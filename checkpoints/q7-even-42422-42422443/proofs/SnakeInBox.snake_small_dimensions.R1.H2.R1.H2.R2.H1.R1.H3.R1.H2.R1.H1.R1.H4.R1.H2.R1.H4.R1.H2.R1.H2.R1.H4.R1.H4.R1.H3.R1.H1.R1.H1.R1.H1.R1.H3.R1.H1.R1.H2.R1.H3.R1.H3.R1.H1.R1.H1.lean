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
private def s19351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107503656) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 1622086) (lf 59927477723149) (lf 59927477723149)) (lf 14967070931) (lf 141304358887615)) (node (node (lf 774704907278172292) (lf 8264979098121896673304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825639449) (lf 96767358402586) (lf 3825639449) (lf 3825639449)) (lf 70925010313297) (lf 3326241)) (node (node (lf 103914654638221) (lf 9150593961442522431532) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 8781641058972081029152) (lf 12819325103) (lf 12819325103)) (lf 1126030764565946594) (lf 3260781)) (node (node (lf 125905692565667) (lf 6936696422425988169736) (lf 125905692565667) (lf 125905692565667)) (lf 15705260170) (lf 16980582645) (lf 810743599766863918))) (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 140747824168986) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12839492374438441811996) (lf 70926889590881)) (node (node (lf 14429642887) (lf 1080962877084827676) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751533025091610) (lf 114360215797796) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1013431976714698912) (lf 3359031)) (node (node (lf 122606352326807) (lf 136355549610104) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557171361) (lf 8707854091473201627184) (lf 106115557171361) (lf 106115557171361)) (lf 132507057823917) (lf 3359103)) (node (node (lf 11745435815) (lf 87970325725196) (lf 11745435815) (lf 11745435815)) (lf 15034097864) (lf 140754200461496) (lf 16107765899))) (node (node (node (lf 2617319431) (lf 16913072252) (lf 2617319431) (lf 2617319431)) (node (lf 1369121227842879528) (lf 129753378816036) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53332690001951) (lf 141304224555201)) (node (node (lf 50031738724379) (lf 6862972514117985091624) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 122058407919676) (lf 68723570860061) (lf 68723570860061)) (lf 16443613413) (lf 3260743)) (node (node (lf 10625756967207516209176) (lf 1117024664285020260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15302557896) (lf 1144046262788374758) (lf 14362435670)) (node (node (lf 101716168319113) (lf 120955675049996) (lf 101716168319113) (lf 101716168319113)) (lf 1761367) (lf 9372081034554964132026) (lf 13423018008))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (node (lf 1387172460931514421) (lf 130855172161606) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 1008928926708973726) (lf 3227913)) (node (node (lf 18143888236557) (lf 9371954888128416448552) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472877) (lf 130856782774366) (lf 139101174472877) (lf 139101174472877)) (lf 6913040425) (lf 3277145)) (node (node (lf 1335331) (lf 114358336749576) (lf 1335331) (lf 1335331)) (lf 1035945575462789254) (lf 1085498367919390896) (lf 774704907143184412)) (node (node (lf 7315267629) (lf 8117360102938608271372) (lf 7315267629) (lf 7315267629)) (lf 8120885273) (lf 141304224653533) (lf 136349911810076)))) (node (node (node (node (lf 155655) (lf 116559775957036) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 1933420) (lf 103915728511117) (lf 103915728511117)) (lf 16846119067) (lf 1153061709118554334)) (node (node (lf 10403111059) (lf 8412670144302153367576) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 122056126218266) (lf 12953526453) (lf 12953526453)) (lf 8657838113) (lf 3326245)) (node (node (lf 846764701413228684) (lf 9150539925943575281722) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325167) (lf 8707655926492527198244) (lf 17114325167) (lf 17114325167)) (lf 1639378441399517284) (lf 3244399)) (node (node (lf 125905692598437) (lf 7674584199774221926408) (lf 125905692598437) (lf 125905692598437)) (lf 6375989319) (lf 16980549861) (lf 1116988374428614702))) (node (node (node (lf 729663413244969092) (lf 105565599039546) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7449485359) (lf 108862389141536) (lf 7449485359) (lf 7449485359)) (lf 121510733455517) (lf 14167680482238421467232)) (node (node (lf 31338296188937) (lf 1080987066340999196) (lf 31338296188937) (lf 31338296188937)) (node (lf 137451705696443) (lf 130852890460196) (lf 137451705696443) (lf 137451705696443)) (lf 15772459235) (lf 3391803)) (node (node (lf 999903581619609754) (lf 1080981572540874836) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695649) (lf 9445669823322025230406) (lf 141300197695649) (lf 141300197695649)) (lf 1080994218402152620) (lf 3309953)) (node (node (lf 15503515811) (lf 108861046964236) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 8389615723) (lf 1026943867054456899))) (node (node (node (lf 11208302727) (lf 136353669906516) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 108863462883376) (lf 132504104607919) (lf 132504104607919)) (lf 105784551419033653416149022) (lf 141303419248833)) (node (node (lf 10404369013426366930962) (lf 1008916278968844328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 120959567364166) (lf 68723839311901) (lf 68723839311901)) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 123705863954585) (lf 1144052859924365436) (lf 123705863954585) (lf 123705863954585)) (lf 15302557828) (lf 1144045712696983726) (lf 1966147)) (node (node (lf 792726454291169416) (lf 6493947545257412608012) (lf 792726454291169416) (lf 792726454291169416)) (lf 122609976631495) (lf 68727329366109) (lf 136349643374616))) (node (node (node (lf 900803497552822404) (lf 136354877866086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134153036562613) (lf 122060555403356) (lf 134153036562613) (lf 134153036562613)) (lf 1843297) (lf 3195149)) (node (node (lf 51129237069837) (lf 8264925065921484406828) (lf 51129237069837) (lf 51129237069837)) (node (lf 7084401006900703232156) (lf 6936714446720102334490) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 197918938923048) (lf 3244381)) (node (node (lf 124255955353763) (lf 130851011411976) (lf 124255955353763) (lf 124255955353763)) (lf 114912455614601) (lf 1666398940121808978) (lf 1134992877333479452)) (node (node (lf 4094009357) (lf 7674737324360576057356) (lf 4094009357) (lf 4094009357)) (lf 8120967193) (lf 139104664527037) (lf 117658348077086)))) (node (node (node (node (lf 548883) (lf 138550008840236) (lf 548883) (lf 548883)) (node (lf 130304812884133) (lf 90170288537626) (lf 130304812884133) (lf 130304812884133)) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 5838675991) (lf 9150548914451132366872) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 103364830920736) (lf 12953526441) (lf 12953526441)) (lf 141302345490641) (lf 3326251)) (node (node (lf 990895282651873420) (lf 1080987068756918336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862567473) (lf 8191246171619522560036) (lf 70922862567473) (lf 70922862567473)) (lf 1639378441399468076) (lf 3359091)) (node (node (lf 125906229502117) (lf 8117414143935113560072) (lf 125906229502117) (lf 125906229502117)) (lf 184724396580942) (lf 16443547829) (lf 131953878720570))) (node (node (node (lf 9463472261) (lf 138550948364346) (lf 9463472261) (lf 9463472261)) (node (lf 130853696299174) (lf 130852622024736) (lf 130853696299174) (lf 130853696299174)) (lf 139103053717661) (lf 141304359002337)) (node (node (lf 101715631349897) (lf 9372062967922403770396) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 120958090969136) (lf 1548349) (lf 1548349)) (lf 1053968771944571042) (lf 3350935)) (node (node (lf 35736342749213) (lf 1080990368768245846) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 9445732873716808532038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1957999) (lf 11275427880)) (node (node (lf 3288670245) (lf 130851279847436) (lf 3288670245) (lf 3288670245)) (lf 14430134419) (lf 16980599019) (lf 1117015860944044099))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 130853695766576) (lf 132504104607913) (lf 132504104607913)) (lf 140202833862871) (lf 9482770506746634698944)) (node (node (lf 120407194820755) (lf 1144024267790204968) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187741) (lf 140750776959046) (lf 106115557187741) (lf 106115557187741)) (lf 6912794663) (lf 3342667)) (node (node (lf 123708011454621) (lf 6493884492663606050824) (lf 123708011454621) (lf 123708011454621)) (lf 12027736546106338197510) (lf 141303419363537) (lf 17046790270)) (node (node (lf 1342104577880981538) (lf 8191048000041778364428) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 122060220809366) (lf 114852675792889672121417788) (lf 98966515908636))) (node (node (node (lf 900812294652502148) (lf 138555109113976) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564857) (lf 129757271130206) (lf 1564857) (lf 1564857)) (lf 6510338129) (lf 3326221)) (node (node (lf 51131384602653) (lf 8264979109117012951084) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592315) (lf 8117414153830718210074) (lf 4362592315) (lf 4362592315)) (lf 7449976939) (lf 3211615)) (node (node (lf 88253503491431971867082756) (lf 90169080578056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876623) (lf 2056419) (lf 1134993976845107230)) (node (node (lf 26941055082509) (lf 8191345237617185357836) (lf 26941055082509) (lf 26941055082509)) (lf 6376104027) (lf 9445872513900345131196) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 126455514972206) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025444) (lf 120956614574106) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12839492374438441861204) (lf 70927023841345)) (node (node (lf 10671546515) (lf 1080956280014962716) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 130852622024736) (lf 16711622825) (lf 16711622825)) (lf 123709890896033) (lf 3309873)) (node (node (lf 10551960982613844549654) (lf 1035945575461994582) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 96718788228421268288241696) (lf 8707709976285125509168) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104127639781) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 9445723832432693313544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 184724396580942) (lf 1056889) (lf 1116998270033264704))) (node (node (node (lf 1155205) (lf 138551351017536) (lf 1155205) (lf 1155205)) (node (lf 26941189365801) (lf 108862657576996) (lf 26941189365801) (lf 26941189365801)) (lf 1135028616763703452) (lf 141304358904001)) (node (node (lf 828750302635278472) (lf 9150341752166807830558) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 140749300564016) (lf 33539064504365) (lf 33539064504365)) (lf 7315693605) (lf 3547567)) (node (node (lf 53330676293663) (lf 1135039062526099552) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 9445732879214366670928) (lf 581699) (lf 581699)) (lf 140203907735787) (lf 12483387450)) (node (node (lf 92919941079177) (lf 90169349013516) (lf 92919941079177) (lf 92919941079177)) (lf 6241820755) (lf 17114816731) (lf 1135043454868357240))) (node (node (node (lf 1188972293469052934) (lf 16107962464) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1080969475564880040) (lf 114362497499206) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 122610245099679) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 8265105207707556298792) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138605) (lf 122060555403356) (lf 106115557138605) (lf 106115557138605)) (lf 130857387704486) (lf 3260753)) (node (node (lf 8265006124671624773784) (lf 90169080578056) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 127008023044231) (lf 141303419347121) (lf 954846693215076376)) (node (node (lf 1417261) (lf 6493992581253686394892) (lf 1417261) (lf 1417261)) (lf 8120885333) (lf 139105067180253) (lf 117658213859356))) (node (node (node (lf 147336437276676) (lf 6862963498122637312024) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564823) (lf 140753327095916) (lf 1564823) (lf 1564823)) (lf 53332689952801) (lf 3293467)) (node (node (lf 103914654638235) (lf 131954818514988) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 8191345245313766752282) (lf 12953575611) (lf 12953575611)) (lf 15906726115) (lf 3514795)) (node (node (lf 95119098552483) (lf 122054918258696) (lf 95119098552483) (lf 95119098552483)) (lf 1486246157188972610) (lf 2007157) (lf 837764098019508268)) (node (node (lf 59926672416781) (lf 1310752) (lf 59926672416781) (lf 59926672416781)) (lf 14967087323) (lf 14093889002893577273406) (lf 13423149096))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 1704016) (lf 103915728511141) (lf 103915728511141)) (lf 16846151899) (lf 141304358756543)) (node (node (lf 85771370446980) (lf 963880281621315608) (lf 85771370446980) (lf 85771370446980)) (node (lf 8120639541) (lf 103364428267546) (lf 8120639541) (lf 8120639541)) (lf 53332555735073) (lf 3195173)) (node (node (lf 121506840682637) (lf 9298167914032467279916) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 6936768495413189017636) (lf 12819325087) (lf 12819325087)) (lf 1941613) (lf 3309933)) (node (node (lf 125906229436579) (lf 9445453616455050592264) (lf 125906229436579) (lf 125906229436579)) (lf 5436465223) (lf 16712114405) (lf 837765197531136046))) (node (node (node (lf 1204363) (lf 123157382692916) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 90170691190816) (lf 1433647) (lf 1433647)) (lf 123709890978005) (lf 70926889590849)) (node (node (lf 7895918115861830975622) (lf 8264979100320919928860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 120957285662756) (lf 105016045559963) (lf 105016045559963)) (lf 1153045214564843680) (lf 3408183)) (node (node (lf 122608365609119) (lf 1135043458961997944) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 8707863098672456384560) (lf 106115557105825) (lf 106115557105825)) (lf 139104396091565) (lf 3383707)) (node (node (lf 11342766215) (lf 90169349013516) (lf 11342766215) (lf 11342766215)) (lf 16107839688) (lf 16712106168) (lf 16107765827))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430828) (lf 130852890460196) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701855) (lf 141303956250849)) (node (node (lf 10404224882845128286226) (lf 7084387486198430908456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 129754989428796) (lf 35738221977645) (lf 35738221977645)) (lf 134706081079461) (lf 3293511)) (node (node (lf 88521357631641) (lf 1117024664419237990) (lf 88521357631641) (lf 88521357631641)) (lf 14228717700) (lf 1080995317913796782) (lf 15033524320)) (node (node (lf 101716705222793) (lf 122055186694156) (lf 101716705222793) (lf 101716705222793)) (lf 5839151175) (lf 2072701) (lf 116558433779736))) (node (node (node (lf 110511187370117) (lf 16107995236) (lf 110511187370117) (lf 110511187370117)) (node (lf 1387172460663054372) (lf 140750776959046) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1144037465621479582) (lf 3293449)) (node (node (lf 33537319477275) (lf 1080989266169593896) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472861) (lf 6936696432321592819738) (lf 139101174472861) (lf 139101174472861)) (lf 8121016361) (lf 3490139)) (node (node (lf 303139) (lf 120955406614536) (lf 303139) (lf 303139)) (lf 126458200121478) (lf 1153054011731607728) (lf 837755301926486044)) (node (node (lf 4094009381) (lf 8707655913298387664908) (lf 4094009381) (lf 4094009381)) (lf 8120967253) (lf 141304224653501) (lf 138548935098396)))) (node (node (node (node (lf 286727) (lf 123156845821996) (lf 286727) (lf 286727)) (node (lf 130304812916909) (lf 1949806) (lf 130304812916909) (lf 130304812916909)) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (node (lf 14161207443) (lf 9150539907251877609496) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 129752707727386) (lf 12416622761) (lf 12416622761)) (lf 123710025212113) (lf 3162411)) (node (node (lf 990879889489084556) (lf 963880284305670208) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 8117414159328276348964) (lf 17114325151) (lf 17114325151)) (lf 1639370194860933164) (lf 3285391)) (node (node (lf 125906229469349) (lf 8117306057544056471560) (lf 125906229469349) (lf 125906229469349)) (lf 7449731143) (lf 16980549845) (lf 1135002772938129454))) (node (node (node (lf 872488965) (lf 116560715481146) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 120957017227296) (lf 131403519221927) (lf 131403519221927)) (lf 139103322218709) (lf 14167680481138641207360)) (node (node (lf 2214797321) (lf 8486529180390187106332) (lf 2214797321) (lf 2214797321)) (node (lf 1126004373065261210) (lf 103365904662576) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15369789603) (lf 3522875)) (node (node (lf 999903581552459926) (lf 9150548947436481200212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197630113) (lf 8781641079862801956934) (lf 141300197630113) (lf 141300197630113)) (lf 1135039063399415980) (lf 10201686040)) (node (node (lf 15503581351) (lf 120955675049996) (lf 15503581351) (lf 15503581351)) (lf 14698586323) (lf 8389615707) (lf 131956428857440))) (node (node (node (lf 13355786375) (lf 138552693194836) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766697) (lf 114361021104176) (lf 106114751766697) (lf 106114751766697)) (lf 123710025195735) (lf 9482770506747171700960)) (node (node (lf 120407194837147) (lf 131954818482216) (lf 120407194837147) (lf 120407194837147)) (node (lf 95507501207548606221221916) (lf 122059079008326) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1892455) (lf 3244363)) (node (node (lf 123708011454623) (lf 76974940848136) (lf 123708011454623) (lf 123708011454623)) (lf 1630279) (lf 141303419363565) (lf 16644137080)) (node (node (lf 828759099802173576) (lf 6936669403027247153164) (lf 828759099802173576) (lf 828759099802173576)) (lf 122609976631447) (lf 68726792364093) (lf 92369446043676))) (node (node (node (lf 900812293645844612) (lf 16644964472) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134152768102564) (lf 129757136912476) (lf 134152768102564) (lf 134152768102564)) (lf 6510338141) (lf 3244301)) (node (node (lf 51131384569883) (lf 1080959579623637036) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 7305649328194964455450) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 197920146898984) (lf 3277149)) (node (node (lf 1351717) (lf 140746616209416) (lf 1351717) (lf 1351717)) (lf 14027399305) (lf 2056437) (lf 864777999202385950)) (node (node (lf 7315365933) (lf 8191246158425383026700) (lf 7315365933) (lf 7315365933)) (lf 1549304248956272724) (lf 139104664395965) (lf 123155906297886)))) (node (node (node (node (lf 548899) (lf 139649520484396) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 96767358402586) (lf 130303739076749) (lf 130303739076749)) (lf 53332555767837) (lf 2105473)) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 120957017227296) (lf 12953526425) (lf 12953526425)) (lf 123710025113761) (lf 3178801)) (node (node (lf 990895282853224588) (lf 1080989267780206656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 70922862567457) (lf 9445624768634053771300) (lf 70922862567457) (lf 70922862567457)) (lf 132507057873125) (lf 3506547)) (node (node (lf 125906229436549) (lf 8707754990291166740488) (lf 125906229436549) (lf 125906229436549)) (lf 184724396580942) (lf 16443416757) (lf 1135009370007896122))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (node (lf 130854635831471) (lf 140748226822176) (lf 130854635831471) (lf 130854635831471)) (lf 1135030266232520916) (lf 141304359002305)) (node (node (lf 87971199107208) (lf 6862945487022662680606) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026805) (lf 122057602613296) (lf 35738222026805) (lf 35738222026805)) (lf 1876069) (lf 3375425)) (node (node (lf 53328528793629) (lf 1117024663345496150) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 8191345275000580702288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13503584176538450182222) (lf 11543863340)) (node (node (lf 2751766537) (lf 140746884644876) (lf 2751766537) (lf 2751766537)) (lf 14698569875) (lf 16980599003) (lf 1135030260728823904))) (node (node (node (lf 1188963496369373188) (lf 139652339056726) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8855301943827497320616) (lf 108864268189756) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123710025162911) (lf 9482770504547611443392)) (node (node (lf 120409073901723) (lf 7896161319033439420456) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021045) (lf 120960238452816) (lf 139100906021045) (lf 139100906021045)) (lf 131407143526599) (lf 3178833)) (node (node (lf 123708011454617) (lf 7305541231908302716936) (lf 123708011454617) (lf 123708011454617)) (lf 127008023060679) (lf 141303419363505) (lf 711652313336627224)) (node (node (lf 1342130966160048162) (lf 9445426597056309575692) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 118211594469526) (lf 114852675792886373586534460) (lf 102265050841116))) (node (node (node (lf 1155211) (lf 139654620758136) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 130856782774366) (lf 1515687) (lf 1515687)) (lf 8657838175) (lf 3162395)) (node (node (lf 51131384569869) (lf 1080966176693501996) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592303) (lf 8191246166121964421146) (lf 4362592303) (lf 4362592303)) (lf 893035) (lf 3244383)) (node (node (lf 88255274414894044227608610) (lf 96766150443016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 745539) (lf 2056403) (lf 1144001176099864606)) (node (node (lf 59926672416805) (lf 8707854071681992327180) (lf 59926672416805) (lf 59926672416805)) (lf 6241869851) (lf 9445872513900345000124) (lf 95668786282536)))) (node (node (node (node (lf 1335429) (lf 16107552814) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 122056126218266) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12839366271999406669852) (lf 70927023808609)) (node (node (lf 14429642899) (lf 9150341751067296202780) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 96768029491236) (lf 16711622809) (lf 16711622809)) (lf 141302345474209) (lf 3375413)) (node (node (lf 88521357615255) (lf 131956429357152) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421857) (lf 7674737344151785357360) (lf 106115691421857) (lf 106115691421857)) (lf 130307900350637) (lf 3375485)) (node (node (lf 8412526037914533249156) (lf 9445732839631948070920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 22549364817) (lf 991289) (lf 1135012668542779456))) (node (node (node (lf 1351813) (lf 139650862661696) (lf 1351813) (lf 1351813)) (node (lf 35737416622125) (lf 114360215797796) (lf 35737416622125) (lf 35737416622125)) (lf 1135030266232471708) (lf 141304224751841)) (node (node (lf 101165808427144) (lf 9297915704756752678942) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064504349) (lf 108864268189756) (lf 33539064504349) (lf 33539064504349)) (lf 15906676963) (lf 3162439)) (node (node (lf 35736342732825) (lf 1144046261780856928) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369674953) (lf 9445732885811436437596) (lf 15369674953) (lf 15369674953)) (lf 140203907735783) (lf 12886040640)) (node (node (lf 97318121824393) (lf 96766418878476) (lf 97318121824393) (lf 97318121824393)) (lf 14832804051) (lf 17114816699) (lf 1144050654123114616))) (node (node (node (lf 1188972293469052932) (lf 136354475212896) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1080969475564863656) (lf 120959567364166) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 140202699612319) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 9150548923247225389096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 129757136912476) (lf 106115557138589) (lf 106115557138589)) (lf 127008761233574) (lf 3293521)) (node (node (lf 1008911880453079196) (lf 96766150443016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 126458200129735) (lf 132507057660081) (lf 1008889888743620632)) (node (node (lf 3288703013) (lf 8117306059743079727116) (lf 3288703013) (lf 3288703013)) (lf 5839167513) (lf 139105067180221) (lf 123155772080156))) (node (node (node (lf 147337511018500) (lf 7822194189957278826520) (lf 147337511018500) (lf 147337511018500)) (node (lf 1368215) (lf 140753461313646) (lf 1368215) (lf 1368215)) (lf 6510321745) (lf 3326235)) (node (node (lf 121506840682651) (lf 8265096202707324796972) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 9445723842328297963546) (lf 12953575599) (lf 12953575599)) (lf 16846266603) (lf 3309929)) (node (node (lf 99517145063587) (lf 129751499767816) (lf 99517145063587) (lf 99517145063587)) (lf 1925339) (lf 8389599349) (lf 963864887586111532)) (node (node (lf 33538124849165) (lf 1343524) (lf 33538124849165) (lf 33538124849165)) (lf 14832853203) (lf 141304358985967) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1802332) (lf 97318390243469) (lf 97318390243469)) (lf 14967070875) (lf 140204578824415)) (node (node (lf 94567463469188) (lf 7896161310237346398232) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362543129) (lf 108861986488346) (lf 4362543129) (lf 4362543129)) (lf 8657838161) (lf 3227941)) (node (node (lf 121508719763613) (lf 9150449847353957941294) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325179) (lf 7674638258362913259556) (lf 17114325179) (lf 17114325179)) (lf 68726792478765) (lf 3342701)) (node (node (lf 99517413531813) (lf 6936714436824497684488) (lf 99517413531813) (lf 99517413531813)) (lf 6376005711) (lf 16712114389) (lf 864786795295408174))) (node (node (node (lf 1335435) (lf 16107601972) (lf 1335435) (lf 1335435)) (node (lf 3288719399) (lf 96767761055776) (lf 3288719399) (lf 3288719399)) (lf 139103322218715) (lf 70926889394241)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 122056797306916) (lf 138001394393243) (lf 138001394393243)) (lf 1153045214430625952) (lf 3506487)) (node (node (lf 855771900802187414) (lf 8265105231896812109908) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197728417) (lf 8191291226307494019142) (lf 141300197728417) (lf 141300197728417)) (lf 139104127590573) (lf 3211649)) (node (node (lf 15503532199) (lf 96766418878476) (lf 15503532199) (lf 15503532199)) (lf 16107962577) (lf 17181909176) (lf 1008922874092453972))) (node (node (node (lf 4764917767) (lf 123159530176596) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381414440) (lf 140748495257636) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825364418591) (lf 141303956250817)) (node (node (lf 10404368998033204142098) (lf 7822257249148155150376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311925) (lf 140750105870396) (lf 68723839311925) (lf 68723839311925)) (lf 15906676901) (lf 3342663)) (node (node (lf 106113677910173) (lf 1135043461646352504) (lf 106113677910173) (lf 106113677910173)) (lf 15302459524) (lf 1144046262788374702) (lf 15301959780)) (node (node (lf 6789194545579406164104) (lf 140746884644876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6376054855) (lf 70926889492573) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 136354743648356) (lf 110512261243017) (lf 110512261243017)) (node (lf 103916265447589) (lf 129756331606096) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621446814) (lf 3326217)) (node (node (lf 51129505521691) (lf 1080990365681238056) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 8117288053041151606810) (lf 139100905971885) (lf 139100905971885)) (lf 8120999977) (lf 3178845)) (node (node (lf 11208532131) (lf 122054918258696) (lf 11208532131) (lf 11208532131)) (lf 14027399367) (lf 1153054011597390000) (lf 864776899690758172)) (node (node (lf 3020201997) (lf 7305757406889440149516) (lf 3020201997) (lf 3020201997)) (lf 6510256153) (lf 141304224522429) (lf 139648446742556)))) (node (node (node (node (lf 548871) (lf 16107536428) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 2097280) (lf 130304007577741) (lf 130304007577741)) (lf 1810525) (lf 1153061709118423230)) (node (node (lf 14161240211) (lf 8265105198911463276568) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 130852219371546) (lf 12416622745) (lf 12416622745)) (lf 141302345490653) (lf 3195179)) (node (node (lf 990895282853224602) (lf 1008916280579457088) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1581121) (lf 8707709969688055742500) (lf 1581121) (lf 1581121)) (lf 1639378441399517228) (lf 3309935)) (node (node (lf 125905424130181) (lf 7674638242969750470664) (lf 125905424130181) (lf 125905424130181)) (lf 7449862223) (lf 16980549813) (lf 864793392365174842))) (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (node (lf 131404458762415) (lf 122056528871456) (lf 131404458762415) (lf 131404458762415)) (lf 123709890928797) (lf 141304359002361)) (node (node (lf 3825410057) (lf 9150611967044938924060) (lf 3825410057) (lf 3825410057)) (node (lf 137451571470490) (lf 108863462883376) (lf 137451571470490) (lf 137451571470490)) (lf 15504007331) (lf 3178813)) (node (node (lf 1318945) (lf 9150593983432754987092) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 9445723866517553774662) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1135037413930598572) (lf 10470121500)) (node (node (lf 1384489) (lf 122055186694156) (lf 1384489) (lf 1384489)) (lf 14295916691) (lf 8389615675) (lf 131956428505155))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (node (lf 132503030833321) (lf 120958090969136) (lf 132503030833321) (lf 132503030833321)) (lf 140202833862875) (lf 9482770506747171700928)) (node (node (lf 120407060603027) (lf 1117002670025932840) (lf 120407060603027) (lf 120407060603027)) (node (lf 95509714830349899919622172) (lf 129755660517446) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6913024071) (lf 3260747)) (node (node (lf 106113677893785) (lf 76974940848136) (lf 106113677893785) (lf 106113677893785)) (lf 12027736550504854511682) (lf 132507192107217) (lf 16643981379)) (node (node (lf 828759099802157192) (lf 7674539165976971395084) (lf 828759099802157192) (lf 828759099802157192)) (lf 122609976533143) (lf 114852675792889672658419772) (lf 94568469331996))) (node (node (node (lf 7379454317793297612932) (lf 16913399932) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134153036538020) (lf 130856648556636) (lf 134153036538020) (lf 134153036538020)) (lf 53332690051153) (lf 3260685)) (node (node (lf 33537319477261) (lf 9297942734051098345516) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 6936768489915630878746) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 197920146882600) (lf 3342685)) (node (node (lf 55528357437477) (lf 84671522357256) (lf 55528357437477) (lf 55528357437477)) (lf 114362699792520) (lf 2007267) (lf 109961767116830)) (node (node (lf 7315234829) (lf 9445624755439914237964) (lf 7315234829) (lf 7315234829)) (lf 1549304248956272664) (lf 139104127525053) (lf 136350046027806)))) (node (node (node (node (lf 1106053) (lf 105564793733166) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 103364428267546) (lf 130304812884109) (lf 130304812884109)) (lf 68725987057693) (lf 70927023841401)) (node (node (lf 10671562903) (lf 8412471988117571960860) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 122056528871456) (lf 16711688377) (lf 16711688377)) (lf 141302345490593) (lf 3211569)) (node (node (lf 1302559) (lf 1117024661869101120) (lf 1302559) (lf 1302559)) (node (lf 70922862469153) (lf 8707854084876131860516) (lf 70922862469153) (lf 70922862469153)) (lf 139104396091627) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 8781541966586139164680) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 22549241934) (lf 9298276040562678857908) (lf 1008911878976176192))) (node (node (node (lf 1122437) (lf 16107700288) (lf 1122437) (lf 1122437)) (node (lf 1071961176731410598) (lf 96768029491236) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1008927827197329564) (lf 141304358969537)) (node (node (lf 101165808427158) (lf 7822176178857304195102) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026797) (lf 129754184122416) (lf 35738222026797) (lf 35738222026797)) (lf 7315693667) (lf 3408193)) (node (node (lf 35736342749209) (lf 9150621011627589025888) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933327044768) (lf 9445723872015111913552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13503516619794991923246) (lf 11678081070)) (node (node (lf 3288670217) (lf 84671790792716) (lf 3288670217) (lf 3288670217)) (lf 981902380739747986) (lf 16980598971) (lf 1144037459983581280))) (node (node (node (lf 1188972292462395396) (lf 125359358771296) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1080961229026328744) (lf 120958896275516) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202833862815) (lf 9482761497348356702400)) (node (node (lf 6862900449933387776138) (lf 8265096200508301541416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 122059750096976) (lf 139100906021037) (lf 139100906021037)) (lf 131407143297191) (lf 3211601)) (node (node (lf 864779649745649816) (lf 1114120) (lf 864779649745649816) (lf 864779649745649816)) (lf 118210990497927) (lf 132507191877809) (lf 774702708119928856)) (node (node (lf 1342130966965370924) (lf 6936696424625011425292) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 122060220711062) (lf 141304224768237) (lf 105563585773596))) (node (node (node (lf 1269899) (lf 139654889193596) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 140752387571806) (lf 1515671) (lf 1515671)) (lf 6510338081) (lf 3195163)) (node (node (lf 10478164998020239958042) (lf 9297996777246626889772) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523358271) (lf 9445624763136495632410) (lf 8523358271) (lf 8523358271)) (lf 909419) (lf 3277151)) (node (node (lf 88255274378863047984037892) (lf 103363220307976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 876611) (lf 1859795) (lf 109962438205480)) (node (node (lf 33538393350157) (lf 9445723834631716569100) (lf 33538393350157) (lf 33538393350157)) (lf 6376087579) (lf 2089087) (lf 102265856147496)))) (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025420) (lf 129752707727386) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12839492374438441861148) (lf 70927023808577)) (node (node (lf 10671546503) (lf 6862963500321660567580) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 103365099356196) (lf 1531963) (lf 1531963)) (lf 141302345375905) (lf 3391797)) (node (node (lf 105014166282395) (lf 131956697792612) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 8117459201921619902512) (lf 106115691323553) (lf 106115691323553)) (lf 139104127639725) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 1146892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 132506252353737) (lf 17181909236) (lf 1144019867797536832))) (node (node (node (lf 1105927) (lf 15034024032) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 120957285662756) (lf 35737416622121) (lf 35737416622121)) (lf 1826911) (lf 141304224751809)) (node (node (lf 1269787) (lf 9150539910550412492830) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 114361826410556) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681061) (lf 3211591)) (node (node (lf 53330676293657) (lf 9372063005305799114848) (lf 53330676293657) (lf 53330676293657)) (lf 15369576581) (lf 132507192058031) (lf 1638539)) (node (node (lf 101716705222821) (lf 103363488743436) (lf 101716705222821) (lf 101716705222821)) (lf 16443482325) (lf 16846250171) (lf 1144052853146370172))) (node (node (node (lf 110511187370119) (lf 138553498501216) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 122059079008326) (lf 1482805) (lf 1482805)) (lf 140202699579551) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 1080987067146305576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 130856648556636) (lf 139101174472885) (lf 139101174472885)) (lf 130857387475110) (lf 3342673)) (node (node (lf 1008911880453079192) (lf 103363220307976) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 117661167575174) (lf 141303419117745) (lf 1116976279800709144)) (node (node (lf 4094042157) (lf 8707601870102859120652) (lf 4094042157) (lf 4094042157)) (lf 8120967255) (lf 139105067049149) (lf 125354795368476))) (node (node (node (lf 147337511141389) (lf 8264916047727113371672) (lf 147337511141389) (lf 147337511141389)) (node (lf 104465954029718) (lf 87971265249306) (lf 104465954029718) (lf 104465954029718)) (lf 8657838173) (lf 3375389)) (node (node (lf 103914386186381) (lf 9150539918246993887276) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 8117414157129253093408) (lf 12953575583) (lf 12953575583)) (lf 16040943843) (lf 3178861)) (node (node (lf 125905424130211) (lf 130851011411976) (lf 125905424130211) (lf 125905424130211)) (lf 1794187) (lf 8121131061) (lf 1008900883859898412)) (node (node (lf 59927477723173) (lf 1441840) (lf 59927477723173) (lf 59927477723173)) (lf 16846135515) (lf 141304358985951) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 1818718) (lf 130304007577765) (lf 130304007577765)) (lf 14698569883) (lf 140203773386943)) (node (node (lf 94568470126730) (lf 8265096191712208519192) (lf 94568470126730) (lf 94568470126730)) (node (lf 8120705081) (lf 120956614574106) (lf 8120705081) (lf 8120705081)) (lf 6510223393) (lf 3309861)) (node (node (lf 121508719730829) (lf 8412670162993851039802) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 8117360116132747804708) (lf 12819226783) (lf 12819226783)) (lf 68726792429613) (lf 3211631)) (node (node (lf 95119098552453) (lf 7305649318299359805448) (lf 95119098552453) (lf 95119098552453)) (lf 7449747535) (lf 16712114357) (lf 131953073414190))) (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 103364830920736) (lf 4228259887) (lf 4228259887)) (lf 139103053766869) (lf 70926620958785)) (node (node (lf 1677910025) (lf 9371783744745506291740) (lf 1677910025) (lf 1677910025)) (node (lf 104466222637210) (lf 129753378816036) (lf 104466222637210) (lf 104466222637210)) (lf 15504023779) (lf 3359035)) (node (node (lf 999887088878043286) (lf 8412679184486756958292) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197695665) (lf 8781587036667273412678) (lf 141300197695665) (lf 141300197695665)) (lf 1135039063399416036) (lf 3277185)) (node (node (lf 11745419427) (lf 103363488743436) (lf 11745419427) (lf 11745419427)) (lf 131956429430984) (lf 8523849851) (lf 1117009265149542484))) (node (node (node (lf 10134560903) (lf 125358553464916) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 103365904662576) (lf 106114751783081) (lf 106114751783081)) (lf 105785658228184424664186958) (lf 141303956119745)) (node (node (lf 10404369013426501156891) (lf 1080969474959999016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 114362497499206) (lf 68723839311917) (lf 68723839311917)) (lf 16443547813) (lf 3162443)) (node (node (lf 106113677910169) (lf 1144050660901109880) (lf 106113677910169) (lf 106113677910169)) (lf 125358554284164) (lf 1144046262788341934) (lf 1966219)) (node (node (lf 828759099802173604) (lf 5903651734897633214476) (lf 828759099802173604) (lf 828759099802173604)) (lf 5839052823) (lf 70926889361469) (lf 16107372568))) (node (node (node (lf 756688309476966532) (lf 16108011622) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103366442524836) (lf 140751448047696) (lf 103366442524836) (lf 103366442524836)) (lf 1144036915530088606) (lf 3178765)) (node (node (lf 33537051025421) (lf 1117024660258488360) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 6493992588950267789338) (lf 139100905971869) (lf 139100905971869)) (lf 197920146899044) (lf 3195229)) (node (node (lf 15235063971) (lf 129751499767816) (lf 15235063971) (lf 15235063971)) (lf 13490512009) (lf 1007733) (lf 109961632899100)) (node (node (lf 7315234853) (lf 8117414146134136815628) (lf 7315234853) (lf 7315234853)) (lf 8120868889) (lf 139104664527069) (lf 116558836432926)))) (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 87971265249306) (lf 103915460010125) (lf 103915460010125)) (lf 68725718605853) (lf 1153061708313116862)) (node (node (lf 115459056910483) (lf 1080981568514342936) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622837) (lf 140747824168986) (lf 16711622837) (lf 16711622837)) (lf 123710025212065) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 1117002671636545600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221944865) (lf 7674737337554715590692) (lf 35738221944865) (lf 35738221944865)) (lf 13429788191944845590572) (lf 3342703)) (node (node (lf 99517413499013) (lf 8117360100739585015816) (lf 99517413499013) (lf 99517413499013)) (lf 1712209) (lf 16443547861) (lf 1008908580441292858))) (node (node (node (lf 2483134469) (lf 136351925076026) (lf 2483134469) (lf 2483134469)) (node (lf 104465417232550) (lf 129753110380576) (lf 104465417232550) (lf 104465417232550)) (lf 139103322218653) (lf 141304359002353)) (node (node (lf 88520954929289) (lf 9150620974244193681436) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451705688218) (lf 114361021104176) (lf 137451705688218) (lf 137451705688218)) (lf 15772442787) (lf 3195197)) (node (node (lf 18144022470681) (lf 9150593984532266614870) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545776) (lf 8781650087062056714310) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1135039063399366828) (lf 10604339230)) (node (node (lf 26940786647049) (lf 129751768203276) (lf 26940786647049) (lf 26940786647049)) (lf 14698602707) (lf 17114833147) (lf 1117015862219309152))) (node (node (node (lf 13356032135) (lf 16107880534) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607917) (lf 122057602613296) (lf 132504104607917) (lf 132504104607917)) (lf 123710025195679) (lf 9482770506747171569856)) (node (node (lf 120409073885339) (lf 1135017068535447592) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187765) (lf 130855172161606) (lf 106115557187765) (lf 106115557187765)) (lf 7449927751) (lf 3293515)) (node (node (lf 123705863938201) (lf 6051162634893771505672) (lf 123705863938201) (lf 123705863938201)) (lf 12027664488512300269574) (lf 132507192107185) (lf 16912572540)) (node (node (lf 3959808045) (lf 8117261023746805940236) (lf 3959808045) (lf 3959808045)) (lf 122060220809414) (lf 114852675792889672658288700) (lf 95667980976156))) (node (node (node (lf 900812294652502150) (lf 17047617662) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1396149973103722518) (lf 140752253354076) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 70925010329693) (lf 3293453)) (node (node (lf 51129505521677) (lf 7084387488397454164012) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808193998979228) (lf 8117360110635189665818) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1925227) (lf 3162463)) (node (node (lf 55528894308389) (lf 87970057289736) (lf 55528894308389) (lf 55528894308389)) (lf 745551) (lf 2007251) (lf 1008893187278503966)) (node (node (lf 33538393350181) (lf 8117504218126684389388) (lf 33538393350181) (lf 33538393350181)) (lf 1794139) (lf 9445872513900345131228) (lf 139648580960286)))) (node (node (node (node (lf 1138821) (lf 125356003328046) (lf 1138821) (lf 1138821)) (node (lf 846773498580074636) (lf 108861986488346) (lf 846773498580074636) (lf 846773498580074636)) (lf 68725718556701) (lf 70927023841377)) (node (node (lf 14429659287) (lf 8486258964412544385052) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 129753110380576) (lf 12416524441) (lf 12416524441)) (lf 141302345474257) (lf 3260721)) (node (node (lf 52229017165851) (lf 1135039060378615872) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228421268288241712) (lf 8117414165925346115632) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132507057873069) (lf 3187075)) (node (node (lf 8412526040113757855906) (lf 8191345235418162102280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 184724396580942) (lf 991349) (lf 131954281373760))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 103365099356196) (lf 1450033) (lf 1450033)) (lf 1135030266232520860) (lf 141304358904033)) (node (node (lf 101165338640520) (lf 8264898036627138740254) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311931) (lf 130853695766576) (lf 68723839311931) (lf 68723839311931)) (lf 7852630117) (lf 3522881)) (node (node (lf 53328528793625) (lf 1117024664016584800) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 8781650092559614853200) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507192090855) (lf 12080734260)) (node (node (lf 97318121824421) (lf 87970325725196) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 17114816747) (lf 136355549110392))) (node (node (node (lf 9740061028098481635332) (lf 126458870415456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880044) (lf 130854501072956) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 140202699612375) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 9150539916047970631720) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021021) (lf 130855843250256) (lf 139100906021021) (lf 139100906021021)) (lf 130857387704518) (lf 3244369)) (node (node (lf 1008894837821505688) (lf 84671522357256) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 127007083520135) (lf 141303419347153) (lf 864774700667502616)) (node (node (lf 1342130966965354530) (lf 8117288045344570212364) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6510272597) (lf 141304224768221) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 900812294651707416) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 130857722298476) (lf 1564839) (lf 1564839)) (lf 70925010329681) (lf 3277083)) (node (node (lf 88521223397517) (lf 8265006130714777223212) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 8117504225823265783834) (lf 4228341791) (lf 4228341791)) (lf 16040960235) (lf 3318163)) (node (node (lf 88255274414894044227608580) (lf 120955406614536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 876635) (lf 137455329886418) (lf 783720902490964012)) (node (node (lf 59927477755949) (lf 1261594) (lf 59927477755949) (lf 59927477755949)) (lf 104576584825608357357961242) (lf 70927023726687) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 130852219371546) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 12839492372788973043740) (lf 70927023611969)) (node (node (lf 14429708439) (lf 900814493943431196) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 108862657576996) (lf 4094124059) (lf 4094124059)) (lf 1153045214564942032) (lf 3522869)) (node (node (lf 122606352326811) (lf 1117019164847833190) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744801) (lf 8191246178216592326704) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091621) (lf 3539325)) (node (node (lf 8412526040113757855876) (lf 84671790792716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 131956429430984) (lf 140754200461496) (lf 117661167083606))) (node (node (node (lf 1543577607) (lf 1966280) (lf 1543577607) (lf 1543577607)) (node (lf 35737416605737) (lf 122056797306916) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701911) (lf 141304224686305)) (node (node (lf 32437673631771) (lf 8412724190796216795166) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 120958896275516) (lf 68723570860077) (lf 68723570860077)) (lf 15369789605) (lf 3227975)) (node (node (lf 10625756950164884652056) (lf 1080990369707769956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15369674885) (lf 140203907735727) (lf 14228217940)) (node (node (lf 97318121808009) (lf 108861046964236) (lf 97318121808009) (lf 97318121808009)) (lf 134155184283858) (lf 16846119099) (lf 92369177608216))) (node (node (node (lf 110512261111943) (lf 139653010145376) (lf 110512261111943) (lf 110512261111943)) (node (lf 11363716799950966136868) (lf 129755660517446) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1144037465621479638) (lf 3211529)) (node (node (lf 1286173) (lf 9150593959243499175976) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 140752253354076) (lf 106115557073053) (lf 106115557073053)) (lf 8121016421) (lf 3227993)) (node (node (lf 1008911880453062808) (lf 108860778528776) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 126457260597382) (lf 1153054011731837104) (lf 1134990678310223896)) (node (node (lf 3288702989) (lf 7305703363693911605260) (lf 3288702989) (lf 3288702989)) (lf 6510272537) (lf 141304224719085) (lf 16107405340))) (node (node (node (lf 1206988891270258692) (lf 9150359763266782461976) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362543157) (lf 90170288537626) (lf 4362543157) (lf 4362543157)) (lf 6510321697) (lf 3490079)) (node (node (lf 121506572230797) (lf 1080987067414741036) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 8191345248612301635616) (lf 17114341567) (lf 17114341567)) (lf 16846282987) (lf 3195245)) (node (node (lf 99517413499043) (lf 8191047997842755108872) (lf 99517413499043) (lf 99517413499043)) (lf 1925259) (lf 8389566549) (lf 1116987274916986924)) (node (node (lf 59926403915789) (lf 1540156) (lf 59926403915789) (lf 59926403915789)) (lf 14832853147) (lf 141304358887647) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p19351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191e3a58be50e5504e63098b57176104c65f7810b825204dc096807500e6042c09886470f3604e43b54647957204dc3a8861d17a21d2c3a9874e8263042c55c812906fa118c5f3876f0ed6187c3b9410b82520df4323812d00ea01cc3a08131091a042a317c69d04c104a6094874682732f9c3ca848b15de042c3b24129826e04b403a873d0c5e18dc3cd87b302721d7c09487708e7b04b43ab8bbd026e1d3c39e8795825a2f242524757957212245ea87948ea70a6c5ab464788c61d02092c07505fa027c09242df85be1e545e6875a85bf0b7c3a9875685bf04f45d9413b85fe18e419a413782761d0c16f8647026e1caa323c74105be04ec09686468e8304b403a812717d104de0968075026e1cbc17e8125013e0f7c3a046478526024c05a4451886e2bba049c025002e007404b809285bf04ec09687430e762f4c09e86b30e56025405a413b85be04ec39d42df8c8e2f740968451066a0be45f68bf1177e0ccc39a87390e5a073e16f81cf0e652fc6097872a97db2f74096845117d70cd413c80b488a32f7455c82950526191c5f3874b0e5618543a8845117cb0f843a046478c8e1cba5dfc2fb177d2f7609d8bdd0e752bbe03a807317da27240778aee97bb19243a34721817e0a82323c13b025a01d409384530e421d0439d82fd0c8e04943a5809507c21caa390c12d02760c5c39d46b380ea17e613a827102490c5e03a8bdc827704b409d8ab90c320c5c5de8750862f2fac397413b8c262fac5f2812d00ea01cc3978bbd024e10f43a885a717de0bd42fc872b0e4204ec14287230e5a1acc08782b1062d2fbe03a812d012a049413880b497db038407289e097d72f94186812d00ea01cc08a810b02611cf61ce873c97cb2f945f5848d15722f4431188d70e952fae5f28be98e5e2f9e5278075022e284a5f2c12d00ea2ef4093848d157218643a84799972e1e625f1c2990b3d2f8613c833497bf05441994bdd85fa0cd413a812497b72d1c3334bd987d21caa5ebc3a907a51d563be877f07d21d5235bc6b70d721c7a5eac12d00ea009400b801d17a6049c22e830b024a024c3a1813d0e552f4e39781390e852f4639781350e552f3e39186a68ea704e43a94bcd826a04f43b7475f8f6604f43af4bcb860e08ba5e4c42f02631cb4098872e977701cc4d04bb18e761d2c30e87508bdf0bec2f74b95972a1cb23dbc29916ad17be0d08247045d147e2c4851f0bdd1eae2b985f286130c242a147978f561edc3138796975316245d44bad80e62eb25bbc29105fe094419747b596ee2ec43da469f860a2eea32cc6590d3d2f1e2d78608826304c439d49c380ea01cc4fc8bc7138603845444bc780ea045c4fb4b9b885e05445cd4bc585ba0a245e1c58d04d12e6e03a807317352f063a786230e752efe19a8273045d2ef603a8455024d2eee03a85bb055d2ee6039824f043a01cc0128017049e14840cd82168f6b1e7431387b4976f16242f94bb58336087a5d9c1370ed52ec630d861d0f2914fe29f8230974701d45d14baf851209a25d6c52304392eae0708a829753147c2f84b97972e1ecc3118794972f1884313879a825302541858124824f049c13c8128972b01d40398b95172d2e9e54180e9157d2e962c685f2972f01d40398ba4972b2e545cb4ba5972a2a1a5d1c2f9054d1c462c3828f0b3d196e32d87110ad11ad625384da8d3b1ad438e869c974316ec30646a18cb61a841374b9f835614f426e4b9d81de29f25cdc2e3021d2e662c8826a972f29f407789b4972b2e4c4db80e513812e4e07480e115251eee0f281e713c51ee63dc87bb0c321e625c8cb0903da27625c7c6250f7121fe0f684f30a1908ce2d7860a846308c413b823290f721fc1f1887a8b6b16d41564b8d812e2e2e1d483d0971315c42644b5184de2d443594337835212b426c40bb8ad615cc1df40b3817609d40594333866e09c41994b878532251e2c285a2928b24544a28619128d2e16081803901051bee14b81ca8caf195c37d408580e6084c01b808497070a440e58b8184ee0cba5bfc2950b492df601c834496f701cc01c808496f30a642d24b778f761ebc30f879891b3236413c860e91bf14e41c083af08ae16e41e882790c19236e102808491b30f442b98608839b069426e41c9839209cc0e648918532168a049c09501261184445c37d0051221e443888b11220f5c44948d78536169246ac29b0b45234e46988db11be0f5c46b48d391a623641ec88d491a70f741f188d2910f221444683d9110d22161ee83e311092dd62c1859c96e701ec5b8c24116df19a438c869496db01cc0424b6b8e2e1a2a375c70b0dd52da601681b300a91a3e32b868e96cf13dc1c04b658ab60e92343c6f70d0d2d8e200857696c3153427b85288d1b1c643464b5f880a0e02342c02f0d0a01ea5aec1af16b7010c02a4b5989ea08a40e94b578b0216825aac297038d1aee38b86ba96a713cc2854b518e461a825a7c1bf00d52d3634587170ccd2d2e2a683a296830c2c2d78b40969302bc13e4b478e2e19ca5a2c7030dee19ba342c1750cd61c543424b438972142a5a0c4550c62183259fc1a504f9063618285bb055505f60be818d00512cf614b809707a602dc025806506bd250e149814d0169239e4a184e111cd249e0d284d891130f8c1f483dd1112249c0c3c09707a105e60bc81870051) (ReplayFast.packedGroup 6 0xedc1a4476f86f61dba608c5c50a19303e5c6835c981b197435d834e9817074c348831695fb00e40414285850a2bf25a8c4d309612cf61bb841c898f12fc2638576965f10143b74afd96a20c62558c5ff0ca1236e0578712910b00d4025836700d51ca65a383f3019200443524727899e0d4238ec02b00f11c660fc879a8e2f16ec18282a88e2b123c55847138376070c13e470b87522cf237cc38307291bde0ed87ba8ddf01cc46d46b987d222121a6c33906990d4619c8350869f0ce41a746b195fa0e0c59746ab8d721aaa348c6b10d211a2635886888cf71ac433d46c98e321b22341c7190d050fde37c83f68d531c7435446e38dee1ca2370c70b0e4d1b7e38586e08d9f1c5436f46bf8e2a1afa352c7170d491b3638b86ee8ad31c4c2b443f78dc60fda1bcc6cd06f11b2e36583788d931b241bc46c78d9e0de2352c6c706f109be352826e8d471a8c137412780ea049a5bbc0f701051ace1d886b28c7318e45bb40d980ea036206ac07501a9036e03a80da81bb01d406e40d780ea035a043c073010d02060398080810701cc04146f58e161bd2604c03b077a131c1a44b2787fa2c9a603c59910d51c3637b870c980b0db41a24c03808e012413e479d80e61e725c2c4cf09cd2cee0398103167519c601586708ccb1ac43324b3780e62e12338c07900e319c435886dd072901be037801500e1067e2e5841c832f010c4e7401b833e006c0cb4b2787f615da57ecb2707120e2c59b4af1821e1f3233ac7190ce92b8e148832c93972b8c4ea89cb01ca279a571cae301c203bc5784ae395fa03a45714c018cbe19a638c866897ff02ac05987c697fb0c545624bfb80760d125f3c02b17cd2be61fc843493e30f9420f49d195f227c407589d095f3039c0798af897f316e43064bf78b9614325b7c02b036a01ec5b782448ce700ac3394bf596de090a577c49307490aae18182aa95cb19a438c865f139d275e021802b00f619a438c865f15dd273e0558052938f271c07680e301e2273a4e3c9d701e603ac4e349d793ae039c572470186e20dbc2e5870097e715c427f8bf189b615225f7c83b1066186c41b4661892219825f6ca010706280a5f5c15b02ae0a4c1974be9875215da380c7010a192f9e0da8b5a97cb032400781d697bb00840ca467f8df219fa5ecc0ab00b104fe08b8475015604fa5eac41b17a71b9c36a46ff8dfe1c6436a4bd1865a016e13c80b680b3016c000805897932f242194bcd877a0eec5d94bc9877a2f061dd8bbc977f117c04f83d286430fe419046818d621a025dec381176713fc27e8576964f2cbc593838d16492cbe1c38385165d2e8624c83a08edf12543b74b9b8c0e118a5cbc499171f0dac1d04b738bfe151259dc03101051abe38c86ae967312743304b35893a0e92599c49107492c5e35886708d270e14565468b8d161c5c34946e78e321b9a57fc46508020f4a577c1b500a92bb6243839a8e031c04375841c95630fe42314a4787f2123423147bd8b1617c23dcc0f108391ece242839a8f3b040c041479b805601ea3ccc39b0f2b091434c86da8ee70dc43b2467380f2199c33487170e3219cc32f80c50012015212ec25d03351dc601580548cef1c2c33b476f8bfe118a3b5c47b13551da6025836706bd1d963ab807a8ec7172c10080f30a1a2d1403e475f863e0ca413e4757968a14323a9c1b511951d4623d848715fd1d1601581b516e51a6637b86988e831d043a2847108f62cea3a2c741166a11ac59c474188e6121423e8b328e7b2cfc1af472f80d601a414b80b48e4700d41a247038dee1c0a368c37b08c114e629c83808d67026c1e846a7860a2e8214cc299039519f61468268826301d409846618aa20e922d0c7b90b421e6c30a879c8b43187431187bc8a7f1e645cb8b8f0f5d114e13a8271025511465e0874a8643123c21b43178da20de215fc07b039f0e4c099c6710d621b72098c303054d049617f832e8217049403a813315721d3c0e78151029604c4396872f05620c8418d82bf081a042c39c869f055e1d442b586150b421d2a085c10b0b5a0bdc05f82a101eb1a9c391867d01e90afe39680751562105c39f82bf0e7202fc54042bf80ea02ec15741cf8e9e04cc55c837d0e8604dc30b82950ea21d1c34f82ff0a7e1ce41978735039e10dc3968415156104f614f80e70ec504e638a8660826f1d2c3108742826704941928ba306fe01cc3a78739026204e40a2872f027a0af415f87370e66085c10e81910a4e19143a58137026504f61928a4682731d0c3a7837d086e1cb420a82c1162d04de19281310e862e8c39c80bf0e5a05345ec41338e9e01d40398aed057a0afc39b8733042e06140c8873109ca1d12098cba30e7201d40a8814b0e5a1cbc16080bf15d904be11781ab0a810496512810b826e1d3c097810b025a0b8c0928332825f04bc085812d027204c4092c133021604b431981250e8104e6099813706fa11443b44133826e1d3c097810b025a1904098c3170e5d04be085812d17ce04c43968133025e2bbc3a1872b091a0a4c5f5413197ce042c09b8131025a04943a782e30c660cca098c10b026e2e6c3a7412586fa118c092845e82531c6437f410b8252042c098812d00ea0df4093845f013e1acc3a1873b027a02d43954131826e1d3c098810b00ea04b409384530d6604a409c8ab90c76)) (q (ReplayFast.packedGroup 6 0x2dc61ca8cd30ee12d6e0188b6c8cf3010c5ad8c270e4d0dce5b8807c859b171c166401186e600441ba8d99053e19e434781d69b37040410480809b330a7c07580c89b2f03fc63e4d958112046c06b4d93820202026c8c1b902ca06526c7c1bf04b5363626184bd0aed0e6623683989b170c94191856284c70a0c1314d898b9613c43ab4d87851a02da6c2c215010d360e18782449b030fcc07280c49aff07842798d7d872e35ee37f850a9af30d941a04d7786f6145421c435180860d426bac365074535ce0fc807a9ae312ec2608d6f964e10ca6b6c1df00f535ae24583a09ad302ac3e04d67813e0f426b2c3650685358e1b4872f80d20d7404b872e8e17107438586ec9a2307fc6884d618922155c1cf4d5f8b160efa6acc487015635641cd4bdb97b601e26aec5e30a5d32260268c889ab700e41a448fb92020f9c47d46d98db20e4a6acccd300b1355e14983309aab025c1e947d98fc21f5c1ec87d8991b00546464d538fc20f8c3ed4d51804e066a6a7c4790725353615a88209a9700d41a44d498206021a6a3c107010135161af83d29a8701941b64d4187a20f6a69fc4c71a7b00ec1a44d3b840e341a095c095025534e608285e5087534de33b86d8961b152c6834b09813600a2581c4d306c524b62c9826a925708040ff8b02924b249458c81fb161124960fa81f1161924862388399870a0e6248ec37b110f152c29346598cb21c7a35ccbcf0e350f7e026835e87b7221c35c891d07be0f6c496491d92560f9449746b987ce1ae41f089249197232c48e84e5124134d62a8839e9a6713c41c386a49a6303a41f980c49a5f1b541ca4d2d8daa34a2695c3f1070a1b22694c47b072532be0188cae9a4f08240434d258032020a3abc75700fd348e19182569a43101408f846098872d246214d1f86d20e8264ec389078a327268ec4f303ad346e021834e9a3306ac26c4d17880a03622d9c5b10b660e0268ac01500420672689c6530ca216044484d11805e12e46644d0f89320e92686c61905eb0bd418c4d0b8a72182a684c58d0cf9341e27b852a9a0b16bc3064d0387f20e02602c03b180934061c3839499ff12e43424cd78672335a67ec4cf19f133ee0218cf799ee1c9a67cc4e90cae1b0a67bcccd0df133d6102808099e7170c21946ef806e1bba368c6d108be0c2c3054cf186f614a2677c0fb07fe10d2674c48d183d273e2438ce9139d33b60158ceb81de01e2674ccd3072532ce346866909e607b4364807b07de001465980da81831a3433484f303da1b2403e807b018200140eb4c6d8a5e14a42d88c6c98d310146344ce7978a006a672c20704b533763348cdd0daa0e4a671c43319c313ec27c83bd19bf0eec2bb4cdd8086199c33586bb0272014c1ef834e99b3079c66c4cdb89060e4a66cc4f30972142c66786898d121c1266bc72709e21b2a66ac02d19021be4669c6650db933460f28a9c992313146484c05898a3012667c16302e9333635f86d699971b6c1ca4cc98a162d1403d4cc78df204ce099807a998b0fcc3644cc3894e0d7a660c28d0169007e00f806c997f13dc2a24c2f985e032265ec36d16f932ee0168c0c9973100c2008ca68d8f13cc0f0850b0e061b1a0d3c1a702d11b2e35f86ca996f13cc36441d389e607840e94cb589e6074a659c29d03ad32c607f80828b7710dc21a858b0b6215da182c5bb060a182a657c20d16d932b61d483be995702ec2804ca98812101c653c4bb098215da652c1a9095a05a2651c09f07a93286278850a8b1316242644c9f871a1a9264ec0e107ea045c22486f10de619d435f80c500120d3a64dc3b107a530360cb804307120f146064c9987f210ca64bc16504f9325608b83f50189324e27a81d28e4f0e2c3934c91840e006a647cc6f07013236010819a991700cc0344c89809e09f2643c4f7190b01d45af4c83898a30c2640c1b316b502e614680b898ff11bc20c4c7d8062020a63dc213006e020263cc1f100f531de2c3826898eb0f141a64c73878a0d86267891883770d840dd4c71893610da1a6c38b099e0d32637c4fb18db13e42bb4c6b8b2209b2634c11f01ad319e0ca8199098609a2374c6bf0dd131961e2834e98c7077c27a879b162e0c5a630c1df0f35317e593857709f60e0262ec5290a5a17842b14c5b83921fe262cc0270331315e2628bfa98ab0a3c1344c5383e206bc628c79b18021dc2627c00b0d09146625d84c106762c9c21c85190701313620385769897300403d4c498a4e311e2f38b27070130c627b82071861308e01a8c22988b002c1a84c438e26019a620c5e10a4d2d361b384c50e451cf65a68b5886c3153c27b804b006a0d9c611834300d60d7405880af171a1cf4303822d0a8906ee025803506ce308c391834300d612ec0dd84d906c130fe145859304d130f61068b7a9877170c2934c398cce01fa61bc03b098a0d22308c3050b76184261ac4a709b1107e2e1841e986713dc618c54f0a5130be33b8378985b164c33e4b4981622d2260bc3f1182d1c2e58b807886c31c2c1b04c2b8b2619f403346f58dea1b02273c4c10a5a162c1a4416d89d605b42734c298b1617ca613c6bb0cb9309629684310691308e1b38c21809601a260fc5ff08bd02762df82aa8133026404e8028983b170c2874c1b8b8a144260cc16303a5305e235841a982b163c2644c138966) (q (ReplayFast.packedGroup 6 0x19d435f8ead01892e9e23a8c9c8f5715bc3d54a87974e039c0798a869d6f1c342994eb581ba035c07c82a88bd717742f54eb398b23ac60de81b704f93abe025836906b93ab60048c64957f03bc55f4cd183d23342755c38514d13aa62f0849b1c5926160f489849c6307944fd4a9781562a5a4ccc29f1d51265e718899708ee2662754c36f06e22f9266ec38319b93a9e1058d5c9d4b0dec21c4a73870e29ca57cc48b15f126160f28984952717b429643f78bda2a4a1e1c3c307ed3a8e17f85449d4308ac116827c9d3f036c04685769d3b06cc6674e9b96ae167c2c2843895cb2b9403c4e99891a2ac274bc6691b25187e2fa8bef0c3a187c42d4af781e6039c57b4e9588160e02749c1ed1c39389e1018e269d2311dc1c84e8f89e21422746c499086d3a2e0798ade9d130ddc20c409582be02540ad4e878b861952742c55d1d013a0e26985769d0312741d34d8981e6362273fc0f313fd30e614f80e7019230e273ec273016d39ee24b8d349933122c64c4e79853e032271ec0fb1c7939de0da867897b703845ed8e7489bb06ac26e4e7581c23252739c105087539c6144827c9b2707b403d420f806e083a47cc21d11f1352624783f91735086610c8d48999b24846668c648dff1bfc1c8420f841e364a288c1f70b961442737c22909ea058c6054e6d899e13a2735c6d7124139a62c882689ccf30b4134858d087538962388858816300cc0588e2484bb0bec197416182c20972732c4f1193d398e33a8c949cc30a8c13e46a589e20e2c3524e5f89e20e2c364460f8c920cca2b4c2ff0c1d0fde1fb85689cbb16f41564e5b89aa0d8a063c0e3053e031a72cc1f71b05395e0b384b09cab13cc0f0850c84870c3c1214e5388f60e6a728c1f70b9613c42864e4f8c0a1702121c22903ba090a617c3f5185d393608382189c73133c71c4e4b838206e413e46a3844a089c3514e49878a112271cc4f51c71391e3818b529c8b07dc5fb4b5383c22d4a721c3f31c85143e2798ccf0d12143a34ac6950a21390e072841a9c830fcc66d8d330da538fe04480dc8893045c1fa84488d2b091409486949c7b0ffc06c4e3b8b760e0271cc2290a6938de17e832c973b0c541224b9397262e745434c59803231625d5c0ed175538d61f980e9083935de1bd852a952714bc6bb852c95232a4c0798a909c670e1c1c189949c6311b4240899a826704cc1ca4e2f84163422649c163192538b6293837b086538ae1fa86a49c53010c3934e27837a3862063c3f5022e031a712c1c100cd31362048c4c9c470dec2964e218daa0e6270fc1cf00f1387603d8e1b870e01c270cc2650035385e2f681050641385624f815a8b4f18642d3472981d61ca26c4c2011b111ade5e386b68633188c18c4e138706336a6ccc3f31b31180e24a86028023004c008492b83f224aa6abc2fd1aad36460198d9084c715f41314d39893634e2597c11f165d384616d8dce9c1f00e41a1492d851a24b243ac09717ad160e2c18be283af13d40eb483b90e620ec31188749c1b0c8c12d4e0b87fe0e02704c49316c9381e1ff80fb086d0c2618485409bab00cc6ea4e0586d22e82701c4a7124d38061fc848f086937fe1b387229bfb0dac39148db87fa329a389c0f90546047406a40698e2601a446d806a8e2701240238b490e2601ba6fdc11f080a03e406b4df9842a2db26fbc1ff00fd37d623a83c5071211221d1c55b07452d3e0198b4e9be708645bd4d638062012c6b14425884a0e026a7c3851a9d36ae6d5866a9be3084c2964cd9800e003402a484f805a33621f0c4df10ce0d4c0d2884f0df60f843e34def8f8a0f844264ded8b0a16726f5c3bb08462ef26f4c555074530060158be7180235ca6f3c4b3068133660d98cd89bcb010c63246d98dd61b626f1c71d0cd234b2069c03506ce0d0a04ec0d3013937861d483ce993f0fc464f4ddf8aaa37761b583a29aaf051c6ab4c2f853e13d46174c6587123192686c09701691ade30786a705fe0bb22d3c5a70d6e34322e7c5ad0b9d272e03a8073138f271c4e54ddb86fe04bc1184319850e15ec15b85ad06321ade35b85cc9bb301d415382ad04e215ac2d1463d8c7a0a545ab4a0f80ea289c14f8a0e9baf041469d4dd5837e06626e3c5810b391a7603a8dc6860316b415041d58d3a0c620e8c3010a8903265b58b4703aa07441bb800f019134ee2f2843685bf153c69d426b851616440c5826a851f161c1474127825a049c16f428f851e168a6e9c60d0a8137462aa8d0e9b9f164c5d74dcd8ab2178c2954dcb83ca0afa6e4c37d093210d26e3c301054d2f4603a80730212053c5e881109a1317b42954bd186fa0a3408282691a12164c21946358e8600a2092c2950c6a0492149c293029a2f426e2c59910b523562c288d48c07180c09184629b8709e41e84dc181de01f26dfc0311b2536f60838dae9b7703fc0404db982c62d6263cc02f18f117ae2f585769b6f0fe424584629b6b07bc6c14daf806e36ba6d9cbb31a0536c601b820f16d936be1078080859b0c441664dad99a60e6a6d5c13917b136760218d9c9b53124c1d04d9d9b3a1be2133c28d04cd1ca614f84f50e512f4e5e9841c9b4f161c33e4da580420cdc1af4c81805a32021a8c38b06a1368e2fb893c8e1f14d4348870e9b430da4025835e9b3f129c26b4057984e015a6ceccd300a9) (ReplayFast.packedGroup 6 0x2aac0d881b516162644601803304d2226c2b785910fde222244acc2d051a39a448345cf8582173a2e8c8b5118a0bdc05f82c10b5a17442e747d79b4e095418e828d04ee0cb40a68153185a138e3eb87da89c3138c27088ac89c7138c44a84df112d138e27184e511551f5e45887d68fcb1f8c3f286150fc10c7618e8255185a27441998153029a1f5c3888d5291630f8c3f046178c42185c45849d1851a1d7c05a49c9958607744f1494187fe10ca307c1530c1d0c76146894106391d462388750914f059c2bb47ef81be399c1338d17114e22bc040817f00510c7606f8e7105fa0c7474d8c2d051a09a45e28e670ade104c3f78d17030e10fc56c47ef81be399c1338e95115d104e06f8e9d08251fa655580f301d62722222c59915f511061f18870887f111422087ef087e1fa2429c9d11581110e5628ac108ee2af2220c4410886214a61cc1e91871229e14688a6950f0a344a049cb809e396a4a0c1530169239e0b28198915f2a1c45789bc913701d403988af150e279a322c6450e21111642f884d088a1faa12ac28f04a919f64e5876684ab0a347348254863b0bfc7384255851a02dc1468255049e099c6ea81651ce20c7405a42558cfa099c473825511360644431467d8cfa239c1248ec505f606ac738467d913619f42c8886491cf099c0c582511136218a457ca87136a03ac4e048a784d215bc04748a59d16271244dc4b304ce30b469e44e1915e138444d48a39146229430d88a691c7238c47389409d3b105c20a88449d370a3417c82690ad60aa2208c4130fb610443eb44138fc6212c209885c9d2b00dc0414e6386ca359421683a09c9313fc1c049f187e627c471a4d3f88fa171471a45818b3a2dd42c08526931f14dc1c045b78b6e18221f5c3c508e60faa4c5c54d073d1bd62638d3f0aee164c0ce4177852a3a6a0b9c177000a05ca378c6f1160e06d44c546f1836206cc4c740c58712031208bc47507ea045c1c48e490dea1bc40048e6297130fcc6224b338ad62e22255c4ab02d124fe0168e9c91cb157459944af82d215d42b884af1d290966689825891c724fc47184df11c924fe27284e3127d0d66359802906b202841ea4f098aba16920e2c27704e20712382c67b0e09323e65c8c8e8a2b14541c04c0d8242048c7254b9186d62d2a35cc02b181918be17e832e8ba7122c1cf45d18d720a822b3c5d10ace174a17ac28b04f909fe13f862f05e9230617982f111811eee3dd8b9096bb00b45ae4efd806a0d9c025806c963307a458c4e0b80ea382a18cc2f1063136e60ed8db89d4f12f477e4d498ab23a9a64dc1231a91026e04d8c9a8b770dec2dd46cb89ea1b2c7144f078b6e0e0202bc02d00ad3c1633486d507353c0e2c783be8d4b0ce43524b1983da077c58c46d98db2106a5eac397076e2f52780c16303623b0277fc1b51ab13bf60b38efb89a612c2264c57509913be60f981749a6b0c241174ba18a820c245fc449d893a34d258ac5750ada0efa495c365174124964958924929307c40fc8b14928b0bec183815c922f20ec4a289170c3a252248bc615122d25263118948848f091c148825c9beb37fc1b3804b19863b8a37acc650dea37d277bc0ff15f931c62f08c709deb12a42644ef380ea0e02778c2151a8d2fd6025835f1c0601aa348c22903be1a4418a8bf49ddf0dac6d44eed802a013c61a83449dd70dac6b54ee9805619a403c4ee78aaa35d2558c49515612f365e68d02961b178c5864ee5892234d2771cdff182a034a770c54d074936be074871c895b03f46d741a9835212b426d4e6f83b639ba76fc58519593b762628dfc9db7039c4fb48398c2a20e276cc61f10bd12c627c84b09cfb09ec73e4ed7994e37fa226c44d07013b56262803b03313b4e2f08b0c80f303a403c4dc181ce07d403f4cf58762026c0474be5806e33d2348c1df1b8119ee33d869117c903063348d93000e0302768c02f03fe34441b881329d9f340436a81330d1a2d660028b589d9b04046c24ecb89ee340a764c82d10460af442e4ec781ee31f2762c86709c62002761c52110013b065ac82290d171a2c12042eb84220baa723c4c5042d332e1c18e47199536760da8d9c9043208441482bd10713afe01581329d7b0edc2598d5a97b708240864ae5996e1af2070c02b17b603840048ae49a6708540404c6d98da179c2974c1d836601625a3c00d1a6526662598c1d08651ca65a381eb13321ca2210c0f108413aee0f6807c9d2f3a5c36a4e9380563a4a694c7030db634a21f7c3ef070107360e68d9f066e066275cc5f71d6f3adc3614cbd896632f2710cd2b1c413ab661e897a9ccf0a347334da38ab2368a679cc0900760d2425984bf0a122c9c6794e8f86963012735c5e11c59236e1fd88da9b4717842974d7d805a02ac02b4cf9964e12342198651077617f42bb4cd799c2149a0ebc1e303ad19e6016867883af0a7c0eb4c45808624be1c58cd68cf306cc33c47278d963792384c5c51d1d0d4626781b3097233e41a84057808606cc02b87268843172c21046bf8b320f14497453589e20e2c29a87070e121a3435f8c45196932766378a928d131a242854c9383ce13cc25c8d7c923f16646d1470f8b32247a2f8c5f118e91bce27a870f192517c635f8e6a889315cc2f84097812e0f520ebc16303ad03161e2811708920fd407186f10de6)))) (q (q (ReplayFast.packedGroup 6 0xa24dec27517c1210601a84010e463c0c1a143ad875a123c4de43ad804602bc01a8723068626f41de83ad07f20e0404784a901f621024e8cb15124d26f601a87230686163c4dac3ad077d264603a83ff16cd11262b784488e3f13dc38f49518aae2cd24a4c27304d2364208dc11b1c7d23f60ef865984521d12078c3851d2103b647e865901da03c44e0492d917a1ad42a04919958a07d455c490984ee136c1844907904e0d12240c337186a066a128c1290dce12042e28e89182104ee1488251027523f654889b690f721ec1f283e911f922d6138827304ea310a32cc659157e22d44f34659952227522b3c36709b5097e2b3865904bd092e148824b065d0c061fc843680e301c403e40f581ea0c02473cc8906c5236e6008ac8918b3c1c68542d985120b6419748bf8bf238da45ec5410356151245bc4c50a5122d607889bc8def00bc0fd807a887f06a4014406380c610fc37b89dc916300d41a148ad84223272455c49b1a75217642e885b0c4620ca0e7c1cf18f1226e06983bb077a37fc025836707fa330c2bb48978a76193a44ac6d50f6522260fc813290cb2dd46f6834890a3073c6b9484d864a2ac2425c07b0cd21b54490484988a602da423cd9f12310fae2cc83ea908b133c75b8e28908717dc4034841964e38ea41ec8db1c4520c60218c650712133c75c41f183e204ca417c54f1a0d20b65938bc0905706c440043358bda0cd2413ccb916cd2026144829103351ffe1bb85088ffb0fc42e28c7e838b071457147bd8b661ef23f7c27704e2072a22cc4591acd1fb61fc8dd68fd70edc6f347e789e234423ecc03517e91aa635483008faf02ec6ad4235834208d40e547bb88020e0239fc1b50fe51c861b28c568d7f11cc35f423584e208d226ac04f09aa0d7a38fc54d0a891bce26782290de514d626782290a6910661f88c1705921062365c58b0d570eac1df468b8d1636e2322c4f303d62fda214c42d085210c45e4463589ee153c71745d1805e312c64045cf96f62f6c57e45ad877a37aa2cfcdfd094e3b8a2c8c4810735161e0ef8b591ad915e65c683628113022475945078a962dca271c2950b3d111617f8bf888770b9c5d244178b0e3152050c0a11611068e0d18178882b2dec7268afc8827041c6c243d986562ac218bc4f507160c5a1ebc59901561f221d8c33907161b2a17bc02b1ced0b6e5a28ca085670d945be426b896637f212ac8030ffe137c3fe419382022bf20b2c52116f502fe41382b3106102062608c8e80c3115c5fc405d90b6217430a885e8093361c543806104aa0b6c16e828d19820c6c5cc826b03260124040805d0761020621d819304d60cec035404980c20a346608b99032609ac12a808108260cec024806a810309540308081150e3304192828d1732060c0c982f704d60c6c0a382db059e0b740b283b1017e138a1d8cc0300d502fe02e83d70fce2124422882b017e00a41ee84450762210a1ebc3d710b618d441687eb07b202fc42683b108890f5e1eb83e310a200a467a83b18762345c0c342f784d6008c00e806b06760bda208c5131de90cd67528d0884930bec124833485430a840ef81e5160d054e17f860c816b2e4c05a89c080c3361c12a82d900c224b41468415017300cc20b40b5936e03944da406383c21eea030ca870102095416c857904aa0b6c16e81650102018c12a82dd107a210403085070ba22192030c0b900c22b6a040c58704aa0a34040406384aa0a340318587010302d42cf406380c616b405c825505b215e40a984a5073a2032031cd870b222a1c2e780b900c2095416c82db00c602042088b2103da2782208c28d082117461f188468b9f095416d82dd02c9164614680b704aa330418d82d900ca018c2c888e71ce1164612a82d9198236fc0a980b900c20b6c16e857902ca25242c845ad84aa0a3405ac325016916464f981f313b515e6405880f07c62022220c3ff07f6023a05cca87017110fe0ef87ba8173361c12a82db05ba10ec49682d9006602e420bc1b911cd02e612a841319810186146825500c202e420ac0b508270c6c5a440b980c2095405c831b1ce1018614680610823095419180b484cf25440d989d882cb104c20840619b0e018412a82d904ce24b40b280330331099e12a82dd05b2099c1fbc4f70a590cb656f80e913890c7631087e0854327840ed89da84cf095416e82d90a5e0a3413b82db04ce191405a83f704ee14bc0a383251b1614b41d0837f06f613ec1b48d0b08c60a8404b87d9082629a2030c28d063a018405b431d851a0c74196892c863b361c032834684cf054c324833484ab0a3418e825504ce0cb60dc80b685ef18d43a583e30e7d09565e28254854310f404b843e84ab0a3463b82a105ee3a6c417828d04aa0c7413b832d02a63a6c1f1882c85ef0a841468255063a09dc19681530fae0cbc3098147082a105c2bf82c10b5a173c38d8bcf04d2164417b844107c622dc27288be88830954146831d04ee0cb40a387ec85ef0bdc3904415851a095418e8277065a054c42e8441054330b4425828d04aa0c7413b832d029a054c616843b108a1f5c1468255063a09dc1978613065a051c74d8c2d082a174445e890905ee02fc16085ad05421aac38f82690af2173a2e8c7d7082a0a3412a831d04ee0cbc309832d028e054c74d8c2d0af6174427288950582) (ReplayFast.packedGroup 6 0x1b54346812913f20e0c4ba8d1b1b3a06d4002805903a6024405481e11caa347435182270d510436071820f0706043209ac3f108da2f4c1cc410d97b627fa071ca05021a27ec09a80e3195e2822071c383018a038c4fc8cdb0dae04e46408eac826b27ec0868135141227f4062803915c60e0c76389f919b61b6c34c81b11b6a27fa09ac9fb021a0314504895519f600b409a8d9d190e2ada09acc81005a04e46ce86d70732293a086c0c50706038c4fc8483192627ea071c0f715f90316071810d018a1be436a8129026a29fa086c10d01c71bbc071410d82e603140868a7f0cf22a32086c0c51516038c0b980c5021a08342a784f7186634242598a7f1506078c179417381c605cc65780c5151505ce4b680c5818a038c3778cd513f5031607180c50dde1be436a812902e600c45b681d918aa27ea0b9c6f90daa04a44b8813589e6079c5a140e381c627f2062ca09187a038c55a80e3007204347788aab026a02140398a9b090e03145598ecb156e0e6c36a868d03ad05860428ab4826b0434072cb3713f1038e4fb838307720e5436d86990daa1abc3468129026a27e4086817301ca36f44ff80e313f103960728161083a2a720b9c383072a1b4c35d86db0cae1a6436a868303e605ca0b0c2b10505038e01c830f1cb2038c0d681f716a60a7c2598d1d02c20b2a266ceff13f1107e7618b7a883b041c63e43b98772021450443b9846e043420a8135021a27e401c8ef1050727ec14189fe826b2cdc08640e5871e0d2c072410d940a011602285cf00720434022838316f6366c37781d9026a2a2c27986f917b61b545748129168504d61c1833907e6282465b8d2c821b30f402240c9820234ca022c045070603240428db115162f6c54140c98df21b54373838306720fcc66284ef019232dc50440e5997a332a064cc7b186e131406f83b7083e37c2022c383019227e42418135008a2a6c63e8b5b021a08546498ab4808b27dc1c189f919b61b5437384831c860edc6ad84b313f60e0c66d86d30d761b6c32b86990daa1a0c02281f30706336c36a86e70906390c07283f3083a15fc36d86570d320ce40d88db509d213341dc85a8826b0e0c66d86d7027204d454d8c8112e504d609a8a7f0b9a25b209ac38319b61b5c09c86db0d321b5433a86e709060ce41f980e5198a390c20e83b71ab612cc2be869b12e22a9c6ce81b50a0a000c02c8245026a360234dc38319b61b4c35d86db0cae1a6436a86830b9a01140f9897a8afb0e0c66d86db0cae1b5437384831c860edc6ad84b30afa33ec73681b112e115f61c18cdb0daa1b9c2418e43076e356c25980e50dae04e433a80730d3625c45548d9d104e000c64a857c8d370e0c66d86d30d761b6c32b86990daa1a0c0ed8044819327f434d89f709da1be40188df918fa2db406f81d907e61b6c34c86d50cea1b9c4fd89ff0362366423d82450006107416280c88d3727f437c86d7027227ec5ae89548afb25e45ae8aa489db064c6f944d189ee143c296838105ce17a420088a7033910860868082878f03dc63442f380862da432f8683127d0a0e0d88db50d322f82130c483084105ce25c8045870606c46c184e902e613b4122824109a215f4141826105e61a6c3508045078e0d3a128c1291836304c1284bfd8b963a2472247ff88060e0218bc0eb062d1ee6715895688431ee475e84208f73172c3ff87b8973b13dc620471b8e362ae41898aaa96c7026c06e40fd81fa2bf23dcc5cb0f71007e00c801e8e370c3c5fe465b96c60e022e6ce1319a62d722d4c6e701ca0fcc662841d0b52196c38d85cd03b62e72625c54f189531562798b429897082c2ed8d06988719a436a86f897ef00bc5fb4c2f88e20afa22dc5b30815103e22d8b6a81eb1a340948e55018232dc65a8d1d081e089c07a4c179a021b542c3c6690d1a161a5fcc22318712fde0f28cc695e3271c5784be9835215225f0c6db0df11a262598d7a86eb2c541a4417580260dd4344817497b734a43224bcf996e34ba33dc5bf0559032614f81630daa1b4c34186af019205c411e82ca862f13d41f9829f0cf60c5a5e0c2091a8d2e660158b9897530bfc3198d04973333746c94b9387f233a25c0c31104892b86262852e833f03cc0cf46ff8b96143438086fe8f2b16441888794952b077c099490f82ce0672345c229035e076c34546e181f610e234bc6e10d2d0c9e23485590bc212ec2608b2708660eec653832719c214ac0ec843701be121c03e8471152a0cac32885fb1c362b82193ccf9064e17f42d1864a921b163c5f4490b9d5e36846fe88b11c062e3477e4871921e24341ee890a8c33186430e887085770af415d87e28d4f0c1476586a696d72fe4783860c96b3218c272886a912f225c32a4b4582523282590c36506ba3bb41ad4b0b982a0d12584c3250ca92c1e0d0854295c703f46994abf8452292a548c27504f6072a543c3d3013e118a394c0eb0e511b461bd86d09157041445543d98aa60f62523c20b1b991fb624687ec862f0ce418b49f380960d72458c36b116111661d7845893cf0e34617472996d61ca24f1c3391cbd12961ce84a4859f0be414482cf065d278617d8ea293bb0bec11749db8b5e2ea24ecc30b046527561398b80853b04ec14882490a91030e05e829d031a030c08a8a468a1f100c724418f83ce143a0bfc17f031e)) (q (ReplayFast.packedGroup 6 0x37fc1b382610cfa209a1d9c0c90096034c1b3835d171a308a130c6791bfd071e38d87d481931a84500406980d22cec35680c883570ecc20583af139503263508ac70d422a7c0d586a100d22cec01880c9195e2ab40188b6d03b206c45648ad10c562aea0d5c6a100d232bc63e8073038e13dc24a85ff03560e04057814315fd071e3498caf0062032455686d914a506ee7828c788243121456f4069824201a41b3804b01a61da444d835d09aa26441dd8b670376071c70b8ed70bb213dc10b8d070a76170409882a70e2a370a034c1210d4201a452c89bf114e385c1308a9e914f00d40f889bf153e07941308ecb091e085c3be848515a1098601781e50d2604ca0f8c5070a96098424d85e1098207c41a1406982421a84563854f137e01a43a38eca8457079461740698a9e00d403488650456301c589422b8a9e13dc717822a82431ab409046f789aa071e5c68efd038e09d41e846ad9bfe034c1b3804b06ba12ec0e1c0bb1219048609086a1158d04863508a5b0d42048451c89a9149231e433486d51ca505ce1b38c23110a13545aa412182421a840dd8ac68243070c643854f09ee00d4255801d116a1aa41058c4b02e6139c0908c328d530444457872c895713dc1c088270d51070e35081bb095613dc52381c3093e1d043a14509805e079442544ab937e2a7c115cabb0dee19a436a89211595070e2a7820b189605cc7068c330456070c25588a6859b0a7c16641ab892a13dc2a58b730bfe14240d58945045d0b360ee80eb059a39e4356494f81e603a450a493f88a60572453c22d006a229a090c4bb045608b427b86e3004600747508ca7169204841e580a2914f3a846538c03011600a2354c4010d520d22444cedb13fd1b660188b6d03b231f406f8b3b1d8e01cc4fd89f7140a06c41f986d9140e209c6ad847b17a91b661f9846d07321b6436a83b70cea1a0c6a58d990966000c667484d8a96178c426487f84223862434c5b317492186084872c906703ac4e647ff81d227c23b7c0a107a91be60918b9a8dc7143c32d464789ee139c294852d0a96191a257c47d1c6910662358418834f069c44543b3881612bc1d980288d9f0b2c34bcc29186d099e13381b1129d19f6087867c8c570c442e3847d0b322e0434b862a8d9734d42a146af880e19e46ad86a99abe149a351c21303cd1a860008a028d3724b4293467980ea32a41c0464b833606a447145cd8b9a356a25ac4b5131a06c44c446478b6617ca2e6c6cb0a4d12d60da81b31609099e0da8266870709dc35a830883cf13145b041d3934a07744d3404583da04ca000c1d303ce2e640228001071e3a3c50442cb89ee084445b42c180562a520f3c00112a903d6074896c8003074c25a80f503ce27fc079800081eb011407a8203096a037c0df81e703a60e0c19c86f90daa04a40f684f30182142c4fb84b318b232ca07ac0f513f9000637c86d50cd2074c1658d930002333207ac4b50b9a1be409681d303ce0e0c19c86d5000b07e4334807b000a1a340948e551a3a0b0407a45cd93f22bb40e981e703f21b54334807b000212d40e989f901de333416544b583ce310c75d81d283cf079c50443eb81e62aaa141c1df1d9d079e0f38531008a00cc1a58283037e081c0e68c91098a0a3c02281bf09690a0e0e981e7070633dc0008a9513f9079e0f38a09008a320c50541e7941201140f384c5186e282c1db804509ee141c2be89fd03a61be436b86cf050627fc76d8c87140e0fac506428383a60e0c14189fe83cf27f40f38a0a8b5703bc56e41e783ce191c02284c50b9a170c27b81d30706192c2d588b68c97074c2a586f90db61b8c73f8a5514de0c442cc84850c55191e0e9838303be01c22e6c4f703a60e0c29685a90b57076437c81330da6000435d8c6513fe03cc0738a69190e28622d4c52d03b201c20f3c04518ae13dc10884c503ce30dc6f6803309ce0e3c1a583bf07560ea42d48d430b55172624f8741066916ae3238b668b53084476a802516cd08fe3fd823f106515fe27b84c50afb0844549450989ee152c2a044b78b9212dc284452b8422079a283c54b17391416604803b0692395c66f42618a960982152c0f9054a036227dc3bb186d12d6267825510c2139443444ad8032354220ec4fb0ffd0f0e27c8e5680d3178424d832b0ca2180401a826100d10ee61d783ce866b350c5bc8def10b509862f08b9d09360982194c4851b89098626084bb067635ba022c04504c22672179c865180d0b2e1c183390df207b427986d50da604cc364812901821aec000887f0a160d3c2d584b7096a0f0a141c1f500e109865fb89fa848b15645238ce1066907de2f0849b1aee338c29541f18776329c2fd864b0ca20ca42d141e78a9635720f1c4f71da638bc56241d7805e07c20e9c045133905ce1058d2282c30ffc455410d9a62045423240e3890603bc70f40c58b260efa05ec02b111102a627b850681231dbc5b94045808a3bdc0624045940a024402280e31412084c5ad404581c61bbc04880e3008a02a425689f9021a02f40428ac2821b02144bd40bd8706336c36d869902c20c3c0da81dd048902a607b8c7b14110246071809101521be436a86e713f204a41308045095a27fa054cec70189024607186ef021a1be436a86e713f204a413080e3008a12b405e8aab0df21b5c09c86d30d76) (q (ReplayFast.packedGroup 6 0x2b14027819483e32b140f7c61f107506ee0dd82b91a9906ee40f82c3105106be5ac8800834f22f41178544817f208405f82b7058a207a0b4c169157905be548816f039506563e882bb0fa505c618583070a8905be59f8b06809f05bc02789f482df03cc0738afa82d32bdc41989ee824313140104119989a035a078c025032901a649d89370c3a2442027c0eb13a500fe01082070a9e08b465f82ff04ad00be641802194061a84500802f007e104c03480f112b200bc01f8069009e03c40e48a9b036a0082063cd4f1a6e031a078c02f007e104c017803f00d2046402781c900e63b2c27b8e0b009e25cc0d88b670cf625d40f788010a96048407881fb166e260a090c97f13360a7c59b83110666230a08cc02f007e104c034802f007e013c0e481b3004300bc0398b6709ee00fc705804f0cf60fec1fe8ecb0072329c1a48507077a10a42d68427164e05bc29384d309620084581818708b20f4446f815904ea09742a4404f80e62d9c76584f70a9e08344178ed3188e134c5d0403f809e00fa084c5e90a5902662df82a8807f0264034803f12e102660178b7b007e026451e40f1861e11e43cc4099805e083403481c903b200fc54d8e53036a1b6c34c80990a96200204cca35146e29140da8b80809f013c017403f805e00fc027c21516f500fe064802f009e00fc078806900e6209c4b180730072191c0ec81c912ba25cc0d888010f2a152c4b5404f80d203c40e4803f12b606c4400854b132e127c3fd40418e2e0744154403f805e01cc5b380f10212013c200806909ee00e44138907084207246ad864709560efc58a85850082272c0b481b31396152c29181d9025a01cc5b3867b080200b427b803f035608bc08c84650a9202641ab808f1115046629d8363007a015409c86d7073611ec090404186aa0d4c22b8cf5034e152201fc43d005a01cc5b3850308d2113c225839b0daa1b5c341813900aa0164005803d007e01040b8836313fa0a0429e8799118209bc33f8119116622ec18c88b88357048c303846482df0ccc3fa88050fee1fec0b2c625056e2b12027c06901e200bc027854b036604240398b6703920594026849f0356102c1e8856b017605ba0d5c56f075e0eac0b7c59d11a5059601781090072013c0398b6702ca06aa027c069005e03c4084803909ee01cc5b385cd098207240b7804f0d960d5c3558e0e82df06ac2dc85b30a8222f42a28ca5045e0d6413882fb06ba168c19d864d093e245c55c81af11a505960b287d6821301a4078816f0392152c017807316ce101c2028b7b0a42356c3a0849f077e164c084416f805e13dc03986af16cd042641187fb02de2152078cc3d005d03861858d0480f7171c257402f94061a840178a9f005e26e4017806912e200bc03d899100d213dc07081c901e2152c08481d9037628fc76580170e6206d455c84e70b3216743a541bb83b20e141ca86d50cd21c7406f81bb146e2a4c51a81b50e6214643fc41bb83ea039c57341098f3619a444a8a4481e328d40da880081c313dc2a780e103b23b4c4178c330bce176408484bb194e06ec59383bb0046005c1a183b506a60c246e940e18f3619a436a81091322284451f80e101e2288c0f88a44805f01a411586a1005e257a0fdc31108ee1e620ddc4f716ce31242608b26821318d42a781ba805f08ac130822b00d200bc0e48108805f00bc03d822b00d2153c31a81bb130a212c4b241bb89ee3b2c1fc81bb03f6008c34e84c1097602a42ec8e4e845708ac4ce41f18a0e130425d81f1164e005c5b3422b819208ac03d839300d207240d987311d9607940d9879b057e19a425986d50a0e1ecc53a4393872608ae1c2802d04550e4e2a78a07037612cc0d981e5057f313c62841fb83763b2c01184f7197e150c30284d3098202a20ddcecb004a008c27b85270bce176477d80a987f215dc1e483bb076901ee034807b12e201ec551807b137200ac03d8069015206ec1c2846d057e077c51a41bb839228fc51a81b51002152c0fd40a9805601ec054838508da0e6415f86d503b219a46d784f7142219e461940a980f606ec05481fb89ee29142c88c850daa3ba450840a9805602a411184f7190a291c5088c39146d06ee51f807b80d201ec4b1899d0a12267403d806903f606cc0e48a4d037620042a5812083f700bc27b81fb14d232142438a19090a28ac537884d01522fe452a41fb89ee153c53481fb14de160460341fb8c5602a2084c95b18f206c433488010daa152c3d9896a80f701ec034895480f7267403d847b037627f203dc99d005e01ec1c2810880f7267423d867d09ee00bc0fd807900f60764619867913ed07ee27b81b30cd619b433481390dd61b545b485910726002c1b7868503b207ec4178c330b8619e471a8a1b1442213450a46858a9e00bc27b8685096630cc293820b0b8639fc385467d93f206cc0178dab19d50ece36683b2888f0454223445d88ba0d8a315c22303ca00bc03d866f0d1e30641b882be888f03a41f9867287670f04223426180d22532084c46d1b9501a603480c900e600c40848367120d042627b8073070232bc02580d306ce0eac37b835c80d3267403489f900d20324130899107662eac4c8889b16ce0d9c084876684c309841d9c0c90096034c6ff836709760d7426a890d1896308c5aa888484c30ecc03480c909ee) (ReplayFast.packedGroup 6 0x17642918153034327840d3416f80c20084604812109ee01842938021186215f428381491706046c7538b27175e2ee45b341498042048408d8061132213dc2be8507025a05bc2f385b5029105be0b7827100c2048428385a5004230c43f7811b09ee15f40968c09031b008403089911d4e2c9c0a48b67031a1a742d087350e621cec11e8ab882ff3024593416f8042048408d8061132213dc2be82a70a0e04b46048149804201847538503164e16745b3874b0e721cec18c87470a461d3a08dc02100c213dc2be8c310a0e3a9c296811b188e005c01281990fde341411540f19d4e0a245938b67002e03c20a3cb270e8e2d9a030c021169a0182084c8fb10f901b602584d5169201b2057c0af009236445a440cd926e033449c4061804201841088ea709ee0424017816f024214ac08d852d0bd2176c0bf8147029105fe2bb83c90802272c1c081cb0611052627b8021042214b42ed85e90a52321c75382650aee3454200822d0702052422a8bb082df0424010806104223a9c27b81210a5214b42f485db0aee0f2420084610702117c00e81f4828f0a4443f411b8e222de400d4109805e0424010806104222c3427b81210a5a176c16e815300360a4408d4137826e1d3a084c02100c20844586849f02120084030821109ee051c090852d0bb6102c0a4c4f7004208442968b0d0702005c0128073033a03b4173872c8213008403082111d4e13dc03a8b67080e10246268d8d0211051e017802100c2084458684f7024214b42f485db028e05242058b6682af2fbc30f8ed90c4e21ca0a4c017004a1ed40cc87ef1a09051e3888be3003504ae18e87e282371fbc54881cb167e06842a44113851e1932076c32d151d0376435886f0c2a21b2030c021010a018206dc73302161cc411c873481a31ce439b82bd0e9d018601084c500c1033e5628443057624dc066c6151275032e06e811b023a392a030c16f004204ac030826f0b661a5a030c26f09ee032c0888061019e0e02030c0cb022200bc095806116f21fbc5c1826f004213dc29684f7030a321405f8b6b05722b12065c02f025601845bc8b8304de008428180cd05721c5c06588af038e0982066cac5114a03343ea87e3030a0b143e840cb96f21fbc5c180210196036468b8e2316d6061415c80bf1589033656288a50faa1f8c16387cc8197008427b852d0fde2e0c0c28b67017e03442078ac503460a6415c409d958a21b4435862310690186017826f0256008414b80ed00c2235c1aa809d0526051c3078beb04f20be40248113095a035204ec12b00c2235c04e811100ea0a5c5b380cf09ee3214017802100c204ac076814f019630b461b40cb991a07c4161853b0af102760308021005e04ac14b80ed013a388c00d8c59082e0a0445780d701b6052408f871703de229411f409d80c20084017812b052e03b40968503013a22bc46b872d04c219ec5b3409d852e0084017812b01da13dc6428e15052e01d45b3802f0042018409580ed023a0274068840f01960a34644817e81970084017812b052e03b4030814911ae0c1a030c2970042032c030852319cd01860658021005e04ac14b80ed00c204440a28157019a138c2c28c3682af388c00d8c59059e0372066c02f004204ac0658061022201d45ef84f716ce32140678407088a055c0668dcf009a35020abc12b04ad01860658021005e04ac14b80ed00c2055c17e8b7f02250bf615f8405093d0186010802f02560a5c07682fd02960cbc1448295003632345dc8b67013a0184183c113023e095e12b87411d91095e562844300b9044e457828081970084017812b052e03b408980cb02ba044427b83068197044403a84f7019508fe5558ac5088608fc12b426f80ea1aa2089c021005e04ac14b80ed02be055408988af023e127a089c12b0e5a2d9c227849e81db0ccc07681130faa1f2c3ee872d0e360c7c1aa87e3058a1f4420b826e86ab148c434801a863f2aac0da8980852f0a5c09588d7035d0a5e14b812b16fe06ba15fc0d701b20b3c2564297805e04ac1aa84f7052e04441c982bf02ba0c1e642849e857f13dc0b8811f1a0a0eba14bc02f06aa13dc0af815507262d041d7412b825605be5a6802082570d642a5802f09ee04ac14b87ef02dd04ae017854b06aa13dc095831f061618cc0d3412b8042152c1ac835509ee3a9c0958111029e050c03a83070bbe0afa183c54b123a195432884170c0217ec2568eb4825700842a5835906aa3a9c27b830b0bbe0ed40ad8171060e04ac35486e28817102c1d58c36876b18ec0d7439389ee149a065c0cb07010d661858359022201d42ef84f700423a9c15f435986b20c2c2a5802f09ee0e4c0af81570c660ebe45e8bcb0a890e4e1ac830b0a9613dc3188641117a15140aa802f17950d662a5835581da044c3ef430b89ee221a184c017004a0662183c4f70bbe175462680411d3d0bee62b8020819b01d427b817f019a0e02161c0751d4e13dc2ca82bf989a0e020e8c71703a20a9a15dc443127108ae5c18733176208aa15cc83b0c3220e441b42b782ae18bc0af42818f961f74137c4e50fc109863e987e10fc60c643ea42579206240431188f6845f1e943d783e70eb508b61e4840106c614ec233422b9572077456241fb8806393a030c53b00c20d8a0fac53b08b907c605f81f0832b1f8c30b87da809f))))) (q (q (q (ReplayFast.packedGroup 6 0x31627f81fa81731a7c35340b5897a0f0a045c03b0de9017e1c38e4080bb008462e403f86761f62017c59f1b410086010802f00ba152c01f814709ee177c2f08c3718ae22dc02f8747136a05e201fc08b004201742a58121007e00bc2f185e1028e30dc62b803311c6192c58a8bc304e6159a045c121007e00bc02e85e30a96008427b862d028e00cc2a081a9082e066a02ec021010a008462b84c5007630dc641805d007e00bc09a808b180a17b4218842b1d962f1403280b48117008464184c50076017401f802f024a148c087812b0172031416e808b027605fa09ac02118ae131401d8c37190600fc017805d0c7a04d460285ed086210ac5e280650036148c325406586660a4403282b6826b1a8401f8021190630dc02e802f024a148c24f87411bc204d40b2880a826b148c62b84c505ba0cd400d412b898a00ec5e2801b033a0a4454887ef192d049664186cf059615c42d789d509b6054a062c523048e18e45f98ba502fd022e01985e90bb60b7418d890f011502d6012819a80bb0084042802100ba321c61b8ded19061a8401f802f016a17b4765842b0b6a059406285230e6503163cb8af5158a0a7c3c840b58042320c02e86a1007e30dc6f68121005e04ac29180b5026a05240628732816b008462b86a1007e00bc090805d190600ec643812b0a46043c0a38065029629240928b950169052e6068154829300ec09a802517620674302843a826b00ec26886468257320c27b86cf0ae216bc48481a6816b13dc1c08401083a321c29185e909a215dc72b8b9f016a1f343ea823b0f9d04960b28af0821f13dc00d81990b1a00940b3841d0cb503c65948b31026a2cb202ec6a1007e00bc02e87b70242008427b8c3701e21764213842b14c6055c282853b0f2e0e02078c02100ba00fc62b8c371bc21722062cab903be27b202ec121007e00bc01084f700ba148c76a81a9018a176428240c5804200bc02e85231daa009461b81210036163427b83bf01530eac1c040a380661c445ab8c8d0536019a02ec0a302421a8401f802f00420b2c5318c371bda162c01d80c50856192c5e182711a0a01a422180a900b903162f9849f0e8216bc03440a98622244c48a84e5118d028e010854f19c900be01f802109ee00bc05180a90a9617fc4f0892d021e069a054c0a3061a00bc01f80210d4213dc0a38c8705be04846f885270a5a0764108833301e230dc06281ad0382092c31c80a904f2298c5eb81ab08d22f7c3f2818d0f3205a2087c54f040e14ba078c9d509c6049414a856d04ba2fc2051c02f007e13dc051854b0bfe1a6a051c0a30a9e008427b81211be2051c017803f0d42031417d8065190e14b41088b7901e2008427b803f0d423034531815d05721144226408b811615da078c0f11d961cec38d89f881e31294531810f138e04ac42e40c58042048427b852d042230dc6f68147005e00cc01f80c5003a0094615819a818b13dc2968211190e30dc0198df11d960e0420080f1029203146464149887e22bc08884e081e3031425640a389ee03c2045c1c10372392c6068c0316920f2c04580a281e30484293402f805e0484185402f80420214017405d963611dc58f402f8042062c1088191028e00cc017803f0d4213dc5318149066630dc262886501e213dc350803f00420844293833300ba2f7c0a5842314a606ec0d187e50e5a14e20ddc333057e38f417c824a8293064427b8021098a149c0a38033186e0ef443282b90a76395c228882c81e311a422181491c0e03c40dd8473164906ee34985a8834726a4078c0e7150901763a180f100b9064601080850042062c1088121005e00fc35084f7186e149c6f6849f0e82046c09b805d01e221720c6c9df07d62c720c5c12107ed05fe27b819d0bde2fa20b2c1651556077c4f2416f901e204430a881282cb07740f489de82a727742a3411b93da246408d414993d611dc4f4411b96522cb44f68b3102362b120a3c03f06da0bea08dc0f3070a01c2078c4450a7100fe0108b4d007d036e2bd859b04bd02a664d8e1700420b7c197811a80c302c40198c66807f051c030803f1d9603c401280170046008475384f701b615fc5d181fb0152130c28388090666326c197414780c200fc06d81470a963a620a3c06100423024078814900c200fc765873b0e36008406d80250046264475384f7015207ec15387ef0b3a063476a411b9d96385c2478c9b0e860a9c39c873b0e9e05942a58ab081b7018401f8ecb0046008475385e701b503c6030803f1d96008c0108ea718620b7c26180db8bb202a201fc02100c23a9c0a3802100c2046c01f815309ee0ccc1088d0902de13dc0a983330afa130c1088d090bda3a9c59380f116ce092406d416f937a1fbc1488b3f0539054e27b854f040e18d461889e11da6130c19881bd01e100fe03080211d4e00fc0a3c54b0a0e130c0a3403f807e046c030899100423a9c27b814902a6311c2da873b0e721c6c5074153804201840a4803f02363a9c27b81531be205fc4c88b670e761c6c53e8bbb144e039c430415380423a9c2618b2716ce1d3c39d871b144e0b14163873703221cca0a4c0610afe008201fc0611322008475384f70a9e081c31a8c3105be0744769803f09861764623860d0b3a2ec412d873303c6062c0dd411b82920084090811b00c213dc618850702de) (ReplayFast.packedGroup 6 0x34c2c784a7186a305410e894881f328340028a0303f201c40578367140a1fb447c40af86ce125423d891a80cb26641a44011892a0d9c00884d5169204ac37c40118bfe012c24a83671dfa0d7426a8d13079a1d7a007c11f01f2056a002c065021202bc0028021019a001401086b1015e019459d8085001e04ec56481211545003e018808518fa04045b681d901be3b1c0c8800f158217c455d400f832a2a140c68011001d065619c84f5062e3884544400f89ea08a47378c0b16222bac00789e6831b0fcc1f88af28277000459540af80ca2abc084800500421ac4032803116da07640428ad7015e3c0458740af82422a82032c0050042028c05780b100c902be0028065031a065455c849b0bc204ec05781f6832b008405180210d620a0c0c8c001159d063603280050042063435680cd819a2ab42f88ab6831b00040c686ad159506360008021070a1ab4238839703171b542c38ace80cb2abc56a80050042028c0028ac700ca0e3463a86c30e1a38e2057c0af19c2391c62041839b3e0dd426b417f899e0f144984005800a27f20b9c169155d03061c283990daa0304540416980022ab20b3ce4b00d905961c4872682b30e1423683f10732214436a8007196d00165048a03000a01c60008a00800b01c4084800482a32f546ad4071800a01c420a815082a712e451e4151800a01c45018a0709da07243a884a10f5a237437884f31c4101c60028a03140e0e140388afd019611c442c842d1ab612cc6bf4071800a280c5038385041e0544081808708e20e5c36a86d3025213cc72a85c300e225ac24d87ad1c0e1ee2038c1d913fe06d40384151800a280c5038471070a0e5c36b81390daa04a4373820f09e6054408c8a0482a329544ae81b519b234aa08cc5111d7a2ff2038c79905920b1444c81851141001650181190162001403880d8823301c45018a07070a00040a8811913f211e40e78a9e823307e4002804b06ce046461141519406000450081f9000a012c1b38c8b0233303c08c40cf836212e477c40bd89723282038ca07140600140678071016300044d44005800a02c44a68bff136d02c65018005140e02c42518e248163280c00280cb03f220343a38a07016211c442c81f9070a11c41cb86d50cd201f406f867510a2000c4b78e7512da02f42c3897c817b0ffc10e85e50b5a10e2002c005138a281c0388a02800b280c5038005017a07241338800817b0e140588471039e25c2058c385017900165018a07000a126c058847103c2087447f40059406281c0a88469000a26ac1c28469072e1b541f88749196d00161c283970daa19a40fc807d025a00146b941519406281c03889c1070a11b41f887ad179d01c61c283950daa04b40fc80710266001600380048277126c0828325027634e446a815e829b07243f8414790c621ac26f88668277126c2f28b08823b0f14447893307ce24a208dc56f0991016e08e82a300b504260698dff16f62214084803e823300d41b38347110a20345fa8109831205ca078ccfd18e9029e1208059044e0894053828481db3c1438c40d9806a012c1b3872e81af07e40d88cfe819f0d9c41f40cd80022c7a065c4a10ea22162058c5e5181200ec19288ab1a72126c1fe83fb164e19542638167051e2e1c0cd40af9ae238b2051cdff007e034a00dc4c5186e373c00d40698982149a033c5b70c1216e41c0406580422b5a027c1e90265009e0428026809321ec08440278092009c5a6804f14c501260248067004e01940108bc7027610ac61b40678092009c032802100cd019603287b70145019601985250b062d5c38880ae804f012403485ed0bb2009c0108231178e00ec2628c3702960eec218842b02762ae4636851d00ca2f144ea8b8309021412032c06502be027673e86fa80d3127c3a0885880b703e406c4027804e081c2628c37077631b2013c207004201245e38c37029622dc2d88c29064601a4533802100922f1c61b814b093e131410388b70b6213e461483231b1e01a47138cf1016206dc4938027185200042c585c300b610ec04e874101da22a202dc2e91a2a037c0788cad06c5009e713832300760b5c169819d004e032c06b815900b60aba065c303055e365475840b1840e00840584067978e019a058c2531a32238a04ecd95013a0b4c06c811d04f9027673082e880d31d0424f806880cb200441a823d1035012602484c5186e0eec6048c6f0a4d0186219815108710126042802100ca15a40248147013a052c24f813b00c102be5ee80b0813b081c5704067893e04ea032c0850092051c0108ae1040e052c26285270b6e245c030c11b009f00045334049810a051c010809d0ad22dfc0a9804b009e081c0588741093e0cbc067827905f201240c28ec8809300cc03380491d91013e0a98033009600840a3809d16fe14bc6bb8bf50162127c02781bf1c060194197836305f21acc0658110809f14bc26184bd006600842b4814700c2019c0138183029a355c057811905f203340274153828e02745bf8ae1040e2e0c26281ae8293222c0148ba30b8103360ca816910a611dc066409981323bcc153409d95c2051c0a9818516f202740a4886c82a713140d7814b9bda30da0a4c835058a20920a3c21115c104ee42c886b0c3621ba09ac38b108904ae1fc8840824b078429a412183b61bca087c3ff0dc1)) (q (ReplayFast.packedGroup 6 0xc01186ef00721e744fc80ab090e013c4fd4023987a29aa001c00300be03945058039004608145f28dbb01be340436e8681140e04fc4fb4003807228143ce80b301ca02345058039040a36ec5f280df01ca2f041c38d010dba1a0436a8675090e02ac001814113ee27fc1898a0d091a030c43e82b5110102360118a0a80bf2dec0ec820514da340436a812902a63282004c00d0012267402f800100560e3c010836d14be3b4451c8bfb096613cc0f68cc880bf0e3c010805f011a28240f68ed10f363afc337866906e20e1438186d50f660e6c2348487144628b45198cf30aa61d1c5e6408d871e0084535802b1456121c060405f871e008402f8a08810730240828e0106420eec5e685dd0bd62ecc263802516a1017e02f808303da022675f8385140d020e01583f9091e326c0418c0909e607b46c987650cde170c38183211c0e2f24219850b020a0a9c1bf83bb09660314741850481073b4401584f303da364c3b286690b861b541ec87b31489017e1c7802115b6017c0f68eab1d7d017e01584f303da364c3b286690b861b541ec87b314dd013e6d68c1c80130024006899d009e281450583f900560e1c504813303b238c401d8c09098a13ec4568c6f0702321461288890e59013e027899c808b047c71e4009801a0114004404f9d26282a022c99d0056059c0224009801228240278167071e017c04180df0ce22672041c5ed04160914251808680bf17b41058167020a26740438469072e1b54334879b1c6213ec60484c50111013e4d5820b02ce0e3c1ca86d50cd21c7406f804f09421d4406585590d6e217c5378ad90bee16ac580404f84160e3c191808300be1d0424f804f029629b4534891f14dd020e30886b70bc60bb2027c32300be020a004c009135e2b0c0158167009d00264ce8009011a00ac0b3838f016202642348559064e31046708e6a816300ac0b380b0811b02340158167071e033404c84690bc215641938cd7128103361ff807502ce0e3c1cb86d50cd21e6c0ec8cd109f630242628da30946022428a8858811b00ac0b3838f011a033404c8559064e3aa46708c40819b00ac058c8891c3d02360158167071e03ec1ff8c71011a02660278442811b03ec1ff8c7100ea059c1c783970daa19a43cd81d919a213140138515021e0ef41dd8088801300244ce408998de14b2004c167005600240994087907a10da041c38f093e28f45368a6914de06cc2cc85f7127a2de4470400983d22952001c0030012273a006c00d13f901b619c83f309e20de433b89e30e0e1af4267892f069a14cc00483c10bea0432006c00d12a9017e10585e30ab2044c177400d801a01b202dc85710b6137c42a4011855216f404c400d801a00440c9820901fa021c06f805b13f20e1c66d86d313ee0fcc02f8b47000e273a02dc9f909060e1c504802313ee13141f98150802300440064023815600a44fd401180722dec61e81d90106037c504801113fd00364ce800d070e008c4ff400d933a00341c3802b01c627e2006c00d1d262672006c99d09ea0e1c50483951d7e1b540f286691b5e27ec2628d4902960034503805b13ed0036206838f087a11b4710849f001a1ea43d884e516e1016e08f84051bf60a9404684c70406101402d80891bf501b6058806c819303ac0f5801080db01b44ce802b08f6030674b839a816330f45048b7b040a213c4fd406d941600fe1c78021141100ce5178021146100a66808cd31839008e0798de2803f06c425c8694800b00140118193133900165018023000a02bc0198561003e00a470b80d3019900a6002801f0066158450186ad02d1007e00280af004600cc2b08a0303260004014813b01a6007a014c005006615843568a030066008c0c980288067280c00280af0046008408480b100da0324019803f156a29340608ab28193001401180af021202c4036817281630c9408285e51a7222ac3f6837b07fa0eec24d8e07016101b650181090042001405780c9006628245028159140d00fe1b3804b06ba1acc01a803f00d904260108df50191034e44d88aa80db1c4c03640b1898e14140ad889708a6251a011c0d30046034c00280b10d5a1582058c005015e034c08480b1004204446fa8033029204ac4dd4149807e2212095ca4d16322aac3f4807d0cde19a438186d507321914591411181622aba069c1730163032401180c901621ab42b08004816303240028021015e04246fa80b1006608741b38885007e22bc088889e807f0d9c025835d0d6601d40be8dfe80470d9c39180d3007e034c1dd83bd1136012c01a8005015e1da424d853709a614ec5de8577004600942eb85c102923764327403386ce012c1ae83cd0256180c01940298002296c23d80288023172c23d801082cf0e14539413b8bc2084445583fd07f6363471140338066059a07cc3a9086502c60f08b19139102be2b280210ac500a6000839b031626a200fc9a914c228e41c381d680231bfc380837717a60e42002c035000a184c1794005800a280c0848070800b280c0028021014605a400280210146280c00089a9140600140108c17032100160148ab50052280c00289bb157205a4025801106ce0d741e6812b0c06369401a8ab70fce1e8400f8a9a805302bc504401f8052392c1d6801e815f280c00280f9016226cc1b38769002202bc4d587ed0e46) (q (ReplayFast.packedGroup 6 0x28ea04cc00112c102560008a64811f0004525408d940a021c4fc408b8c1207c2044c073056600e459083651aca163c6d283bb01420f442458d030ba6144c20884a90abe36f426385bb0bfa175c07f8db70bf222fc2d1864e804736846ff8e03094e008c77e4087966e2672041c55d166901c61598b2100723594032cb150385018e01c8e6315f9017e18282ab0e2901764ec845e809f0f1401f404b80022b4a01fc8b106d637f46f08846806713d409a40038486294a000c00100e20e3c001800501b1000e0008003071e01c4010804b06ce2d3c6fa402998d609b41de8d4a80470d9c4f98d0d04e613643b4400380e2028c000c955000600040198022800300a40018001004607e4044402380462672014c023000608dc0da80010a06013c01d803f00be0fe4604802903f200ac38c8ebf01da19bc33583710ee611a4381813900ca170c02c83bb060202ac4fc8105043a1ccc5de4029807e017c0278c090046000c11b80010a0601742478083043a0784399802880bf000c0da800100be07e438c8b6f1d7e03b4335830d06de11a409c8059014a018c0ae815f022a047c06f867308f62862031c48708f628aa02fc03f009e0174096838f0046000c11b805f015e184c2ff8495165e1dac42f8003036a0e6c36a812900461fec00089ab133e078427980c90f32202c25b827f030a208a02fc003036a20fc400805f0bfe125406085ef1a25017e0118003036a20045bc886b0b3226ca02ec02300063bfc4d0403f809e0e3c0018237036a000428185610e8e200402e83f918120e0444884ef10d600fc0fc802b16de03b470e8765061a189c2348e8714f500fe1c78003046e00042818561036a200411a803f10350176001838f046e00042818561036a200411a881b007e000400181f9011900fe011803f0005013e01180030002140c031402380462cdc266800280472814027812d0045013e001804f1dfe28aa027c0031dfe008a014c3f91b662f241e48b930891008e000800303c200e40da847b1ca61e6436a86db0dae1b9c09482510d3204e408c80a6803708dc0e48752801302ec1df85010151000600d8029001200040118085009d008e014801b130e000c00d802903620e3c01080231329013e1c780210052006c4ca8e3300060a0c4a94033871e2fb416040298002006c566801b009e00cc04280288067000c00d805e8053006c02780030036000460b89be8037006c4bd801b00660e3c0108969071e00840018237010a08c44ac8229036200a202dc1b1004500ce00d838f004225a44a58c170005008e0b181db1d81006e5048003071e008400d8023046e06d41188d5900522cdc0194029800608dc042802783921fca00dc05b00460e3c0018237004208c40da808b1dfe00cc013801b020a08442f6808680370e3c00182370046016c010823118ae06d40458eff0066009c60484fb186e131400d8a910fde2e1c670808f00b9006e00181b50052006c3f8823b0fed009e010848f0936158c0134033845200ca047c329187e05ac20680950a46381c04782a7013205e41ab80b518bd02663a587370e9e034406d4095871e00846208527028e009c213823306a6117a014c1d900060e3c01081b5046e1cc440080290ac6145c24d87fb08e20e041fc81671d7e26b2045cc57186e13140018237071e1cd43f98a91170e3384061805d06ae0e04220817880b70e3c0018237004600840da81c91002016c0018237071e158c014810502c21fb424d8d8b012a056c424815e80b7085c3f88e3103a500fe11489b08047008c0428023000608dc0e481b5071e01cc0108afd16f6107c40080df1ab6145c1db803f08f6394c36a86e707de106a01fc03f14d9008e001838f004600840b383950daa19a4630899c80470e3c0018237004208c4011805b098a30dc0da808b170e02640618eff045228c204ccc37071e00844e8408b871e0084056405b800606d41c7823700420724014c23704621fcc05987bf045202c2011c38f000608dc01080290076131461b8c57036a02642b18495015a1fbc01182110bc6362c58a80bb001e249c15782eb051605ec04588e680472e1c00182370fde02641c78021002202fc011847b00b5008e01189ab050629b2061c817103a137c40c40bf800608dc3f78a91071e00842b18337034a0bd43af819d03b2148c04680bf134d02b661b84c500762c540568255051e3b7c64683628133000c11b880110c62e1c1f0886a805304b41c78003046e008411881b503921fcc04c8563092a1fec0618d8b0fee08ec04681b51356268c01489b0818708dc10b87f108f60a82060c5ff16e6151c1bd8353183d018e11b8063043606d40a640b181562a62056c337124e13640cd819904e6164c108826881170f240454099846e06d40e48800805326844008e5308f600a436a87fb015a1b9c24a86490c7e190c31b89ad0fee201440188070b2e0f9c20c85a6811b1e6c33486d51d7e0e6c23d802280bf00043458a9e809f00041c78021159d00fe3458a3c80470e1c5364003800627f2006c1051c0100260008992800725540018009001a00fc01c8023166e213c0598cb100722f0403989fb040a2f9407280ab009e285427981eb090e10a41cd86891ab5013e01c8bc100e627fc0f5829f018e21e45038e5d1a05008e5bd8205109e2a8a001c009001a) (ReplayFast.packedGroup 6 0x1e3408585231a1d03ce3128791175a1e4a06ac1310d3e36da060c22906221e0c5d18784817f2aac11481250b321e2205ec3d301e609e430540b1889203e2057c2f905a20042054c0a9001225a2054c02112cd028e0158c01022902860ef89d680e7004c5244069805631146c48a5280b30a7c05140418142086201cca430d4a28e2013ca61017a28e2010c021140e01a401c4021804e282c0208027004230f405880af13fa27ec0d881c912aa04b405980ab197600b443b40418112009c01089f91aea010201cc0271415008601080a8804f30f4013403180e62672013cb7b13fa009c0968077011a084c4fd80a7004e25440138213042a00c4053803906ca2ddc05f80d4806300c41098b7d039214844154031842627ec10a8213014e00c406a80271d8e0dac02c80bf818208a405f82cd142d035606a8a368183291405f8a62804f084c4fd89fd004e029c0188db90d1a1c1c0608a0081ab02fc52940d3881a01dc08840278a6208c41098215004e288c51a8a3712b20c3c1148815038a1cfa013c9fd036208a429882310426009a038c009014d00b61b28a00801300b409680010012013e05980d2805b00b401c8b7713f100b60048001009e27dc20684f1025601c40c98aab12ba1bbc54e802d0b8a2b142ae88e51aea2b0406a8a528257173c51240718002172c2788b7b03b2143400087290df9013e000840d001214c4027895714fa064c50a8e510dfa1aec7148071142d013e00083f3081a00242988955188a01c4500400180ee02340008a048013029c028804f081a14c42818008809f01dc0468001009d034e23f802301a504a61e783d50ade09d42d141259bda371c64c4121886a0b8c21940a389e619141f98704809f25dc09085310146296c0258dfd06d622c429884cf1b3e0494248804f14d104965378ded0e1d04864bb8b8f0095040e08183808223000404641038da2040c22f41078ae6100c0818a8708bd040e2018f06813315d428087ba808301cc020808909ee01a459c809881ef1b9437e87090fd61ff206cc0f71a4a0f1a032cb2107920d940328015079a351400b855b010203646bc40e189e220c206ac3f5019502de0fc86588027077c015838d07e2318c6b680130e7902860818e94806300c46b140998a4e022427b892d07062daa020c0211d9a02246878b3515de01cc27b85b30f562edc020810701322ddc07b8ec7041a006407080d5016e05c405040a5845e02943d383e90eb1029605283e30eb903865d481a0814304bc05040b79a0a038413c8271016d03fe0888d74806300c463e80ff029e347a05bc0b702a904660fc80f50b8a11f403e866f0cda1c0c3758b3d1821043e2498075023e1014690850f0df23ad4087801900ca026a089c55515dd000e2e5820100061d5c33683770dd6067a087c499022500160028e05021d045e6f68b751af1045656884f303da17143b2411380ea33bc70584fd0109044615983651c1e163c01c8073077e01941d5898f06b5043e01a80651d5d04362aa83a4814b02941db83e5045d04266ed8cbe80d313dc039838101120fe403488271ab501a61d58068820f116c1c040c7870210941fe8527018e24b2080c76713861db2063c60d018e09dc35a40699abe01a41df40ff86d2308207ec221009103ee23a80d281e7122c1fc8bbf1b6d03c60838dbd0b1210e2072c3c50b320392076c4890b32224a075cb15195503961a786c10dbe0fb2004c8b11bfa163c0398b150011038e1b287c081b70b6c03e40d9867e2c5476f8927119501961b28d6500ca0d12069c7c70f820e743e240d18202349a066c5990c521c943a686c8805b12e401681b3031d007e0f9801e81970ce40b240c9952e25ea063c37b174103061c58e3881632e4401040af8d460082056c1e70041028638f802081332d84010409593160082047cee10041022e5a58020811315340104085877a20b2037c4cf126901ae6f68b751a79015e08f840500ad018e2ab8aee80b706cc3fc40598aae3a02003c00702e9015e69080c108c5011e2cc816c806f156c6874029972e0012001c20100fd00060008085006e011c29886ef025a00a40448dbd00ae06d405580590cc6197434c86bb1c52000a02bc95f024a259a023c6ef13f900de29886ef025a00a40448dbd006e31f45ad8eeb06d622c46fe8edd016237840c4806b00de011c46a894310e214c4031830f14a6049456140298a6202bc04282310ac2206a000c0290001008e0558954800314c409680230002022402b805b12b635f45244057804604b429880a112b228d404480ab036a28e402c8c271c51008e2988057025a018c0d880a700463bac6fe84b3140203c45034063825a023c63e8d9700463bac06f8a131492045c5274057825a028463e8d9700463bac06f8a111472045c51f4001839214c40008231015e1fca014cc3d13f600a4045806312aa02ac02b8a00811727ec01480990156025401c8bc1015a07f40d984b900b22d1432f4029814e14c40188b6d19622f0463e8eeb06d622c46fe8029016210c459983a7055a15741278b75011503161b28bfb00762c846b284bf07520f4413d84d907bd030e1b28d6a81830c145b140bf8716048205ac48b060102c6707842d15f9017602e84608003000425a40af80022afa056c001157902a60008ad6814f000450140a18002)))) (q (q (ReplayFast.packedGroup 6 0x940538a09005a155c00c89551416003421e836516421c8446c81c90022016c52240118bee004451a81b311a100b600c89551416003c4ce800d014e35d4012c3f1076201ca00cc955141600341f880a7076200b450483a3014d00460da8842801b2824007899d14162554008800d140e000c71486bd0cd233b44fc400d801a2972008c00f133a282c4aa834b0022006447e8a4e803300344aa4011814e156c6ba400f8042282c0388a08801b0034028840d014e28043908011146a06cc007401180ca029a006c0510042000c11b81b5133a029c007800d1451003e390836518b500366d58cec8007000c4ce8b7b03b22bf406f819301b200344ff802113ee01645044003814e3bbc4aa80110142029c77789550022006400188fd14c1000e0538493001e0d940018d61022e006459083c91dde1c840e48955002206d4006840d0eea232446680810682357c4678621141900660538eef001e25540158003092600340448095190e13dc1b280191492284c02180790cd619b409c86eb1902014c51a87ff098a30ea00cc0a7001e124c04a83651dde2554500804313ae314c0ec80ad13f5003e50480a7001e3bbc001800d021e009407480f5142600ac00c8718804b000c4fe80a71dde00940158954804b282400680a7001e043c7778025023219844b54025941207e403e80198cd604e433786570d0e28240fc80a7001e043c00681b518021d141118019142e028c2a8844701210066053800f14120d94772800b86ca06d43b8800b007a033c1af84cb09d213ac259859917f62912007ca091416012c00684f1001e1d8c4ff80a700ea2d7c2498d21001a10346fd80eb0032359404d4011800627f2007c00313fa029c007836503f21c643378703194212cc5fd801109722842008c00d03f203a40da822906e5003e05b800d0006284c5c48a488007029c249800d1c12000c012811307423bbc1b2896712d202a44af8057133a0e2c03689568007029c7048493000626740868a0b00122822001c00f014e3824249800d0056009408983a106ca015c4a78011007229dc52b8a7b08fa000a01cc3f300d229e452f8ac300f61ba47144011943a287c6c48a14801f029c068899d005600342498323001e3824012811307420d940088a79143a29dc52f85991c52133c1f980e908fa1af436186690dce195c03f841b170a011c1db84b31a7a2902008c0a709260e841b28113004a03444ce802b001a0c8c0078039040600ec03581cd00820fcc07480110b8a282c27881ed0ead01065108a1f142e11f42cc806e807300e450f8a1706a2284201cc02b07e603a40088d3f0dca1bb401c8b171bed004653d8c4514c50036053800d002201144ce87ed0042020c0204045808a0034053802513f90116022804b814e3bbc4aa4045805601140da8a090e323004337866b0e0604e402a800b01ae003405381df140227ec1b28bfb1dca12cc6508a0a808b029c031800c80230034022899d00960044526404b801a009402540458096008459a8a6b0aa2002453640258aba2bba008c04b001a3bbc4b181df004a29ac00887451dca08a4536402580963bbc4b1802b001a35841b288fd14b629b45f3884d190e197c52a8a190cd23702008c04b06ca236a006ca05010e029c008805f008a018401281ed0019009624780a71ad6044c6878045002201dc1fc824d0126026402e80251b9224ac43a4025804a005c082814317a2087c6db89db033502660128017016a32640828bd106762ed2049c0a71a1e093c2478125008a057c049853f1419024e21880a4801b123c0928755091e1df40898d6b012600346f6877f07ba0d945eb877a801b123c1fc8433001a112402e892b1aa9018602f81ed014e01140088077091e0fe409687330e86087410d82b1020a00340b58e8d1bda0b5417282e10e961ce439b873b050e098c178862703a901160538da900c2029c24783f9008a117c29c8aee808b123c03080a7024a0d941fc838109fa374402f801100ee01140f6821d016235545e487bd0091011624781050089018600880a7091e36a41b283f90206041c04c80bc80bf0044504404595f20ea42dd4011814e385c0088045091e2d9402f806101723b2c20e8a7b14a2295c0ef8a1f0c160a7c17f80be8173017c70b80b90182295a05cc0a7091e2d9470b8011008a017c030808f01710306247808e817307a453d8a51143e0c4414f878d0ef20bfc12582d91772343a030c05f014e385c0088045091e2d946db812300c2030405c8a568183022408440b994f6294450f8311027a0a7c0a2878c80c3017c0538e17002201142478b6507f23b2c53d8a5114ae077c50f829f01ce02fc06081771145004605c8011060636da02fce17014e123c5b285310462018420e80f301aa02e402f811f1b6d03ce1fc80610702385c2478b6515562b140ef822901e623ac4748515016a23b409280c10c42189448240f38a2e146c28e8ce11c59035650681e9008a029c1fc848f16ca14c41188061070227dc14f80e7017e0304746851d113903061fc81451a1e36dc17f88c4817f0fe424780bf11e223bc31288f30a2a23d205fc0a707f20e0428b8aee80c3385c2478b6507f201d450680bf03d203540798a1304520c4406087870eee1e145d68061016a1e2c70882bd0f0103ce0f48b65053e03043bc878f01e6) (ReplayFast.packedGroup 5 0x29c00283a1067a0cec1b58025002a15445ba8011001a0f6c1e783b919461dbc0588575023604840ae80f10302267402481ed019200e45174015874a029a008c00d014e0014012808f011213dc24b80c6801b029c1b28005011600340088030801b0034053836517f612fc01d8d65010a0012008c0a7001a00ec6b283bb06ca2fec25f8025000a39ec08b801d06ba0d7c0c38b8b121a09e404f8011093210b4080401180ea0eec00280a71cf600941cf85550a76004421885eb175a2c64444876080230dfc1be8075086e170405782a7024e1ed40828a32801b029c1b28025000a0044707800c802300541af801109a6005c5854015802a01341a28b8b182a134c1ad401186be134c042400d814e0014017802506ca39ec08b83410686046c00a835d06be061c2698589001a27e46b48954801b267405384991ba239cc49280fc800b029c012800d12160014059801112aa02ac0714011800a27e2006c00513f200344aa8a0b000a009405580b301a626740158011014e03ec52e40138156009450383c50d7226744418de11c1d00365008025014e22c46f0836b1bfa282c6cf8c73140d00165058013140200140538025018a27ea002c00d0026280400289550d1627f2009ca0b099e0d2c006812d004a1034053808d140e27f41e282f7007e2552006c00d172e029a006c0a7125628040538499004a00b42ae800d1bda3c2446b8b7f19de24fa006cb37133a029c4958025004e00b42ae8a0d093200cc0ab8323049e00340b781ed00250036053892b025a25545058b37133a00ac2e1801309e203843b28201001900ce5e3813700cd00b668780a6804f00dc0534025804e029c016836b000602cc0128955015600ca01cc0ed14f100ce053848b0cc21f143958125179a1f241f187c2805b35ac0534027814e3bac0004025800627e200cc6911415004e0008a0b12aa12640198a710bea17dc53c855d0656194c12c812909ba05fa000c0071416004c000899c8027004c0038a048027282c4aa802b0006004c500801113f1004e06180a6802338a46138196800f001c503800313f2029c007c003009d00365608003144d001e5058007001e26740098954800f282c006800f133a25544fe84f107e2032c2358011014e0e3400c85f7000e0d9459083b301ed006600880a709e20fc4065800706ca006464f87a30aba283200cc0a706ca199c676801903fe29147428a228033199c3cd4007947207fc25c81b3004e001c73286fc8023029c1f8843d09e20314065801114c615743a48e650cce33b40418a288023184c03585f708de17141c683f109e20332006c01912aa282c007899d001a)) (q (ReplayFast.packedGroup 4 0x27f2005c02b014e0d9438c81b50cde19ac34386570272002c5ec849d13f10056053800501fd004e6f480a68023029c0028ddf116237f41b5858f09660efc1d483ab1d5e281c50089fd07e20ce41c483c50f3e0e0427b86c71411001e50380a7000e242c4588de1006a0dac0028a0b14020f140c18360801b31f44ce4005804a0014053800d002201d4018801312aa377c0148a07140227dc5d389f88027004c0088031000a00940538a071bca1ae436289f90cca37445f389fc802700345004011801a28040088013014e37f424b849908d200944aa8043140e27e4506838900460392008c0a7002637f44aa8011001a009400a8017133a281c0168a00802f029c6fe8955002a00946ad8de1004a02cc5038a0113f20f1423a80231119005604380a7000a37445008a09180227f2009c005014e005424c8017003a22c44aa8027001a0cf4500801313f1009e053800d002a009400e88b112aa12645038a01004e10bc57e899d005b1ae44fc4027802a029c0068025000a125c5ba801d06860e744588955002e12640088a07140204741ea83cf0ede09e408d818116d62dec4ce86b901ba28ca00ec5ad0009005e24c80b30b5a22c200ac00d004a001405380150aaa15445ba83a106d60cec4aa8017012e027446981b5149e292435f8ab8802f) (q (ReplayFast.packedGroup 3 0x3a000c0070006029c0028955000215442aa808913f2282450689fd0b8a0c5400f89fb00d602cc1eb4005800e000c4fc80050042267405385570112156c506801913f900160038003014e00142ae855113f228244fe8a0b001a00244ce81f904d6036a006c0df01de0032002c005014e0dac4588dfd141228342e280bb1bda166428f8922801700145024007800a2814003800b002200844aa899d002627f464189fb03ca00542e88a00802b3b9c053401392aa029c010899d0112077c4eb8a0106ca1c8400d400b802225545038a0907e2002c500833907122b946f2400b941200444aa80a706ca00544ce800b0026) (ReplayFast.packedGroup 0 0x16001c00189f90002029c0028ddd12a90016053800700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19351 : (runProg 6 (evenMask 217) (s19351,get4 s19351 0) p19351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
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
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6101 u7 7) u10 10) u71 71) u74 74)
  have u89 := (R (R (R (R Z6102 u7 7) u10 10) u71 71) u74 74)
  have u59 := (R (R (R (R Z6103 u7 7) u10 10) u71 71) u74 74)
  have u123 := (R (R (R (R Z6104 u7 7) u10 10) u71 71) u74 74)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,(R (R (R (R Z7044 u7 7) u10 10) u71 71) u74 74),Z1115,Z1115⟩,(R u101 Z2313 101),Z3246⟩,⟨⟨(R Z294 u72 72),Z4995,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1397 27),(R (R Z7176 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2449,Z3475⟩,⟨⟨Z711,Z5491,Z711,Z711⟩,⟨(R u91 Z1590 91),Z7477,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2748 u85 85),Z3814⟩,⟨⟨Z916,Z6782,Z916,Z916⟩,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R u121 Z2973 121),Z4370⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4827 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,(R (R Z7067 u7 7) u71 71),Z1147,Z1147⟩,(R Z2355 u38 38),Z3276⟩,⟨⟨(R u91 Z558 91),(R Z5123 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1470 u25 25),(R (R Z7207 u10 10) u74 74),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2483 u108 108),Z3572⟩,⟨⟨Z757,(R (R Z5783 u36 36) u56 56),Z757,Z757⟩,⟨Z1644,Z7675,Z1644,Z1644⟩,Z2792,Z3880⟩,⟨⟨(R u91 Z967 91),(R (R Z6886 u7 7) u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z3101 u108 108) u123 123),(R (R Z4574 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7092 u7 7) u71 71),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2389,Z3306⟩,⟨⟨Z628,Z5328,Z628,Z628⟩,⟨Z1510,(R (R Z7243 u10 10) u74 74),Z1510,Z1510⟩,(R u98 Z2584 98),Z3647⟩,⟨⟨(R Z803 u8 8),(R Z5857 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z2853 u103 103),(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6911 u10 10) u74 74),Z1029,Z1029⟩,Z2170,Z3155,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4889 u8 8) u72 72),Z181,Z181⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7143 u7 7) u71 71),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R Z2430 u103 103),Z3353⟩,⟨⟨Z673,Z5402,Z673,Z673⟩,⟨Z1541,(R (R Z7285 u10 10) u74 74),Z1541,Z1541⟩,(R u52 Z2651 52),Z3729⟩,⟨⟨Z830,(R (R Z6740 u7 7) u71 71),Z830,Z830⟩,(R Z1815 u97 97),(R Z2908 u116 116),Z4130⟩,⟨⟨(R u21 Z1099 21),Z6976,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u44 Z2233 44),Z3198,(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4804 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R (R (R (R Z7050 u7 7) u10 10) u71 71) u74 74),Z1135,Z1135⟩,(R u101 Z2322 101),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z443 65),Z5023,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R (R Z7183 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2454 44),Z3496⟩,⟨⟨(R Z718 u74 74),Z5677,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1597 91),Z7509,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2774 u38 38) u56 56),Z3821⟩,⟨⟨Z922,Z6798,Z922,Z922⟩,(R u37 Z1969 37),(R u121 Z2977 121),Z4410⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4838 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1152 21),(R (R Z7073 u7 7) u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2362,(R Z3285 u56 56)⟩,⟨⟨Z582,(R Z5174 u56 56),Z582,Z582⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7213 u10 10) u74 74),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u121 Z2519 121),Z3591⟩,⟨⟨(R Z774 u71 71),(R Z5792 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1651,Z7775,Z1651,Z1651⟩,(R Z2802 u102 102),Z3891⟩,⟨⟨(R u91 Z977 91),(R (R Z6892 u7 7) u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),(R u57 Z3110 57),Z4651⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4873 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R (R Z7109 u7 7) u71 71),Z1236,Z1236⟩,Z2404,Z3310⟩,⟨⟨(R Z643 u5 5),(R Z5375 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1516,(R (R Z7259 u10 10) u74 74),Z1516,Z1516⟩,(R Z2589 u116 116),Z3663⟩,⟨⟨Z810,(R Z5871 u56 56),Z810,Z810⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z2858 u103 103),(R (R (R Z4035 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1038 u116 116),Z6920,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2207,Z3175,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4895 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7158 u7 7) u71 71),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2435,Z3373⟩,⟨⟨Z680,Z5424,Z680,Z680⟩,⟨Z1547,Z7309,Z1547,Z1547⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3745⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6746 u7 7) u71 71),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,Z1851,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4182⟩,⟨⟨(R u21 Z1103 21),Z7001,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u44 Z2242 44),Z3202,(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4811 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1139,(R (R Z7054 u7 7) u71 71),Z1139,Z1139⟩,Z2341,(R Z3263 u123 123)⟩,⟨⟨(R u27 Z522 27),Z5033,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R (R Z7191 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2469,Z3525⟩,⟨⟨(R Z722 u74 74),(R Z5734 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1621,Z7534,Z1621,Z1621⟩,(R (R Z2779 u38 38) u56 56),Z3833⟩,⟨⟨Z927,Z6833,Z927,Z927⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u121 Z2981 121),(R Z4498 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4847 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z7080 u7 7) u71 71),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2374,Z3293⟩,⟨⟨Z608,Z5191,Z608,Z608⟩,⟨Z1500,(R (R Z7232 u10 10) u74 74),Z1500,Z1500⟩,(R Z2537 u97 97),Z3613⟩,⟨⟨Z780,(R Z5828 u56 56),Z780,Z780⟩,⟨Z1655,Z7790,Z1655,Z1655⟩,Z2806,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u52 Z1002 52),(R (R Z6899 u7 7) u71 71),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u121 Z2106 121),(R u121 Z3136 121),Z4663⟩⟩,⟨⟨⟨Z141,(R (R Z4880 u8 8) u72 72),Z141,Z141⟩,⟨Z1245,(R (R Z7116 u7 7) u71 71),Z1245,Z1245⟩,Z2414,Z3314⟩,⟨⟨Z657,(R Z5381 u36 36),Z657,Z657⟩,⟨Z1529,(R (R Z7264 u10 10) u74 74),Z1529,Z1529⟩,(R u52 Z2604 52),Z3670⟩,⟨⟨Z819,Z6719,Z819,Z819⟩,(R Z1788 u36 36),Z2893,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6927,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R Z2219 u108 108) u123 123),Z3182,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4901 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z7164 u7 7) u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2440 44),Z3380⟩,⟨⟨Z687,Z5447,Z687,Z687⟩,⟨(R u27 Z1554 27),Z7347,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2703 37),Z3752⟩,⟨⟨Z904,(R (R Z6750 u10 10) u74 74),Z904,Z904⟩,(R u37 Z1880 37),(R u121 Z2939 121),Z4246⟩,⟨⟨Z1107,Z7022,Z1107,Z1107⟩,(R u37 Z2278 37),Z3206,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4821 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u85 85),(R (R Z7062 u7 7) u71 71),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2350 u38 38),Z3268⟩,⟨⟨(R u91 Z550 91),(R Z5084 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R (R Z7200 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2476,Z3550⟩,⟨⟨(R Z749 u7 7),(R Z5763 u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1629,Z7640,Z1629,Z1629⟩,Z2784,Z3868⟩,⟨⟨Z932,Z6873,Z932,Z932⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u52 (R u44 Z3069 44) 52),Z4542⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4857 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1202,(R (R Z7086 u7 7) u71 71),Z1202,Z1202⟩,(R Z2380 u102 102),Z3299⟩,⟨⟨(R Z616 u108 108),Z5205,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,(R (R Z7237 u10 10) u74 74),Z1505,Z1505⟩,(R u52 Z2554 52),Z3620⟩,⟨⟨Z787,(R Z5848 u56 56),Z787,Z787⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7811,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2834,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z6903 u10 10) u74 74),Z1018,Z1018⟩,(R u44 Z2118 44),(R u121 Z3143 121),Z4722⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4885 u8 8) u56 56) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1252 u72 72),(R (R Z7137 u7 7) u71 71),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2421,Z3339⟩,⟨⟨Z668,Z5390,Z668,Z668⟩,⟨Z1537,(R (R Z7278 u10 10) u74 74),Z1537,Z1537⟩,(R (R Z2642 u116 116) u123 123),Z3692⟩,⟨⟨Z826,(R (R Z6734 u7 7) u71 71),Z826,Z826⟩,Z1811,Z2900,Z4086⟩,⟨⟨Z1095,Z6947,Z1095,Z1095⟩,(R u44 Z2226 44),Z3192,(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4954,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z7171 u7 7) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2444,Z3447⟩,⟨⟨Z700,(R (R Z5469 u36 36) u56 56),Z700,Z700⟩,⟨(R u91 Z1580 91),Z7383,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2732 101),Z3763⟩,⟨⟨Z910,(R (R Z6759 u10 10) u74 74),Z910,Z910⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2946,Z4322⟩,⟨⟨Z1111,(R (R (R (R Z7038 u7 7) u10 10) u71 71) u74 74),Z1111,Z1111⟩,(R u101 Z2304 101),(R Z3234 u59 59),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4796 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,(R (R (R (R Z7045 u7 7) u10 10) u71 71) u74 74),Z1132,Z1132⟩,(R u101 Z2316 101),Z3247⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5013 u36 36),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u27 Z1398 27),(R (R Z7177 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2450,Z3489⟩,⟨⟨Z712,Z5492,Z712,Z712⟩,⟨(R u91 Z1591 91),Z7501,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2753,Z3816⟩,⟨⟨Z918,Z6792,Z918,Z918⟩,(R u37 Z1959 37),(R u121 Z2974 121),Z4374⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4831 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z7068 u7 7) u71 71),Z1148,Z1148⟩,Z2356,Z3277⟩,⟨⟨Z560,Z5131,Z560,Z560⟩,⟨Z1476,(R (R Z7209 u10 10) u74 74),Z1476,Z1476⟩,(R Z2486 u108 108),Z3574⟩,⟨⟨Z760,(R Z5786 u36 36),Z760,Z760⟩,⟨Z1646,Z7679,Z1646,Z1646⟩,Z2794,Z3881⟩,⟨⟨(R u91 Z970 91),(R (R Z6887 u7 7) u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4868 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7093 u7 7) u71 71),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2392,Z3307⟩,⟨⟨(R Z639 u5 5),Z5352,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1511,(R (R Z7245 u10 10) u74 74),Z1511,Z1511⟩,Z2585,Z3649⟩,⟨⟨Z804,(R Z5863 u56 56),Z804,Z804⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z2855 u103 103),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z6912 u10 10) u74 74),Z1032,Z1032⟩,(R u44 Z2172 44),Z3158,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4890 u8 8) u56 56) u72 72),Z182,Z182⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7144 u7 7) u71 71),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,(R Z2432 u103 103),Z3357⟩,⟨⟨Z674,(R Z5404 u56 56),Z674,Z674⟩,⟨Z1542,Z7296,Z1542,Z1542⟩,(R u52 Z2656 52),Z3739⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6742 u7 7) u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1817 u97 97) u103 103),(R Z2910 u116 116),Z4142⟩,⟨⟨(R u21 Z1100 21),Z6979,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u44 Z2235 44),Z3199,(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4806 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1136,(R (R (R (R Z7051 u7 7) u10 10) u71 71) u74 74),Z1136,Z1136⟩,Z2325,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z447 65),Z5026,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),(R (R Z7185 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2463,Z3517⟩,⟨⟨(R Z719 u74 74),(R Z5709 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1598 91),Z7516,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2776 u38 38) u56 56),Z3823⟩,⟨⟨Z924,Z6800,Z924,Z924⟩,(R u37 Z1970 37),(R u121 Z2978 121),Z4414⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4840 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R (R Z7076 u7 7) u71 71),Z1181,Z1181⟩,Z2367,(R Z3290 u56 56)⟩,⟨⟨(R u44 Z583 44),Z5178,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1496 u89 89),(R (R Z7227 u10 10) u74 74),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2523 121),Z3596⟩,⟨⟨(R Z776 u71 71),Z5793,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1652,Z7785,Z1652,Z1652⟩,(R Z2803 u102 102),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z6895 u7 7) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2096 121),(R u57 Z3111 57),(R Z4658 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4874 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,(R (R Z7110 u7 7) u71 71),Z1238,Z1238⟩,Z2409,Z3311⟩,⟨⟨Z648,(R (R Z5378 u36 36) u56 56),Z648,Z648⟩,⟨Z1521,(R (R Z7260 u10 10) u74 74),Z1521,Z1521⟩,Z2594,Z3665⟩,⟨⟨Z813,(R (R Z6713 u7 7) u71 71),Z813,Z813⟩,Z1765,Z2887,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z6921,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2209,Z3178,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7160 u7 7) u71 71),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u44 Z2436 44),Z3375⟩,⟨⟨Z681,(R Z5427 u56 56),Z681,Z681⟩,⟨Z1548,Z7311,Z1548,Z1548⟩,(R (R u52 (R Z2672 u36 36) 52) u56 56),Z3746⟩,⟨⟨Z883,(R (R Z6747 u7 7) u71 71),Z883,Z883⟩,(R u98 Z1857 98),(R u121 Z2931 121),Z4210⟩,⟨⟨(R u21 Z1104 21),Z7004,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u44 (R Z2244 u36 36) 44),Z3203,(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4812 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1140,(R (R Z7056 u7 7) u71 71),Z1140,Z1140⟩,Z2342,Z3264⟩,⟨⟨(R u91 Z541 91),Z5039,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R (R Z7196 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2470,Z3545⟩,⟨⟨(R Z723 u74 74),(R Z5739 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1622,Z7538,Z1622,Z1622⟩,Z2780,Z3840⟩,⟨⟨Z929,Z6853,Z929,Z929⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2982 121),Z4506⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z7081 u7 7) u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R Z2376 u102 102),Z3294⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5196,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1501,(R (R Z7233 u10 10) u74 74),Z1501,Z1501⟩,Z2541,Z3614⟩,⟨⟨Z781,(R Z5832 u56 56),Z781,Z781⟩,⟨Z1656,Z7803,Z1656,Z1656⟩,(R Z2827 u56 56),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u52 Z1005 52),(R (R Z6900 u7 7) u71 71),(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u121 Z2109 121),(R u121 Z3137 121),Z4666⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4882 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1249,(R (R Z7119 u7 7) u71 71),Z1249,Z1249⟩,Z2415,Z3315⟩,⟨⟨Z660,Z5382,Z660,Z660⟩,⟨Z1533,(R (R Z7266 u10 10) u74 74),Z1533,Z1533⟩,Z2632,Z3689⟩,⟨⟨Z822,Z6722,Z822,Z822⟩,Z1799,Z2894,Z4054⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6931,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2220 u108 108) u123 123),Z3184,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4902 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1380 91),(R (R Z7165 u7 7) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2441 44),Z3441⟩,⟨⟨Z691,(R Z5450 u56 56),Z691,Z691⟩,⟨(R u27 Z1558 27),Z7365,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3753⟩,⟨⟨Z905,(R (R Z6752 u10 10) u74 74),Z905,Z905⟩,(R u37 Z1882 37),(R u121 Z2940 121),Z4250⟩,⟨⟨Z1108,Z7024,Z1108,Z1108⟩,(R u37 Z2285 37),Z3207,(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u85 85),(R (R Z7063 u7 7) u71 71),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2351 u38 38),Z3270⟩,⟨⟨(R u91 Z554 91),Z5085,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2477,Z3563⟩,⟨⟨Z751,(R (R Z5770 u36 36) u56 56),Z751,Z751⟩,⟨Z1635,Z7652,Z1635,Z1635⟩,Z2786,Z3873⟩,⟨⟨Z933,Z6877,Z933,Z933⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u52 (R u44 Z3072 44) 52),Z4546⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4858 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1203,(R (R Z7087 u7 7) u71 71),Z1203,Z1203⟩,(R Z2381 u102 102),Z3302⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5206,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1506,(R (R Z7239 u10 10) u74 74),Z1506,Z1506⟩,(R u98 Z2573 98),Z3642⟩,⟨⟨Z789,(R Z5849 u56 56),Z789,Z789⟩,⟨(R u98 Z1752 98),Z7836,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2837,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6905 u10 10) u74 74),Z1021,Z1021⟩,(R u98 Z2148 98),(R u121 Z3144 121),Z4726⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4886 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1253 u72 72),(R (R Z7139 u7 7) u71 71),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2424,Z3341⟩,⟨⟨Z669,Z5394,Z669,Z669⟩,⟨Z1538,(R (R Z7280 u10 10) u74 74),Z1538,Z1538⟩,(R (R Z2644 u116 116) u123 123),Z3694⟩,⟨⟨(R Z827 u72 72),(R (R Z6736 u7 7) u71 71),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z1812 u97 97) u103 103),Z2901,Z4094⟩,⟨⟨(R u21 Z1096 21),Z6953,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2227 44),Z3193,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4957,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1390 91),(R (R Z7172 u7 7) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2446 44),Z3449⟩,⟨⟨Z701,Z5474,Z701,Z701⟩,⟨(R u91 Z1584 91),Z7387,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨Z911,(R (R Z6761 u10 10) u74 74),Z911,Z911⟩,(R u101 Z1901 101),(R u57 Z2947 57),Z4338⟩,⟨⟨Z1112,(R (R (R (R Z7039 u7 7) u10 10) u71 71) u74 74),Z1112,Z1112⟩,(R u101 Z2307 101),Z3239,(R (R Z4792 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4797 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1133,(R (R (R (R Z7047 u7 7) u10 10) u71 71) u74 74),Z1133,Z1133⟩,(R u101 Z2317 101),Z3251⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5021,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u27 Z1400 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u44 Z2452 44),Z3491⟩,⟨⟨Z713,Z5539,Z713,Z713⟩,⟨(R u91 Z1592 91),Z7504,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2762,Z3817⟩,⟨⟨Z920,Z6795,Z920,Z920⟩,(R u37 Z1960 37),(R u121 Z2975 121),Z4378⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1149 21),(R (R Z7070 u7 7) u71 71),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2358,Z3280⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨Z1483,(R (R Z7210 u10 10) u74 74),Z1483,Z1483⟩,(R Z2487 u108 108),Z3578⟩,⟨⟨(R Z771 u71 71),Z5789,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1648,Z7771,Z1648,Z1648⟩,Z2797,Z3888⟩,⟨⟨(R u91 Z971 91),(R (R Z6889 u7 7) u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z3103 u108 108) u116 116) u123 123),Z4594⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4869 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7094 u7 7) u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2401,Z3308⟩,⟨⟨(R Z640 u5 5),Z5354,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1513,(R (R Z7247 u10 10) u74 74),Z1513,Z1513⟩,(R u98 Z2586 98),Z3651⟩,⟨⟨Z806,(R Z5869 u56 56),Z806,Z806⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z2856 u103 103),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1036,(R (R Z6916 u10 10) u74 74),Z1036,Z1036⟩,(R u44 Z2175 44),Z3172,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4891 u8 8) u72 72),Z187,Z187⟩,⟨Z1344,(R (R Z7149 u7 7) u71 71),Z1344,Z1344⟩,(R Z2433 u103 103),Z3359⟩,⟨⟨Z675,(R Z5408 u56 56),Z675,Z675⟩,⟨Z1544,Z7301,Z1544,Z1544⟩,(R u52 Z2662 52),Z3742⟩,⟨⟨(R u65 Z859 65),(R (R Z6743 u7 7) u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u98 Z1845 98),(R Z2911 u116 116),Z4146⟩,⟨⟨(R u21 Z1101 21),Z6983,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u44 Z2236 44),Z3200,(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,(R (R (R (R Z7052 u7 7) u10 10) u71 71) u74 74),Z1137,Z1137⟩,Z2329,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z450 65),Z5029,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R (R Z7186 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2464,Z3519⟩,⟨⟨(R Z720 u74 74),(R Z5710 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1606,Z7519,Z1606,Z1606⟩,(R (R Z2777 u38 38) u56 56),Z3824⟩,⟨⟨Z925,Z6821,Z925,Z925⟩,(R u37 Z1972 37),(R u121 Z2979 121),Z4470⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4842 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1183,(R (R Z7077 u7 7) u71 71),Z1183,Z1183⟩,Z2368,Z3291⟩,⟨⟨(R u44 Z585 44),Z5180,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7229 u10 10) u74 74),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2529 121),Z3598⟩,⟨⟨Z777,Z5799,Z777,Z777⟩,⟨Z1653,Z7786,Z1653,Z1653⟩,(R Z2804 u102 102),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z6896 u7 7) u71 71),Z989,Z989⟩,(R u121 Z2100 121),(R u57 Z3112 57),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4876 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1240,(R (R Z7112 u7 7) u71 71),Z1240,Z1240⟩,Z2411,Z3312⟩,⟨⟨Z651,(R Z5379 u36 36),Z651,Z651⟩,⟨Z1524,(R (R Z7262 u10 10) u74 74),Z1524,Z1524⟩,(R u52 Z2597 52),Z3666⟩,⟨⟨Z815,(R (R Z6714 u10 10) u74 74),Z815,Z815⟩,(R Z1786 u36 36),Z2888,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),Z6924,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2214,Z3180,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R (R Z4899 u8 8) u56 56) u72 72),Z191,Z191⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7161 u7 7) u71 71),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2437,Z3376⟩,⟨⟨Z685,Z5429,Z685,Z685⟩,⟨Z1550,Z7332,Z1550,Z1550⟩,(R (R u52 (R Z2673 u36 36) 52) u56 56),Z3749⟩,⟨⟨Z896,(R (R Z6748 u10 10) u74 74),Z896,Z896⟩,(R (R Z1869 u108 108) u116 116),(R u121 Z2932 121),(R Z4214 u36 36)⟩,⟨⟨(R u21 Z1105 21),Z7008,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u44 (R Z2248 u36 36) 44),Z3204,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4815 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R (R Z7057 u7 7) u71 71),Z1141,Z1141⟩,Z2345,Z3265⟩,⟨⟨(R u91 Z544 91),Z5082,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R (R Z7197 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2471,Z3546⟩,⟨⟨Z724,(R Z5747 u56 56),Z724,Z724⟩,⟨Z1626,Z7554,Z1626,Z1626⟩,Z2781,Z3854⟩,⟨⟨Z930,Z6854,Z930,Z930⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z2998,Z4526⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1199 u71 71),(R (R Z7083 u7 7) u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R Z2377 u102 102),Z3297⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5199,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1502,(R (R Z7235 u10 10) u74 74),Z1502,Z1502⟩,(R u52 Z2542 52),Z3615⟩,⟨⟨Z783,Z5844,Z783,Z783⟩,⟨Z1657,Z7807,Z1657,Z1657⟩,(R Z2829 u56 56),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R (R Z6901 u10 10) u74 74),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R Z2112 u97 97),(R u121 Z3138 121),Z4670⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4883 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1250 u72 72),(R (R Z7122 u7 7) u71 71),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2418,Z3316⟩,⟨⟨Z665,Z5383,Z665,Z665⟩,⟨Z1535,(R (R Z7267 u10 10) u74 74),Z1535,Z1535⟩,Z2639,Z3690⟩,⟨⟨(R Z824 u72 72),(R (R (R (R Z6731 u7 7) u10 10) u71 71) u74 74),(R Z824 u72 72),(R Z824 u72 72)⟩,Z1800,Z2895,Z4062⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6935,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R Z2221 u108 108) u123 123),Z3186,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4903 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),(R (R Z7166 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2442 44),Z3443⟩,⟨⟨(R Z694 u10 10),Z5452,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1560 27),Z7369,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3754⟩,⟨⟨Z906,(R (R Z6753 u10 10) u74 74),Z906,Z906⟩,(R u37 Z1883 37),(R u121 Z2942 121),(R Z4274 u36 36)⟩,⟨⟨Z1109,Z7026,Z1109,Z1109⟩,(R u37 Z2291 37),Z3211,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4823 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u85 85),(R (R Z7065 u7 7) u71 71),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2353 u38 38),Z3271⟩,⟨⟨(R u91 Z555 91),Z5090,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R (R Z7204 u10 10) u74 74),Z1447,Z1447⟩,Z2481,Z3564⟩,⟨⟨Z753,(R (R Z5775 u36 36) u56 56),Z753,Z753⟩,⟨Z1640,Z7654,Z1640,Z1640⟩,Z2788,Z3875⟩,⟨⟨Z934,(R (R (R (R Z6884 u7 7) u10 10) u71 71) u74 74),Z934,Z934⟩,Z2054,(R (R (R Z3099 u108 108) u116 116) u123 123),Z4550⟩⟩,⟨⟨⟨Z88,(R (R (R Z4861 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨Z1206,(R (R Z7089 u7 7) u71 71),Z1206,Z1206⟩,Z2382,Z3303⟩,⟨⟨Z618,Z5282,Z618,Z618⟩,⟨Z1507,(R (R Z7240 u10 10) u74 74),Z1507,Z1507⟩,Z2574,Z3644⟩,⟨⟨Z796,Z5851,Z796,Z796⟩,(R u98 Z1754 98),Z2839,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z1026,(R (R Z6906 u10 10) u74 74),Z1026,Z1026⟩,(R u98 Z2160 98),(R u121 Z3149 121),Z4730⟩⟩,⟨⟨⟨Z176,(R (R Z4887 u8 8) u72 72),Z176,Z176⟩,⟨Z1307,(R (R Z7140 u7 7) u71 71),Z1307,Z1307⟩,Z2427,Z3351⟩,⟨⟨Z670,(R Z5399 u56 56),Z670,Z670⟩,⟨Z1539,(R (R Z7281 u10 10) u74 74),Z1539,Z1539⟩,(R (R Z2645 u116 116) u123 123),Z3696⟩,⟨⟨(R Z828 u72 72),(R (R Z6737 u7 7) u71 71),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1813 u97 97) u103 103),Z2905,Z4110⟩,⟨⟨(R u21 Z1097 21),Z6956,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2229 44),Z3194,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4959,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7173 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u44 Z2447 44),Z3451⟩,⟨⟨Z705,Z5478,Z705,Z705⟩,⟨(R u91 Z1585 91),Z7438,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2738 101),Z3810⟩,⟨⟨Z913,(R (R Z6762 u10 10) u74 74),Z913,Z913⟩,(R u101 Z1902 101),(R u57 Z2950 57),Z4342⟩,⟨⟨Z1113,(R (R (R (R Z7041 u7 7) u10 10) u71 71) u74 74),Z1113,Z1113⟩,(R u101 Z2310 101),Z3240,(R (R Z4793 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4798 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1134,(R (R (R (R Z7048 u7 7) u10 10) u71 71) u74 74),Z1134,Z1134⟩,(R u101 Z2320 101),Z3257⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5022,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u27 Z1401 27),(R (R Z7182 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2453 44),Z3495⟩,⟨⟨Z717,Z5674,Z717,Z717⟩,⟨(R u91 Z1596 91),Z7506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2771,Z3820⟩,⟨⟨Z921,Z6797,Z921,Z921⟩,(R u37 Z1961 37),(R u121 Z2976 121),(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1150 21),(R (R Z7071 u7 7) u71 71),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2361,Z3283⟩,⟨⟨(R u44 Z574 44),Z5137,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7212 u10 10) u74 74),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3589⟩,⟨⟨(R Z772 u71 71),Z5790,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1650,Z7774,Z1650,Z1650⟩,(R Z2800 u102 102),Z3890⟩,⟨⟨(R u91 Z973 91),(R (R Z6890 u7 7) u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2062 u72 72) u103 103),(R u57 Z3106 57),Z4610⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4870 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R (R Z7107 u7 7) u71 71),Z1232,Z1232⟩,Z2403,Z3309⟩,⟨⟨(R Z642 u5 5),(R Z5369 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1515,(R (R Z7257 u10 10) u74 74),Z1515,Z1515⟩,(R u98 Z2587 98),Z3661⟩,⟨⟨Z809,(R Z5870 u56 56),Z809,Z809⟩,(R u98 (R Z1762 u97 97) 98),(R Z2857 u103 103),(R (R (R Z4034 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z6917,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u44 Z2179 44),Z3174,(R (R (R Z4747 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7151 u7 7) u71 71),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2434 u103 103),Z3372⟩,⟨⟨Z679,(R Z5412 u56 56),Z679,Z679⟩,⟨Z1545,Z7308,Z1545,Z1545⟩,(R (R u52 (R Z2668 u36 36) 52) u56 56),Z3743⟩,⟨⟨(R u65 Z866 65),(R (R Z6745 u7 7) u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u98 Z1848 98),(R u57 Z2915 57),(R Z4150 u36 36)⟩,⟨⟨(R u21 Z1102 21),Z6986,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u44 Z2239 44),Z3201,(R (R Z4775 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4810 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,(R (R Z7053 u7 7) u71 71),Z1138,Z1138⟩,Z2339,(R Z3262 u123 123)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5032 u56 56),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1424 91),(R (R Z7187 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2465,Z3524⟩,⟨⟨Z721,(R Z5714 u36 36),Z721,Z721⟩,⟨Z1620,Z7531,Z1620,Z1620⟩,(R Z2778 u38 38),Z3825⟩,⟨⟨Z926,Z6823,Z926,Z926⟩,Z2011,(R u121 Z2980 121),Z4486⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4846 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z7079 u7 7) u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2371,Z3292⟩,⟨⟨Z596,Z5184,Z596,Z596⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7230 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2532 121),Z3599⟩,⟨⟨Z778,Z5820,Z778,Z778⟩,⟨Z1654,Z7789,Z1654,Z1654⟩,(R Z2805 u102 102),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z6898 u7 7) u71 71),Z1001,Z1001⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,(R (R Z7113 u7 7) u71 71),Z1242,Z1242⟩,Z2412,Z3313⟩,⟨⟨Z654,(R Z5380 u36 36),Z654,Z654⟩,⟨Z1527,(R (R Z7263 u10 10) u74 74),Z1527,Z1527⟩,(R u52 Z2600 52),Z3668⟩,⟨⟨Z816,Z6717,Z816,Z816⟩,(R Z1787 u36 36),Z2889,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),Z6926,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2217 u108 108) u123 123),Z3181,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4900 u8 8) u56 56) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7162 u7 7) u71 71),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2438,Z3378⟩,⟨⟨Z686,Z5443,Z686,Z686⟩,⟨Z1552,Z7337,Z1552,Z1552⟩,Z2700,Z3750⟩,⟨⟨Z898,(R (R Z6749 u10 10) u74 74),Z898,Z898⟩,(R u37 Z1879 37),(R u121 Z2933 121),Z4226⟩,⟨⟨Z1106,Z7010,Z1106,Z1106⟩,Z2276,Z3205,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4820 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u85 85),(R (R Z7059 u7 7) u71 71),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2348,Z3267⟩,⟨⟨(R u91 Z548 91),Z5083,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),(R (R Z7199 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2475,Z3548⟩,⟨⟨Z728,(R Z5748 u56 56),Z728,Z728⟩,⟨Z1628,Z7637,Z1628,Z1628⟩,Z2783,Z3866⟩,⟨⟨Z931,Z6869,Z931,Z931⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u52 (R u44 Z3066 44) 52),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4856 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R Z7084 u7 7) u71 71),Z1201,Z1201⟩,(R Z2379 u102 102),Z3298⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5201,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1504,(R (R Z7236 u10 10) u74 74),Z1504,Z1504⟩,(R u52 Z2552 52),Z3619⟩,⟨⟨Z784,(R Z5847 u56 56),Z784,Z784⟩,⟨Z1658,Z7810,Z1658,Z1658⟩,Z2833,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z6902 u10 10) u74 74),Z1016,Z1016⟩,Z2117,(R u121 Z3142 121),(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4884 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1251 u72 72),(R (R Z7126 u7 7) u71 71),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2420,Z3326⟩,⟨⟨Z666,Z5387,Z666,Z666⟩,⟨Z1536,(R (R Z7270 u10 10) u74 74),Z1536,Z1536⟩,(R (R Z2641 u116 116) u123 123),Z3691⟩,⟨⟨(R Z825 u72 72),(R (R Z6732 u7 7) u71 71),(R Z825 u72 72),(R Z825 u72 72)⟩,Z1801,Z2899,Z4078⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6940,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2224 44),Z3187,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4942 u36 36),Z247,Z247⟩,⟨(R u91 Z1387 91),(R (R Z7170 u7 7) u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2443,Z3446⟩,⟨⟨Z699,Z5457,Z699,Z699⟩,⟨(R u27 Z1565 27),Z7371,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨Z909,(R (R Z6758 u10 10) u74 74),Z909,Z909⟩,(R u37 Z1885 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4314⟩,⟨⟨Z1110,(R (R (R (R Z7037 u7 7) u10 10) u71 71) u74 74),Z1110,Z1110⟩,Z2299,Z3219,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4826 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1146 u85 85),(R (R Z7066 u7 7) u71 71),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2354 u38 38),Z3274⟩,⟨⟨(R u91 Z557 91),(R Z5092 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),(R (R Z7206 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2482 u108 108),Z3570⟩,⟨⟨Z754,(R Z5780 u36 36),Z754,Z754⟩,⟨Z1642,Z7655,Z1642,Z1642⟩,Z2790,Z3879⟩,⟨⟨Z935,(R (R Z6885 u7 7) u71 71),Z935,Z935⟩,(R (R Z2058 u102 102) u103 103),(R (R Z3100 u116 116) u123 123),(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1212,(R (R Z7090 u7 7) u71 71),Z1212,Z1212⟩,Z2388,Z3304⟩,⟨⟨Z621,Z5292,Z621,Z621⟩,⟨Z1509,(R (R Z7242 u10 10) u74 74),Z1509,Z1509⟩,(R u98 Z2577 98),Z3645⟩,⟨⟨(R Z799 u8 8),(R Z5853 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u98 Z1758 98),Z2841,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z6908 u10 10) u74 74),Z1027,Z1027⟩,(R (R Z2166 u74 74) u108 108),(R u121 Z3150 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4888 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1329 u25 25),(R (R Z7142 u7 7) u71 71),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2429 u103 103),Z3352⟩,⟨⟨Z671,Z5400,Z671,Z671⟩,⟨Z1540,(R (R Z7282 u10 10) u74 74),Z1540,Z1540⟩,(R u52 Z2649 52),Z3727⟩,⟨⟨(R Z829 u72 72),(R (R Z6739 u7 7) u71 71),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z1814 u97 97) u103 103),(R Z2907 u116 116),Z4114⟩,⟨⟨(R u21 Z1098 21),Z6973,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u44 Z2230 44),Z3195,(R (R (R Z4764 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4963,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1395 27),(R (R Z7174 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2448 44),Z3465⟩,⟨⟨Z706,(R Z5490 u56 56),Z706,Z706⟩,⟨(R u91 Z1586 91),Z7474,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2740 101),Z3811⟩,⟨⟨Z914,Z6774,Z914,Z914⟩,(R u101 Z1903 101),(R u57 Z2952 57),Z4358⟩,⟨⟨Z1114,(R (R (R (R Z7042 u7 7) u10 10) u71 71) u74 74),Z1114,Z1114⟩,(R u101 Z2311 101),Z3245,(R (R Z4794 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19351 ok19351)
