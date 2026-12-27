import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1080962875944468532) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 8855446054063609479208) (lf 1695883) (lf 1695883)) (node (lf 62129856897071) (lf 8191048000041778364428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171595) (lf 3391869) (lf 1171595) (lf 1171595)) (node (lf 97318524526737) (lf 1135023667417153620) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255833) (lf 891789700019830796) (lf 15101255833) (lf 15101255833)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339658901) (lf 1026904287253135384) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 783720902826508332) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 738675009270349850) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 999880487445594132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572064459407374) (lf 878304193193394216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 837761900137103400) (lf 4228243487) (lf 4228243487)) (node (lf 16711999689) (lf 1112519962998456388) (lf 16711999689) (lf 16711999689)) (node (lf 3178773) (lf 1062939680603734052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 7181033517) (lf 1080966174479351866) (lf 7181033517) (lf 7181033517)) (node (lf 16040714383) (lf 9150593972437638709312) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485287) (lf 1062946278478807052) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1215997190170861574) (lf 86871083409438) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607889) (lf 1144037459983581280) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227672) (lf 135799082319884) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 891790796914212878) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 98966516621364) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 1144013271063314484) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 1071941381696372762) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808609) (lf 882802294323183642) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6510092319) (lf 878297596391964716) (lf 6510092319) (lf 6510092319)) (node (lf 12953575601) (lf 109962840997934) (lf 12953575601) (lf 12953575601)) (node (lf 1117019166727536808) (lf 108863664685126) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3227941) (lf 1062971569662165086) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1026927930309902400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8855446079352376918102) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1071933684510752780) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731948684) (lf 13422952587) (lf 9731948684) (lf 9731948684)) (node (lf 1482805) (lf 1135039056821846128) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 98415820800014) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255266875) (lf 7305604288900155785236) (lf 8255266875) (lf 8255266875))) (node (node (lf 50031738707987) (lf 131951865454704) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953542829) (lf 1135030261064368224) (lf 12953542829) (lf 12953542829)) (node (lf 15369789605) (lf 135802840809540) (lf 15369789605) (lf 15369789605)) (node (lf 116061638510497148659564608) (lf 8781541976481743814682) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 24741763391523) (lf 1135014320024813612) (lf 24741763391523) (lf 24741763391523)) (node (lf 125908377247941) (lf 1116998271174115392) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943843) (lf 1071978764487606323) (lf 16040943843) (lf 16040943843)) (node (lf 3424565) (lf 8781650085962545086532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 61026049777679) (lf 123158724870211) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 806229005090111500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 8781316789903305113614) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 139647641542782) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 1080947483117223960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913288357932669026390) (lf 882803943187972116) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8658067565) (lf 96766956011540) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537312397) (lf 109961767116830) (lf 10537312397) (lf 10537312397)) (node (lf 16980025501) (lf 8264979098121896673304) (lf 16980025501) (lf 16980025501)) (node (lf 13208400238163494748198) (lf 11812208691) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326217) (lf 7305793448880598712356) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 1135002772938129454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 1080987066341130336) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 639588121490604044) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 1071978764487606352) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 1135006071473012788) (lf 2751782949) (lf 2751782949)) (node (lf 1794187) (lf 1144024268058640428) (lf 1794187) (lf 1794187)) (node (lf 69826438324271) (lf 792723703766220812) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 147337511018500) (lf 3383707) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030849705) (lf 1135024766928781398) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239497) (lf 76973800554508) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 891809492772634638) (lf 16980549845) (lf 16980549845))) (node (node (lf 6641530511650192507012) (lf 1116999920173121560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 954857688666898476) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 96767358984218) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578693311) (lf 8707863083279293595668) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606218076303) (lf 954870334661230632) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 1134999475544096808) (lf 12953575583) (lf 12953575583)) (node (lf 16175112393) (lf 108859637760070) (lf 16175112393) (lf 16175112393)) (node (lf 3293461) (lf 1062957276011003972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 7181131823) (lf 1135014320964337722) (lf 7181131823) (lf 7181131823)) (node (lf 184725470445649) (lf 9372026958916594040896) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372026984762366017742) (lf 882782498147827724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1215997190170861574) (lf 107213659177000) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8855301943827497320592) (lf 1080989267981631588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 1112470481350590478) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 891790800135438350) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 107214867234874) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 1080969473349779520) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520133) (lf 1112496871106445348) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 1062946279418331162) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089473536049176) (lf 878307491996762156) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 581699) (lf 864793393506025530) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 122053777408080) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 129754184286316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1080971125838446656) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852433429) (lf 9372026976508780085344) (lf 7852433429) (lf 7852433429)) (node (lf 132507124990128) (lf 999876091680899084) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11812348044) (lf 117657408987222) (lf 11812348044) (lf 11812348044)) (node (lf 12416622757) (lf 1135043458626453624) (lf 12416622757) (lf 12416622757)) (node (lf 8389402709) (lf 1112518859862933518) (lf 8389402709) (lf 8389402709)) (node (lf 16980599003) (lf 8781343814799604269076) (lf 16980599003) (lf 16980599003))) (node (node (lf 1270064576834265106) (lf 136352529350776) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12550840477) (lf 1144046256412147824) (lf 12550840477) (lf 12550840477)) (node (lf 15906676933) (lf 135802975027270) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 1071941381092147226) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275619) (lf 864786795295408174) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 138551888150652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 1112519965682810988) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 1071964472044535876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3473779) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 131954818703472) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134423) (lf 738667312688955404) (lf 14430134423) (lf 14430134423)) (node (lf 9224480056518695862450) (lf 7231817309306648477710) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29138736029715) (lf 711652313336627224) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515671) (lf 105563586428992) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 98416223453204) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980549869) (lf 96766956404756) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080595983) (lf 1080950781316562974) (lf 2080595983) (lf 2080595983)) (node (lf 1135012671697354908) (lf 8855392002071987912728) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16040911047) (lf 1112497972765573188) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 8781532974780047196196) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113757855876) (lf 864790093830291508) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 1135032460892930148) (lf 745539) (lf 745539)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293509) (lf 130850474541136) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 864793392365174842) (lf 11342766245) (lf 11342766245)) (node (lf 13758931085) (lf 8855446057362144362542) (lf 13758931085) (lf 13758931085)) (node (lf 13503584177088541573166) (lf 8191093036038052151308) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 95118293082253) (lf 3211649) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766697) (lf 1080987065200279648) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295834777) (lf 1062947927746248716) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 1071953477867782158) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957683957892) (lf 107212988186654) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825541145) (lf 1116987275252531244) (lf 3825541145) (lf 3825541145)) (node (lf 794705) (lf 891797396601225242) (lf 794705) (lf 794705)) (node (lf 1148555360443547838) (lf 792723704705744922) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 855771350710796430) (lf 1035935127954047016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 963864888726962220) (lf 17114325179) (lf 17114325179)) (node (lf 15369576617) (lf 999907976914124870) (lf 15369576617) (lf 15369576617)) (node (lf 3244315) (lf 999907980739330118) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 1342130966965354530) (lf 954868683447631936) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5839151123) (lf 1135030264822464608) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762097385646) (lf 882782501369053196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113810124972175) (lf 95667175841838) (lf 113810124972175) (lf 113810124972175)) (node (lf 434227) (lf 1135032463510175844) (lf 434227) (lf 434227)) (node (lf 745499) (lf 738668407637180430) (lf 745499) (lf 745499)) (node (lf 2039993) (lf 78073916162062) (lf 2039993) (lf 2039993))) (node (node (lf 204821) (lf 13423370396) (lf 204821) (lf 204821)) (node (lf 8254906427) (lf 123158725263456) (lf 8254906427) (lf 8254906427)) (node (lf 64328745918501) (lf 135800692539428) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889525345) (lf 882790194729222170) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 303139) (lf 1008913530458210348) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1026922980091658298) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 129750358917200) (lf 7449960547) (lf 7449960547)) (node (lf 3195179) (lf 8707755023276515573828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 15906218125) (lf 1135014321366990912) (lf 15906218125) (lf 15906218125)) (node (lf 117112149942421) (lf 9298276037806919712880) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 5682263785514463297550) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 125353990381668) (lf 5570207763) (lf 5570207763)) (node (lf 12148056213) (lf 1144052856904466556) (lf 12148056213) (lf 12148056213)) (node (lf 191323345469524) (lf 806229005626982420) (lf 191323345469524) (lf 191323345469524)) (node (lf 17114816699) (lf 7305649324896429572116) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 139651064234110) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953493677) (lf 837755302798901272) (lf 12953493677) (lf 12953493677)) (node (lf 15369543845) (lf 16577331280) (lf 15369543845) (lf 15369543845)) (node (lf 3416479) (lf 8781713113267584204826) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468220762288046086) (lf 1080980469271363668) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 62129722662957) (lf 6051171644292049518604) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522871) (lf 108860241739846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 891803995751956615) (lf 3375481) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403384938639) (lf 138551888470140) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631495) (lf 96766419460108) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8707556835206096961550) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836929063844724740) (lf 783709907374686232) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466519) (lf 136349912006776) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 1062930883168067604) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 8707745989688981749780) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 4228112399) (lf 1135014319085289502) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 837756402578964510) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 135802840023108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211535) (lf 8707755005684329529380) (lf 3211535) (lf 3211535))) (node (node (lf 6912598055) (lf 954862086377865268) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 1135039057962696816) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 8707529812508821061644) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1008908580441292858) (lf 12416524453) (lf 12416524453)) (node (lf 16040714439) (lf 1144024268998164538) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 882802293383659532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046280383705464964) (lf 107212585435160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 1117015865977405536) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950489) (lf 1071955127001006092) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 8191237152325639897102) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 94568469520428) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 109963243552820) (lf 12416622761) (lf 12416622761)) (node (lf 1859683) (lf 135800021450778) (lf 1859683) (lf 1859683)) (node (lf 70927023841393) (lf 8191093043734633545754) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 999903581552427150) (lf 1134999474403246120) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 1116987276057837612) (lf 1581121) (lf 1581121)) (node (lf 16711753897) (lf 1112518863621029958) (lf 16711753897) (lf 16711753897)) (node (lf 3178785) (lf 122057602613328) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 7315234853) (lf 1008911878976176192) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 1144046260170244208) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 8781541968785162420236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574581174410) (lf 102264246198330) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482931) (lf 1135033563021803622) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 882783596854009870) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 1062927585975828494) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165338640532) (lf 123158389817440) (lf 101165338640532) (lf 101165338640532)) (node (lf 16845889723) (lf 1026943870007279712) (lf 16845889723) (lf 16845889723)) (node (lf 13134604257418382426148) (lf 98417297588260) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926621089857) (lf 882790197950447642) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15235063971) (lf 1080971124496269356) (lf 15235063971) (lf 15235063971)) (node (lf 1459221260487139394) (lf 1135009371148746810) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1007723) (lf 130849870561360) (lf 1007723) (lf 1007723)) (node (lf 3326251) (lf 1062957271447371844) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 116561655914580) (lf 7449468967) (lf 7449468967)) (node (lf 134704470204565) (lf 666609714087493644) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023651) (lf 7305577264003856629774) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 136349106659448) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 783709907710230552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690001951) (lf 96766955773972) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8781388850795878055956) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 878300893987373086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980123821) (lf 7822203197156533583896) (lf 16980123821) (lf 16980123821)) (node (lf 1892455) (lf 129754184122419) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 96768029753380) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436579) (lf 1035935128356700206) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1080981568782991446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 639588118269378572) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 8781713137456840015942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972293469028356) (lf 3473785) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1071953480082833550) (lf 1026937276360065108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711868629) (lf 882782500765073420) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 7231862345302922264590) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 878307490654584856) (lf 99516071190675) (lf 99516071190675)) (node (lf 1368215) (lf 837756401773658142) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 1071938082557026324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 69826438225983) (lf 8191246162823429537812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 34636696870927) (lf 878297596123529256) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523358271) (lf 1134993977985957918) (lf 8523358271) (lf 8523358271)) (node (lf 15504023721) (lf 1062957276212330564) (lf 15504023721) (lf 15504023721)) (node (lf 3326223) (lf 1071946878650286116) (lf 3326223) (lf 3326223))) (node (node (lf 15503532199) (lf 1008913530995081268) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 1144052854287220860) (lf 1679499) (lf 1679499)) (node (lf 62129856929895) (lf 792718206208000012) (lf 62129856929895) (lf 62129856929895)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 1080971125033140276) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 8265006130714777223212) (lf 1794243) (lf 1794243)) (node (lf 69826572574767) (lf 8707556834106585333772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 1144030866671910996) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868617) (lf 1112497969007476748) (lf 16711868617) (lf 16711868617)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190661) (lf 1026927927625547800) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 810742500590780460) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 1112479278249050138) (lf 6510338129) (lf 6510338129)) (node (lf 115457101795695841518534718) (lf 1062930883168305172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 87421577519247) (lf 864783496760524840) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 954855490448949288) (lf 8523341871) (lf 8523341871)) (node (lf 16711999657) (lf 107764153057348) (lf 16711999657) (lf 16711999657)) (node (lf 3195157) (lf 891820490170613828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 3959791651) (lf 1116994971498381370) (lf 3959791651) (lf 3959791651)) (node (lf 184725470445649) (lf 9298167925027583557696) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203773485231) (lf 1071953477733564428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 148436083138566) (lf 86871082819614) (lf 148436083138566) (lf 148436083138566)) (node (lf 7084346957107568115856) (lf 1144037459110920259) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117010369560772760) (lf 666610813599121422) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 8191246159524894654478) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 98966516031540) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1008908580776837178) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1112519960179884058) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 891809493577941018) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6510092313) (lf 878300894926897196) (lf 6510092313) (lf 6510092313)) (node (lf 12953526449) (lf 1008901984512376878) (lf 12953526449) (lf 12953526449)) (node (lf 1117024664419893416) (lf 135802974634054) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3309861) (lf 1071978768916922462) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1035933476740448320) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933445) (lf 9150621006130030886998) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107185) (lf 76974404534284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755192972) (lf 13423370384) (lf 96766755192972) (lf 96766755192972)) (node (lf 11363716797751741530148) (lf 1135039060579942512) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510305365) (lf 135799216144398) (lf 6510305365) (lf 6510305365)) (node (lf 8255135803) (lf 693635711844433940) (lf 8255135803) (lf 8255135803))) (node (node (lf 1270046982769172498) (lf 131951865233475) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12953542813) (lf 1144037460319125600) (lf 12953542813) (lf 12953542813)) (node (lf 130307497681093) (lf 108863462883379) (lf 130307497681093) (lf 130307497681093)) (node (lf 116061638510497148122693696) (lf 891797397205205018) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 29139809902627) (lf 1144008872681259052) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840311429) (lf 116561655595092) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846282987) (lf 1071978769118249054) (lf 16846282987) (lf 16846282987)) (node (lf 3473717) (lf 999906878006476868) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (node (lf 61027123585039) (lf 123158725681248) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104419007622332438) (lf 1112473779751305228) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 666610818766503950) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 139651064135806) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 86871888756766) (lf 1515699) (lf 1515699)) (node (lf 12913153249393756520478) (lf 891794094777851924) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 8389566573) (lf 999895884232376340) (lf 8389566573) (lf 8389566573))) (node (node (lf 86321998758028) (lf 963857191004717086) (lf 86321998758028) (lf 86321998758028)) (node (lf 16979959965) (lf 1144024266716463128) (lf 16979959965) (lf 16979959965)) (node (lf 16040911075) (lf 12013928576) (lf 16040911075) (lf 16040911075)) (node (lf 3178765) (lf 882795692287361060) (lf 3178765) (lf 3178765))) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1117015863360159840) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823917) (lf 5682263784414951669772) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195205) (lf 122054381387856) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1135014320561684532) (lf 3825541157) (lf 3825541157)) (node (lf 1925259) (lf 8855446056262632734764) (lf 1925259) (lf 1925259)) (node (lf 69826438291503) (lf 7231862344203410636812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17985536013) (lf 3441023) (lf 17985536013) (lf 17985536013)) (node (lf 106114751783057) (lf 1026943869671735392) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950549) (lf 135799081926668) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 96766553358350) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822122132367603810436) (lf 1134990678310223896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 1008900884195442732) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 882803943590625306) (lf 6510338129) (lf 6510338129)) (node (lf 140203773386943) (lf 8781650059574266019860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592731) (lf 1008898684836642856) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 783720903631814700) (lf 17114341567) (lf 17114341567)) (node (lf 16175112361) (lf 135802974240838) (lf 16175112361) (lf 16175112361)) (node (lf 3326229) (lf 1071964475265761348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 1342104577880981538) (lf 1144021520219095098) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 184725470445649) (lf 9372062987713613070400) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372026984762366017710) (lf 8191237151226128269324) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87420906365063) (lf 94567664803884) (lf 87420906365063) (lf 87420906365063)) (node (lf 8855301943827497287824) (lf 1117018061242564708) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 778331) (lf 693632411363393550) (lf 778331) (lf 778331)) (node (lf 1693419988264583224) (lf 999877188910710798) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7895918115861830975622) (lf 105563586388032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1116998270368809024) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520101) (lf 90165322604580) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590897) (lf 1071953478673088538) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 158336117375006) (lf 109964250415148) (lf 158336117375006) (lf 158336117375006)) (node (lf 680003) (lf 109963646304314) (lf 680003) (lf 680003)) (node (lf 7315742819) (lf 135804584968272) (lf 7315742819) (lf 7315742819)) (node (lf 3457321) (lf 130853695914094) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 1116998270033264704) (lf 11611185293) (lf 11611185293)) (node (lf 12544308434414017740820) (lf 9298276029010826690656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958547) (lf 8781713105571002810380) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 123154967126112) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 1144050654123114616) (lf 12416622741) (lf 12416622741)) (node (lf 1567320846489043028) (lf 1071934784022142990) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16980598971) (lf 693635715065659412) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421711769747) (lf 138548935221372) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980074677) (lf 1135043455203901560) (lf 16980074677) (lf 16980074677)) (node (lf 15906676901) (lf 11811815475) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 84670985928730) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 878307492130979886) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 139651399778430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478821) (lf 130850474541107) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424567) (lf 999907975236288582) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 136352864755832) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038151) (lf 1112479277309526028) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 756688309610414104) (lf 46730922074131) (lf 46730922074131)) (node (lf 2023609) (lf 13423050896) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 81371847065620) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105000128748) (lf 7305793440084505690132) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228112411) (lf 1080971123556745246) (lf 4228112411) (lf 4228112411)) (node (lf 1135012671697289372) (lf 9371900836136794882072) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16040911015) (lf 107757508788275) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 882795695508586532) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 1080990364876013670) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 7305577262904345001996) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342661) (lf 8781713150650979549278) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879653543) (lf 878307492936286266) (lf 11879653543) (lf 11879653543)) (node (lf 15906480269) (lf 9298167915131978907694) (lf 15906480269) (lf 15906480269)) (node (lf 13503584177088541540398) (lf 8707601870102859120652) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552868493) (lf 3309953) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833321) (lf 1080987063388209219) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852185) (lf 1062926485860220940) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 96766553751566) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230220957885309060) (lf 92369446854696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639529) (lf 1135001673762045996) (lf 8120639529) (lf 8120639529)) (node (lf 1056865) (lf 1112497969947000858) (lf 1056865) (lf 1056865)) (node (lf 1148553160883421374) (lf 7231862351899992031258) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999886538786652302) (lf 1080956278874701864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1008900885000749100) (lf 12819226783) (lf 12819226783)) (node (lf 16712081609) (lf 1062958370958917683) (lf 16712081609) (lf 16712081609)) (node (lf 3277083) (lf 1062958375522631750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965370914) (lf 954870336271843392) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107586579) (lf 1144037464077221984) (lf 6107586579) (lf 6107586579)) (node (lf 9372022478413690945710) (lf 891789697402585100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6420178585566483398790) (lf 107214061830190) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 483379) (lf 1144039659006836836) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 806234502782550030) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 8707863079980758712334) (lf 2056315) (lf 2056315))) (node (node (lf 466969) (lf 116561320050772) (lf 466969) (lf 466969)) (node (lf 8254873627) (lf 131954818285680) (lf 8254873627) (lf 8254873627)) (node (lf 59930162274341) (lf 999897534573559844) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889525313) (lf 8191237158922709663770) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 319523) (lf 1026915282369413164) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1035930179346415674) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 135805524607056) (lf 8255299691) (lf 8255299691)) (node (lf 3244331) (lf 8781541999571487998020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1144019867797536832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443416773) (lf 9372063014101892137072) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 6051198666989325418510) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 125357412974692) (lf 1812127763) (lf 1812127763)) (node (lf 16443154597) (lf 85772108693528) (lf 16443154597) (lf 16443154597)) (node (lf 191323345518676) (lf 738671706172063764) (lf 191323345518676) (lf 191323345518676)) (node (lf 16846250171) (lf 738671708118220820) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043492070650799079562) (lf 756691608145297438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953493661) (lf 1008892088639291416) (lf 12953493661) (lf 12953493661)) (node (lf 134706081079493) (lf 122057602613299) (lf 134706081079493) (lf 134706081079493)) (node (lf 3482023) (lf 1062934183045595162) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 1026916381881040942) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229558381068294) (lf 1117009266290393172) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 68727060930605) (lf 792711609138135052) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 8707863110767084290118) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469028356) (lf 3408249) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 131404458745999) (lf 139651399639166) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 135801498337292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8781343811501069385742) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981044251920580612) (lf 878300893584719896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564839) (lf 138548935262332) (lf 1564839) (lf 1564839)) (node (lf 140202699612319) (lf 1062947928283119636) (lf 140202699612319) (lf 140202699612319)) (node (lf 69827243663455) (lf 8781532965983954173972) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 6375596047) (lf 774711504212951080) (lf 6375596047) (lf 6375596047)) (node (lf 4362592315) (lf 963857192145567774) (lf 4362592315) (lf 4362592315)) (node (lf 16175128805) (lf 999906881429028932) (lf 16175128805) (lf 16175128805)) (node (lf 3244303) (lf 891802894763343908) (lf 3244303) (lf 3244303))) (node (node (lf 11342766243) (lf 954870335466537012) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 1144046257217454192) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 8781316788803793485836) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 1008913531397734458) (lf 12416589993) (lf 12416589993)) (node (lf 13893165199) (lf 8855446063959214129210) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 891809492638416908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980976582794) (lf 10470162571) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751733905) (lf 1135030260728823904) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711753881) (lf 1071933685114978316) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 8707745986390446866446) (lf 974935) (lf 974935))) (node (node (lf 5838659603) (lf 107213927710764) (lf 5838659603) (lf 5838659603)) (node (lf 12416622745) (lf 954862086713409588) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 999897533902471194) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 8707601877799440515098) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140077751713934) (lf 1135014319756378152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575999) (lf 1135001674567352364) (lf 8657575999) (lf 8657575999)) (node (lf 1117024664420122824) (lf 1071965570347876403) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3211553) (lf 129754184122448) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 7315234829) (lf 1008911876090257472) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 1144052857240010876) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202577) (lf 891789700623810572) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7600842271574514024582) (lf 107214867136570) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532083) (lf 1144040762276560998) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 882803942785318926) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 1071934785230585870) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 125354795688036) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 1035951069262037088) (lf 16845856923) (lf 16845856923)) (node (lf 13134604253569890156580) (lf 135800692932644) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926620958785) (lf 891797393983979546) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235080355) (lf 1116987274916986924) (lf 15235080355) (lf 15235080355)) (node (lf 1459212463387459588) (lf 1144016570403504186) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 135805658841168) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 1071964470836330564) (lf 3440943) (lf 3440943)))) (node (node (node (lf 122887) (lf 3309935) (lf 122887) (lf 122887)) (node (lf 4228243471) (lf 117661167083606) (lf 4228243471) (lf 4228243471)) (node (lf 1098995421161226388) (lf 806225706555179020) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023635) (lf 666610815545278478) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 136352529252472) (lf 10403094675) (lf 10403094675)) (node (lf 466995) (lf 810731505474502680) (lf 466995) (lf 466995)) (node (lf 69825498701855) (lf 98418103058452) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658067579) (lf 738671711339446292) (lf 8658067579) (lf 8658067579))) (node (node (lf 86322065875085) (lf 837756401438113822) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123805) (lf 8264925054926368129048) (lf 16980123805) (lf 16980123805)) (node (lf 61029808365639) (lf 129754386006124) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211529) (lf 999895885306118180) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 1080959577409585198) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 1135024764311535702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 8190993956846249820172) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375425) (lf 1062958372301406278) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145138219417606) (lf 3539321) (lf 145138219417606) (lf 145138219417606)) (node (lf 1071961176731410574) (lf 1080980468130512980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150809) (lf 1112496869495832588) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 7305649321597894688782) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339626131) (lf 109964250251288) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023591) (lf 1008893187614048286) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 1071955127537877012) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747998) (lf 8707754996888236507156) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 1144001177240715294) (lf 4228341807) (lf 4228341807)) (node (lf 16712081639) (lf 1062957272185798724) (lf 16712081639) (lf 16712081639)) (node (lf 3391763) (lf 90168544067620) (lf 3391763) (lf 3391763))) (node (node (lf 11745419427) (lf 1026919680415924276) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 8855446048566051340318) (lf 1695939) (lf 1695939)) (node (lf 69826572574827) (lf 7231817308207136849932) (lf 69826572574827) (lf 69826572574827)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1116991672963498036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 963880282963492908) (lf 1925315) (lf 1925315)) (node (lf 69826438324327) (lf 8781343810401557757964) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 1080981571400237142) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430052505) (lf 76971183071244) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 738668412804562958) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136316053) (lf 1080947482781679640) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 864785696119324716) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 96767358427162) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824415) (lf 1071938082557263892) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218076311) (lf 878307491728326696) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 1008898685977493544) (lf 12953575611) (lf 12953575611)) (node (lf 15503794345) (lf 108857020432435) (lf 15503794345) (lf 15503794345)) (node (lf 3227925) (lf 107763951337540) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (node (lf 7181131821) (lf 1116999922454822970) (lf 7181131821) (lf 7181131821)) (node (lf 22549364817) (lf 9371954901322555981888) (lf 22549364817) (lf 22549364817)) (node (lf 140203773452463) (lf 96766419533836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 148437156880390) (lf 107212988088350) (lf 148437156880390) (lf 148437156880390)) (node (lf 8855301943827497320616) (lf 1144037463741677664) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253129368) (lf 806225706689396750) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 8707754993589701623822) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 107214464581684) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 109964048859200) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 98418103189540) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743073) (lf 96767358664730) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 158333969612824) (lf 878304193461829676) (lf 158333969612824) (lf 158333969612824)) (node (lf 106115624272048) (lf 1135002774078980142) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117024664285675688) (lf 122052099571763) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3375401) (lf 122057602891870) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (node (lf 11879686285) (lf 1035935129564659776) (lf 11879686285) (lf 11879686285)) (node (lf 7852433477) (lf 9150666047623862812768) (lf 7852433477) (lf 7852433477)) (node (lf 16175194289) (lf 8707863078881247084556) (lf 16175194289) (lf 16175194289))) (node (node (lf 96766755192972) (lf 116557897359444) (lf 96766755192972) (lf 96766755192972)) (node (lf 11363716797751741530132) (lf 1144046256076603504) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389402715) (lf 1062927584633184270) (lf 8389402715) (lf 8389402715)) (node (lf 17114833147) (lf 8191048004439824875540) (lf 17114833147) (lf 17114833147))) (node (node (lf 1270064574955216914) (lf 131954482839664) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 16980123835) (lf 1117024658647875696) (lf 16980123835) (lf 16980123835)) (node (lf 125909316706469) (lf 108863665078342) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162371) (lf 999883785980477466) (lf 3162371) (lf 3162371))) (node (node (lf 55528088969251) (lf 1144021519279570988) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167502018) (lf 123158725361760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 1071986461069115443) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 8781713136357328388164) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 125357748936804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967038163) (lf 738667308125552652) (lf 14967038163) (lf 14967038163)) (node (lf 1859763) (lf 6051225688587089690638) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 85772108652568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 94568470151212) (lf 1564857) (lf 1564857)) (node (lf 12913288357932669026334) (lf 891811142442729492) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 14020102025499227619436) (lf 1062946279015677972) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1302559) (lf 1008893184392585246) (lf 1302559) (lf 1302559)) (node (lf 864793395117523100) (lf 8265096191712208519192) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15504007367) (lf 11812208759) (lf 15504007367) (lf 15504007367)) (node (lf 3195149) (lf 8191237164420267802660) (lf 3195149) (lf 3195149))) (node (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 1135030261869674592) (lf 1646791) (lf 1646791)) (node (lf 139104396091565) (lf 6051198665889813790732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227973) (lf 1071986461069115472) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 1333096278779019300) (lf 1144013270727770164) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8634058124478226382986) (lf 9371954890327439704108) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584177088541573222) (lf 7305649320498383061004) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 147337511018500) (lf 3473791) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607919) (lf 1026943873429831776) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101239449) (lf 999897532962947084) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 999895883829723150) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309074) (lf 1135014318682636312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 1026915282704957484) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 891797393312735258) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443678942) (lf 8781713109969049321492) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218043535) (lf 1008913530189774888) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 837764099160358956) (lf 12819325103) (lf 12819325103)) (node (lf 16711983305) (lf 999907975236206643) (lf 16711983305) (lf 16711983305)) (node (lf 3162395) (lf 107763951730756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3293535) (lf 1335443) (lf 1335443)) (node (lf 1342130966160048162) (lf 109964048818240) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839167571) (lf 1144030867007455316) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 8707745985290935238668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96216999387271) (lf 107213927612460) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827363070096) (lf 1117018065000661092) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 745555) (lf 806229005224329230) (lf 745555) (lf 745555)) (node (lf 1693423836756623416) (lf 1062927584633421838) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1253401) (lf 107215269888064) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1135012668878323776) (lf 1531963) (lf 1531963)) (node (lf 55531981545509) (lf 98417297195044) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590881) (lf 96767359057946) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 158336117375000) (lf 954870334929666092) (lf 158336117375000) (lf 158336117375000)) (node (lf 811075) (lf 954865386053599290) (lf 811075) (lf 811075)) (node (lf 8255283307) (lf 129749620490291) (lf 8255283307) (lf 8255283307)) (node (lf 3522857) (lf 891820483728162884) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 1116999922857476160) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 9372063005305799114848) (lf 14295916741) (lf 14295916741)) (node (lf 811091) (lf 1062926486464200716) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 123154966773827) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1144050657881211000) (lf 101716973625493) (lf 101716973625493)) (node (lf 191321466421332) (lf 1112519959374577678) (lf 191321466421332) (lf 191321466421332)) (node (lf 17114816747) (lf 792723704303091732) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 138551552606332) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550774941) (lf 1144050654458658936) (lf 12550774941) (lf 12550774941)) (node (lf 16443547845) (lf 12013928528) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 8707863086577828479002) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 109964250431534) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1008922875233304660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930565189677) (lf 5460875833932270125068) (lf 59930565189677) (lf 59930565189677)) (node (lf 3473719) (lf 1062958370958999622) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 136352865214584) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038103) (lf 96766418903052) (lf 14967038103) (lf 14967038103)) (node (lf 8389599349) (lf 693632413309550606) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801122323) (lf 878294296514854936) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564851) (lf 116558702706772) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 135799618797588) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 882786896194338836) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 1116999920575774750) (lf 6375596059) (lf 6375596059)) (node (lf 1135009372759752860) (lf 8855446045267516456984) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 15503777959) (lf 107764152664132) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 891802891542118436) (lf 3326221) (lf 3326221))) (node (node (lf 3154452519) (lf 109963243511860) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 1135033560404557926) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 666609716033650700) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162439) (lf 1062971566440939614) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 109964250529850) (lf 101716705222821) (lf 101716705222821)) (node (lf 129756131000460) (lf 1144024268595511348) (lf 129756131000460) (lf 129756131000460)) (node (lf 13503584176538450182190) (lf 8781388846397831544844) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6346382602072256233604) (lf 83572548526104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1080987068958376032) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950537) (lf 1112518859728715788) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 7305793436785970806798) (lf 991351) (lf 991351))) (node (node (lf 1677910035) (lf 107213659275304) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 837768496401563700) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 84667764465690) (lf 8657838161) (lf 8657838161)) (node (lf 9408965512754617893054) (lf 7305649328194964455450) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 1080971124227833896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 1026915283510263852) (lf 17114325167) (lf 17114325167)) (node (lf 16712081577) (lf 1062958375723958342) (lf 16712081577) (lf 16712081577)) (node (lf 3326235) (lf 1071965574777389126) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 963875882702389312) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1144039663100477540) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8191246158425383026700) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 98965711314996) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 417827) (lf 1144039662764933220) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 98418103009294) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893333) (lf 117660831678550) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909018) (lf 136352864796792) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 64328208785445) (lf 1071946878650048548) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889394241) (lf 8707745992987516633114) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 811043) (lf 1026927928967725100) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 1080966175620202554) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 130849266335795) (lf 909419) (lf 909419)) (node (lf 3260715) (lf 891820486949388356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 806222408020246540) (lf 14295802005) (lf 14295802005)) (node (lf 2007251) (lf 792714907807285262) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 131951060148336) (lf 5570256915) (lf 5570256915)) (node (lf 16443154581) (lf 711652313672171544) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 738671710735466516) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 8191093040436098662420) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539944263818) (lf 878294296917508126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980123829) (lf 8264916047727113371672) (lf 16980123829) (lf 16980123829)) (node (lf 130307497435301) (lf 122057804611678) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 882802294994272292) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1026927929101942830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 1135023664799907924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792429613) (lf 7231763265011608305676) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 8781650087062056714310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 145137145528324) (lf 3424633) (lf 145137145528324) (lf 145137145528324)) (node (lf 855780697969049742) (lf 139651400097918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101255893) (lf 882782497342382092) (lf 15101255893) (lf 15101255893)) (node (lf 8389566565) (lf 693632416530776078) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645083369476) (lf 837753102903230488) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564823) (lf 774706006990356510) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 1062930883906732052) (lf 140202699579551) (lf 140202699579551)) (node (lf 69827243663423) (lf 882786899415564308) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 6375858207) (lf 878296496611885096) (lf 6375858207) (lf 6375858207)) (node (lf 4362592303) (lf 1008893188419354654) (lf 4362592303) (lf 4362592303)) (node (lf 16711999717) (lf 1112511166905303108) (lf 16711999717) (lf 16711999717)) (node (lf 3260687) (lf 999889283538616356) (lf 3260687) (lf 3260687))) (node (node (lf 11745435815) (lf 963877534721294388) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 1135043456009207928) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 666609719254876172) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (node (lf 828759099802173604) (lf 1026922978950807610) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040845519) (lf 1008916280579457088) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 96766419140620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046286980775231620) (lf 10470162499) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607913) (lf 1135030259721961539) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227720) (lf 1112519959240359948) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 8781532962685419290638) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 95667981738030) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 1008905282241953844) (lf 16711622837) (lf 16711622837)) (node (lf 106993846205060452603936802) (lf 1071941381091909658) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841345) (lf 8781388854094412939290) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362330137) (lf 1144006673658003496) (lf 4362330137) (lf 4362330137)) (node (lf 8657575993) (lf 1144008873822109740) (lf 8657575993) (lf 8657575993)) (node (lf 1117024664420122792) (lf 1071965574978715718) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3277089) (lf 130853695766608) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 8855446078252865290324) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186193) (lf 999876089399083020) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 97316511015053) (lf 105562781081664) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466531) (lf 1117024658312331376) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1112496869630050318) (lf 14698569883) (lf 14698569883)) (node (lf 8523833435) (lf 6051225691885624573972) (lf 8523833435) (lf 8523833435))) (node (node (lf 50029859659795) (lf 125357413072996) (lf 50029859659795) (lf 50029859659795)) (node (lf 1126004372998078618) (lf 1080987065535823968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676963) (lf 107763951239219) (lf 15906676963) (lf 15906676963)) (node (lf 70926084087873) (lf 8191246166121964421146) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1017911383462019235) (lf 1116999921515298860) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1459221259480481796) (lf 1008911880117026880) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726115) (lf 12013535312) (lf 15906726115) (lf 15906726115)) (node (lf 3375413) (lf 107760730112068) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 117661167542358) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 666609718650896396) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8191020979543525720078) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 138548129915004) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 837753103238774808) (lf 516147) (lf 516147)) (node (lf 69825364451359) (lf 96766956331028) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615725) (lf 882802293920530452) (lf 8389615725) (lf 8389615725))) (node (node (lf 10537361557) (lf 864777999202385950) (lf 10537361557) (lf 10537361557)) (node (lf 12148121757) (lf 6862999526919656341528) (lf 12148121757) (lf 12148121757)) (node (lf 61029808136231) (lf 129754184212588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227913) (lf 1062946280089419812) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436549) (lf 1080971124630487086) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 1144031963566293078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 8707502790911056789516) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 1071965571556163654) (lf 3440961) (lf 3440961)))) (node (node (node (lf 145138219417604) (lf 3187075) (lf 145138219417604) (lf 145138219417604)) (node (lf 1071961176664227982) (lf 1080980471888609364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255881) (lf 891789696731340812) (lf 15101255881) (lf 15101255881)) (node (lf 7852564533) (lf 738668409583337486) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525670547) (lf 963853892469833752) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023575) (lf 109962438246440) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161129118) (lf 1071938083161489428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 8781541973183208931348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882882575) (lf 878300894658461736) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 774711505353801768) (lf 4228341791) (lf 4228341791)) (node (lf 16175128777) (lf 1112518863486812228) (lf 16175128777) (lf 16175128777)) (node (lf 3490067) (lf 8707863092075386617892) (lf 3490067) (lf 3490067))) (node (node (lf 15503515811) (lf 1026927929504596020) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 7084360464600666636328) (lf 1794255) (lf 1794255)) (node (lf 62129856929839) (lf 7305604284502109274124) (lf 62129856929839) (lf 62129856929839)) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1080973873275338796) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 693631317019148300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 17985282052) (lf 3359103) (lf 17985282052) (lf 17985282052)) (node (lf 97318524493969) (lf 1117010368419266646) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868569) (lf 98415686582284) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 882802293517877262) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136348821) (lf 1080971123154092056) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 109962706681900) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 98418103107610) (lf 794719) (lf 794719)) (node (lf 140204578824383) (lf 81372451045396) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014032031887) (lf 109964250382376) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 1080956280015552552) (lf 12953575599) (lf 12953575599)) (node (lf 16712081637) (lf 108863664291910) (lf 16712081637) (lf 16712081637)) (node (lf 3277077) (lf 999906881227702340) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 3959808035) (lf 1135009370007896122) (lf 3959808035) (lf 3959808035)) (node (lf 22549495889) (lf 9150666030031676768320) (lf 22549495889) (lf 22549495889)) (node (lf 140203773255855) (lf 7305793435686459179020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 148437157003279) (lf 92368641548328) (lf 148437157003279) (lf 148437157003279)) (node (lf 8855234388183685070992) (lf 1080989264223535204) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867118911640) (lf 666610818162524174) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693423836756623476) (lf 8781541969884674048014) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10671546503) (lf 102265051504698) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 1008911879311720512) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 882803944261713956) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 999895884635029530) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 158336117096472) (lf 864785695783780396) (lf 158336117096472) (lf 158336117096472)) (node (lf 565315) (lf 837768497206870068) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 122057803939920) (lf 1925227) (lf 1925227)) (node (lf 3408169) (lf 1071986465498316908) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 15906250925) (lf 1080969473014235200) (lf 15906250925) (lf 15906250925)) (node (lf 5704818709) (lf 9298240000213807661152) (lf 5704818709) (lf 5704818709)) (node (lf 16175177905) (lf 8781650055176219508748) (lf 16175177905) (lf 16175177905))) (node (node (lf 11812348046) (lf 116561319952468) (lf 11812348046) (lf 11812348046)) (node (lf 93091568007182266614972436) (lf 1144046259834699888) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389353557) (lf 1062947927880466446) (lf 8389353557) (lf 8389353557)) (node (lf 16980599019) (lf 8707556838504631844884) (lf 16980599019) (lf 16980599019))) (node (node (lf 1270064576834289691) (lf 136349911965816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12550840493) (lf 1135039057157390448) (lf 12550840493) (lf 12550840493)) (node (lf 16443613413) (lf 108863463284806) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1062934181703188506) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338083) (lf 810743599766863918) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 131954818383984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129722712165) (lf 1071986465699643500) (lf 62129722712165) (lf 62129722712165)) (node (lf 3359031) (lf 1062957272789778500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 126457260564582) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 806234502648332300) (lf 14430134471) (lf 14430134471)) (node (lf 1728691) (lf 792718206342217742) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 107212853936152) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 102265051545658) (lf 1515687) (lf 1515687)) (node (lf 12913288357932668993566) (lf 891794098066341908) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 16980599021) (lf 1071953478270435348) (lf 16980599021) (lf 16980599021))) (node (node (lf 2080595991) (lf 1026907585788018718) (lf 2080595991) (lf 2080595991)) (node (lf 1135012671697354924) (lf 8486457120597125791768) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15504007335) (lf 891820490371940420) (lf 15504007335) (lf 15504007335)) (node (lf 3244301) (lf 8707745998485074772004) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113556504708) (lf 837768496066019380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 1144037461124431968) (lf 1646789) (lf 1646789)) (node (lf 132507057627309) (lf 792714907673067532) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260741) (lf 129750962896976) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 1144021519816441908) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480325) (lf 1144024268192858158) (lf 15906480325) (lf 15906480325)) (node (lf 13503521126143666995246) (lf 738667310071709708) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95117487743109) (lf 3178881) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849681) (lf 1035951068926492768) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852233) (lf 1062926485121556492) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 1062946278613024782) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230218758660702340) (lf 86871888715806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 1080958478233501740) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 891811142845382682) (lf 8657838161) (lf 8657838161)) (node (lf 1148555360443678910) (lf 1062930884510711828) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122608365592719) (lf 1026927928699289640) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 954857689472204844) (lf 12819325087) (lf 12819325087)) (node (lf 16711983273) (lf 999907980940656710) (lf 16711983273) (lf 16711983273)) (node (lf 3195163) (lf 108863462965318) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370924) (lf 109964250579008) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5704933395) (lf 1080987069293920352) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762365821102) (lf 8781532961585907662860) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96217938927759) (lf 95667176431662) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 1135032459752079460) (lf 1466419) (lf 1466419)) (node (lf 1007707) (lf 1112473779885522958) (lf 1007707) (lf 1007707)) (node (lf 2040053) (lf 1071934784022380558) (lf 2040053) (lf 2040053))) (node (node (lf 204823) (lf 13423050891) (lf 204823) (lf 204823)) (node (lf 4228341787) (lf 1144019868133081152) (lf 4228341787) (lf 4228341787)) (node (lf 64328745918533) (lf 90167940087844) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590849) (lf 7305793443383040573466) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1335331) (lf 1008900883859898412) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 1008908581582143546) (lf 1614019) (lf 1614019)) (node (lf 893035) (lf 129754385449040) (lf 893035) (lf 893035)) (node (lf 3162411) (lf 8191246189211708604484) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1135012668542779456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 9372081019704308629600) (lf 14295916693) (lf 14295916693)) (node (lf 111830139851395718072385586) (lf 1071933685718958092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 123158389719136) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1144052853146370172) (lf 134702591025301) (lf 134702591025301)) (node (lf 191323345518682) (lf 98415821193230) (lf 191323345518682) (lf 191323345518682)) (node (lf 17114816731) (lf 7231862348601457147924) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008776339) (lf 139648446849150) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980074653) (lf 774704908015599640) (lf 16980074653) (lf 16980074653)) (node (lf 16443547813) (lf 11812134992) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 8781650062872800903194) (lf 3326211) (lf 3326211))) (node (node (lf 55528894308389) (lf 1008901983371526190) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1026937273742819412) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 5682236762817187397644) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 1071965570347958342) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 138551888011388) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430036119) (lf 98418102992908) (lf 14430036119) (lf 14430036119)) (node (lf 8121131109) (lf 8191048001141289992206) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801155093) (lf 878296495538143256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466535) (lf 123155772473440) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 999897533499818004) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023824959) (lf 8191237155624174780436) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 2080563215) (lf 1134993976845107230) (lf 2080563215) (lf 2080563215)) (node (lf 1135012671294636188) (lf 774706007795662878) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 131407143297191) (lf 107760126132292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 8191246171619522560036) (lf 3162383) (lf 3162383))) (node (node (lf 6912548903) (lf 109964250480692) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859970) (lf 1117024659453182064) (lf 181426532859970) (lf 181426532859970)) (node (lf 8855504637150434525356) (lf 8191020978444014092300) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211591) (lf 1071978765695696990) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 963872584167505978) (lf 11879653541) (lf 11879653541)) (node (lf 14966972615) (lf 8855446060660679245876) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 738667313292935180) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7526974222789667537028) (lf 83572547936280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607917) (lf 1117015862219309152) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 1071933684510515212) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 882783597659455502) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 94568470110252) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 864790094165835828) (lf 12953526453) (lf 12953526453)) (node (lf 1843422) (lf 98416626106394) (lf 1843422) (lf 1843422)) (node (lf 70927023841401) (lf 738675006653104154) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581552459918) (lf 1116999921246863400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1080958479038808108) (lf 17114325151) (lf 17114325151)) (node (lf 16174882985) (lf 1062958371697426502) (lf 16174882985) (lf 16174882985)) (node (lf 3440927) (lf 108863463358534) (lf 3440927) (lf 3440927)))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 3020201997) (lf 963877535526600768) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 1144040762612105318) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 8707754992490189996044) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7600842263877932630150) (lf 107214464483380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 417811) (lf 1117019164512288870) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 135801498353678) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 8781713106670514438158) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393365) (lf 123155772432480) (lf 12416393365) (lf 12416393365)) (node (lf 12819325083) (lf 139651399680126) (lf 12819325083) (lf 12819325083)) (node (lf 13134604257418382426180) (lf 1071946879254511652) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926621089889) (lf 8781532969282489057306) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11208532131) (lf 1080958477897957420) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1116994972639232058) (lf 1613893) (lf 1613893)) (node (lf 876643) (lf 130853897093200) (lf 876643) (lf 876643)) (node (lf 3309867) (lf 999906875724660804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882795696851353733) (lf 3260783) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154436111) (lf 116561655455828) (lf 3154436111) (lf 3154436111)) (node (lf 16443416725) (lf 1112467182681440268) (lf 16443416725) (lf 16443416725)) (node (lf 2007219) (lf 7231790287708884205582) (lf 2007219) (lf 2007219))) (node (node (lf 82814444134824463330082835) (lf 131954482741360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 774702708455473176) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 1112479277846396948) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 8707601874500905631764) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618171440365453450) (lf 783713205909569566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953428125) (lf 8412490000317058220056) (lf 12953428125) (lf 12953428125)) (node (lf 9003074083391570215076) (lf 122057602818142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 891809494249029668) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044026257412) (lf 1035923581135798318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 1008923974744932438) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 7305550241306580729868) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 999907977518104646) (lf 3440955) (lf 3440955)))) (node (node (node (lf 145138219270148) (lf 3449251) (lf 145138219270148) (lf 145138219270148)) (node (lf 1071961176731410598) (lf 1008922877850550356) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150857) (lf 882803942651101196) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 792723703900438542) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981059645284720644) (lf 864774700667502616) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 2023615) (lf 810734804009386014) (lf 2023615) (lf 2023615)) (node (lf 140202699514015) (lf 1112518860265586708) (lf 140202699514015) (lf 140202699514015)) (node (lf 69827243532351) (lf 891794095449096212) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 17044242358287) (lf 783718703467708456) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592287) (lf 1080950782457413662) (lf 4362592287) (lf 4362592287)) (node (lf 15504023753) (lf 1062957271447273523) (lf 15504023753) (lf 15504023753)) (node (lf 3293455) (lf 1062939679261327396) (lf 3293455) (lf 3293455))) (node (node (lf 11342766215) (lf 1008905281906409524) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 1144050655263965304) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 6051225687487578062860) (lf 1957999) (lf 1957999)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 3959808045) (lf 1035930178205564986) (lf 3959808045) (lf 3959808045)) (node (lf 14966972559) (lf 8855446067257749012544) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 999895883695505420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 13087506576) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 1135030264486920288) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008923978503880856) (lf 98415686975500) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 882783600880680974) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 107214061928494) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 1116991673299042356) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 1071955127940530202) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808625) (lf 738675009874329626) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6509813785) (lf 1144021519011135528) (lf 6509813785) (lf 6509813785)) (node (lf 1441222253865320504) (lf 837765198671986734) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1080990369708572840) (lf 1112519963132674118) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3326241) (lf 11812208720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 1026926277485690944) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 9298239993616737894484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657395039200723052) (lf 1062926485121794060) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 96766755192972) (lf 107215269789760) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466515) (lf 1117024662070427760) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1112497969141694478) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 7231817312605183361044) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738740763) (lf 126456924700774) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953542837) (lf 1117015862554853472) (lf 12953542837) (lf 12953542837)) (node (lf 15369789637) (lf 107764153450564) (lf 15369789637) (lf 15369789637)) (node (lf 116061638510497148659695712) (lf 8707755000186771390490) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1351717) (lf 1135001673426501676) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 1080969474155085888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1062971569863491678) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 8707863109667572662340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 7449468943) (lf 123158725222496) (lf 7449468943) (lf 7449468943)) (node (lf 52232641372183) (lf 1112470481216372748) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8707529813608332689422) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 138551552508028) (lf 10403111059) (lf 10403111059)) (node (lf 417831) (lf 1008889889079164952) (lf 417831) (lf 417831)) (node (lf 69825364418591) (lf 882786895388893204) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067573) (lf 891809493175287828) (lf 8658067573) (lf 8658067573))) (node (node (lf 10537361549) (lf 878307491057238046) (lf 10537361549) (lf 10537361549)) (node (lf 16980025517) (lf 9150395792063801491480) (lf 16980025517) (lf 16980025517)) (node (lf 13208400242012121219110) (lf 130853695766579) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260681) (lf 1071953479344177188) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 1116999921649516590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1026943870812586080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 8781289767206029213708) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3547567) (lf 1062971565098647632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 97318524526761) (lf 1117009268907638868) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 891811141905858572) (lf 16711950551) (lf 16711950551)) (node (lf 7852433461) (lf 8191093037137563779086) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361316282518) (lf 1008898685172187176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 738675004706947098) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 891794098670321684) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431759) (lf 837761898996252712) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 783718704608559144) (lf 8523341883) (lf 8523341883)) (node (lf 16175128745) (lf 1071964470836232243) (lf 16175128745) (lf 16175128745)) (node (lf 3522835) (lf 8781713118765142343716) (lf 3522835) (lf 3522835))) (node (node (lf 11745419399) (lf 1035935128759353396) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 1144024267790204968) (lf 1925327) (lf 1925327)) (node (lf 69826572574823) (lf 693631313797922828) (lf 69826572574823) (lf 69826572574823)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p36876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c04084ef0325248634f8027003e1c3c3889069218613bc83b491d81060aec368833c91cb0d5c4728357090624744a5872b128124761a8835706820e2c85b829712260e948458921062a1a541588673123a249c48781ed06f6045c862c2e10f8e1d5c85ac8710d5541be08c811712c527864ed872b13c12b0646e872b11a9289e2418a27158226bc837909f06ae24da837d0af126d25ce4cc835912e52b0683784830e5a289c85a89bf15820a5c040807f0186237285dc6410dd542d68378a27090642bc1ac8916a0df120c39d8a27213e269c1b1892a944f120c51390b920de42a6529873b154141be2418a27213e14644c590a513ee0d8449b4a438fba21d643b88748a33120c84f82350e6e1cec52389830a3242944f4451986261b1434f86950812100415c868b0dd617142f0906f147e19bc35588730ea220e429c85190a3619a452186190e1e1c3454dc39708ca13ea513c483216a42ac8548a9b067e0c5c5134a9ba1762a8438b8a9aa1771cb43908ace944f2b0485d872d144e42dc10f89e0a16f020414690b6a1770e2c85d50c38052007c30c861f040942ee85d83a49583430c548872d1581430e3958737153542fe513872b144142d6241835b06aa0d1485a90c1217e42944f350c1926e1c844a750bf8d3e0e2c362870f215b42944fb8737215a280285ac483068a262c39b8721133a0e2c36290b4a17b2a4438f8aa0a1770a8446550af86b60d8c85750b98e421c8c51c50b78c3e09e285ac97f1326267434f870f0c3e25de10f8976a1671eac4308878a1630d541af90af934e1cec4d750ad8c3e087c4e350ab93161cb44cc50a9a14a429e4fb872d141142961898695056219cc0e590a38d560b0c850d09310e5427e84f8a9b0e5e28e284fc72d0e76293a0cbc9af0e5a26fa0c9c19305ea065a312c69f0c494276041807f02c6251a84dc65d0dd5066e1cb819aa1330a84062509787160e920cdc083010204a40cd5095902a210e430884290c71d5c431864ea127220c3df508b85d20b940418081032141e63688710a0eb1d5c3e382e08f531f7443b87a8a0d7222441e50698052007c38787110c3e1864236907490bf218442f462587161b148488710890741ac241862520d241e283fc73d0e4a294a83cc8bd0e4e2382839c8e10e4a232a460c725129d1896040807f0182238438c88dd06b6226a241d06b0c6a102c1fc808100fe41fc84586250906030c46c88cb0d5e163439888dd06b21b142f786ea89071894849908b20fe41ac241808100fe41ca241c38b0c6a102c204808100fe00ac01480270d621abc2c0858d091e120c292843f11821cc406090950d3e10242008083010241e427d819105e20be4334870504f91896845907f20d629ac31288c1810201fc06088ca8c4b020403f87310c4a1b1406088dc8c4b0e2c34f870f0c4a102c20086350c5a425c040807f0186230284bc28b1181189634f838b0e1e1ac431287310c6a020403f83a501824256153835911b9424e83f906921160e2c34f906b11b2121c84887110d8a232c39888dca12310242008083010200ac014801f002e13ec08f8190a117020403f908b093241ca847c56b05fd423634782d8a11741fc040807f018223642459087211301fc04080c11135421e041807f004e005c1a9810f02c5421634f83950e221c4c330826905fd420e24c88d8a10301fc04080c1117941e61ca869f0e22198483c507fa0d641a483f88d9092a230283fc8bd0e7a232a83ec6c5048e1baa83dca4b0e7a2a5a83cc0830102009c00f83950e26065c134907782560bfa83ac20505fd41ae040807f20d641ce06088d8833713d40cd506d85761a7c3688668a0d741ac2c9906ca0e30bb4334506f947e07344d3506d810201fc06088c085b30ae416c506b91aa41a6040807f0181419e36286eaa0cb1b847c45063846e08e471050619eba08ec704505f84a60d440f2505d810201fc062505b839a083282cc83d11121e9282bc729148d415611d85af0bb5414e444880e84f71b14387427984f20bcc13d5051836e0812827c7e70f0f21643c34bfd861e0c245fe504d984a312439c8c4ca0970e2c388504980fe012c04b504788d60f62800c07f049e104c0268098909b21343f2c86f0fc91eee027900084cb099417087bb10ee1f2a1edc3b107b5411603f804f08220262821cacb152e1ca452550418482026208fc121023e13ec2048032a07f020405b503d90fa1eba3a5c0890ece1d2c3f283bca077133c81cc769206f21644105035874e14cc1de47b7874e14cc02483bc8e9b1d343db50338b761032818c049074e0ef40eb87e90f4720bc3d1502f896e19a23d8c87f0f6140b6052900ba0161ec2815c4bb0819075602081d5011140a626385dca04f0c841d2502588c2193c4089023910621923f6c87d0fd9408617087bd203f22243e3501d84aa18d4153501b8262069a80cc7af10fa1d8a80bc065014940561cb86c52009404e3b1901190fa1dba807c87d0f1940363c7900b90fe1dc2804c851105e1daa0eac1d50ece1e8643787a0a00f10b423050058d3e13bc38841f98d4207e417f5003884202ea800c41107913ffe34f86251ffb08042b84ffb8a3614e27fcc3031fef0ac40e882c29feb086c10982fe98871a6434d8c429fe70c0c1cf4ff18a36157a353c6950d4d2d7e181830d16bd) (ReplayFast.packedGroup 6 0x19ae0cb80bf0cd62354040807f05360312335c19707f2102c1ac85ef002e0d5401481e7068a230448e866b152e281455581d10ba214547bb466b8e6e28644fb8a8b056619cc3354921846e3dda48ec9bb0e6e26ba460c0bf032e0d6c48e80bf063e020403f83a5018a0e2c46088ca923b10042c1869d08160e84142829b0c5a09ec83948fd95961c9454b480f856219cc49047ab87120e923a9c1f504e9065e05f85950b2e247434484a7032e0d6c49b829d064a425a335c1d11241065e05f8595032e191482e87aa832f02fc2cb8595123a1a243a98651094e0c94345866b0ca6162c01480170e1e0bcc1c888fd0566203c1b181e7043a0a7c46588d9215e065c39d8a3f03a227a20cbc19712431a5418490a2923b00ac2058029017e162c2bf85250b2a2484175831f123a1d4a490c0bf0b2a248417b869f0ea60a741d24921817e1654490875306b624da4a9c21d12970bcc1d24937a182251a490c02b081600a405f858b0afe149448ec91d122f1b14387891720e1247636290ba922f1b1420484010c962a6c387490b872a187c0fa827c91fb288c508873b143123de388864b11e30e54316483d907a2a4455e873b148d20f683d883d0e6e28e2475c5790c5920f639c873b1521203e49b892b0e76251a3d5c8d911961cec45e475391ee410a28cd0bd0e6e1c8456244838a3228e42418aa08a3341fc82b8ac484ff1a7c2ca85830b1e14942f7866905da0bbc387862d04fe09d2241c7271521066e31685790bdd065e4fb873b13d102fe0cb8483107a02fc47b87530e76260c39b8a47033627a428c90b083370c4c34a807f056219cc85286ab134e21cc2f287510f7e0b0c0df8253053222f205fc4830ea61c8439b8197107a02fc4c98ac50d3e0e2c362891d0e1e28841ac8355215a26da05fc4830ea6065c41e80bf03360d54390899d141a0d6447546258d2a19c480386ab1216203a0cdc3210d3e18941c586c503361c3c1d288f10c861baa3a9c197107a120c3a987ab032e0d543a947ab931627dc1ac90a5135d1d4e241883d13160c4c0cb869500fe23dc51c86c50e722a4447e89210d5621e43a987ab041a06fc48b89f7214a26bc2f282530532232a48bc68b2162073448b49218cd619bc48bca8b0bc21baa489c20d12030b8480f87a491fb02040f581ef03da2a3c56089ce91ef42e48544197890620f40cb89370e5a252a0cbc483107a427c855835306ae429c852819691e31a7c20484010ca6195c388906909f520f605f8483010601fc41e88f102c523d61c8891c91e3125c24680e7020223c4338867313e123c647889ed058b0ac434a86ab10e61d443df82c491e30c4c184897a91d30ac4162483d817e125c497464b8d3e1b1438640bf890602fc325883d11d21c5c4a5808300fe058a474c08300fe058c4a7483d890602fc3258a27004e005c41e899d159e1cbc52988f111d2122453948f1804e005c0848a0d06ae23ae85289c2907b120c3258a27004e005c3918717149e266441e8a0902120d5c85289be907b009c00b883d11d30d4c085483d891229ba325c64b06b642223e3c4ff0a2d192e05f8a270906192c3ab84890eaa1c8c5394757804e005c0858361021d1d562448a2c8c97020c03f816312560df603f808302c61c8c4a740bf8906289c05f837d0eaa13bc325875713060d6c48947578906289c05f837d0eaa13bc32587c70eae020c03f816312551d5e3ab8027002e0b04852810906c6269a3e3c08100fe0d541ad8359018222d485289168c970e6439c864b033a24123aac6c50d3e412c388837107220e5c1ca864b0f8e1d5447b873912091f1e4c1873913251d5608b83150eaa1a1c37585e90f8e1ce4510896f13b51f1e50889c9043e269a3abc92b06c227a23aac6950eae1ce450889c90eaa28fa3abc6951442276c5538755856607b433790c48c97257439c896886fb1b14493875506fa19ac33786eb0bc228fc4b3819d12010df63aa892706fa20f4475437d8d8a1a7c1be89210e1a13ac1ca839106e21d5449386950626192c35588710eae1f1c47a88e911e223f40f6811d05c123d6362869f0e1a13ac493906f11e92486385851691eb0c4c1ca8371124e1a5435588710eae1f1c17081ed139206744ab464b8566284449088f486fb1d5449386c50d3e247438787110bee186430f84d509d6192c18a906f107a0df41598a11124306744ad483d930606744a94755924e1b1436c838b216e24743aa883d12e625dc4bf483d8d3e412c27590b70716247426a870f0c32192c83783150bee0df415782b112420c5c4e3437d8d2a0df44eb8a1f03da0dec862437d8d2a07bc35588710eae1f1c407883d05c2157c3268461142e0df44b149c78d2a271c4f381ed06f60acc862490b911221c23aac66b0cde19cc37583550bc227ea325c69511d623a447888f511fa0c4c0f6837b0566047417087c70f9e1d5c3aa8871102e1aac3258460817f02fc48549e18d2a42d24b7c21f136d242e51389e11216293c0ce892712dd2b0630c839504f92786241872f2101239643087aa817f120c040807f11ca02fc4df872b136e426445540bf8716120c05f89e11582120c1c580bf13c242dc45749e1810201fc85f909913c142fe040828b074a0b9c13a40bfa1860e2c48e8483010201fc05f82a1043e42fa861c38b123a41de10f88b8924f)) (q (ReplayFast.packedGroup 6 0x21f43cc479f8fb21e7a4d7c5c30b8219a24b4c08112d1269e0988039019e03c24cec02f08192666096810a93271c2c27e498b876a19a24c1c207026201ca4bfc505099d25ee81e884892ef1104268476d8fb21db24b9c8590f39207643f881c92df40dc2674969819202e24b3c3af0822013c2a883c892c7036c25d815292c300dc044495d8d461a7c27f495b87ea0fc4351869f09f1255e322862c929f021c3b1876510fa21fc3c6875b028a001c03b4947806e01da4a0c23b011523de48280cf11ed1e4e42c8792923b2474044493788aa042a495c8c51045249e15f82bd0065247680485da90a320bc42885da922f15a41f183da921f202421248c180862302013c0270032104c04e4905807e021a46ec1ef1fe12366288842a919300fc04690090bb123164178850917b104404e48b980aa0f2a457c61d0c2e1032455c69f072241e2388c69f0e21229e35a86970e32180c37e41d5836207523b7c76f10fa1d62102c56b04091ff63fe83ee91431f8c400489b8086225604487c1884a1d763b687d910111bee437875c8cd721fc425401f8202007c82e819711b9007e335808300fe020406288cb003e1bec3e08895033e22841c4819106ae0d0c17c88ab117209d410f88ae8f831f0400f866b010201fc06288cb080211ec26488c4880310242009091071613e23e0c0830102064c3e088a08df7020403f80c51135007e335808100fe031446588bd0e6a007a335c07f010219ac45388c90f821bec204840111b20e941c584ff120a01fc04080c5113611d484349058df6102446487c1080223641d2838b11c3120427f48d982020c7c05f48c98df6228245ac38b06460e9219ac2b306691bee040866b00fe1bec453c0c51179222617482e503211bee04180810df519ae03f808102021c743358927018a2382335c66b1141221e44488868cd70404397816500fe020406290830cd5228603f808112091f0604180810f823c9c0b48e8c8f83020c040816d02e6399a3aac4b502f60512380c2f507491ab6067814489db1f4c044410180fe1d5400fc0811d2635946b0840b010601fc20086ad1142007c3e088af04b6095c12f8fab1136249c0c988e10c5e135427687011192221c445888910ee1f6c3e581630202225408c82e1062a0c4446c8595114d04060418081024204040c888b507123fcc45e490b8ee21f8e43f87e28f831ab4450808301021f02356c0830d59241606288a0803f0204041905d003e22f437dc389074a0ba40c8401fa0ba0204749889b0106064c26a8d651e5a1024200801f11c213e41bc812903220e3c1c988b9115e0ccc12f821f0df622ac443835d111222d43ed8ff291fb1d8c04348f7828a235680787629183021c1dd87d38eda1f643f547c1872609d417c81908f7f1fc443787728eaf12c40a2475581020312356cf2d010205a474941a3904e21f43ff411f80ca022c015d0130145007e041802b0052005c00f840101021ab40c984f5072e064408f88cb03462252356c8a10342232a335c8a1033a225228cc8770f810df607788e884ff22243e9419b8d2a1ab20cbc0bf0336065c13f840908020d6c18f829d074a0e2c1c4851709fe11f4497427f80fe020405f819b058a09fc2ca81970a3213541be866b145a29ac52b8723061e29cc2758a5b0ea70474312466b810601fc24b875702c6226a1bec08300fe19ac24b875702c60df2335ca2d14d62584391901514e50df63ab866b1256243c80a837c8a33145c0cb42c5853e031213fc1970a2e065c23a84890d1202fc0cd808100fe09fc2f282c5121623d432380c5115641dc45742c5817e066c0cb84750802165420484ff21160b1414e829f117a236439188e0858b020403f80c511b2238439187ab117909fe200840b0b2a102404086eb0d8a13fc2bf827f0c9218cc1c9875284ff0a745398a2d0e4629aa0cdc197033609fc52382c50916123455e89050e462b1480a819d12d10b16041807f0a32058c28c819b032e09fc52380e714f61d5c1b0849914022af4181867f058914660cd894084ff0d6c4a0419b832e02fc205840107f2020413f851909161a243aa869f0d8a0e2c37588c104f60d640cd4519817e09fc18f835b0a320e2c1d2829b1135146613f80bf0a32163c3aac35b0eaa251a28cc0bf04fe065c1ad85190eab1c7c4a745198eaa1464335859906b624ba3aac35b0b06251a28cc499092e166a13fc27f032e02fc28c895d202a294c38f87548a3309fc05f85190eab292c2cc8a2c8a3309fc0cb80bf0e3e294c3aa85188ea31d443df88e88a331b1434f840b08120fe401580271462235451a843f023a146426a8625061227a434586eb06be17bc15c88eb8a7a19a228cc5190b0a28b246ac47d145920f608e842d08c5120e85088e884ff065c05f8739090609fc2c7859114d509fe13f84950912125c335c75721391466362869f0816100447b427f8816102420083f9010200ac014802704fe160c535427f8d8a166c340848b08fe10fc13f86ea89071c9c39c80bf159616645394197832e14642418401017e065c28c883d0d3a1a042cc85830056102c014858f0a4a020448b862d072a07d413a828711aa28b439e8a5e8a33065c05f866b0b1e23f455e88eb0a3123f605f866b0b1e065c475851911f923ae205840101021a7c1c5827b11d623060fa828504e9) (q (ReplayFast.packedGroup 6 0x19045fe510581ba10fa3dfc02d03c515562aa8a0c82270f4c3df9016821b044c00c810ca20712f433451018a3607bc2af867b107e20bc29c50ff80a2078c016810aa1fb16d43e550fb942e021a87cc447118143de3f186fb218343044b050f5846e2584879c76320222b2a878c44701e521f63b587630e9a404443e50ef888e0eea876c77121d7284404550e58e8a4392874c54907ce1eea873c249208943963b1808ca1c70f8c1e450e180aa15541e6471587221b4438a48eb8a8e23aa86fc3950e1d43761f28868a1b714e441d87f4a1b30fc41ff85ee8f93210c3e450d780a6152422a83cca1ab0f9c1e450d38b76190c2f747938f260fba868c5270bdd433e2dd86410bdd433685d90cb8b7e16f4864c44d08a619a20a4c4b10291431e25584cca1871db404350c18086288485fc1cd077942f6323854b0bdd42ee20786470a9217ba85cc04b022142de0268241012941ee023907aa16b10e407250b18246049c01950afa022028a856c7930eea028a855c635040e0aaa854c7710145429e0d8822ca1471a3422d909f8cc6155a84ec56907ad4266293909187c61eea815c41d2055422623583d6a10f16bc0d890838e9e1ff2840c5af0f992a2e54583bc8f731ee4116507f9036133283dc5d9109a41024bdc25f036214cc116897b0bb11ee63dc87fca0f3104402780968a8306e42a0507790a620fa839c64f04161f42838c25f045921fe255887ea0df12ac3fe5069883601ac12a80baa0b306dc01950578962051a228c4510cd1412e01f808ca08f15ac316504387da133a820c447077d408e2b1906c951f2a3c17f5003a01e12c48018144a03f12ac3e6500989561f2a803d00f09620524801c00f0f9526fe25889be9ffb036c0a94ff9806e021a7f9cff505553fc62d787ca988710645fec5690c592d7e02d80a2959f09bc05c45418a82158c2924acb80b62b1612f80a49497016c0524a35883601ac05d4a05840a0bfa4c9c4a90f99245e00380a291bb0f941ed48bd8ad20f6a449c06b0fbd220e20d806b0169220602d87632022029243fc3a90f9521f60528009045921de01b8a348e97010c3a5486f874e292a436c41d132520f634d883c90d71a6446e4869882e411a433c07f2081219634c8ff08ac31a642b0455f8d32157a1ddc3a707750efe1d383be87730e9c1dc43bd874e0ef2230c69b08c1218634d90068d531a5435446ab8d2a1aaa231c69b08c51bfe34b86fe8e071a5c38146fd8d2e1bf21eac3a907a90f4e1d483d285870ac416142c785620b1a1e8c3a907a120ce1b98ff28fef107c50247df8832245a3bdc7df0ef51eb63ef87ac8fb321dc3fb477f90ee1dfa3a7c7d90e9d1ee63ec87b88f2b1f643ca478b8fb21e2a3bcc7d90ef11f3643f87cc802721fc00940d79066035a40bc833102d2036419880c9077218441d4853910621923a3c8830e8d20e64418880905f220c41c47d591061f5228ec82f0a3920d641788928e9321bc3a447f190de1fc23e5c87d0f951d1643e8744904f21f442947fb90fa209a327c86d0c9d1fe6435864e8fef219c32747f590d2193a28ec8350a390fbe3fd83ee8f9f1fe41f747cd8fee0fba3e5c7f507dd0b863e782e08f931f34170477f8f960b823bec7c905c1035e3be80d68ef71dfc06b47478ef6035a009c74700251d3e3a780128e931d2400947458e8a004a453c07f11790e0e1c188a684f71a7c13d48b9875e22e2560c69f20952af61898bfc82ab020c0aa4151810605420abc08302ad0566041815887bf0ec41ef43d787620f5a059c08101652a8604090028177020405d470d8d3e1c3254dc30f16bd0cf615d833c8e2b1a7c38a470f8d3e1c3a0a9c08302a510fe1d9843e813701fc04d409d80fe027204ac07f01290f1e1d783c68e271a7c38940e5857e039254bc6a11ff915c63508570952319f47fc43dd87620f721ecc3b107b114961da8524878b0ebc1e243cd875e0f321e5c3af07950f261d783c8837b0af40de40b9810202e205ac0810169026603f8098812f01fc04b44738d4611ca05bc421016d216634a8c428f770ebc3dd485790ae20ae42c882a951f0b340844a8b8fc61d6a53dc21703c529ce20c840c94df099c8284a6b84ce0bfa42dc82f10b5297e29f854d0cd1296e378861094af070c0784a538842293e137862c8ecb21fc3b24a4b808608f4299874a8ecb1d94523c23b011128e62ac859e946b251c03a89138622244a518d059041928b642685d8944f288c21347618fb21d82511c8011422021a510c061128d287e170864f20461f220f4c21905fd07860f4801b03c102de040806904e202da4ebc18305fd1f4617087df0fa11e3e43f878e8f3b275c3ce46a790ea1a9a50cc79b0359281604084bb0312281250bc75b142321fc3b24a0d875e01541e449638106258a504ca3d14aa1c845264821904221643f34a0582a6008405a49bb8d9e1c424a7c037129d1ebe4dd87ae94032cbc5938721165527de28984ce8f1b1e34079887d0f0127c62a881e4908321dc42049db802a276a4f6c4350cd12196432864e93d3012c0ad80db0221279e01181e293b7008c0ef49d790b21d7a4e7c02508192726266884b903a20023c1c84b10fe200203ec87f0f0501ee03e800100f5271e3b489730359270e07a878590de1e124dfc0cf029126ee43e87e0902721dc40949b78f1a) (ReplayFast.packedGroup 6 0x4b160b284faa587245c0a252c1920a4afe81c84cca57b487c95dd1ad10014ae625884cea56f01941e952b5872609da959c96f07dd4ac681b84d2a55f1bc427243d180ca0f42956c4b10d594aae41084d0a5531e5441252a78776208426652a588264122951c75d08514a8601b805b1496028c4a380750702045c0f68876a53f0b2c08445ad8b5e08c22d5c5cb099d05e603083d082ef00f41d384b110021ffc40187e30f9a404437d83bb0b5616b4051807500ee1114221885302ee05e418881ed0ef94a7645083baa537010c04352998262033c0798781252f40448b15295884240fa2fac58703c517b62f683f70be94a4e25d815483f700cc49381fb05fd1b2636386c9081945a602983e122d14a4600a802303cd1d2e1d3874aa51f19cc355528d8d7e0cd2945c06b083640fa944c6b50df94a1e1ca861f04f54a1630c8712a49b19c4391924ca507109c91480a4a50316ec2f8527f8d8a1c424bfc4ab12fd49f60bd84b523fe028a92dc76714221f9481a925b077949ee020823d011149e632184210c59193621282090232193293bd213084d49d6120809ca4e7010c511921ea4e3143c31d8422a4df10fc88c526d8b4e1b642f852658fca4992935c2b700251936281850f0c9949a63f686fb23b5499e37d92659006487a433c7ff243d21763e588490bb5210602688668c9b18fc42e88411026157c3268460a4c706cc0f8822ca4c318e4213525f836249760da81b30a71496e030875b0fde01d403b83d324b30c4451852578df6477283bd07710d5476e03084ab23b54956161820d249f23943e151b5a36a3ff229cc20d249e14e2929c4070bdd49461068ffb249f20bc3d3524d8d52290c1cf524b8db2133a22cc039225d114622c8450a49312ec923c15b1ff949167fc92438eba487a920d21d084948fe8578758a47b12c4266523b87de40dc26552398d3a167288cc5f50bde1b1c88c5237842e090c15650e5846e06c487252358e921d9a919c549219d48c685787fea45f1444916c1692457488c21252298ef22022913c4b1244b1f2c3ff52238ffe40445af5221819e12c484350a9819e42a290fc511084948763b08808a43718d446c521980261d1c3be41d5846e075290bc0cb0025485603090fb806e43ea909c7f11005484642584d2a41f107c27d520d8eba0222905c4b10f99482640c8460a40f454423047af80921ebc81a520589760662901c7e3077548062dd862ea3ff1de43fe490b807a2d7c48583bca3fb06244b150b7817a42da8fdc6d90be547e6096810ea3ef115408751f586f609928f9c207054d47c63b08076a3df29ac8f6c18d016947ae3f183bca3d312e425b8542a3cf012c2089166a3cb12e420643bf809214cc1df51e380ca028a8f0c15b01b647728efc46f07b1477601e83bb133201d28edc4af095a00f41e880750232476a4ccc4411331476e1dd83bd07a20f4c222851b2049459e1f39166a32f11548cb51d9888e431c25591a4a3af16bc11651d1a3a20eea8eac44723a743bc8e8c821218d473e370851309a5473680891c8a3970c2435451c984be405a8e3c2f904ed47160988447008e43bc3f387eb0f0e1d848e0d1c101e546be0238061235d470e1f288bca383001c03a51bf80d643761d890dca37b033c8b751bb82aa13fc8dcc6d107221c3a8dbc399055546c602d91b0a36b0e3c0ab51b384be40b483851b1808e46be897875b235b1f8c877c04721dd46ae12480988f3b1e740d3514d82e6141c8a651a9897e12f42a151a7819e12c4079878b0ff9150e2a185530cd12b3e05e8acea34b40dc1f751a3a18e45048d0c7791049467e838900b202d4676067915ea33707f42a881bca33300e402d912f0eb240448a2519787c20f1a854c3a900ca05a400990a8a32b01cc160820703bd464e0fe85230379464625487caa31f12c48b78507201e41fa535c0b514d640fa8c6c78b1049462e138827305fd46260c6818f05fd29ae1c98a6aa18f141c863518781b6055a8c2c75b230728447fc51818a0e45fe25584e2a2fb0f1c1e4853f219145ee2ac83d2a2f304b40d3517785fe1ac42d251758262450a8b9c2070b4945c61728194a2df05b425a814494af295c3a250fba1f644ba8b6c5b5045945ae033806905fd275e0c389d6946307bc518886aa2d3103c8b3c455078d45963e8881908c2218425684cca2c705a45af5161896205a40a289b7936e069a8afc4b102d242b40a2515d935e40aa8adc62f0ae618ca8acc137026a0bfa8abc32d0b5e08ec8aac2312032022a8a9c13322a31f4440c5125876244928a7c165014545368a0914b834e25cc3ba5149a02245028a3c06f05fd45160b480a2a287033c079514182e6028a89fc6470bdd44f6232843ea27701940b491398146404c04351378b5218042ec51358b7640ae041902aa26704c4569513180b601d288fd11f010d44be0988074917b106445e512d8a0a132a895c32f0666287a894c5690b3d449e209824f009a0272892c5bb14e5448e3e9904087bb15b41ee50f9874e43e2890c17b014d447e3e983bca23b1dc45088088a23716fc88cc5bd0cd1445e1e9911584aa156431651138db2132a838c5b5036241c2888c76d0ff9443e29383bca21b1f34414510b875e103c20651098b6a1f32883c20700ed2b168088ac4926f014c49b4555881e15525fec5bb0832)))) (q (q (ReplayFast.packedGroup 6 0x20ec29d518380d621a28a4d14123061dc2870c25523e542860d88748a0b315649974ff7a2921ffa559c441155f103c1f08aab8a920f12553c40f21c128fe911921e943b142c21249fb80b605cc28384ab26c526ce025809c8c6347c43f5462b8c620ffc315493ba70e428496a48f588260272468c0db02a122161d8806f20b1189e38988ab07160daa311c6230c4e1032353c67d1fed0de60f8860110c9065e337810186261aa205fc6a7110900a601480bf032e2abc08083791565040601480bf02020c7c1c583a5005202fc080829b11a104060148197155e02fc51f87330e5e04021bcc7190e2e04065538595155500a6080802913660de451f829511a10de649d837306f223d249dc029136628744fd835d12752876181839f0fba146401489b3010601fc49d8363155e19e447480e702c500a611a840b07f200a42f786470201274e1cf8673239500a611a807f0052005c9c8938f03ce078c08088d112760a1c1a489d3043e28729c8c237047239329c7c07f1f0208ec70b538d8cda1aa29c5c1ed04194e2633c88e891eb287447a8ab2a70f19cc16153859c9a08e470b5383872a1c4a8e5ca4323954b1e9638ff8a443011491053818d7e1bfa8c2c03700b6461403b537f86321a3c0ed82d8a6fb149c88f53418efe4d02841d0f31ff1232e3c185da8447088c112908290af233c46580328c27184c42b84e0a6c74d8c271537b8ef220c29bcc16102154dde108856d20a14dd6035803284330b2410c81dea6e7056c824536f809a4dba9b8c4050c654dbe125809ca6d7187c324535f80c24d7a9b3c41b00d6220c1ec816508ba138a9adc2f904394d263be87518cfa1d42149c2931f11422603588072692216c1f6860c9afb105c8444ac580b62b143ff4963a39a1ffa425c26f0f3b02f494546ad9096133a149d3671c5a258c7dc82930c6a09143ce816102be3bc479a88d90a22033c258880110121e3c3cf935b0d5a45bc74d81651f7e02f4441841f1f624dac1d491091f891e766be804b1de204c43ce8ad3092e1444577479d8f3a487a6becd7d01294db62028032a6cf3ee431a9365a6ca109a91fcfb11f8a2cd6137928a92c73ee431a8963166a35f6213879d817a3a6c3ff880320221bec3ce4b359f724914716406380c605bc051496392c63ee459885151f8d2c9691f807492c73ee431a8645164a2cd474d479d80b62d7c8a0845902ca05a43ce8fbf1de2258c79a4b358a0210ac3ff901115963f12592c5011f7218d49b38517083e3ee42808635085620243cf880710b6200440e86451f8e35e46be936d164a05940c48f35096206ac38e84ce964b02d405c806700d20a3413582ff164a1ac43918b34a6db3f1459b92ed017209542da8610a52b09bc94a479d80b611643ce536b84de2b3c151936982ca0e640d55367817a10ac7169365a30620024f3c01513cd4d8e418877901454d8602d935f884e487403b479d9de205a49af4293a6c238b47dc8635040e0a7c14482930f3a3a6c14e82171f8e3d9c28a803b0852016c3ff880320221bec5af807302d204c40ce8f351de2056c57453619f7218d410b8fc71ece4d645088515100210a23cec79d1c5a4d849458fb0a6c3109c90e8a208f3b4d8400a804b207e02cc778841f02ca04c47df807b0a161e729b0c099012a0fc481f80b900b20594213880110061e3c37d845900ee3bc4001815b0eae3cd29afc15b1e694d762588169028d4d6e0af81611e6a3bc40b492aca6b301049abc23701114d561ba8264a6a70b440ef535180d622f29a7c15d23f94d362da9306a697107c05a53498836201c3ff885b0ff61394270816508ba02ec1ef82550ab2184a9a3c5030851494e1fa925292af10841378956a68b05c45af53438c7210a24cec083097e0cec4ce50db8b5216cc86d534191161bfa99fc54b0826093c867511780ca40443f6911701490b4e0f181e103720b4c3345035809240d43f4874d118a14cc0d882390b5e40c42d685dd05824cf619686d906d94cee209825101354ce63c185d8a66f00f41dd533580860eea999c7ed202201941e880a308ba4b12998d26310c94cbe03083d2a65b0eec995c82109954ca62a585eca64f133c861d0c3104911c625d8471264b038c21f52bfa57e0232434c3b107c221a2991c8d5010d4c86196825504654c7e035931d876221a298dcff505fe4c661d182a4a62f4afc0455315a3ea08c2506c3e314194c4e08e886087bb01bc1ee514780da451a988c411078d4c3e01f8a26a61b0e5c0ac530b864a04e2984c18902b14c1e378860ca60b016c87d43cd809e0f32981c05b2483490403a530180c201d297fc21703c14bf610690b3a1661aaa3e0c7c1010d29ce1d88a72a5f7016c5af876f25c5287e28d8a1ea5f3487403d52f780d6106c1ec509d8832427297ac6ab105e21ca4cec99d02ad4bce028810f005a0792978c17b16bd4bbe34486eaa5db13bc975c3970e254ba602d923f00ed4b9e03588dca5cb00f454592e3807a01d2970c043011142e615c82bf2171349e01e803b1a4d4b7e5088801084d447e021911ea5bb016c05052db80ca02a296cc04707754b5e5cb8b950b9e2e6a96ac673239513b602184ed07754b4e350869f0c514b4602d8076a59f01b41ed52cd80a20422965d1210eab40343aa52c98b521f2a963c05b0055139e0b2845d09cd) (ReplayFast.packedGroup 6 0x32c40ac436d84960b440b0836c8157056c06d804d04960b449b7809502120fd409b924701564fca8ecc3a723b1463e08681090882032c8c753f381b6013404083f307ea00cc92381b713ad4fc6139818f154141fe2558507088e41fa9f7c4b111b24fb696487fea7d7092c49141e9842207a29f4c8d927cf400c3ff53e581be05629f1c5af26354f8609684a2a0a315ac828478d826246f4067878ca7bf23142ee53dd82da12d42714793896a1e4c8de47d5866a1f543be53db81b6056c08553d981b6057496653d784962ea29eac447218d235625d88d4a7a7153c33452b591064ad494553d1a68e4f3e80f8800829f0e3c0a78194a79b056c46842df8b760b7a9e5c26b01720e2415447bf80321efa9e4c059220e279a8f6c06723d94f1e8ea8f74a78b062455093c3804205629e0c3f5080e17c29dfc06914d54ef613580b8a41b1a84351806b07bd1f4e10d82ac88db1f4c877418da41a109a095c4ef09ea128206cc067031a11b406c813502554eee35083dea2db06c48b653b187e24ec298dc4b50f950a260f09291053e0a2481f50fd895643f293cc13108b2001c07852398c8e4ca291bc2151751440e25884ab1e8943ae25a816d028d40c615c82bb06d9406615f82bb02ad372e09181212599370605a818314d536d620f8189016a0a0405d40b3816608d4021808914222004123921f1a9532c601080b49957036c0ae805105a204424e1c4bf22050d2e9cd83ba82930fd420385f2816702cc9228d4a816743ac05981491956270c651834b21d60ad415885270a9640c4658434b81b6057432382b124a617b40ab834b1b82049c6da8b029b8302140604db5846e32c26cdd2a3010d347623386689a2b007401881de8167191c0594ba98592078246ac0db02b10b761f883ff0be50b6e351812905fd0abe350923881670b6c09380b2828718ec9af41278a9648dc10b85ed06aa0782059c2af05b6049c1d381431b96016405982552031050e15782db0286049e13784210b764b4c94a862f054e02e409383971fe90b6e16d82dd0a96085c2f681e10f530d5415242df8ad249e216ec2db05ba0b7c1d38dcb00b202ec20d93bd00c2366a16fc2dd0287059415b82b30086021c3b5876314221d34807880102864eec6da8d1d031228746e042dd85b60e9c21085bb24f24b4c317856b05ba235455042dd855e05941cb82dd03064c6a16ec2b70566010c04387631422403c4008143243e345216dc25504d609bc1458287203206fc2a585ed03c209ec1b0834b05b60b7c16e82b3176a2eec5c08ba9041a1c9c3d4839ea77b010c9de5019808640649dec0870ed61d349ddd2451a5608dc9d7501985660ad469a823720324a6a9dcc3a30559406680c822a91430ef44508a1ca06308dc81853b78a4e1b642f653b585a2078296fc63b25be4a6a872c04121c94936187924ca2fb0f9c8be46278c96189a848c039212124ee184893aa71b1cac9c653b38cde1aaa94cc039253148de3239236a4f309bc93c50bd848642f228ec3ad0a39035e15b80d68ef70adc3bd4747856e1d1a820c04720814e061bf9380a2cf014c8b3528f86124a3a946c37f251944f625b913c959f1084567519780a6465a516ca2d07794c460279310879b10441e645418b821502665c0f519954ec61ff85f0a75f0acc15a82318b6a08c29d6c427275722841de53a18242066289fc527227d4e7e3a685ac8c130e9c255929b0a0e05cc3b190110ff61f2c053860909c94d4e2da9234a53f1d8c3fd84e4a46b12ac1d387fd0eda4a6a8aac60309c9068e0d184e4a24704dc94f48d580b2372a0a4d29b11aa0adc15981489b970adc15a80431b9523c6478862881eb36d49d08c9701ea35fc875c043074e0adc15a805b1b971d143b1929a9387010c15b82b1120a111c4e1492380a24d4a3d0c0432246241207ac7a12742325c15b82b121d634d44918cf9007e24143b3878501ea11045538dcaa1d71e849d08237192d248e9d08c9700b600dc15b892302ba4e7a491c2d1056e0ad41588087124648d26e5c23b1b891e869d08c9721d620043d08dc51b96357e31e850f08511e869d08c9705660ad43d085a722a91e869d88d5f2742325c3d093ab0ec64ebc9d653b18c8e357a9d7d3a1192e0adc15a840f1afe0e9c021805b0e894eb63b587a30bde149c9d690bd1a694eb615a82b10082075a9d5d3a112c2325a4e1c9c30ecd4ea61d388c0a74f0e9c15b82b500b600f4213874f10114e8e22383bea74336d43d093a3000200e467c93a1114e00f46bf53a5882221029d1c05b274633e409890910f0e1d7c03a512f8e8a1d6489748a7809e229a9d1c7a1056e0ad402593a1114e35fc1d3874510cd4e8615b815b273f457c68e5091856e0ac43d9c13101e11e8615b82b3056a0ac411a8d5f00b64e7c64b8241049234d46e2803b0b5a1ecc3d0874903ae0e9c1d485271afe42446cd539f846a0adc15982b5006e02243b587630e9a1d141f58230a73b0184971539b9142108a9ccc4ab25811f4e3e9904a8b8f171c3e55397882e10329cad08110014e4e07c8032a72311ac1f2909ca71f01ac8e1538780b645029b1c4ab099d262e1d9898aa67325cc80d51fb899e169c8fd5223849e17ca8f9c0bd252947c63f2880308491e2e48787610f1647024b3c3e712cd472e0ad91fc90774ce4213453b8fea)) (q (ReplayFast.packedGroup 6 0x5084a3a82550b5e429c1168f59001206bc87d940b1dc15086055804301121d9c37d94611f36008c02c874b10de251c87d85271eb2081ca108ee0a8eb1084055808528e7032481f54719e024c6c761546f8b520e12a05c0510e96502c4a3546d8dc22472075c0eb00e951ae021886f00ea04c4769546993ae28d2991d32322dd519e1da81b90065519615c810ea8c716cc25987caa2031a1c2ab50f79002200c87b9100a8c34914055545f862e0bfaa2eca231439516e035841b07b64ad694582012569516600491d6a817081ca0554578d62168aa25c45705ae043a954d44b25524ab2a2ac5a90c1d505e31c9416a8a7110499b5451a1de2084a25544f88ba05948bf52278b6a489aa26c4a92101512e2589449888e1332a23d0fd0ffd5116165832a90ab1f3442a543ba37e391a9cac061272950c64d788f0a72b00f49ca807691bb106c46e54278d620bfa9cac17907a6509c9ce50db8b62436a8c7c4ab272a287237bc3a721010db69cd90ee86971a7425240ab86961bdc7cd80ab1eb214cc01e85af047221343708f9e81570db47cc91d51dc2463c7928d511a9a02aa8c7d1d51dc205b4283804d007a0584a1882d1231e1fac096876128750db620f91c51dc2472c792803d28621f843f387eb201e40dc3b0836c909b0ef442685dca88716a48045441a71e3db2a1fc321027150f6782938f1ded50ee03a81a7000e50343cd5439825a04321c2c3a70fda476c3e5436d896204ec125816105a250d49b7844107ea133426885010db20db41b7832d070a051c19e81650da213f2966c16105a24fac01692cca86f16a43e65025888a110c812543585a20584026810d022204b4016807b040e4faaa18c3bd0776461e2938441230d4256877904fa09e43c27d4c3e526cd3c461c5871299bb01d403b812d040e4bca37bc34b1c39037622780dc86970d2c37b8fa919ba3c4484a54298c7216a42999331847228b284ac3a7212a20043ff87e30f6e3d6c87e8f5e9e230e9c90f88010fc61edc99b8f5f088e18e49f78ecd23963c4266ec6f71f52337401e83a7212a20043ff87e3266e0ef4220852726624af48c390fd1dc54cc695e91871dcd425650e84270c723e8a66ed21f037e4cc495e91bf19ba472c3ff83a728363c8c6828d092129337666c8cdd212a3b7a998d429237e3e527d4c6f71f524e3c2fb9431266220043f187b728523d5aa18c5f7037e487c1d38801285250ac7c85429807a20043f183bd10061bec3ff87ed00c24cbc9ce925900ed4cc62128a1d0a2a3e92958c2550c553ea69c88fa90ded42561d3942e9f5317dc2888425257a200426a83a721023ea476f84b123963c8a7d4c5af007a20043f183bd266e200c37d87ff0fda1ec4a148179265e4e742e8811910c242549984d59a1de111c95887e6908b119433446f78dee35647c9806b286201ac4228fa69ab31bdc7d38d59084e18ec7d44d5990021ffc40187ed0df635626aec16d096a13926acc7e31f4e35746ac9433874e476c8845431943a43747d04845874e1ffc86e90fd1f411bdea198f5d286a50c403085f7007a35746ac8801100e1ffc40187e3106a1fb437d9337077a05e4997939d00ee14d4296842d023221ac0f78133107e2114423906b1f52214c40b87d110e214541cd86db08c21bdc3558740a86750cca1ad38f1f2550ce2fb81bf220250c621285151f514406030803d10021ffc40187e30fda1bec99b83bd265e440403b40dd81ba44f2a17c8010ffe200c3f187ed0df650b68ed9080a85712ac8405429807a20043f183bd266e200c37d87ff0fda4d7c9ce8179265e509e0978861212a21aaa12c17509c9504e22092f2a8130134a09540780d611ac1ef54018b52176a9fec7cd098e176a8c3c04d049605841688a31822200b40f340eb81d61d1237ac15b230d0d2e6398e21069638243db87e5100650221a5c03d1c420e9c37a841b083e108470d8e1f1c4601842858a1d0c7216a41a587ff10064c6c22086fb1bf211646558de68deb06fc01e8c7118da388406483a71462388c31c85a9084e200440387ff10061f8c42d87ed0df64cdc1de84410a4e14a49fe805900d201ac971807708b2386c09682071bce4cbc37a92f30c220b3412a940112d14ff6213880710b631c4636903f04aa183c30885590dea237470d46f5807a109c40087e3077a4cdc33d88030df61ffc3f6935f02f24e742ae842d023204cc10687a520ea1bd44314a31819202dc6378e210b5e501c00a802300b2019c0358e1b146225a413981e9281200f440088030fc61bec1de84590a4e4ff46f35407816e02d451891c31c3528c62fb81bf280e00f41d3935f084e20043ff87e30fda50041de932f060228c2a11d38f1c194b9e20d92e6a84301449fe49e1a0d627827fdcffb10ca41ac41b51f9834e032c8fc47af8f5e429aa0fc4b5221a4f72a0ec35d03c9506e25892c8a38f0bd48e354198fd223142ef54178a664fe2a0ac2b9057a0792a09c24b281d50460018756a81f058404a540d8f1e1d5aa05c52727f9502621394078c7a3892a02c9af0c5d500e1968232a80331bc4eb8df92636462470f53ff82ba055a9fec2d103c94fee09082fe829f048c0a750a78b5e08e485353f98b5228b29fbc44107714fd61c68276a0d3059483453f3805a077a906c41b241943c601e8131019e43c2658c41f0312) (q (ReplayFast.packedGroup 6 0x294103901ca8ff133c19686d906d551f602180871422200411b8e7d1d0a143c212547180863ab45108077143a3a9402c90dd1d654abe25a817b255d51be0b991e2a5631564958546b871618baa32c41d222d3dce1348f72a8c30afca32545f8086490c0444ffd82ba3ff2a2cc6a10d3a168aa1ec043291d502e15c82bd03bd45de20f818901693dce13682fe9a5743e47694a6fa02e180495b49479fea0a9a44dc3a3055521de7fa91768e97095431745c78572517a0cfc089142220043b19011293e2d7c0cf84248a5f010c0988905223e1d9c29386fb0f0a01eca05927886635284400432f9ee6171c11d832f042e0cc443b889b146a14bc3a590fb00b201845508fce8e97010c0448331042e226c3a5852728fa28d4a4c8ef68a5f171c11d832f1ee60cc410b8877113628d41d3804301121d8c2d487670fca1bec3b5874d275e40242978fca9137010c044876b0e9a1d2c29383a704aa09bc537889b1e0a51f48eb80511f9e06bc4a381e294df0954044876b0e9a516487d49478502220a44dc5a901121d8ca4c90091e0121de2e38f7304760cbc19882170e96149c20f8877017608fc4f348778b8e08ec1978f7304de095410b804301121d9c3f287850df61dac3a687630e96149c11f949903c2475c16082b524f23c148df852f1ded0cc602180890e96149c19882170ece1e1437d876b10b61d8c02183a7047e5264a6693c903c20ae416092791e0e21dca3e943c90ef33b478085af28e218dc4eb934d0ab229ba198c217008602243b387850df61d2c293887704de4144198487780861d2c29380890ec61d9c37d8785074e062410b823f2932078416092791d86506c782452f8fda4cbc34c946e866308fca4c94cd03c20ae4160918924f233b2197c5c71ee608ec198886f1a6234bc6958d2d008602243b387e50df61d8c2768441065e28d47b6806128d601d4096852f1eea51bc20f80d91ef202ec3228021002a01a408782cb85aa0b2ca30452f9ee6010c11d808910de171c198832f146a3db43b183a7288651f2197c86f1ee608ec2e3832f1eea16bc02180890ec614a61d39008865f05944378d2f1a56010c04487670df61d8c807876b0e9a062478b91bf1eda01845108075096204bc0a38145065e0034a408876866321bc6978d2b008602243b386fb0ed61d343a585290a5e13b412a85af045e475c00481b3128e01d4099812f041a21dc3d2833111355186a0282fea4b708fc4915237847651827b9c5c7008608eca308089142251f4400925b1abe51fc1378421292a3dcc05d805921f63bfa7b9c5c704761d2c293804328c20224a3e925b142220046af8a1d10de3dcc10b947f04de191482882af047e078491b82b923123f5aa4ac23b0e96149c437804328c20224a3e925b142220046af8f73042e5262a40c1ed23ad51fe0218089142220046af946128fa3f72a02c70b01ba5012828c06920a1496e11d85c7271e010c0448a11100228746af9461237e3fba44dc44310c5171e2e380850182010c1d3949500b621bc11d89610e9613b43b385270df601dc103947f113643eca40949924b552063b187ed2022527c2fb85a929024cbc3e58a4b0c02131ca4e489b8b8e021406094950476226ca3fc04300b625843b386fb00ee081c3a5852710de34ac697947f293652aaa50c7e3221d5256a4a821704761d2c29394a11d42018487d94991cb5528611d949511370f94a5045c780860e9c11d874b12c213b40c685c71135535e6af8ea8a9ab1bb450087230e522cfaa69c3f712ad53462548158a99f081c15154cd847e48daa65c52729314bf618992fca993515442d880724c1348e299884c9a3f347c69182fea8031b84a0054c58ad2470c20c909d2252168c233854f0d6226bca6254c7847e0a92a62c8f1228d530e2d4948ea98322044b054bf8fce1e1c07b54bd8aae1682a5dc9e721b952e629387bea96f197c37554b58b5218dc2eb54b3819e1d12592c05b164952c634f862aa95f12ac26553eda7da4982a56c02d00360442950c75b0ee24a82a55c645225251f47b654a985720aec1b2525b80863bdc92d8960a83314cca0c87b6a94f437472c54a588da396a894c3e52251500631b9400a7f314cc9fc547f808625844378d2b1a5e51fc7bc53f98c6e4fe2a51c63d1665528611f8b06a93f258450b9130a93b25843b588c520a9526ea3f8960a93308fc9da549784aa292aa3fc05b0ec61d9c80886fb01460294a3f8074a92b21bc73e54938b5218e42ed54918b5218e42ec548f84be21f643e8088a91b270c0ac548b8c72110494ed29d084d171e3b184c30b8d522626387caa90f153c34581e0a90b110490154838b4a168c28f8556a903016c3b386fb0ec640446c28d891f9e028c525947f822e0e041308876a8fb010c92d547b826e115c253547980d60f62a3bc6e113ed47e68b7816d23f151d634b86990c194f6616893d88a3b06d428e42d78d5e0b5c22b8692a827010c1de93350a4e504aa30c63903194d8e2839362a78b12ec9e2540b840e0b040f040aba8c23e6c055823b28c2502c7cd80ab00860e9c0448763271e46fc7ce94431f31502ea308f9b015608ec05594611f36502c7ce804301121d9c3f286fb074e3e3c3b192c90fda352c6a791daa8430594956540ba8c23e6c055823b28c23e6c055804301121dac3b3874d0df6) (ReplayFast.packedGroup 6 0x4f0e0d890a70b5a095419693c3017506360c68ecf242a382a0c6d49d00c205040c68de9026201d4a72c6fb100650969388e30831b527490a8237031a18ec77a53b980c24854714863923fb116490e8426a35738c43788e2a93ef1e4c0a08431017a1ee43a348c1882646aa3a3c0bd0e8e104c124809b0132006400a815f1182018402483a913ee33a42da84b10c8e1f343e587ef0fc205e41de83bb08ba149c220926f0caa486a4fbc0490262033c0d887450eb21e043f0807901e2073c1de48c19d86345c8ea8f45083e47b432393cb14d61f3e7fa93b88e8f3c0c84a91d51e8e3f7c379c15f0fed10c60a087932696230471f82470c8e01241d485b5086212c43e587e110360ef429385ed13ee390a218c1b10b6a091c0308647191232140738049075217dc6ff80db02ba47f471e8507095643f488487cf0fc21fbc4148749077a4cbc0bc811b0862035c29385350a5a15742f692530ff21be428b86271c864ffc379839d068a309237cc4310e8e20443be84610df2141c25594249183039ca72860581660184073804907523fe43b18767223e23043f687fb0df61f9429a852d08864cbc0bc807500ee1a6430254e580c201241d48dad1b623fe488f88c10ec61d9c29a852d08861fb43fd86fb0fca4cbc0bc807500ee18161c291db0c0a04bc0e285b3204a1d1432785070ef652fe0b684e4a69705043c980610f224d2c8e28deca697091c059929b223e48543b187670ed2149c67586470fda1bec3f290370bda476c78389f78db227da839c447297e43ba068c76b0ec61e8c3a281d301a2033483947919c7e43ec78141418f260ea47dc80610076050405e84130492026c04c81b1002a012c776815f1e62033c25887490f2246f40a28fb702ca4d2a0a0c0611c5253947fc876b0eda1d341d485b5046e4394a5087fd01960cb40a084a927fe3cc2a75c18911a95396714803b00c20ea477681311ff21dac3b187670eda1d3437d878500e6295c06580cf1e6216d411b90fd29421ff47db832d09524c22a6fc23722d91e4e3c994e529be0cbca558e0ea9d3036c9ff54dfa9be5392a73c4b128ed53963c98f63295600ec714823d01121dac46294e3a8023ef2a55c0bd0f73012c67b47938f721e4aa52c6e129691ee62d494df1da604c401e832f1c1e02f49e3841f088e42548778f170fd21f9c25d8cb103121d343c3832d017203cc12a800d04651e4e2d483a91ec63bb403094a5017a52ac0d882450f264884798815f012a1fdc00a8fb7207e12ac12a87b88f270fc420f809b1f6e057c3c98f30a94b3bb409880611ec601142d483a91c5208f482587630ece4b2437d8785095201cc52b80cb001a033c798915702b20624a5254e186260832a6fc5330f6e1fa43f087af047223143f69137265d537687e881b26c5536e0ad907890631db441854d9847208ec70554bd9346073c4da54ab84723d8aa52c87f1f6d52860d88230a93f2414508880108524d1c28a8fc2a773091c9dc549da93a37a40228e0aa93b010401f8ecea81f1e0ca484cf7848a503a679ccf719e60bfa8f6c41f23d9526e31e8e4ea82f0124a0b5429809250a2a4ac63b0c723932631cc6318c20bfa6e4c78f105213926e3cdc71b920bfaa38c6a3094150e611b8f74a5471a7435086510cb252f27b8c23b1ee1248611d8920a30b073c40750f79fc64f5478350e1a5460222236c2d100a211b286dc05b08b143069028156994f0d740874a31842a083c17f491782d2245c3ab446d877a0eec29384411461098e1a18158824f090c09341fb83f607fc17f413d827a43dc8709438827b098c87b813d2949098e87b826321ee50e4059813d065e010c0448a11100211b47318ca7143a143c9388e5d2182436c73050f7a1f243da093c647024d2c1e1738b06a1ef43dca1c813d24e633ac0598043230943de09e92451cb5436e9c88e58a183109402188010ffe200c50887e30df6430487b83bd07760e1433d844321b550f624c85a4a87304f487c9413865e49cc78153958b3e123c2ce4b0785ca09f209ec13d160e50e4870c0850182091c02189610ece1bec3b190110c8e438290dc2470bda1ba488c4b07a87204f43238043010a02243b386fb0fca0ef429380c1160e517c7508a21040e091c2f68ae506b60ab2583c08501820f941238b0694730f942888517166110be2938a3885c316d4a1e413d827a50e490d82170086527c4b0812d0ece1f94168941284c7010c0cf413da43650e404280c101ce0cbc021949f12c204b43b1876709da404437d844125a2081c0cf8dad027a292c12a82ab054e0d5c1a8810c827b13b402189610ece1f941de867b293e1bec96883110ec6404402d832f074e18d4322818d1fca3ddc6d88209038a14b452580a30e8a098c08b842f05c21df406b8853027a16cc3e5521ba8720cbc7568043011a2844400921b0ece1f9437d87630fda3ab402183bb077a149ca388a1d040e525475b9129272a3a92a4ad2711d7149be929926ea91f05a43ab4f71846e3dc29cdc54b29314a869cd83bca30b447c043918514220734950547d8a4e081ca4c5439a872085c9be9498a8730214060832f28fa49cc4908647046a010c1d3911f010e23048c285270ece110410385ed0df60ab4898835b06aa50e28f5c801039a47aaa40c58f0bd9438696890e11495407602d92d1084e))))) (q (q (q (ReplayFast.packedGroup 6 0x43f43a28179095a12c408d877b241117e61d48e3f1b5a36c49dc4385807a01841d4921f10021ffc40187e30fda1bec99b83bd265e4e7403b84450d3204cc1c2925d24d514ee263949286db323c649838481a34cbc34c8384819b085ca05407986da01e406680bd01a214ec0308dc90bf200ec90f88010ffe200c3f687fb0df64cbc0bc80750d322d9e2ae8133025e0ea40d89109002612c415b86f88bf33b3c8738ed68a7701e41b6803d257a14ec2fc842726be20043ff88030f621f8c3f686fb077a4cbc0e686990b6a4ebc1c245f980f20db495e853b007a018490f88010ffe200c3d887e30fda1bec1de932f00ee17e430081c5039a08b229dccd319aa487c2da88010ffe2d9c40140d1819a01e41b680bd16d2034431c85a9075201842138801100e1ffc401885b0fda1fec37d9475265e05e42ae855b0a7600ec9af8075041604bc122904519be4fbc37c90a08a7719ac2d483a91d9e334c8229109046a12b429d4b698c7227da068c0d10c7216a4213942910021ffc4018cd319aa2d9e3f186fb0709034631c80d093ef01848fe436d86da033405e93a5200201e41d489f71de233d4678920e93ef01e41b680cd017a4e9485b81bf075216a431c926110021ffc40187ed0df64cbc0bc855d13ee4fbc0af8ebe93ef1f8c03083a9007a4cdc971935f026604bc10687a520a6407c430436d9b9201e2068c51106d901e603c80cd01a233b476989f70f2702f435c40d180f2033405e80d102821ae6122904481a301e41db86b90f2603423a3c24520691ae603c83b70262033405e84130492191c04c80150d7227dc35082fd05d6194432d869f0272116c2238b6716d617fc5b446b9a78e42548bb8f16831b11041f39310828305047b140d180f203347bb8db30e8d01e603c80d10a4e033405e93a520023bb4781803d077a1fa446294a51e0d01e610b80cd017a4e941209001009a00e409880791f72063484a91d505823d1c7ef81df004645da03cc0d10a4e033405e93a5216e0ea403c8fbd294a212496484b101ef057c7984079826200e403080d10a4e033485b81bf077a1fa43f087e70fd623143f687870ec24cbc03c855d02be41cc182820d0f4e424c161867f0cf203cca5a80cf1e9503460668241009a085ca0580bd20020ea44f380f71e0e33b478186e129ba034478040f7819a085c026824113ce0784160940b019a02f49d29001007204c407b818da0e63ee207bc0cd017a4e941d480f71ae23ef437094dd01a23eda07bc131007241ca068d4cd23dd033635c80d11bda03348d78e28819b1ae406880cd190e322c0c68e3f1bda0f9c2a882171c8601541e584410b6a00e409883a90dc2144ca6e84d3247638f440f84b10f0a03dc6ff4c5989fa11d427f4791831202ea07bc0551172110407b82c118b1034606886b900c20cbc3c880b30b6a485467583a927734a6c3b1876726971fb43e586fb0fca476a866c6370dc241526dac21700aa0f2c22080f7058208fc0f04c5983c207940118db481a300dc06686b9242a33b47768ce9031a3c0c11d80890ed623140684a17806e01d450b904a8d73433462c86b898bb50bc9304c5987524af462c8c5d241f487c2da88010ffe200c3e587e324d147be20f91eea3d712ec0c4920ea19b49cc35c4de381c644f235cd245019a1ae46f18e2d277237a26f1c6b9042e154402a9415075202041f383cb089a114c6e48c5f1be237d42d48639084e4fbc3c188011bc608d480f89e70f7e37bca3382d303120ceca464dc980c2372235cc061042e090c2a5864703c20abc15c818d1bd2539422c453b8c7252442ed86b90cea14ea0c6c2431191050e2a883e70b4903360668143031a3b4c90a8e0e831b49cc6f2806108b21bec40192711c2d050e06683b7269606340668143285201846f884590df6200c3cbd2711c99050e3cb8049257a37d493891eb02851e5e32380490f2e37d428a863b24e2050c40087ff1a62081c3f187ed0d621abc1de932f05b2149c0e78559182e12542cf4d3180c220043ff88030fc61fb437d83bd265e01dc2938559040e16723cbc06108b21d6c3ac86fb0f621fb4401932f0f2e109a0c6d273019b063406690cd1c1e3b4c6988f77120a1dac462892128023dea698cd2d1a6253b2866c061248a37946e4c1310072499c03a48c9a19a2aaa066c18d119203323c1d2710f06500252bc3e70b3d232646482370472295a464d2451192295e030926708b2317c6f88c5b29d92326922806124c22004401866b0df61164a008df48f2f18048b640cd831a03346458c8729da38fc11c8c87191653b471f8e4328021b84424884f207a40dca3b9363095212c471e949d1bfd1dfe87e881a8b6302ec14380b4830305b48de84b51b9103360c680cd19da33a47fc876b118a53b4781823d01a3500478340cd831a018409880cd048e0f9c55586470a9208dc220803b011a1d9c37d878500e603dc10381cf0b4a124c5ab40cd924200ec04687670f0a0ea4030876302621bec0398a57019a033c006820b041242443b4903712e61dac3a6809f119236c47f38513034e06b41cd877f0f2e060443f9363218e518c2d886df01da0342464c3a90b524b2425488c90c6e3d2c804949d1fc523262d4891d1192073c26380f6a9df006489e54ed881e15243238aab089a486a555c40f07ce2aaaa4ec41f0312) (ReplayFast.packedGroup 6 0x106c1f183db0ab251e41d8808100a6249c90686390b524d0c40088070cd6216ca2a860d04aa1bb451a81290ada159402986390b52465c22a8b6708ce0fd41fb85270a9a15cc2bc85d7292219a436c82350dae0a940a7838f0b8e06540a681108a5301ac86e84dd06da33ac93085110ffe1fec403885b00d6106c31c88dd07ca1564a3c945508ba095451a81650a5245fc71545298ffe1fec20d83e528f2117431c880710b601ac46e855928aa095451a81650c1e20043f183a7266e11043a4852922fe3802307d17f191914a620d83e528f211bc03588dd0ada483441d813708360f94a3c846f00d623742b6920d10761ac428b84a686db0db403c852909ba38cc01b934f1e76021c3b4903729ce3f421b6c0790a5238cc26e860f00f20db47b6823d1ff21dac4628cd28c1f3f2c71985a9246a3eb2294c4dd0a5231e4307421580d6106c906820f042a324a678d00f2636003c8b74c7980a601ac20d83b10b520204434845507c238f41e5947907b6147c22e8cf11bfe036c01981fd18f133c6283816d283e4f74007940d1051337e06d833b27fd183e29484dd1c520e9c643806b083648342d490dd11ba0f9471e856d28f21174237860f1bfe20ec09b821b0d620e8ca22460f8c1e507a649d1890b6131e61b681bc90c7218c441452980d6437401b84dd0a52021c3b58769118a25cc20d83e100d60f6c22a80530796149c1d88081124e15b42ba94a50a2e106ca3c846f241a129c096813705fe09ac51a816519aa069a405c41b07c201ac1ed845500a60f2c28f83b10102036c8cd80328a5300dc26e85a90b8a105429480870ec61da463c90371e8a12c4a3b880a8a5300dc52385a90ec614a428b806b11ba15b4906841b07ca51e4237883b0d62119c2b280db07620204a3d8669097e103436993fe98f3403c63c90088a53369c2948d6c98f30e9c007916f1e61202e7f18fbd1e960e9c98d44dd9016137463c807919d6144431c88d9100219ac40e83e71c761b84a52940109a6149c22088b904723832405c06b18f221a44054863851e28d2405c80b09ba31e4035841b0c720f841ed855919d637bc285934721121bc46fa480b98f21374098806b08360f8c1ed85590a2218e49a1880710121e7c42d81a720d2515235ec8631016112a26ecc7900f2137477b806b10d201e477b806b08360f8c1ed85591e021af478344dd89ba31e403c8e3300d621a463c80791c66106c03583e307b6156471e86bd1c85209e0d3917f0ff61e6235ec4ab0b5218dc37894770c1a209c40d460f8a1a390a26ecc7909ba0f9c03c89050ece1e143b588c5007204c42d4860f1fa25294a368527047a36d47b6460f80f2324a26ecc79120a1d9c3c290910ed225cc37d87630ed6216c01c81310b5243ec03d91c124f2002c02f805d060a1f2c035841b07c60f6c2ac85a909ba183c12a8a3502ca130c0d344dd80d6106c1f183db0ab216a431b84c3035a069c0b283770176095430a869709ba1af49a04cd58a0e3f8a63ccc7900f2335466f8eeb1c4e2414508880124e23ed266fc32f257a37aa66accd519be37a4675c037246d337e31c85a919be109c403885b00d623748df85592356183266fc639237e527a66ac06b0c7216a41978427100e216c95e88dd237e15646f793071be9323e11c85d898f316a403c8c79047616a403c8c8f18f337b47148e3323b231e2647c079006e02243b588c5191e334ea008fd0992718dc7e84c8f806e02243b588c529c600dc0448769206e1dac46291bf280243da63cd1bf1c7920ee4eb82ff04d602ea37cc6f90bb91d26a0d87fe8df3149c5b3411b8a4e4fda03cc11b295601e20a0c0bd19ed046e0a09245023601e430280790282046c1b6921f0ffe1fb4997855d0d3205e440186fb0ff62004335806101ce0ea45b38527221220ec6478e13007606c425880750e9204cc09786f8907716d431c883b0bae1b8470b4b6b8aa22d9a41dc5b50c7208e441d4b6780a611541f383ca823701e408d814116d6491403080e718f22da4705803b243e20043ff88030fda1fec37d932f02f22d9c03a4b6ba48a38b493087ff100216a41d4941b1243407c6fd934f1c5517e6028823f042e0b442fc4385840e46da0a0c07902360e145b481410c0b103c86b43858b6a046c030807907520e14302892116d63ddc7fc876b0ec643943a687cb0196528425484b1065a4ffc7a34b6b806e16d41d48a470ed61d8c462874d0f9612a4a0084b100c20ea47bd94a121ca0cb406593ff1e95181608d8079070a05042da8061075238fc707803b036208e48b383f516d640f43e587450c0a52825b5c2391092500472146058962032c19693ff1bfd0e161c2860506da3ee2302c0370b6a0ea452387630f960db487e84b11f6e4d3c79845f9822200b449143859c520db610b85512931046e03c94ab0b6a01e408d836d0b8a034601e80610752487c1c288010ffe200c0d887e300261fb437d82b701a10db62da85f924e616d41d4921f10021ffc401866b0f9a1bec3f187ed265e1a642da9337098e0db4a49823918ca476a2fcc1bf007a0e1490f863910024d7c3f182070863532c1de411b8b6a0edc03c83a9023610c419785f91ff202cc30287630ece34bc9a544318862383a5b4c2172735046e11f85b5007a018407383a9042e248ca4c81af0a4e0ef43f087ed0f96)) (q (ReplayFast.packedGroup 6 0x249c03880590826088c90f88030df611648cb8ca484470bbc178804f00fe0ebc493807100b203445af916322820594933804f00fe0ebc493805908260aec15f8459232e33bc26e8cd081a3404443340ad857a0ae44f8407b806e1d8c3b38a1120221bec400901c80af007c05680d100ae0ebc04082bd057e01ec035803300aa088c4348d32844714441d78081057a0afc03d806b0066014c4348cef191a24143b587690e9a25cc80d8165146a095413794df044d05062208aaa80f7088c1d7808100a6249c02c8141057a0ae415f8455021e04b4933807500f600ec10389f118cd050602980371ff21d9c37d8075025a0502111c83b00c24914419405781a202b400f822300ae14bc4f48c7f21f233924f4c06124e620ce62d84590eb21bec3f68803106623a6213863d193d14be63b8ce1242a359a09fd24b0bd9015e1d88081057a0afc035803300ae43746b98cef191a04fc29782431b7d088e06880ad003e088c9228c8d237e20cc46ed213243d089e86e8dc284470aec1118d7318ee3fe4a7587691a1640dc25894771b05088e28882ef05da0b8c17882bb074e04fca75832f18c612c42d79225084904fe1978c8c81a302b400f82bb017a0344567929502ca005409f82230cc233dc677422391820bbc17682e305e233dc6688cf30b5e4f9c90f414185720afc8fb413f803e02f405686b905e20b8c0738139017a034494a805904de0aec09f8661057600e4098889715ba2b640a08d0b019e089c8974141857604c456e889705722b6c01c92e30eb61f8c96c80ed044e004a09fd2bd1ae5034605e8081057a0aec15f80d10cc2370c03c8d8f076201ac019804f009635cc95e8cee81a30bb417880d102ca06548df80bd027e01e468785b5028233941229045257a359a0a0c04b11824fa431c8d94827f0bbc17682e305e2347ca558d9d00c233ec22c875b0f1e4ab2068c0bd05de0bb417182f10576220c0688d1f1b3a370c1d48061083e02d400a88c11b8e16bc0a0813911ba33ec098845915ba1d6c09f87cc81a302f444180791b1e343c20f80b50172005402c88c11b2a18e4a55888305c60bc415d813911ba339401c8131019e2b8444b8add050604fc1118ad6815b007c05680d091bb220c17182f102722b5409888dc8ebb1d247fc40d181a252ac474883b248a1d72474c0d129560ea41e784ab143a491440087ff0f9a1fb42d788329077491463f40d185e20bb426a819501a202f45678883143a2004401878f0df620ec46eccfb00f2339241dc459237a018468740d181a2200450e40d185de0bb417182f114221e3c7fc8c63237a316a056c50b003e0b8c1788a1d1002200c4048a11103a1bec3cf80d102723fe441d8c5b08b2406c9b1806102ca1b640568c7e907702f441d84130492057c04d483b895623a441d88dc91d312ac17782ed05c60bc41d391d5210233ca46ecce11af204c444b90809077057c83c40d1803e28743ff87ed100212ac922875d01a220eca558c7f0752420241dc833017a056ca6d92a51af120ce63f8c9100f24cbc64c85590fb709bc21085bb0c8618b2068c01f248a1d7450e88030df61ffc3f688010fc60ae401e88a1266e149c22089e918fe01e4030932f193233742ac8c6712ae1edc2d380d08ebb28743ff8081057a0afc1d8806b0066014c0258c77074e0f949a890fd19310da628b849e815b0aec15c8883146a0a041458366803f0da466d80ad1aaa475469f801f18de24143a4c75d1439007e1d781310072007c15e82bf009e00cc02c80750df6200c50e4529a0221ffc2124369a48a1f6c6378749196902b60568d4500c214a4922921f18de200c37d84590e92336a056c36900d632d405687db8576491451f8c6f02ca05a49e68d06815b0da40358cb5015a140466d803902624c0a1b4c3b1003e249c1b48cdb257a21a469f436986d20bbc171804b00a2014c63780c91a4a087469f911f039e0f9457e4529996a487c40482bb057e14a2330c4bb196114a63bc8795122e478c683816509bb12ec0ac436985da0b8c1d280ad05760ae41b48b15162e2c641b984970912125456d8b1b163e0674926851715ee04ac590436985da0b8c1d280ad0a02198432b82bb0572031c06485170e9214a426e83692952094437544dd8122341c25882bb0572336c01c8131019e0d9c07886d90f0a207c26740ad85da0b8c1d288dd18de02b426e851115de1f6c5a0836310662c2c33086570dd608dc2a58d249067144405688dd15de13743ed8b4106c62c2c15c8b1d057a2ce40e88d2503ce014441d47db85722c7418182bb16460dcc577866105da1f6c41986e10e661c746ad8b3d1686190438747db8cf21aec3ee87db0a3209fc474833501ce04ec0b144dd89ba2c9a46ec0ad0cca195c28888dd02c24a94a0490791ab634942ab8d3f0a662ce246ec5111077336c05682e305e204e40988ade815b007c17182bd05e20aec15f85110192031c3a48cdb02724af40988d3f16c22d4c47f804f012200cc5aa80ad043e2d6a3a4c161009642e422a8d3f0156183e12888f48a5312ec0af901889bb14546b1443182160c6c088436d848e053e10b854b24720d840f0414d80f213741b6814d19d6053c31c88d9100219ac5b38527294a38ea0a7c6391c4e00f4a1484271c1a200410b87e30861053603590dd09ba0db4294851100d6) (q (ReplayFast.packedGroup 6 0x142e3c58ee91b86142c74980ab1366370c3c581611dd1142e6e1850b1f4a1e2c7748511243e20043ff878f2022245c79684bb248e0594915417782ee4a0a294c52923c535862dd841d221533ee3f192568a17142c7cb878b1dd236d47128d6119f63e326b0cdb51c4a3e7c2858f9709aa145c281878b1dd235946b08425007a20043ff8809103a1e3c3f1879f077611142218fab1e5a056c1f28bc49f571fec255816d200640649b14833a59220ca285cf9f0956142c7d58a1d1a8a2002285c50b100228747cf450b8a163e343f18db51c4a018401e83bd0a4e3e7c6b98e930156094420990ce8a170f9c2858e931f3e01946b9450b8fc636d4712878b1dd240c47cf850b00c210943ff88030fda1bec1e9855915ae3e3401e83bd19ba01dc29382070c82167a818cdb51c4a1e2c77481610f163ba495280ab20f23e3280cc6b702da43ac27281a703560dfc186839f0fba16dc3ec455d8cf615742ad83110a71370e7128db5a48a3e7a3c5cf9f0f164914712478b826200e47cf8db51f1a14446e1878aa017013c7fbcccf082210746d74dc7a81e4d0a6e1c5111b6a3e3401c813107c23e5c6dfc06124811e2e98884410f1536d695e8f9e9b5f0ebc8f2917c999f0fdc6674d9d84e62a824d9c41304a226ca6cac1ed20b50c6615c831905fd313e3938c4e9b1f0ff41ff86d6890719cc24192d49af3418c8304d739fee28726b3d14124524d1a677c16d19dd358e108905085af153c16b4d5b87524c6a6aac05128951e3601c878c9a8b0ea48844d3381b646d2163c67f058d14762db851c9a63090c91c4d2f86264e32692c01f1b5d346e159912a85a750541694d0f80b64522685c1312299341e06792ca99f710448cb4cf7874e511c50e4cf581b6056c25d816502a5044e317862904aa15640894cf3a0221f2c005914099df46f428589b7826226da675c3a92591318e4008c630ffd33960b48b7499c30ef441084ce99bf013c56f4cdd817a02aa66dc63919a7097c9414cd1884e48748984ccf8b8645f24a3d29500ce09bc32293cb128d331e93287b698c316d46304cbb807a1bec3f290bf25a132d6288930299671f7c00a8ade996323c413a4cad8c5223c44dd48bd917a15a4621806d050e515c7b94ca5847a18dc2d4946c993340ec8254c93a83a078a648c61f21bd3236343909b0aad31fe25f8cde98f311cc25040eb807203aa63bc4412225147e28f90c898df12ec04183b1272d319e805823298c71e3c808891698c3010c1d384b10f9623f262dc161209131568bb81890cc201a49fa80b8989b057c9b74c2b82d2478a5b0c08b0ed61da4462903716b7410c2ee42c7860e03bc1634b558d32146c83b4b2397e62fbc3908be096432c845918c210e4e3132591c7250e7a30aa590c7390e6e1c7c6124b1f80a20b440f3443da9aa2d0a0a5c5bd0a49048e193914681fb048c0a580fd2169067e81f8393016901ee01b807b046a067a092c43d024a039258dc04d24e92c6600f8d6c962f49dc99740ad80aa085c0564b1580d6106c1ed4afd8f1e051257cd00b22d9273e0408421139e2a8257bc243042e152c0f04af587ca15a42d142bd81020af415f83b126e92b863b1935695bf103c56f455587ce155256fc54921c52b76207923295b7140c9cc4ad98a92295a4b4c42112d123a67ff85a290cf00f469844dd881e15242f5422382be27a202bd00b214d007e00f805704461374663886711d1249e03f83af009e249a474c4dd198e23a462a80cd196601fc17782bd05e20afc213880110061f8c37d87b719760ebc027803300b201c422c83e3194a2b5e22a931091d34d94433c63d199d137626e8867006e067a433c4dd046a01ee04280c100f63fe226ed22f11d22b5c0af922f11d2219c808807f05de0bb417182f116be016c0b980a51a36137468583af009e249c038939104be347a56bc9e915aa342c26ed2bd09b92b5612288a691d348bc56a8c9116be40443ff88e88b931dc480887ff103a144425888d90f9a172426749f182d22d7c80887ff0ee2207402d85110962457c46c84cf001e17243e640cd8482013406648338ffe4d0a297d0810ee1088e02b801f044614bc4198c5502d20bb4178813b03220aec06088a315f22d7c3bc824715ea089425887fc906720cc41d80010006457a41dc087252e1d8a419c511096220cc65289f10882091c28882bb05723fe43b48973206e4ae436c8367073206b4096883b28c127c626688250eda3fe241dc053027a32ea419c13b01ce24140b18769206e4ae436c8247206114be111801f00ae14bc073883b15aa27c40b1883293e324143b4903702ca0aec15f8159048e12a4288930f13e2133a56ac16505760afc62a8c6102e6056425d8c8c907714bc41d8c5516be144499c877493e31b6431a93c0907720ec29749e985da0bc415d82bf02a2481480c483ba4862412419c2f105c6039c0608139226514be41982bb147e49142974833a48a3152297cc6118b605940b988d51919088e02b801f0492088c95e82bb057e14bc47a804b194a28fc917816502a21372297c52f09ba48bc0b08ca48a5f0aec15f815b194a28fc0b2817302b212ec67744dd8a2200f46568cd1243e4c0c0258801025a1f8ca2994608447088c65d8a3f05760afc0b2816902e6342c26e8d72844f0344051422385de0bc4027807f075e) (ReplayFast.packedGroup 6 0x174e2e983a50716142c372885f0e2e2f722e9c3a1054218fc2e9885f843e2ee22e9c5d30dcb087c5db45d38ba6087c5c045d38ba634ba31fcbef17e22e1c5c28bad0ba719b443c887310be20e410f8bb50e56174c57686e50c7e1acc2fb870e870713641a88353067e0d5418d8b9917362e345be869506262b945b78b8b17220a845cb8b73070621c25c8cb9b17320e941c58b9d0e2e142a5b7c38705160e921c1c88705660e0c1bd81ed173a41d42408ba5172204745b74bbb870e0a341d24bad86261aaa5d2c38b09de1c4485f8c7f02712e8e2778516970b19c43368c3e8dfb1afc1bf8887043e1bf45d285ff09be2fb25bdc6bb0ba61b947fd866d17a52dce5cc8d2f17352bb65c68bb517722eec5d68bb70ba61ad47fd80bf0dc9136624c84d8923326cc453855689b30d541a9909b020a126c5e14439975e087c5d144019ef208dc72042dd97a22f842648bf083ef07dc082909a855f013404a41f786aa0d4c1a8831b2136040c07c82d10872100404e84d915da07dc15783f107ea2dcc48c83cb05ba031c66e8f5496e7252c1d244d986a20d4c84d8103080202741f9807f08720abc1e582d105ba0a6c95184d895db0fe410e41f788020d441a9909b020602741fa83f108720abc1aa831b05722f3c4a5849903ee0e924a5c38907162382313c3f507e20e241c584fe880310e4157909b05a20d4c1aa831b0ace10044a58bce88030c6c84d810308720b442b382af079610041a8835306aa189c705894b12311bfe15080c88c4f100484d82d1055e10e418d85670c4e1bfc4a5c0c9054250f237fc53306a20d4c1aa90730baa385c2898c308c4f0b7484d82d108020abc08183cb0c4e1bfa48cd073039a252a37fc31b213610e4168856708020abc16e80c907420a842e3859f0ad615b47258e3700f20302313cc9518d614cc63d44d9a1360abc1d0829b0542171c26c859e88030c6c09c843906360b4420085678536254a200c2af0872100418d82b90ace189c200835106a60cfc1aa831b01162e645ca8b9b171a24645be87630cde1aec18986ab212e21c45ce88870e2e0dfc37f90fd2511189e21c8401055e0b7418d909b05a202146bc82b90acf0e840fbc2a103ed10e6157835315d5102643986aa88030d4c1aa849915da0abc24384990d0a1a7416e835106a60cfc1aa831b057204e408180f905a22e141d0829b0542171c2cf83dd0ad6159c0fe8203087210245b98627080213641fd84fb16f641cc7b88bcf129601e40e6823b1efd2e1618d813905a2126404282dd06a20d4c1aa8d7920e50abe24d835306aa125c5768b8521ee125c18d813905420a6c1d0835106a62f5c03f809d07e6444c15785c697af0d541a98bcf06a241cc4a581cd063604e416882dd073204b45eb85c71a7631442898f8098a307ac0e685d10baa314433792fc9a77271c9c28e130dc217446234bd79a762f5c635511389b21672884c35515d92e1687b8355092e0b741a88353063644245c2813901f241cc5e781cd129608741fc8f5d813a35e25c2c497025a3d747ac9073179e17445c2510986360b4409c50f78636040c09c4b85a0e62bb45e780c9018e33744538f5511b2073497c4b8381563e224a5cb89170a13245c1443988164db2204c409080600ca0fbc5a503f2166a0dec2d1037a07da072c12501ca10e424e42dd863604e4082835506a205244a58af305ba0d4c87b83a517d20e2457688e191c2145a87bc35106aa439a4a5c35506a2252c873c6470bd9438e17d93be97d303244d9813897bf0fcc20285f292970c6c4a54bcf97d22f3c2648bde87f30fe41f981f2a1bf102c20281f2805324f40148032925f24bc4988032a1af0fec9b8488d911a18fa7fdc6710cee2fd25edc3131b292de65fa8b7917122f6c7fd8bd4a183337406344fd87e20fd427e45238a460f942b850bf871206525f9c1cd21652f265e4872b0e2e2fca85cc72d17e12f163958bc4a16b06dc0f150b383da4bf2850c1ed29c20c4c33890b2a1370c6c09c4be59fea16925eec21f17752f265f88bf50e3e2fe2591cb23178a1cc438c8be6978b2fd439b8be497872f0c5e484c917892f5e28989c696f70e2426d47c7878e0fc41fa87c696eb02e41eb807096e710fc36b866895e71a7c1c585c689bf0e1c35082010b8d136e0c88151a182054226cc1fd040607da26bc4d709b22f5c26f8be689b3136c26c8bdc89af2dd45b984d716f52bb65798aef09922bb283bcf8b0c723e127fdc11d06261892300c6011ff541ce5c98b9b09922e3a0fbc103272507ce0fb81f2a0d320e433686bb20c708e43725061864a4d6c985505b80fe402a828c61f04ed412e2e1840ca09305cc25585110ee2200441480a722aa23624bfc6e112fd410e05580c6a07b40443e580a309524b1281dc779270d40ce0b98b24a0634a6c809d01322814066021911d22813eae2bd84a69f4b1f848774f9f91e249fa089c0650225271e4e38ff88b9305a48af80a3001e17220f9c1f300651aa633786a89f2f1b343864f8d874e43f2796c44725813ba6938850a9d2718f42854e258d22079a6e1c081084240ca6dac5112422487a5adc03b00e525be40e866b16b51f9e3db8d230fce0fb44b74d238092348a6b2c6530cba155a446c85f111926ce0b089b28f170bcc172821c8a173e7c2858f8d1b8610443c591671dd1)))) (q (q (ReplayFast.packedGroup 6 0x1fac3b087e120224072545c447074e133440d881f0f961f942d390d1208126ee40e87cd24da133a4bdc24911e9254e25484ca929712ec0a94947884226bc527487d84be08e48cf40018b5208ec12f887d000a000481691d6924f090411246fd84be029437e8af89233036c0ad804b19f513c621d84f1098122e63ff8a1c8eab1d54978485f8aa20f9c45c483995fa1dc23fec0e329191f7e68e92f68f8f1f1c5fb872917c51f1e391873b17cd1bf602d8cbb0ee60292372c19f032915be01e8a8b25a10f6e037856f07b5108e4e484228ccf10844a346658dce19a232cd03f00ce0a9c9e58a3089fb0ac41bb902109f9195e1c589ba8c7f19c421688528acf0e4c9fd44fd8cf20b0a225c42d01de112a18ec685063a0b62178cf970c9617c2111c0bd108106f6168810e819b033400f81511a4a088c1788c8705722bdc6968237007a0e9c0de808d0ed61d8c3b6874d0fda13f42b38d8700c2174c6db917b0fb5174e2da87fc8acf2ff48df8db721fa369a178c223019a007c69281510056195c171866705e202f44608015009647cc6748db71b7a04e403c845b0a2604c46c3844716ca46fc28b4223819a007c6928151027a321c66089b3044633a46de8d170a2604c4067916089b316a43fe40cd82a2007c26c801f0b8a00ac3328657019a155c696853304720544122856702c22e522b3c2e305e233a409c813116ad0336066815089b30cbc64342bd803e321a056c441239d00ae0a8802b003e02b469682bd006e08dc0448769206e0af40568d2d046e06f426c8d251556110498b85131b790afe15d82bf09764c2227ec25504de45b46db44d9837a1362015c02b02a110d62558503264d00ae15e8085003e030466084350056007c68b8037010a058c7fc84b122761da46c3903722d2349426cd4771b7900ae00f8cc100b613640b2802b1ff1136602d82bb057e056425d8ff92026369a21ac01f19820bb417889e91a2e06440b48ae2878f08dca6041bd837a12ac6d342bd803e321c3c982bd124e0bbc1788070857b013c15e8223009e0af466084111a2e46648cb8ce8835305443238d25078e06a400f82391a590f1e0d48647019a349400f823b190d06a60a881a90c8e34920d4c01f086a05440d483c700f205346c3804f057910d621a83c709b235b43c18d8289b313646de8d2d1a4e4fe226cd4170f0634e226bc41b00d64bdc2be83de886b05441e381a9019a0532170c5730b122c52112c0bd208906a600f83c7086a330464381a921ea34b20d4c151078e007c6608435190e00dc26b81a905de0bb413e82e104be35b458080550449135e12194c31a4910d60a880cd003e34b400f8cc1086a0f1c4938059236510d600f83c702a218d432380cd198235b46928d2d0b5225ea205c05b19a50f1e0d482dd803e36da112c29f281507de471872311b506f615d82bf095212c49848d16835319140a8c01f1a9904163ef801507c642741fb85c3078e0f2421a8a5e820700f402d85d1084e4a0c66893610ffe07b418890111b2a028c3d280f98702045c83a40bf86360d541a9835103ee1a3c26c80bf081604e408182d101f2031c1d28b6f07120e2c51a80c9114e23d404e891919ba0fc41fb84fd0cc6456c23986491646135c7e140f988160c6c09c82d102a203e41458105017e0d441a9833f06aa41cc0d48511046e3dea0a8c40b054202fc26c835306aa089207cc40b05420c6c09c82d101f2041408180bf09b20d441a9833f06aa05440de82dd178a2f8a0a8d07305160e840a88e430a2206a20a8c8f5017a05442b382391ef63a144f88f1e8acf3f9c75c922f1ea5148627889ba89bf18b43874439967e2d0438b8b4288170d4c18d8139020a02fc88443f9847638621c1c3b3075e116a112c1bd17c62f145f041bd837a2fd43988bee83b7363c27c41bd8e6e42e20d4c439172502fe0fb80bf0636076c4a98213063602fc15c81f703b6254c1d081f9050a4dfc081835106a6159c240833f092e162c11281bd091a14043478399025a2bcc2e3862b0cb2155c1e387c707e205940c883d7035108960808516837b07dc05f858b26fe0d4419f8355278253a41aa835306a20c6c0fb80bf03b6162c9e093b126fe03e40818567092e14041cc812d057206f41fb83f91296145c57985c7074a07e42408d7d0c5213fc0b2819103530e0c57281a909be1e6c3c7822520ad06f61aa8351063607dc05f81db0b164f049d8937f01f2040c2b384970a020e6409685f12502252c28b840b0b4e101429090df0af20e942408d7d037a171c1428b7500e205941c1c38309bf347c03c8d12870706a40f5d0030f31040625d94e8817f174c05f835309b20c6c5b78af0817f13641a9831b0ba62eec1c1848d067e0d5431f810117122e045c3872b017e2dea080c35506a61364246863f0636174c5dd8383067e07ac5dc8bf109be2f245fc81010dfa21c226fc387074a12045d2908509aa2de20f5c31306aa0d4c26c848d0c7e0c6c1c383a51776137c1a8833f05721b9434f8af309022e948428f7303d6135438786b310721cac5e88bd90ea62dda41cc313020221e443988e51072418c10646e5862618fc5e4810115da21e443988e510722dec5f581ef20d208322e9c3530ba6125c5d045d38706123426c835106a60cfc1aa831b0ba518fe7fd866d17a9174e2e9821f15cd) (q (ReplayFast.packedGroup 6 0x2bf2241c01d005e115c16a810e86f70c7c300407b86f6065c1d88e3b00f6007401784a11c86120c6fa921f170e200c09686fb27391286220807b06f6065c6508c9f1c86120c2888df5243e115c400898b103a31fc91e8e0689074af4721437b86f608d403d92e10ece1bec021801d005e491490a930109da04b42208b871e0d0dee1d88fd1046a517c03d419b896233aa046c635032e10141fd90110fda445c5378e4e80f702340cd81970a160ebc718807b1d3d066e046819b046a0dea1cfc559149d0dee921808a8337065c0468405004a0fec1d88e3b0a1601e472792950532293c2ac88dd265d02360cb8e43075e3ef4046813d0a15023611a81971c860ebc7de8043011a1d9c3f286fb0a160ebc7de81971c86010c1d88fd1080a0fcc00e802507f600bc03c8fe9242a01841dd83bd065e01d494a826f1e0e11042938fe7025a0a6408785eb24021a2c83e41978a16065c0cd83f3003a091404e8161238a3c1a1bad04f20810a1e3b88cfb0ee5066e0cb83af1f79065e1d7801d0a16065c460897b017a066c74f82871dea04c401c8cb4850f056c9178f38833700f4932850b032e092420283f3227e0ef20cbc50b07e6065c5b183af16fa31340cd92bd1d9648bc73141978a162d8c1f983af003a091404e816102be066c0cb92bd1e1e08e476d4197875e142c5b18b7f003a09141f9809d02be066c0b0819683373f1c74f89f11e71065e28589ab06ea26940cb8287051625d44d4837306160e7c3ee851910ea066c4de848f09360c744d688ef134619fc1be41979356142c4d0837b09060a7c15085890b2625d44d489b5137a0c2c2508196890726844d5850b09060c741a989bd13520a9435485911369120e4d5850b1346120c14d8599135226f418189d28907268c4dc89ab12ea0a94182835b1382173c2c689bd257a120a1bac50b06860d241a789a9134627041818b8113420dd44e989bd0b32164c1524b81875e0a1c147838d12ea26e419e8d650b9f26d4a5e85cf1f012dfe28583f3003a2d425b1c3f3003a02f45a8c24501312cde1f9801d01320d5c04b4a4398c623624e7c40507e6091c5bc493d883e020425c904a8e030ba4380493b8c7a18ec7d34929807a2282457c4ab0a0a4cb243dcd5918bd21662558447265641022b3c3e321390c961928566907f03bc04946ff863e0a7484b46a9861e1aa4250ca4309411a9e11d8f028ce3278c39789de8caf0e241c380b88c3b19c435545e786224eca290c52106ae2f2a290c52116c60c8c604861d0b2a163c2c18c39186a30dc3008c0f06f2179c41f8c3b21260d5460a83070d4d18061c382850749179e33a85d103e218040e885e68c3b2cdc2908b6317fe0c441918c0916de303c30e8c3b0c2e179e2f38c148c2f19e40e58617058518761ad8bca8c2f493c9c545e7843e0cfc60c4521893230cc2498c2d179613241ad8c3a89ef12ac279d10d09c912861ba839e87070c2c0f781cf0cfa4952058d16b0175024e1839388811f02c415086ff04a2024c324861f0c2e023c1c184a089d30eec96c80491da23af46158e52870713a432b408f85421bfc128838b06a20d5c058808f0126192430e861f204e0e0c06380bb146a3374010810907ce18d476e8f8513ee3e0a1c1c2a10c92185c30f838b07061484250c9cf018d0e0e150838b074a0c8c81384a48683245449281cf127902c61a0861907160a841d2908b06460c7c18082e90162409c1ab835107061c4427984f510b213dc5bf861f0c320acc457893f126a239c48f84a1124a04641bd887a89ef0e2c1508357074a0ba41a083830e2213cc845832309ee252445744f785422dfa1c1c61d0c2e1c145c0819486830e2c15083a50646409c1ab83511e221c3c97684f709ea194c017801d070502c62f38b5107160a841d2831f05d20d641ab834106a224ec3668929033206540588b81933a2dfe04980c892532d441ab83410e0a24a427b493b8e2213bc49d8ba696bb424c439928e92772ee45d78b810e5a24ec0e78bab0b122ec22f3c38b05420e94191835706822eda27bc6cd0d9e0e2c15083a521163c4427b85e696a30d5c1a08b5116ba2eda5b8c69916e12d7619182a1212d2d461c582a1204e2d74387861906ae0d041a883a506020c7c5a84b7183e203e25aec34106a22dc4184831516b92dc636686cf0cba0d5c1a082a107160d441d2905d05ce0c7c5cd8b51974e2d445d98b71170207bc33982b10d2a1aac4078871039e03e45d88b9f0bc64daa250c1ef03e22dfa1c1c109070612825cdc619250a15c41d884170bcf10342f3864884031a8410082fe8c5318a4100862e8bfb12ac2889049203e17f42fd80a726f61392422c5bb0c8218a224fc4a7093e1abc42247c9860e1f221a5c6a30695159e0fa85669733010444a4b97988a311c3978c1e972b0e4419e4b918c76142a5c6c64125012e2e35186a107ad2e263219280970f329c0854b85a3d235825bec16126dd2dee20283f304a22de657c85f096ef16bc6474b7595f209445ef4b7395f209345ef4b1f849a2c7a5b2c30909052d5e22d854f1c492c8e18981ef13c22192580c495145d2bf620283f30c8e17c257cc6e70dd2262a579c4ab0dc244b2578c4130096056c9b9897b018d2b560af8ad495db17c42f786d90a4e3382573c1f10c16219243dc7d110f64a3a571c7e51006) (ReplayFast.packedGroup 6 0x274e20283f30b1a16242f889d306ae25124e9c07b06ae274c4a64875945e21d42c6839e939721d41cf858d14d126061d78d411a7e2dd45b98e1913023d5241bc3af0fba350469f8bb700f610141f9883717be17ac5ba8b73046a18d470c8f551f0a2606020851521c120de03d8bb7073220dc43ac5890b0e2d8a41bcbb7073201ec1cf858d14e21ccc53447ab8a262a543998a9e8bd317a45688729153d17a639a871d1549137e39a873b159112865d98ac90e762a7a176c031003a152c0f2427b89be09ec34e83af16322be213dc5e909be09ec2e2807b080a0fcc1da83b110ea0bb49438fff072a17bc2cd927f06be1354250830f0e761ce454a901509d625ac542811d0c4a14de2448a7c894313545568abf156e281c39e851b0cfa2a6429b901509d620dc4b68a8720a612249898a7e85db21d42f4827b0f56171403d83b5076212841768641152e26044cb859714d926061878723156a2aec337851b25ea14da176c40507e617bc1768abe90eb17a426f87ab00f6178443a84df075e0ecc34f86c5163223aa2f4c4df04f61eac3ee807b080a0fcc1d783b3130a17a44c089cb0d3e4a1c36285ef1a7e23aa4e5c4a11492165c51745e98f56261426f807b0bca29242f484a1105f166451745e98f56137c1af89eb0bd2290433e827b0b8a0ed41d783b10d3e3ffc3628a450a3614dc4178873251e29343408b191315137e3d5807b1786137a48fcacd0e3a2b2226fc7ab00f626144cd8b810e6626542c9898684f71eac3ee807b075e00941fd827b130a25e44e5899b09be1ccc39a8995131a1904976891e939701ec3ee87ab04f626144e5869d075e1a045b889950e4e267c69f8baa96e301ec3ee87ab04f6272c34e81a915f1272e4bc8985075e00941fd8b81132e1cec3918739131a267c4ca90150c82247e05d891485db1cbc3918ad10bca2b1a13dc7ab00f62dc44e5827b123e19c213dc07b176a279434f840507f62be417681a904f6277431687390b06277a5dac7270e4627742ca89de96e31eac3ee807b075e2f145da8bb90d3a2dc25dcc3af09422ee45248a55035219042bf8af9148a182c6c04bb9875e12845e5872317722afa5e5c3af17722b1a5e4c39704f52f163d587dd00f60ebc01283fb178a247c48a80bb17922f2c564873b0e462a7c9768ad0979701ec5d9872f0e3a4bb45664bc980f6294452687170e5a29549768a3c9787247c1cf859716c5247e20283f30b2a163c2f549159f16097c74347ab922a2edc5e18357063e1f741d7802507f60dec5e28f8b123e3a1c3d580ba923f097c48f4bc5880a0fcc1fd86410c5a15e42f54bc3880a0fcc2f8858b17bd2ede3ee8bb6977306a46a08af8976f0ebc5b883af1a81260620283f30b2a163c2f748bb843e22ea48ac7dd075e00c400e8915130217942f08975131e078c1aa897d03a23d524c0cbb7133e26043ee83af07f626545dc8387240225e43018f8a97731f741d24bb7922a2ed63ee83af0d3e2dc669f8af89303245417582e315f124563ee807b076a0ec44cd8bb50c8224544cb87170e5a267c4c6838b0e1e4bb4368895513020acc84b82e706020c8418b857111da25f44c8928f10e22dc413b8978922b01ec3ee8bb5080a0fcc2c385f306ae24525dac99b132a1cac38c8997116a267a5d7cbb5175e266a5dac995063e29225d9c72f0e6a2a625d8c9090e5e23e25d7c72b132d137e4cd871d133d07d60fa84de975b1a7c5d5c6c513152e9e20283fb0dfe0c7c5dd8632974b03bc7674ba194da29c438b8a748ce319c44e54b819702266a5cfc58f03bd2e764ee89df0e56278a5cdc29501192dfe5bf8ab897032614397899696ff2adc3978a4496c728bc536872f14e11f7603d840507e60ebc85e86470fba2c644e747dd880a0fcc12385f1075e1a7434f8d290fba2d8c5bcc4a1158e2afc3918a4896c7091c1f983af003a0d6c04e823718f52bf614a88d694f71b14250439f873e2b0c55f872f149129be060808d11ad293e2898a9e935b26b454c8a9f0e562a52516c94d128a274e3958948935b26b45618737159126b6398872d157d25ee5318a710e6229a246ec6c510eb12845638723157d1f764e289b90e3e26f2250c4a10e4e1ce456646a98d521c9c3998ad08d532b1c38e8ac28943295438f8a4c873f0e7c528872b14990e7e39c87331591065e39c8a98811b236c39588de80f70ebc0cb807b1c6249147de407b873e023403d92451fcd01ee03d86470a1501ee202807b07e617bc293911f073f023403d8197080a0fcc64f8ca11c9a2de42508197007a0234726807b0062007431a86470192390c45688c3275a165c2c4935f039a078c70b408d811a142c250807b032e10141d783fb0d5200dc11d8089115a1d8c50887ed100203047de814d084e4cbc7e48635073d1aa6046832f0a15173e0b99138811b142c03d8197075e00c400e8e31011a149c2998a7b1c2d02361d781971c62128401e850b00f610141fd83bd0fc21fac3b086a90b9e26ac4da85af145a18d40468de10aee293a354c7e51006065c72792611c85173e250819700c20ebc718803d0b8a01ec018938508b201dc6fa820712451466348845a89430ec40cb8e3b075e3ed4021807b080a0fcc28584a125c21d9c3f2832f077a44fc7ed44a18762065c71d84a104763f6a250c50b0762368c6d08af900f6))) (q (ReplayFast.packedGroup 6 0x208a225c44b0b1a29c2225c1bf00620074558835d1416079433e8683153e122c5408499121a0b1c3e2880d08fe112c544468380f61cf42ca8ac28ba3125453845cd84fe09ec1d78031003a27042e686831562078c2ca8217158617447c44683837e01ec1da83b30b1e15d4341858713362ae43548ac3061607bc34c906d0e7a08345148a9f0f4a0acc1b9849908fe41d448681191511173613f89c1050a09ec1da83af0bea1734411c6830aad17d61d7831d02c226022e6c27f15622704142827b00f60ebc50583f983a222447b3427f850a09ec03d83af006200741d986810dd61b2c1b0836307f2208c0f385f50e4e09fc55489fd151a26d42ca84991302263c48181610396116c76780ef14f109fe393836106c600c400e86811046079c1d7827f13f2280c4d18499052616544c085cd11e625f40af85e31e263d8c0ce93e884ff1c9c1b0836300620074340882303ce0c0c33e8851112226e44d2859512ea178c16185af0f7a176c13f884f251a40dc95c489187e60ebc00e83b1130207440af80991ec23c4c25894771eaa206c05e9011185639e2428c3af05263d9c0e889b88beb0a1413d836106c600c400e86811046079c37586c5075e271450785f5156a17444ee4823876a0ebc2ab858f1a2917d6340827b0dd61b141428361141e0d8c4e280310d4a01ec1d7801d0e7e2b1c44882930b2a20742fa899f29b2072c0af92b91e250fe6289807a850b00a413d807b125a0fe44a482850e6a1ca44a689510bff1a048334285805224b413d807b075e0a14497894c850b17fc49283f9129224e424c802f003a122c0858685063a0fcc9b78029125a09ec03d83af0062419c1af895112361c9c1428945042e17d22ffc93907f22524014892d04f601ec20283f3075e00741d983fb005e0b042ff88e7021224d44a6868108b61bac8338933133a1b2c4a880ef06ca1c9c7788ebf046a12c426788230b5e214249ac029125a09ec03d83af125f1ccc4a289118dc20a4a2ffc3f9093225221fcc029125a09ec03d830f0e5e1cec391894d1272254483390150d122444499851709aa13ac3a98934853b2afc563871715850a161fc8f8880530a7413d85ff00522bf44dc83af050a0a6c10b8b3713010a164dc83f3075e00741d88995050a27645018981039602740b08f611ec627dc767428586a62512014c9d10bfe0a7413d807b080a0ebc1fd8b1914364b4c1aa80290d02262c1ac835b0d8a276445d862f191a0a14145892e8053274413d83af06aa17fc018801d004a00bc1ac835b13b23234492891b129200a40e8880e93a30a7403d89d106a628b44e8807b04f60ebc50d8353113e0fcc18b829d16e60d4c00e8351013a0fec20292d30bfe01ec0188025005e2dbc14d862d040a16042ba85c70182078c05d831d0242042c245897a930353644c049d9842e34524e8c07b13a217fc5cd89d896e710141fd8a97870e51aa4ecc5ff00f60a744e88b7113b22a5c5ce821f068628943958a28952f0a2c046492f952e24ba4e8c9d90d3a09ec03d840508060ebc58c851313a2145c357898b06861b5c3828a1b943618f431b8fba94373ee431d8fc493a317fc018801d004a00bc1ab83431362286c10f89d10516215a4eec1d11ecd27664ee807b13b2253439884991271277613d807b075e0074017810913b2253449288e70e6224e4245893301de1b8477849d9853a28b403d48bb87e6007404b8295013917fe14e807b0bfe0d5c1ac88bb074a0c8c51648bb880a0ebc01283fb070e0e2c1c4862f017624544ee89e50e32278a2ffc29d080a0ed41d7802507f60ec445d83a505e60e1c1c583890c5e02ec48a857113ba27944ec85ff1f1522ee13d8031003a086445d83f3003a0d6c04e8d7916e52dc634989c0917701ec1cc829d06460c7c5d7831704f62ecc1d790648d2726f439589b8853b09ec03d83f3075e00741498b71053a2cdc45d809d06b60d0c1a98693063e1b844cd8bb393822eae50590a515912dd64d8898d13a227e430b8a9e8d270a840d4807b080a100c1fd8bbb212e0e943ee86d705ee0e244c586490a2e456c62c869291770a7459b8b7100f60d5c1ac808f12a2252438b894c853b2dc403d829d06ae0d644a689490e2e254441bc08f113d0a7645d827b16e20a7403d8837137a2dcc4e0871726d6271245dc27b053a00941fd947311752dce1ad891a917709ec14e88bb06ae031444f48bb906e0314456429d875e0a4c14b82a1051a0a7445688b329b2345419f88ba96e309ec1d78293006200742ca8b71166e2dcc14b85f5152d2dce5b88b37004a0c8c5dd83fb207e16542bd858704f60ebc1498031003a425c86b83f9122a417c4d04b7186462eec2bd827b0542425c86b8648906f0ebc41b4abb929a25243968938952f53644564a858642425a522c4ef1155274e00e802f0212123408849819c5a08dc7b3492f9a2a0ebc7168f670bc608dc4ba483787f20a4a3eec7dd106e2a9438b8a9e906f1c843968ad08fbb2b24566871b1531186e1da83b10c362a5a13dc3af0fba101413d83f3176e17ac7c2863517be08d44c0807a8bc752f40e581cd13f909ee1d787dd1a8234fc57c83af0fba152c7aa8547106e09ec03d887513a624bc2f189ab039627bc18b82d9046e26cc70c492f80f620dc43a89d3080a0fcc018801d004a00bc2f88357125d) (q (ReplayFast.packedGroup 6 0xdfc33c82b10d6a1a5c1d983b1137a162c4ef83870c362eec55b82e706020c7c19084db04ee265c48487bd0bee07bc443870320ea135408c8473150d162e03d8717137a15c610f8a2489b70c0418f82c30396265a250c20d03da01ec1bb8717149a0d4c03d871712910fe615088da86ef07b4528837706a60fe403d820d0dda0dcc14e81ed14a20ddc18b8bbb0fba1284201802507f600bc28b847d09fe0e241d2833f054240fc26d43f980f608343768373053a07b452883f90e01128603d820d0dda2e821fcc2a111bd0dde1068ac903da294403d86ed06e60a74505830906ee0c7c2bf8ab90b162ac49d9887120d62b9c30089e286ef0834505837713362ac40e78ac90ce60c249d9887321260b0a1bbc20d00f61bb41b9829d0b122e821b9c71f0e322b22106c07b041a0dcc2e8807b0e3208342fa837386e61c6438d8a9486e72b0c3928a9e841b164c538858700f61c6c1068a8d0b0e1254532420d8b2601ec38d820d058b298c2458a58841b01ec38d81a9058a1bb4531857b0b2a299c4c3837713de083423f8a5c841b073c18281ef0cea1ad421683730f5a08321bbc69d080a100c342898b067e1b5a1b9c51b0d2e193c15882b313de0cfc50a42c58dda07b403d8b010bd107b603d839903da1bb438e85e90ba20fe20f6c2c515a201ec1b9839915920c3c2b88ab10cde07b44f0867083db0b14568807b06e612841cc8ac9061e15c45588b6308fa2a24337869525da46e44b88a2906ee0acc08e90c500f60e7c0f68597170119c61cf85f70c3e18643388b7f0bab07c4432457180f60e641b9857116c507b61cf81ef03da2dfc30d86708ae30dcc03d83990b120e7a1b9c2c500f60dcc2e887aa86e70b141a4c59314e10b1603d8735058a15c41a482c50916175435484950c3629d423f8c910d661b4424c8595130e296453288fb14ba2854533830b03de19dc08c869b085a0acc1b98a1e8d5301ec39985f48bab01ec399839913950d26162807b0e660d242ea848b0d521e9424a8a748f4b01ec399840507f611fc52292ed0d061acc24a87a50aea161c31647a58bee29a44c38a5914ca297450a86190cee10b4159870f96aa299a354c4950b2a29a22eac07b0e6a15c21a4c2c500f61cd41a4857180f61eac2c98a6286930b142b88595058a15c41a48587092a15ec53286750baa261c4e68a67061607b40e692508ae30b1403d873312d612640ce890686930b1424a8931058a125401283fb017626ac1a488c28723299c2bf8986858b01ec3978399004a0fec4a4839f09420fe4354896d0ae21e9451286d111560e4464884eb0e1e19c405d8a870c3204745bf81f1058a26f446d83498532024406242c587320fe41c886d1073e1cbc19e834902be281c18184fd11b6072c1628b808f4b01ec1cc872f0f4a2ec403d87c50f8601ec1fc8399072a0e7c01488db051e09e48e3827701560b9c5f447c387321f0c1cf47c587f20e641cf861f0f8719c446d87c3043e26f23e1c299012203222b8c07b073e0ed41d886990d362dfc54386190ae213ac17987128f4b01ec39786a9033a25b2354c07b07f22e8c2504683872e40122f4c5e914aa294438d8a3c8b9b011452a8725149109ee13d8a0889bf100c0178157148a054a1fcc91f0e5e1c8c568435d8d3e1b140d4898a808b011439e872715490a16018801d173e079a0cbc285032e2a52142c73d0e762afa13dc27b154a1c8c54c427b8e761ca45664045958e1ca454a4029850a00a413d807b00620074022835d14a20d841b183f903be079c343858b0b1e1bac53d8a4887f300a41ae8a5104f60d8c4d4836113d60fcc1d7801d191a2604520809902be07442e6435d875e01ec13d83f90d5200a426f867d148220bc4c281cf039a26a41ae89ea87f301ec13d83af0db200a41fc8683006200742c3859519251a0e03d802904ff29243988b011479011614280450d0609fc1d7807b04f61cbc36c8029073e419414c88da8d0701ec39a87330d0617d454a46a98dc23d9a2fac49514d109fe03d873304f609fc26f86a90b2a19f44dc8aa90bea17544288a028d5309ec33e83af0d0626544dc8aa90baa07347b3468384f601ec1d7891089bf01ec36c802904f60ebc1fc427f80f61ccc36c80290062007413f89cb19250fe6488839e84ff0ebc03d827b042e4192022c285005209ec03d8031003a09fc26f836106c60fe402281e70d0e162c46e86ea808b09ec1b1807b075e00941fd8045130226f439d87230e7226c44e289b9202a4a1c05d82c51159011613d836300f60fcc00e809902c2057c02289bd0e761c8c39c89b1138a26e48338517053e1a2427590610b2e128a022c3af0762173411c8fb11e6a3bc40d880451f1242a405e8e9a8b9b0ebc34143f989be0a1413d836300620d8413f807b075e00740ef8c8d0b9a26040af86a9006200740ef83af12fa0fe44c746a987e6007404c83af0bc61a0e7aa8f13017a3d8c9178e788b9b26f44d18975061e1c8c39c86730bc627144dc82c3250e1f0c4d088e52715137e13f807b15921c8c568802909be2a7c28b84ef12e206745b184971219112e1da83af039607345058ab10d1e155a13fc28504fe17341ae844b0d0616645384683941609ec33e8ab11336073c341807b0932293a341c683091e29c2341c90d075e00740178a81170e2e9233ec3b5075e) (ReplayFast.packedGroup 6 0x322049c35d0896148c46384c90352024c3448bad0a4207dc03d4523918614841ae8495092e148c186830f1211148e04985230ae21a1c46945718a42132403d85710e4616245564571899206a40498bad0b122ad2291c67b0a42024c291857101de239c48483630d5623bc4399093152115c6049889f06c222da291c4c90352024c2b888db0b16148c5d6458b80f6148439188e28ae3236c33d86ab0ea221ca264c07b06ba132404988bf11ae15c439c901511b6229424c819d113115c603d84c9117e235c39388e285730ae434586688aaf1a74a3845378e7a01ea28cc73b00f50d761ae807a86fb0ed41d785e10aad0d76264835d117e14644674197832e28f4526873714910d76049868106ba233a022c37d008a28f2291c68b116d148626488be86bb132445f80930e7a1ca446b835d11c5146639d88da8993132444f44db8d022eb2264c35b01251316392807a89431a245d6447392b21d4c4fa444b892a230a204c4c50f950fe60558e9087b702ac83b8f88873f097c74541ed83da0234528420d811a0834568438782e6242a1bfc1bf08950df628085cc86ef0c2c9c54373860e0df21a8c3a90ba50cf62099222863b010c1de43158aa22832182c1fd0a450c0602593da84e309c46b142e380de4dda165c0cd16310b0e20c83da811b1b64046429d85720b2a148c64511790a1617b940484ff141c413427784724f0a08ed4592989042e31c93ee820f00e43d940f9875250da049c8df011b041c03d810b011a26b404982a101f1024e049810700f6042c04689ad0fba1bfc84b831706020b9c1c59051023a265c4de89df0c2e281a08ec72d16e903e6018801d004a00bc46d872d10ad024e083807b021602341ab8aba811b041c1068093011a0d0c4a8408d841a041c049808d01f209dc0148a2b12a209fc1c38bbb023a0b9c055827484ff271410f89e484ef0d5c4a84093811a041c0498357106d024e083808d0216024c13b829d060a09fc51289bd043e277a13fc1070216024c0468277053a425c18b86ff060219b4049808d0afa16243558bdf050a21c4439864920d6424c2fb827f132217544bc427f8bc621ac16189fe84ef1bfc14b82a1051a236c45488b3115a162433690b3039a234a08ec107074a0bac04681a9080a100c1f983b306ae0d0c36b88eb0be503e615088e2811b042c083807b011a1cac07c8a0306a628b207cc08d012601ec39580f9092e241a07cc08d012601ec3958b5d107e14da046c07b021602345ce827f0216236c03d810b011a2e7410680f9062a041a046c10b020e023414588da811b042c55f810700f6083407c838b0d3e00a41d282e3011a03240638b7b19b9024e0858107041a01ec1da83b1012603e41c5811d04ee0e9418f827f11d2277a13fc10b020e01ec10680f907160e9418b8a0703da0c7c5d783010c2e0dfc5b842778216024c08e810700f60fcc00e802507f609dc4cb831f05361804148903f013229ba13bc10b0126047403d820d01f2041c1038277173a09fc18ac2950d2615c4182c38b0da20cf41a184de84ff042c46d4277876a0ec4474411d80f6024c3958a6881f32b343958ac68127041c10680930dfe29d2049c10b020e09dc13f8573060a265c4c8811d0cda1a541d783b3212e0a741808321062e25e4476897d03e20ac4355887110e603e4849895501260df434180e713120c26329845a860b29b418988c30542023c84b829d13560c5c4e6861713dd0a7684b82e70716414213fc10b174201ea13bc20d14ea042c083827704fe041c0858029053a023c0648bdf21810a7613b831711b622a44699185116d09fe1d1810684ef2eec84b82970542236c45488d3115a22cc3368bf28217042c24a827683a3178c4c7897d03a225d213bc107041a14840838323212e09dc14e88bb166e02441a98b6f04fd0a7646181070646042c01283fb16de03045d180ba84ff26ac4e6898704fe27ba142c9d5131e26d413f89fc84ef0a6c461410b80f60c144bd849b020e123c03d8305006200740178277050a0d4c1a885990b1a042c0f1831c850b27e43988a0284ef0b04083832300f608341828277212e1a7401480cd139e0074017810f061229dc47f80ef0dc224e41ab829d050a19f476b81d115190c2639884c914f90c16083820d060a2a94290848f09922a0a182c323212e0a842c988c284ff0c1430b411d854222a2083c1ed020e047451e8a2f091e1324519411d820e07b4580410780f607b4526872d147a145c0f6807b149a1cb451e810713d619e41068a5509aa13ac2778a3712be047413f88f916c60c244308314861307b452683091022424c1be8315891228ca13fc1ed041a295403d8a4d0e5a28f42758a3709de257c08e84d5020e27ac184848d0c4a28ca083c1ed04fe2934336807b0e5a28f449681ed149a01ec1068a55020e28cc5b1847d146e0dcc329868f0d0629044af811d092e23e418a861d0c4a21c426a906b0ce21c321b9ca4d16c611f451b8695073e0ae434f83b50766262c83686b314260acc43a85970afa29045c08b7f0a360c4c31f8408820f0ebc1d981070a3109fe0f6807b04fe164c517429d93621cc44dc4277958e1cc4552420d83da01ec376820d06e60a741bb8717149a128403d871704ee0d0c4a4427780f61c5c13b837f86ae252213bc07b0e2e28941fc8701140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eac5d74045803a0a7a017c1a9003a024c14d828b052a0114046802f159106a600e8025011a22d40d4849b01dd06a604982951382011414d899b06fe0a2c4f18a81121a0c449c587a721260b1c505819786a62532047c025003a024c04782a1011a0d24046801d080a0fcc0778ac90b2e16242f986490c3e00ba022c093080a0fcc15082950be100be4cd8a8113c627041bf90a0804b083400ec0ef004a00bc00e804500f500761ad801d005e009403d895112721c944a2401d81de164c017802501260fcc00e807b04f60d64150830e808b01142c9827a8063390403c8e32805f03bc012802f00620d5424a81e480630d84017c0ef092e140401286d9012600740178031092a122423e810f06c601ec1a7835b16f2065c0d485970afa16241ae81d103ce2be4821828f03ea281c5128acd13be265c5568a87156e0ac433f86bf0c1610b45aa41f5901e27ac3918a0e83cf356466b403181de125c0128031091224cc49288e70cfe0dcc8498873092a25241ab92d483cb0d5c03d4197950629fc3918a328063100c0178031068a055a018c3f3003a024c1ac809d019a140436c840500622be417582f7074a274c150887b26fa17ba018c07b0126140407786d907e6007404e80c905420a6c68a834103a212544e983270721009604983f30062007401283fb07621a7c36282b903ca0bb42809015032e0d6c066809d09be07dc06481e705360a2c0e880bb027a383c7068dd11bee05a4294419785da1b140f2869f0572065c26f81f4832f065c36282ed25de405434f82b901de100c017834f02b20acc00e802f02c6125c08742b385da01ec28082b303ca065c34f86c505721b641f9801d013a419c357837b02c21a1c97f832706260e0c2998aad15521ce45204383a38a3c0a193c327084a200440e83b3099e12c476343278c7a2aa455f8a030a66203a176c0ef05da166404982b3032e0dec14d832685db065c362821d00f6079434f86c505720bb21a0c3b5075e4402159c2b303ca1a7c36282b901de165c03d859305db144c4d889f9131a429454c42b383ca4a1c34f86c5057203bc2cb858903a201ec68a81a90942262c2c986350dda1b64201802507f600bc280901508fa02ec159835b069e056428b84970906135418982ed15362af452643139da6514478b42ed876210ac40088070ffe1f8c41a90110e7e13a440784728567140403d86ed07e60074017809d0222137c1c8842b100e20d43a1839903eb2e541b241e5832e03bc0fa85970afa1624049829906c6023c11a86d90d3e1b1415c86350352128449f82ed005e0074088803103ca111c15942ed93e628cc53c838313110ace77294191d9907d60cb86c503ea087634086ea83eb07d40498197208507d603d8093052a0d8c10e41978d3e065c32380cd139d065e077840507e6065c2c285910b2e16642f7807b0d8a0d8c0fa831f043b25144a48739125907d60fa824f0192024a0fac40507f608743c581f4832f0c4c077840307f60acc24d8485092e065c320864b179213ea0cbc07b150a065a159c2b305da1a7c36282b903a20d8c1a042ed805e1a7c36282b9003a043c176807b1eb23b341d9d0ef0a1e47c21c8cd2b1c1d0df60af860e86f702ac063809286bb0d8c1b08d1486af25444a4872312590c9e0cb807a85730ed41d982b88627033425042c5811a0d5c4a6429f935a01ea0fbc687175903be14f81a903ee03bc162831309b607b2189c0ef03ee28bc531851914d90b165178a6314ea1ca403d429f83ee28bc0778a630a6e29a20fbc0ef14c60b1414f83130716409c1938a69019a07da193c1a9175a1a2434084a686270a7c16280ef14c629d418981a900f61c84536869d0b2a161c1aa83f3006200740f2835b06b22be47ae89aa862729d40778a63098a29a2187c09d01910a7e162809305160a544e689ab068a087c50a41f7975a01ec340873714d903be0fb8a69053e29b40778a750e3e01ea077c1f714d203bc14f8a6d012601ec39c8a2f05360c7c84b429f861e29d4046829f14e10c3e077858314ce1a6419381f714d2024c0468a71093223ec03d858f08fe1c9c5328a5d145e046414d837b06aa0e944e689ef06e207c457382b10f9103be07782c5811a29c2077c30f14da07dc53485010126101400e83fb005e126447d807b09160b1414f8a750e4e28bc191835516de0d144f7810f0c5e273450a80ef0c063b9c10f829513550a7e340829e861f07dc35285a503ee29a403d808d0e3e29c453a82b38d0e0a7e0668bac83ef0a7c4c382b314da0c4c03d808d14e207dc532866f0d5621e4472830f06ba179432485a10c3229d43918359145d0d76536898714ca26ac5ed89cd0c361682187c093051e0a644e68d9513550ace4c38093035214041da83b30d3a161c23f82c5011a299452e867b14e210b434086690d962854159828f0532273410f89aa85670234538869d03522be40468a710d3a06a41da83b30d0219a43658a1505661acc2c38a650c9217dc2bd870e853f0a7c2ca8a6c853f15fc049829f0352023453881f714ca0c3c517831f174e0e9432482f715f10c3e337808d14e201ec103839101260a7c0d4830f0e461aac53a887110e64a1c5d6906b2126273434581f113de219454885f71356179432441f7812606a41f9868706fa01ec5d68a750e4628bc150835b26de) (ReplayFast.packedGroup 6 0x16e43e6442f8d3211041d48861102a210c2af8079198a397c81283010b66482c7384381a43e200c37d87ff0fda20043f18511070217dc206c061007a36fc997807724b20ef21c0d21f10061bec3ff87ed10021f8c95e851107520e0403c8f7f1a6a34dca1643d38a22487c40087ff0fc640443f683af07a610160328d73044e405c03192b707a205c40f8869907e70ea401e8dbf266e07448a9931287a702ac73b43afa43e1ffc3f6901110021f8c05583a9054201243db852d07763a3c0328d73202e018c95b83d103a2218434c81f1204a205425788430f9a16cc2af438187523a0c7408e53021600f46df93371cca0a6e096840483eb0d34152404583ea0a6c02283af0b76191c030921f0ffe200c3f686fb265e0e042ac803b0fb601dc1038ad91baa35cc20643af8c8e018490f87ff100640443f686fb265e0e042ac803b00ee081c56c8e2f00f247246ea4045a43e07d414d851107620a841e9804910061bec3238061008a0ebc03b84950b0207343ed83f287a7487c40087e300920eec22182a10a6a200c37d87ff0fda201c41a86470a22018402283af265e4e7403b86a5092a04cc0978209039a0f4c03c83f38182091c58543d38d32219464b8e4f108e0e6e5aa87d10db61bbc1cd8740875f200c37d8061007a441c1e9429b85360fca150d21f00924eaa14dc2490c8643a41d784130c86092494086d9003e10b42dd807f0a22018490f88011006207437d8459085e00ec14d8e5715e20a821f9c2490c8e43a41f983af082614441d48061243e20043ff880320221fb437d932f02f2116434c842f007636fc03b8133025e08242198d73268a07443e889bb103212b423044339366395a217ce791d9e48bc5788f12875f104c90f88030df61ffc3f688010fc614441d4801f00c200f41d78045266e05e403b83bd0d3a1abc220845d038a149c90b926e87e7104c124851100f202f44608035009610bc1f98ef2885f14441d492bd243e33f467c88010ffe200c3f1926913750f4e40087ff0fc61fb41de842f07a5100e20e8349080510b612482b0881b445c20e8e2a880b1104180414b8ac6052a1a1c34302a5100e20e92d3205e0c9a1fdc4410db236d21f9c1311b7d0ed68c98032876712c4905923d099e16cc33b842d0d790d7e87e8f8683eb07d41af921f10061bec70c840f22ce018422c8de68703382c030840f22ce11646f2435fa43e43a440186fb00c211644d98edc862f37440328d73222e107470840d9803e036418b42a1899e12a42588327083a4d8c73741f5870207d406485f70c820ec40248511243e20043ff88030fc61fb437d83bd0776149c29a844318da0184022932f00ee156410381cd039e2d54285859f0db6125458e8b0b06be2d020fac4130bee17141d881f50542149c12890ce876300f41d7d21f10021f8c1dd83bd0cf6200c37d87ff0fda14442e2838287030e045c88391a57a388c4d98ee6870701846df932f00ee04cc28d81ef0a710e0690f88010fc6200c37d87ff0fda4af458b8699070226cc7738cd928650e0658b8699243e1ffc3f688030df620043f18e2318da50ca1b9c63d06e50dfe1d1827b11550dee065874486e7143c6cd43638692130218bd18b062d007600e893c86bb007485841fb803a07ea0f9c01d03e50d6600e8dc286af007489a4349803a1b221a2c01d22b90d0600e902a864f00742064033803a00ca18bc01f231225a2131c4bb04c6252a189c24d26510c3e32282aa8237526408d85f885db47249149260858f26ec3b84091980e02445e342c5a15a415a15cc21b11350ade2ac8a52856b3e7c42242b38d4252c2158d1f3002a108405e86450cce02641fb92d281d700ec40087ff10061f8c37d83bd077601dc0e280ea8537007403087ff1006445c14a86fb07fa107431186c500ee081c14d42a1807601841de92e50fc21fac3f287ed0ec2200c99781790c9a01da14fc24915b90a6e56082a4852b018480887ed014a4ac4997428588421abc358828504f74624058426580c201ec02285590d5e251a12ec24315ee34c4323821704de1ea2106c24104de02f42108658829f449c124814e840706c411c85af262a429a0fec7b1047245b4a508d4504ba1b0c3ea41f7875231720fac641007616ec21393ad26be2c5c4338527039e081c2ac90cf0bd6167c285835f092a143c60b41ed803a013c667841100fe09bc21081ed0819045e02d803b26c2334421392830412082c40087ff0cd61ec480880a3022e0e043be81b1047216bc2d685db0bb21aec33a852b10a60eac0098433210107b6208804f07ce45f43dd86cf22b506a625381a90949079e02d87ff1006404437d80a501464b44898825b04ae045c48941e581822b920e8c2b5056e1d120b5c16902d609920d4c68d13d9065e25888f68243036c02586f502a634cc0cc8121068e0422077c06522be000c89d4093944649c2047c01d03fa080c019408da1da30aa014c1110922042200ec01d005100960328d6702e617f200ec01d004a07b203dc42524260f4a022c867084900be7c687fe804b0234012801d005e2b2424780ee805f007401280ef005e165c248899b121a162455885e710f223942be8ab903de065c00e899b1562282c0e794e0805f1a940228025091203ba012c399003a00941c5808f035200bc16283a500f602344e08317063e)) (q (ReplayFast.packedGroup 6 0xe0c0ad83b11e6d0ebe1ed8045075e126425083a90216053431c89f71bce05349a78df889431544030921f10061bec22c8b671be512662e2849503fa053470c44958a2206fc717921f092320043ff88030fc61fb437d840c87b70f6c02283af085f487c03088030df611642a8855508572d9c6f843db808a0ebc28881bf062e38bc03c8e18876716d490543af87660f6c1d7440581563b748e58f2087b710440df83db00c2487c40186fb08b21ffc3f688010fc6144403c80bd081a1ee477943dba43e1ffc3f6817908ba018440186fb08b210441fa85c5083e0ea405583db1de6042c75f818902be46ea1edc5c50156487c40186fb100220742888411239650d4220923d1e410ece1d78967044617141d9907713ee17141d98edd0b8a0ecc1d491cb1f16042c79043b38156337442043af875e14441d48061080a104c20884251aee35ec7e288010ffe200c03c83db103a1fb437d8b1702f211642ad8ef123960ecc79a440592ce10147e280791f1110161d4824f029e152c21586350bde169c90f880124161012215c54b075210ac4008383080b31347904383903a482c2588382875f14440df83168707169c925833c862f109440186fb0ffe1fb440087e3007a4cdc1de84450705080e214863d1c6107f603c80aa81b333bc79b404581b201140fe8203075e10bc00f80650b9237dc2d784051c221244704864518ca31a4635809f243e079c3ff8035199e0c5a248c4bb0a22382c95e85291bca05947fe43af808a07f406c8203075e21f411c85af1c9e121631e86e1119623621d7c0d90406144402281fd1c2a09964b1934280af015c80b420381b201140fe842f1c25074611c87831bc103662888265008a07f406c80c11ba2487c663803b0ffe37546df87ed07ce04b409881791b9a11745b384550946161ca518de081b3099402281fd04060ebc0e880d88907459c1fa94e883a317dc28883a900c2487c40087ff10061ec43f686fb265e11642ac869912ae0fdc241803b1b7e01dc099812f04120742241d1671bc9036628880c91c1231cc05b921f00761ffc6df87ed07ce04b409881791bce117422a836909461ac406c43af875e17dc288921f10021ffc40187b10fc61fb437d932f0ab21a644ab85a70906331c01d823918ea36fc0d890a70b5a498c099812f23e9120e2068e0a84071444241848500f2325c70a8c9b00c2487c01d88010ffe200c6df87b10fda1bec099812f265e01dc0f78202890b14441d48e091c46487c01d810b0c721ffc6df8df913ee1fb409683e71bce05e422a934f08ba0da2241c3af00f238546638e2e875f02ac70c4265808a07f46ee8e1304ca38b47098511243e00ec3ff8e211b7e1fb403c8131265e392c6f8855929a6459a132c511192a007c1d792bd243e01e46f888010ffe018472587e30fda01ec322933702f21564529826508821174203910488ff18f474f43d3a34248f21bbd22f044e05941e942a180ca14447e292bd0a5235cc9178f0d02ca3fac9248f5083a3074410141fd85420ddc0fe447395aa057c0639078880b0ea425591ff28dd0dde032921f147e48bc6b9880302ca1bec22c842f080a11cc176847e86170c2c480837688ff10bc032921f10061bec22c8a3f100235cc917807f0752007c23f84831db2335c8058ed489070594a26924688ff01fc00f8f1d1a06402c78c44739d9e3c4c9248f64885f487c3ff9011202e1fb499781f10d3205e440186fb1002207451f816f02e201946b98511075200ec96881d104164592202ced71e3649247be43d39de23cd49248fbe83fb0a840fe438184de0aca0fec5110752007c030921f10021ffc4018809103a1ec43f686fb0f3e4cbc22c86990702101401d807700ea081c1058209025e10bc0fe83d300f2042c8f38ad51ca10f4e03f91e707a63984654900b07ce39749888e6308822bca1e9c3d319f2080a0fed21f10061bec030803b00ea04bc03b820904161ffc3f6932f0d32116440087b1075211cc08591e719b207f2239d1e719b2080a217c7b10a220ea4217847300f2042c65c81fc88e711cc1e98cb904050f4e32283d288e735fc101442f8f620ea469e842f021607f2217cd3d040510161c0921f0ffe1fb4997855900c2200c37d845910020ea4202842f08e601e40858ad51cc911ce90f806110061bec22c801f08e50f4e05e83d288e710448b38e531db2335c0f6442f875239e47678079017a3da43228a530b5e0fdc90593731e251016030921f10061bec22c84050822459c7664405a43e018440186fb08b2200473c8ecf103a0ea4202942b1ec910168e58f13096251dc7b5438180c2487c40186fb08b220243cf8511070200ec03b820707361014208846100f202f4217864507a511868b38e5e885f459c78644059d360a4c03c80bd1f8a0f4e1378acf26d20aaa1cdcee523ce3e221c0d21f00c2200c37d84591ece479c76b42a18a22487c40087ff0fc640443f6840507a60e0421786450bee487c40087e300920eec22182a10a6a1edc40186fb0ffe1fb440388350a22007c0308dbf265e01dc4338133025e1a64104886b0d4a211c2258cc507363ae2225c245056110be90f88010fc601241dd8443054214b429a87b710061bec3ff87ed257a14440308dbf265e05e403b812d025e082421784ab08963e3475b444b875201e46e28b550867) (q (ReplayFast.packedGroup 6 0x14e606d815d022114de04180db006514a688b8fa48a4732c4316443b810646a41934437886e10ec24e4521807a18c41de4025a48a009228dc24d219d114604180db0056015411f82d108a2519c2a292908a3300dc3b244e981820a9a0d0c1a115d1137e0498eb888a331fc2288caa89b71f1c5de44b384de10743228271042e531c1d183a1056609ea219c4b30865132e9058dce89931c1408944c58a0652ba250c7830a15126631d8de0892b152c4f34491895e10ca22cc543078910be1cc94ce8857103c1a0414b9072478a00bc549081e0f9c1e4801b002e2aac22985bb0296100c26e4117a936045a045c7630115084e20f8213043609ea206c6ed2401102636c881d09951016049850a87f716bc204905487e70cb406594d087b7103c2a484dd18ee0f121d8d0c915550ebe1b9850a87071c2c317435f8956140c3569346867b0cec0ab42ed9cf243bc729429597063a3a113d2bb143907f61228161114d07de20e822683e324ec285414f883e1e42022c24d2769009602281bf004a053c0fb81f10aa2487c3ff87ed265e15640fe8645042e295a0fed21f03ee019440186fb08b201140df8025029e0a540f8c06503fa17240328511243e28fc6b988010ffe200c0b2816f02e21f8c80887ed0df6405c0bc932f08b207c434d83f31bf638ac6f4826589763ff20fec0650a2217dc90f81fd1ae61ffc716835f0b761904a3241f7a43e0114012814f03ee09943ff87ed05da416410b86450aa2295a176c045004a053c0fb826510061bec0228025029e018422c8de716d6011214ac55116ce379a132c8030df61ffc3f688010fc614442fb81bf04ca10346ea426590061bec3ff87ed100206fc3f185110bee0ea40308459081a37a42d7920b124107de0228025029e06fc0fb8ddd076216ec3208dd509ba0fec55341f790061bec3ff87ed008a00940a785f7037e007c0fb825d192a0184997845903fa15646f88e2d12ae014466741f790061bec400881d0a220114012814f03ee1544132806108b210aa132c421010216ec3208aa709ba442c22086d912a507de0128045029e06fc2fb81fd1c31053e17681f704ca259c90f814f042e1914120804d075220043ff9081202212a480b91e304aa0594152815f02aa054c19f93f2829f487c10b8645048201942e485110bee200440387ff10061f8c41a90110fda1bec80b8255054a0e640a78f390c7a1b843a186ed05290bb60fb82ed04c90c5e949894b0676038c9e987be85db259c03285c90a2217dc0df83a9243e20043ff88030fc6420480887ed0df612a48f18165081a116479092471db909960fb801f04ca259c03d921f037e17dc2d782170c8a14441d488010ffe200c3d887e32416407c3f686fb081a39a474c841d189a0fdc2fb81bf00c21164206932f1cae39a474c855927d6040431681af264109964b3921f10061bec400851103ee17142fb81bf075216bc905901f09223a1c7c3806108b21012127c161023507de4b3933f03ee06fc032809f1ae6487c40186fb0a220c5c22c824e844f12e42e1832683ef259c0fb85f7037e4cfc74d81fda43e200c37d87ff0fda20043f18511081907de4b3801f267e2e0c03dc2410561009602281fd004a07dc03d82270a2209942508044844f01ec6ef85510c7227dc5b38dcc80f70cf417680650a22326c717921f0a5201ec6b98801044e1ffa19ec3a91bbe3754288810b26864af46e788011b9a1f8c6e9815d023507de4b381f70a2209940fb80650b92019419e8f37243e28fc6b9880302ca3f0437d84bb08b2491c779433d8a22019490f807b0a5235cc40087ff0d32089e0b781710fc640443f6901707a207c41f941f783ee089a150cd3305fd07de288934310121e7c40186fb0752042c15081f71cd2018422c8e5702b62c6c1fa924702ca085c8bc92cc83ef18e42d485112686201c42d947510061bec40087e3257a0cf465181f68237085c08d433da66e1104a1a42a1818e0a8403084592812395a150d2bd281239440af824b055d089e74e921f10061bec3ff87ed10021f8c0a7c511037e1032012c1fd008a00940a78555044d053e02281fd004a053c113ce4b044e37720a7c04503fa00940a7422792c6487a0a7c511037e030409383171c3100964b3833d0752053c15082271f7e009474d422787524af490f87ff20221fb41bb8065245e089c6b99017256e3d340b28f090c0e46449234377a43e1ffc7c68eb285430a8475b433d89aa06fc0308511243e0c5c40186fb08b2053c127c3771d35053e800814f018d07f602283af049e0cf40fe83a900c2487c40186fb08b2128431c85a927a22dac6f741fd8b8a14441d4849503fa38ac2558832867b0cf402283af049e10ba19ec045075e093c28881bf0752487c3ff833d21fa0d7e18b8e2a867b392c1d88e2e849f093c4b385c50752487c3ff833d00f207f41af433da43e200c37d87ff0fda20043f18511037e0ea4206942b1f81093e4b383db243e1ffc12783a903fa43f47df424fa43e018440186fb08b2200440e8511037e0ea412791270a960e0c24c93630db24ca419e8635094b169c9e84499862e3ccc0ad8eee87b714440df921f10021ffc40187e30fda1bec1ed80bd081a40047e243db8932018490f88030df611640df854b07b60ec4779449981563f121edd21f100214440df83a9224e) (ReplayFast.packedGroup 6 0x5a14fd3911bb505f620c85bb0c864b4c00f8c430ad2470c1f2817c8257470c036812a850b375414293911c550a1602d85bb188609540529011117105f613692cf0257451c7fa86b115e9005e92280168113442c25483da802f005c1c380471906108400f85bb0c8609bc3ed862f011238d4385870502fa389c95e8deb0ad6158c13d80dd050a04dc334835708ae04ac550417d808e320c040840f170a091c86940898b761084321826f0c5e1bb401d8c8118fa140c25584c51c4e0e9c21288a110021ffc29a852d0fc61fec99b84e509c2110c41e88110866214a00bc04702fa022400b813d01470a7c7444017808e05f404480a3003e10ac023801f0b76190c1538ff909621da481b84d109f6005c74a44fb808220ea268cfaf09a21372215cf831f22190400b42a79e5e005c79e40a380825172044d273008e16ec27d80891f0610ac7c84089808e010432184c51d2a08dc7d7805b011212ec3b1876720221bec52580a304aa05941238ffd1dd603044c182a689f7011c02084fb1d2a016c2e744fb8a06010444a823515b905f66eb8e1b098a389c0be922f1bf905fe0bd8503245505f66408c7d027603ac71a84bb147e46c40b28ffd1bd503ae1d3803b00b6140c50e922b1002200c075817d02fe1f8c37d9337077a4b44221820b0412071490c44c58b76091c85d445f8dca02d2201c79b0f321e3c80892c28717464c1ef4387808e386a1bfc44707161e8214fd22f1e4508a628184ab13924d1a0fccf9115b63b7a093c801103a131206bc35d05fd02be1268ba8809312c495f4047808e4cfc0238229059610b401280af1cfa08a41658047085a009414f8e970092104c1248b8900fe190c86986870b7614f42018eab0a0e12ac57640af80ca011c209822904922e2403f864321a61a1c16585bb0a7a100c14f8025136615140238413045209245c4807f0c86434c34382cb0b7614f42018527004a46bc1c340478452011c093825d0181011e11482cb0c86009412380af1916011c6ec826f08421f6c900856b0a5200941148643048e2b740578e29008e37648d78061084209bc90086ed0fb615647078049190a32241d48e3d0956141c99781b10fde1fcc3f1849100261f3441583bd077616dc27084e50a6a110c22f80d6808f02bc01281f91c7a1074032809f045216ec321824715ba38a4707804906fe12ec0609117008e044c3ac87e118fe3ff47218077077a1a0c28981cd16150e2e9db84d286ff02bc01281f900ca08a41238add1c52383c0248c8519120ea42fb8dff02d230ac8af84b10ee21dcc06982c50fc61f3437d87f10d8216dc48580770b2a0eea0fcc229048e141c0b984ab00ca45043ba882b09ca1bb43b882290c860ea42dd89bb07e2044a057c38b045216ec321824715ba0b2c01281f9015e1074969854304de1f6c9e292010ad60cdc1bf8213054902be0128229048e2b742af8769206e1d9c3f286fb0ec61fec3f685430ae213ec0578f748ae308a41238add004a02bc7db44fb84521f6c2ac813b075202bc030939d235e439499a83d5025e110c430877b103102be321842104de4804376824705960acc33387db0956431c9b1850708821b6427080af0bda4f0422e8aa11ffa15e42bb836900ce50fc15241f9804a08a42dd8643048e2b741c5855f0ec64044165809f09f610748f1901702ca095406082a9054e0ae431682630742037c0fc455fa6b24a6c7b144fb80ca027c114824715ba009427d80410ab6173c7db455b813e04f227dc13d1ec50e2e11485bb0c86091c56e82cb004a13ec1c5841d25a6150c13787db240215ac294c70b04264c6413d438b8452190c1238add004a150c137842124021bb4881838b1e623d8c7db850726b205b494f438b848e010c04387670df61f945108207063a0a94293838b24fe17b227dc2290b76190c1238add0596009404f80650ae2010404387630ed240443f6903723c6405c12a855b02ca0acc20e862d240215642b1870507aa117406082a70af217b492986d90dd213ec334850101ba4ae42af85291e61150e09e8e96862301942a142cb80560b2a114c22913660c422c2cb55265d0c46188858481af1fe40b680d68b2307dc47590ce8b0f1cdc5e04311804a161c7c292151dc200dc0308d4f1a960ea42e285f71ff24ea488f87630ece1da42208443088a1fb437d87e5206e476c510939d0622497c096812f0e8a032c2c8852d0b3e3e649b1887f265e1adc5aa459f8bee13542ca850b0a261b6c2674595888a110c8128b5507a916460128f59037b01440de45878a922d9c114440d99da33a4334435780d20054010842101ba1c2c382827b0cd20b3e22b82cf021d08a62c386410b7600941d485910b3e103448287630ed2404481b90171f0a08a420784dd1e4a0d5c36c85951f3116462c386410b76009420689050ed240dc74580810842167c2c88f848b3f161c87c840c89a31b642684595895613422c8c4dd22161b6425484d1828213422c5c56b284d161e2068585004a46bc8748f848b0b009470e440d804a3b82057c42102ca02bc20684e48ae300940778f168abf00940778ec28453403c25889bf04521f2a2adc065004a45046158f448a8b3bb46858fb6808f091c32185bb004a38a46f68047088e14a420e93b11c7a1b644578e42870f0e1c780454382d20b12184c65f0611)))) (q (q (ReplayFast.packedGroup 6 0x3bca13ac41b00d61bc428487ff024642243fd82550ab228d427383de84e7197432982e5291a036c12382d90671048e20d806b0c76142437888070ffe422442d87fb0ab2296c1ef83ed024509760128f82849b005c7ce421198923c4460f41ff89562a2a0fcd2f126f64aba0eccb21050a076439d872918a507661428b2118521c8461340e187ca10ac26240af88ce0f5a023cc2f183a1c9c619404583fe1cdc3928bf6802f16ec32080e1008a07a42a180470a8e1084969801704ba09c499f81d9015d07a621082730705076606491ec815f152c17f81e9015d011600b854b008a038412e86410b76108454b81d8808b0a7c070801704ba4cfc1ca80170c820384022825d267e03241084045853e038421082b50b06150c02385470c8216ec969801704ba09c42a0933f0a960d541268477008a02bc1fa87bf13ce07e417f83071b3907e6234843f088207e2070c31f01c2005c13a86410b76107454b854b03b307641d2449fa41a51a2216c73308590d562a5851a85df0bbc1aa425b8836096a14ec41d053911962ab849e85230f9414843938d3640921b0c30309f904761f2811c86ab0be487141db8972076a18fc0e104ea005c320854b053e16ec12686e721b22b041c9429f802e1904189427581c2005c698835515ed078617d81e081c303842aa801684230f6c28541e185ee09d415940e18c82005c12685410a96011c2a1854721b211dc2dd92d324a64cfc14f853d08ca0c7c10881e103d2038489e84411c364ea47c141e18c82152c126831303c21efc2d28361227a1224278850a842316ec32080170a96093486c829f0abe08442c185228abf190400b854b049a43642a080470a86151c23b853d06264cfc14f80c303c21efc1b0913d091e2baa29ec641002e4cfc14f80c30abe142c28b84f50a79157e32080170626152c12690d9056a160c2af42b58c8216ec15a455f8c82005c2a5824d062607841b0851709ea2bba14fc017267e090c3208217053d0e5693f8397072a25a21c6c8ab071a18aa2a3c01f1b0d07e67c781f91c35151628b84f51661150e2a193910c8210642dd85690569150e32085bb002e152c69884190ad24e3c291821122510e4e54b83928a7b2c9c59f8739167913d628984f48a5314a474c81691e6514a60b9816d1cd10ce6373833906cd12de62284b7188d11de2dd92d30bda1ba4332431f860e1c2c27f41dd88ee0774399873916950776595872b1659076618f80ae81af0b240ec81dd01ad13ee20c82c31716131227ac51119a910f650094d5087a1cec5a644f189e213d45f7873b177d13d639e858689e32f8c5f08739177913a66248c470e3a307a268cb27167a1c9c5a144c5a28e477c17f40fb81f6130600c93f2896f1c5c62443db87b612dc39c8727169912de5a28723169111de5a38b450e5e2ca221bc043264d10ce5cb843318961ce461144338e661cc43958c20885b1c643988c24821b115c086442b8d464eea1edcb2916561c7c59742a780d60a9c58a43938c5209d43174307872e0e4c317429f855a0a9413780c0850b2c848268c450e46307a0ffcbe30e3e2f9a0e9c79f121d005e142804703a6361c00b84131366094477b90cf171a2b741838fd10a4e1b647d68fcb0a0a21620e9c017083215a432085bb11e24b4c1ed807f0826449414f81d300d607fa14fc07f0826449425d829e87b70b2c09543878ede0292153c47707bd0a1600f80170826011c15389b304a20a147688039219e0c1c56e85271ede22847b04285802e094400f841300fe4494183828486b335cc7b742a7803e005c12882a7060f104c2dd807f083a0c9c25b864125a61642153c387002e09440238add054e0c1c1288413171a1b9c867853d0a8e190400f85bb08420d649698cad1386130428b85750aee10da1e3c13100b64532153c2511366007c209842d21a6149c153892905be3a521c3c29f002d049e220812714390c1e7448f911a8e350c0758f82854f3be495e8fae81d705fc07541ff80fe104c89284190b762ff432081fe853f01fc2099125050b10642dd86410ad232b212dc06b162a11f41ef41ff8ad2074c0ff852283ab0f8497b41d3883215a442283df0d9e13c208ac04b02b623d2074c39724fd005e07480171c1e00dc04387632022011c7b681151cfa525c5fe4115802e03a4023944081d3005c02382851f1e011c00b82851c6619046c48d85053e3a841238add1f5a0e9c02d803b036208dc4b0876b0ec61d9c44087a30e8a1bec12a825b04ae03a410384e881d308dc0d8803b03aa074c5ad80e9060e04549a4429f850a005c0238e33008e3fe43b490370c82091c56e8fad26fa091c2f68fd10db2144c9b192b906fe3f2c79d934f1ded0a169c78641083216ec2b488f117fa0a7c1428017190e190420c85bb0ad223c4969812a850b4e3c00b82850c8210642dd856911e22ff414fc27500de470a142cbfd04aa32cc14283c71d2d005e00b9245053e374415382df80b635ca153c0471c1a4e4470841a38dda068a14fc017248a011ca11428585be04f20d1c1a30849005e922801682fb13d41ef412388ba138200bc123271e005a091c0170832007c2dd817d054e19046598569050a23c414f856918ae24a429391c307ca44a4091859a854f0a9c1abd3911c3d0a9e65982a70c820a12153c17f18e231b4075417d82fa) (ReplayFast.packedGroup 6 0x84273c4ff23720562101c0251c4e46fc71594250406139c7164203804a389c31c82751c61068e9228e2f002e38b40d18dd50b5e141471585030956080c67987fe8a0b009471393911c5d080e00b82031c59068e0128e2702fa068c715417d84de28d403584210c8a15a40be862a83470094713851104de28d40b284ab0c8a15a40d1862a89fb222c9c044f380623f22278c2170239139e32380311c6113762888131138e0e644828a1110021d9c37d8763202200fc02d8a4b00e6236412a90aa894b12ac7f84477920a4ce43b444699baa016c12f80a520221ffca12443f842e191408e44378daa0c9a1c8c3911ff910b629983bf085a1fa41f693de885b4aac1df442b8bbe176c29383ed12ee0f2a211cff10ec6291a07ec0fd00650ffe5a383d798fe1baa086c2d502190f363bc92da876300946a4804f082201fc1f3917d262212fc22082290c723e542108ccf064d0e5e05582df1ba50e569068d68872334cc9d093d886e30b04083436d87ea34ca1adc16d27d10d568ac93d886a7032c8ee43398ee2029a19ac3cd0882108a18fd2f7289e28d2189c4ab0a0e4c5a178c037264d0b6688a83d4856b18b4183908e84a30f942b48af50b36081c293856e849b0f8ca2d42118882217a093c50504221b640938031003e12ac12682350a9243a45b38e1d19323b82126c031003e049c6a8802b0a92103c0ff85ee842300c426e8127003e00ac6a881ff8b7a16fc1d8412780620116015854929da0f9c01ac6a10d3a166a00fc517006a007c28480310a921b640228b3d0192049c1e6401f8062137401a801f03fe13742d3850915264f4201ac0450062005c31d850904221b640128f9519be2b7c7118035086908462a485ed046a09441898e2317323d7a0ffc54915560f9c24590cb0d42166a0cec42d189e308a022c0450062091c28485171526129485d40458062005c012863b048e007c85d88c907ce0ffc5c58d9e806300c40228f990a2a04fc0228031002e145c7d1863b033a1454209825113663c9c7c38ee309622a2a09fc04500623e64022801700623e8c7c392df1c3d03de01e93ac808b00c400b84f50a2e03dc209824905e204fc7db81ff022a3c04223813102be2f840228bcd09262d4a0ffd1031e8a07fc4d98f0083ff51248c690f0827f092409f8115049a08440ff424d9f82084631d819d82be2f8209fc9b30492104c0ce81ff074e04fc25892bd1d8907fe95e8f0a833b3f04799863b09622a4c09fc9bb100249c207bc51709ea00c407b813f1f6e38f412381ff033a3c020ffd29b20720dfa0cec24702ba2da4a1c8b92827f005c01884f50a2e03dc0ce863b027e07fc5f0815d257a37ba0ffc03109ea145c07b8017033a18ec96f813f9c564c3c777815d17c103de00b80310a2e13d4123813f1f6e3f8471e83a72206010c07b8f11042207fc5f3824d1819084600b8f11048e302c5f0835b06a617b425b8c170b1e30041b681cb1ee903de00b8fe1048e084407b82b50e664c9a15ac247177a300c126c36d287108460ff8c1f0e3a4c9a0ffc7190bf64aca09fc19d0c7607fc96f8e01096200f421293ad1002149c40e813e83ff38ac01b8092833b3f0472380430f8100c6286819d00623e141088413136609440ff8ee0842306740188f85049a4d4c70e40318a2e14340ce8017048e00c407b86f11f76084472089b30569084625586f10a1a010c5f08ff91e5a4c9c3b48f050e3a25cc0ae81ab02da3d2207bc21118920e643259383086652041524031848e14340ce80f70062104c4d982b50de20b6405e933b02be440c1d38a8b13763b0c41494be85b3143437885b5074e12ac7c683ef103620ac9ea84e502e6396a15ac01723aa3c12018c0f70a1a067400b82b505b20c7c9a9803109560e9c2da83ef1056138422e83e525ed0c7e28683a70b6a0c7c6ec84ab02e613ca18fc3a700860c7c3048e7d1f1a2b8218fc3130db2537216cc017048e143472084ab00863fe479693270ed23c1436c873312e64f040d5816502da3ff47a442b58a1a1bc438c8e41095610da07bc2470a2e14340ce80171f761bc415a841313660bc4776818101ee2f9a15ac0170a2e38a42558fbb0de214342da80371ff24c9c3b187330f962a8c7888a3a850b099c0704273a41a367a110cf970e1a1b3c193419da48a142400b851705b208841398285033a0e42142c509033a0ce2139c50904e638647c584130de2312412882f084e714240ce8e2f017a2cf2110c50904e608840cec6f11892084438987151e221c343258371072e306c359843317f605b40ce8335004a2db43eb84870926204c620883d187908861108e9100b6359a110c5090442092415a42218a1210a43ff90111526377c9e88173014e091c1108c0a84e7142400f82850de2312434f87130e2a3c44386864b27060e5c6088bfb0a522454698827285b3145c92280170c760b6418f835507210e0e95e8ee686ab18ec19cc01f048e142449485270bda192c37486e7067202f499d835b09a10ce60128c9d1c724b9c1f285650fbd0c7e16c863b0a1238bc7c58413017a092425588c105e2012c2688ef3119a26ec1cc813114310b6631d8509050a0b64748817324550b6631d8509048e0ad621289290ffe149c80885ed270e1b646ef8d59053f26cc73042858a123a74717817316be1dd44b9901b1366)) (q (ReplayFast.packedGroup 6 0x7ac9228dd683d7035c6e78ff9142220046af8e7483bf077c6ef8905142220046af8eba83bf039c01280c103be39ac0b1851102622bbc56984810acd077e01280d71bae2414508880129ad036616580d903be0c2c9178025034607ac75b91691cc10c2e8cc830b19de372400b8eb31d4a332416341df81b227c40ef830b03fa3982185c0251d4e144401c813107c24c4422082dfa47a46348a141df85be104401281df22ce396216fc2cb03be33bc6e48ea3197e416a0efc2cb03bd0b1e1f093110f76104403f8d7d03ee147a0efc419009e0f8c3228569171604ac66788f081b3104416580d915aa009416281df058e3b248cb8f40858f009420880171e7e465c76341df80b600940278131229a0b1c0ef8f40858f0b1c56f8f50858f005c9c88f4c858b39cc00b8e7083d7104400b91971cbd077e00b8d9920b63f4a0d1cea7002e3a9206cc2cb15aa00942d7841112ce03640d18239090a077c8b38ec083bf465c76541a383fa3af206cc025026203647a08d131cd6016c8a6905b1e79036609880390a224c0c0278caf1ce6091466782912089035e9c880d8804f035c0d182cb004e07ac0ef4293883601ac237846b08bd07ae2888079017a1ee414982c503d6230400a82df0b6a0b1a16fc3951dd633bc7d7841f23da47bc323819f0f9d0b1e288888302ca4fa4801863b0f32406c77a41eb9f623bc444185b5026205940f581a6858b14442d4863926864fa44008165103a220ca738fb4852714447978ebf110604c40b281a712e6201414941df8596068c0ef80d6852749c479c41df804e077c2888245052626cc0b08e9b1e6a016c8b184b102d21dc420181ab058a20741cc947e8527009c12281df0a220a4c02d82df1de23afc20991630962457c32382c685bf016c8ce8f390c76102a149c2450a223a6c7348e57082612c467781311d32191c74f92710c76200414983eb13750a4e0128e9507ca35f42ac84b10a22236440088071012207442d879f099e18340d6871d1d3d077e28881df26861ffc808823915960df20efc2450a224d0c3ff9011100220742d481df02c22b2c7348e790962401c168933d099d077e31c85a90a224d0c403885b28ea20243cf88030df61ffc808880100fa077c1aa89f1268a018c130830b1d7d077e28893431002207473494e71d3d009e0ef802700f20e5405e824502be1ee404a809b2676006400a83f107ea0a4c7788153207e370409883a315a60c94156402783be009c31d8e9f01a30344565402782be091446c88090f3e1ffc80888010a222b2c74d841315e2009c72b901b02ca054c32384a9128626ea0efc1df05bd0e360b2901a83bf02f431c82450de6057c04d90b7012a0fc400a903f04aa0e3446c81df10010e367b2850309562274419430b80b600e4098909100e60c2c0d6435580b60d5216fc2df071a11a602d83dd847246ca1c6c23906fb1e0c74f42df85be0dc602d8cda86ab18e494142df82be091431c8e79189a144446c83f510022024335807d0f3e085c16f8e572932149ca528e9e85bf406c0b2815301960dc4260420387ea1bd20efc7b1214d036620c831707ca2e2a06bc2cb0346036401280d703be3f147d985110c8e13cc323841304923a7402d82031e6e12c48b182c722bd080e86e801506f9077e00b81df05bd035e16581a301b2009406b8d811d3a080c7d9851107ca0d547e0938713f605cc3ba845d12e60f7480d8ef3048a057c02580db013a448c1f883f51a6613121aac0251f66105c25d90dd08d600847e48d5f0ffe40445af816509cd0c5e32285690832470c095802104da0e34478862b080e4c3206bc2cb0346036406b831713e20d54234852908fd11a628880250c8a11a47d784ab270e05cc3b887750f6225cc415901b09ca3bac376824502be012c04e83f107ee1d2c8534469848a057c20c91c307ca00545c5809d0a3602521aac0d72722009428443178b5e08e429e40d78596068c06c846901ae077c7b48e9d1f8a0904288805b08260c5c79b84b11486457c8b18635058f003c1634317809a0df20efc025002e4e447d840d78596068c06c846901ae077c29193910a2a144412080251ad210740af8c4d07ee085c3228541062e05941838b5f0eea25cc80d8eeb06aa06dc9f54523804a4e4474a41df804a4e4474a89f11e5d035e0128f6904063ecc1208217009a360403f815f21ba12ec010802300de279c4a5815703be0e3c06b446981b211a40128e951f663ebc02d80171ace3ec431e8fb48a2b00947b0446981b211a428a801705bf3a6c16f8fbe8a2b3f0416f8e9c88d3036423485230a2914f62428e9e8a4714f416f815f048a39e465e85228a7b057c1228f651aea148e62682af0a370fdc14845158b8a3f0474e805b1ace286c7e444698a5211a423fca3f1cd111a62d784690a06064c294847f00b649f428b896488ff11fc9f444699d3227c479942039d3a27c479b40d9817a080c012839501b246fc7d98acf04de02dc8c486450571036605e802501b211a4284c2390b5e12147da40d9817a144459a8fc10a123f14124841301b2026a284cfc109564a2c12a90a70f6a20ac7d444699f66005c91f4203817a00941018025048211a415891bf1f6511a685b80bd04820ac47e080d98f72057c06c8ef284073da459a8f60834749140d1820308d1141686e846b0976) (q (ReplayFast.packedGroup 6 0x54434840f062a3e8c87a8f5a808b374c7118511018601147108ac52685011663982cb081e01141aa8e1e8127140c0498037017607c46cd40bb812612ac2818ff90ed240dc55984cc8127374c6fc817b25e21dc4808878f0ffe4ab49a38de722d207c2022c2791ba6388c565825f0b6a1dc4458901e806728443c79411010d009e1f084fa803f2c1c0fd4001804e007c000804503da009c00f804500020b2c049814d230602ec0b1808902ea14447fc87630ff600dc04483e125ee0494149845d2306366c31a803302ca07ac06c8f0880670f8497b846708de2c5420d806b241a02041658a350b6209ac145828104021ac45f2814314be464c01983c306920dac369843681770b2c92283e125ee119c22e9183083648340408511017637c4722813104fe059451a82550f2e048c72640bb881e091c05d8191078a18d422090cb0852442c2f9880109521022049c14d08aa0f8402983cb22d24bdc237845d162a460c906880b052614440a080371ff2024c3b187fb03a20c7c7f641d18af2099c135828b040215d48ac9444828314447228e0302da05042124191881e02ec90d41759c0637c46778e44828320043ff8a110ff63fe40f58e448177103c2a980ba81b3144423b40458002011406c8473028218e428888d91002207433583e10f764c442938441294a48f473a41418a220f8498884410822337c2308e71007204c416f40d9808a013c208807f00020b2c02d80d90c720f8c18a9311088211cc1148141082e11ac5c58daf22fa101c36386cd0da6076c27f850102ca48c49a1414180b627c41ee8f1881b3016c027841100fe091423981fd07c6337c18a87bb262211048d180d9082e21a42358b8b1b5e01b48be84070d8e1b3436984ff11120644846838906cd03667a6919d1e11011600080d9008a0dc431c88d9100220740a081d11ba1050642f8441239e378207ece0706fa3922022c3cf0089036600080d901fa02246ee40fd80b617dc04480fd148623646b38e030ffe3914808914f06f903f6044949481b300dc044908309bd011631c85a9006e08ec523891d0f061dac3b18a110dc61b74462885b0e9a2004a3a93af08524d1c1fd8011075a0eac11682310fb21fd412c888b10864e042b0860c8003000402287930299011603c804501121e4c71b4045808a02140a640458a2200dc6cd8635012600940228fda80030364000863911b2200440e80250a220dc46eb84731cd6063491e400181b2000411d80250f063aa206cd245011200941f38ea51c6e2b5c77d919915aa3cfa05dd11b087502263238044803f009c06c80bb0282007c04483e101fa05d41af8e4e83db0f8c07e4089803e3fe401b837323061d247f7401f8112007a0bac3e1230603f4723401f87c203f400f8e4a81fb2c5403580810822013c49380bd2622025c8c980fd110502267fc8769206e144420d920d01020b2c1f0918325ee11740ba80891fd505d67fc8a1110021d8c3fd8511006e12ac21a9181268e13840ba8719111a4a220a0c0bb004e036401281410f2638e20a0c0bb004e03640128511059605047ec8025070905060128273010205047ea841f1ff21da481b80898c8e0f9c0ff808882833fe43b490370282431a05dc02701b2224c01380d9072a0c2c2018025059602ec1378645056607b46fe8e3b29ce40dc4028d5e8177009413784210c8a0acc0f68e3503124f1405d801507fe333c229844d0c5e408c3164403859600941378645056607b471d835f8dc218f41af4395804e0364185875d0a2200dc1b98025072a3fe43b4903712e61d8c807826f08420b2c32282b31fae3d0c91e844107fe2a849f8816504261d5c80d81a70356032c77f812d0732014c5c382a487ff0acc1f38021002a44f41f5cccf079618bc3828a5e872b0e540c48fd6872b09bc3228ff90ece1bec01b842101760e5401080590262271c0398399040e0a947eb93c5069a252a185c893002e00946cc82cb03da009400b92451c6d07ae281917e81b30364013401f8c8e2b7c00a90dd1c8e007c72741df8a06287453093ce81b3036416580c103be07ac185924500b6009464e8e391c96103c8b48df3026246748a68e051c8e0d560ff8c6e8617005c02d8025061600dc26e8d0f227205940b481051df63cfc1328fd28617005c01281051c6d07ae16581eb1d6e3334a7641eb804a07ac0d141df81b203040ef8355004a0c2c71c8385806e0dcc7ee430ba48a0c2a1bec4170a090c2e1858df307c627c4702805b16ce1534727863d06fa359c2b98d7d1c8d0c2e1f1805b007204c48a68e4721ba005472785110dc218f46af880106162074335823508550d560ef805b01b2009406082cb06aa07ac4f88385006e343c89c837302ca3d0c1caceff04ca3f5a1c2c9f1004a37ac6fe864516ce153471d837d8b8a1b8431e83fe86ab009401c81050a221374098864506aa357c71d435580b61ffc401880920221bec3cf80a500e606b412a8384864b081c1cc830e8617016c3ff88031012404437d879f014a01cc0d68255085d077e06c82cb03be12c41858ddf006e0c92185c2cb01b2077c258802503d6375c288803706150c9628893270dc23aea185d3270dc23aa20f5c2cb020b10641f08b8b0c8a15a408288f10255077e0ef81eb1ce639841858e831bbe06c48ab84828617333422841eb804a) (ReplayFast.packedGroup 6 0x39fa091c03d088e43bc94e87e50c72200c50e8eb2812302440918eb7257a0a7a0a1c3a7084a050c40041238a22331c7418241042e048a0bec7e3049d048e0128ea7007a109440090dd0fc6443c4f340d9848a058481a409181b205f401e8025076e191c95e921f1cb2529c400880307ca005402c87e30df6398c4608077077a18ec0488123039a0bb20bec9b301b1050e40e84b123f6482a06cc14301b2090410b817d0c724af472f417d807a009494e80f7088e149c4f394a681b34af406c4143807a00940a18241042e05d475290dd243e0cc44f34175807a18e494e918701ed050e0258025243e200440187e30df6050c75290dd004201640b091dc828700941d3810b285239ec73290dd00b2045a06cce532852397a068c04500020364068805b257a48bc90f8d731e9e200440189191e15045e02591e081b300040688025022e4af49178a3f1dfa036476441178002011408b80d10286191c12484131996135401e8025074e2bc4288922f147e487c0b78f411a422004401846b07ca1f8c4dd83bb077a12bc0f38cbb180a14b41c94143a57a48bc51f8f0d19ea3d4209fccff1a02079c90f4117998e04fc1208103007a009410b9265077a43bc08b852729763bf208bc217048200f41dd83bd0882149c4f389f10286492408b8300828743747a0413f82064af44f88a3f1db233d478e4103807a0e9c2d4863924c24fb494e80f7274e200440384c70cd6216ca499475020503f610790b48187016c37e4045a48a000406182cb008a03f49c78025002e38d42558a1d10021bdc71b40fd804a005c0be8e3702fa009401e8e3b0a2218f4950853309663832022c0c3000203f400080c3002e04fc9c88044827f009401e93911bae320463e921f10021f8c3db81e681fb009401e82cb01fa375c6408c7d1c6a03ae50e80eb03cd03f62b484190c8a0e9c06b83e5015e2e2c09588f10a22169c4d784250d5e200412884ca8187491407e80c30002050c0ba83b70c8e064409f8e4e832300948df8e3882eb00941d38175257a487c6f588010ffe06447c68e34832316d4905934f1bf905d632383b7237e144409f84250ffe3e347244143804a38dc725921f0ffe01ac86e8f8d1c8903f6000813d01fa332c01280c3000200f46ef8e391c96016c0a18e15048603045718511257a487c9178a3f1ae60eec1de93031be6200c70281651c8e1104293812d00a21bec04180db097611c446a841708d64f24a338d5520da13fa0a1c0251c72326c0758e471c9e143c915816506fa48b470240fd800203f409e80251bae102c31d8e3a81fb000409e80c3018203f46ee83e50c8e126459940fd818228e406180c1028613541f28647166618ec9178a3f02ca03f20a1d22f147e036470141238486085c24a90dc822f059409692fa818700040618117065e00940a68e38822f0cbc01e83a7004a38e463e8c811bae18e493093ad253a20049f681030cd614ea061c0010186053419785af00d60e9c86e8e47279e2872061c001065e030c08b8ddf2936326c64b81bf007a079c2134117800200f4061863924c24eb440185270df60f9411f93c921ba03042a240c380020cbc06180251c7250a470640c38002030c197803d029a385429988a12875030e000832f0186325c64d8ddf022e3852061c03d074e50a42d4863924c237446328c69275a4a7440081030cd64ff2049c1692296458a022c0251c6d000600080450126030c12e8123004a005c1658d490286416c7918f931f223a4c2d7835a8287005c7c98d4905960ec482d8f908247009400b81231c3504961f38a5f0789030e022800104ba00040228093018600946a38d431f2a049479184b121d23e4c2d4863906b6144408588d9066a0eb41d58801100e1ffc293866b10b6401c2eb8dc7294a0ccc371821f0fb213f43084125804a35240278411059643a47c983b11f2212ec0c4815f02aa0cec8be40c3804a386c0618f9481270114000809304ba049400b80251a920b2c82d80251f263e44749934710020f9c4b3866b0f763d5c2938b76824b024c0228001004a3a247ca805b21d23e4c4b383dd1ead024e0008045004a386c0498025002e048e7c98037075d024e0128e891f2a420c70d4045808a4e3c04940458126011400091bf1f163e1c28592710c7609d2049c04500023a1c02d8123002e4e447c480931f0d048e02280011d0e3e2c091812502ca28fa092cf8b06fa3c846318ee882473a1c02d8f871722359a061c0370809011600080451126106c906808105960f8c58a92f72306144409280c30822013c3dd931122fa15d42b984750692142c1108122824b0f8c97b8467162a159420d920d0102337c55780bb0192114c88589c30525048e49d84b68187032412640bb881e16fc8658458808b000405d8419008a013c208807f0596031c1f1856726222e2c23a8479199e45f42888a7306921b3c21c850a8177000402280c7208a08d40918e910a2202ec0618e8e8247000402280c7208a08d405d812307c64c442208125094205064f88f2a824b3ca494c839a824711cc02240c3a132371a05dccdf008b011492280171ba6388402d835701273a4c6b34045808a024c0918037010e1da481b80c30176399c2888ab32479048e6e98df900b627c48ce8e2122d2379a06cc16506f9030e0f88a26808b491402240bb95be))))) (q (q (q (ReplayFast.packedGroup 6 0x46f642c580023c1a153c00119d90a7e0008ee0852b00047dd428180023f8213ac0011fd109ce0008f9884bb0004798425980023b0a128c0011cd9093e0008f46849b00047a4423180023c5a114c0011a2d089e0008f44844300047a5421f80023cea100c0011e4907fe0008fce83f700047e541f180023bda0f5c0011ed9079e0008e3283bf00047c741db8002362a0e9c0011fa107460008f62834700047ba419f80023d620cac0011ef506460008ed282ff0004707417d80023de20bbc0011c5105d60008e1c8287000464541418002396a095c0011d5d04a60008eaa8247000473e41218002330208ec0011d4104660008dd882170004756410380023ac207bc0011d1503ae0b481a681a3058c56940c3804201648a7894a81474c7403780150042105c5c5810102ba0cdc89184c481370624441407b8c8a3fca022d39f0fd100be7c6907e804b09541cc82a88003011401780010186410c05580250a22109440087ff0fc64044877807b01223b8c9c3809a80f700f43f183bd076e02ac1d3807b01ee399a048c04b02b64dcc04a83f50241009605580250232048c048810327220e0a048d2bd1dc9009605580250122028c0688e8927223a42051c0ab004a03ac9c880a281ef207428884b1245e482c2d5829481d70fe40a08fa6812302ac012803d076e0b2c2fb809101a2492465b8e89052a03dc0c5942904f245641718e76812317dc048922f0215030e022802f0002030c2888017084a20043f190ef0ffe26cc7718f8d0705030e00b8045005e00040758383023a031c80081232362030c7664123a57a395208ed1bf0233009495e8ede81d726cc022407b80f600f47938d051a1203aa03dc05b02fe354c6ab807b1f41042e79481031e5503de05583b701223a4414a948b0601026e74682271ca9024605583b7074e0a541fc810b1ccd01ee285863d02ee357a022c02f000201149228e1f072e287400b87ff1f1a388a022c02f004a032400092451c3601140558e211ba6040c9c88e22808b00bc00b8e23243e1ffc80880451596374a022c017004a386c20b92b5280d00be0228091000200f41d382cb004a01ec0178017159e212c8f98d931b2e059402c809b1fa6140c2558a1d10021ffc40187e309221f343fd86fb077616dc27192e3088a110c3fc8119102e118a04dd1f300ce00540108acf004a212c00b8d99017a02dc137803d031e062428881231e7e12c4953844122b2043c18c85c7061d00be03d8025008a024405e8001059603dc01792bd243e1ffc04d88c1009604747c68ef8813700940a18fd8805f03dc0178249017a104c04d928b04ce057c035841b015f067c0958882805f03dc094802f015d04a607b841b017a01fc0258129216e056c09f402fa57a487c0178f08825302f420d806b241a01fc02580d7025237020a1c02519ee3f4a095c19505d2038207bd1bf257a009405e83a70f721bcc08e8ec1244e487a057d2bd1e1901ee022809100020b2c057807b1096144409591f300ce01645678165017a108413786450566050c0c38ff505560e6407b41438c8a009401e83a7032a42fc18382ab0b4e081c03b85210eb614cc80f8f6e825747cc0338acf02ca02f40c7826f0c8a0acc7fa82ab0732144407bc1d3035502be0228091017a01fc00080af048a1ee407b804d044642dc1f8815f025604fc08e412b804a0e9c08592bd027e3b0207bc0f702be025404d801507e240fc12a812b004a00f4a14863929924a742ac844725ce3b4209fc06b11060a4c22f83d907be0c141ae4129883601ac025815b01b610c429b9193054d035e035841b1106117c094838b06b902be0228091017a000416582450f721bcc07b80af237e0472057c025074e042c06b80ae81ef03dc08e928b04aa04ae95e87af1db1047601292bd1df903de1d3810b28524af475e40d7a41a344a057c03d0c72498407b88030a4e1beca6693c923dd02460488001059602bc06b80250bee068c00b811d27223aca08ec017004a17dc0d185690c8a106466483a7143a200480f812b0b4e23c206bc0af0122000406b83a7023a463c95e8e5c823b4e4401292bd1cb1035e0578091008a00041658025074e035c08e918f1d45047606b864501b213c473f83e50b5e145c0ef40d7804a4e4406c8e7b049e1f9440194d6815f024400b804500020b2c06b811d015e048e01292bd1df5047602d8025002e04740578d731fa50476012801701a202bc9178f3e81af00040488045023a035c0df8123059610fa091c025007a4af490f8ce319ce079a06bc02501ae4af46638ed0815f15a420c864507ca09445c580af0d5e50c4095411d807a016c01282cb0c8a048c0df8217027e047490f8d731b2236340f3413f837e00f401280d1272248bc90f8d111a1a079a091c05b004a048c06b8cc706b1035e01e82cb198e48bc06b813e824700940689391245e331c78a40d1807a49240b292fb16be04b43b89485060102460228001007a034404881231d6a140c4508a1d0a4e20043f190ef1cc205d475b841304922bc40a182c482eb1f8c8778e610f6e05f47414123824605d490f88010ffe1f8c8778f8d1cb905d61248413007a2bc490f88010ffe1f8c1de84f50a4e050c0e84123874e048c0ba8e5d231e397a0bac19102ea0dda0e8cf8d1cdd064690f87ff06ee0e9ca1485a92012) (ReplayFast.packedGroup 6 0x8642e78384843321bc0cf4117810a027c06281bf05a213d428b8b1d101e2cfc598848f093616342cc92f2811b045c04980c304320ccc0e88331047a49ec032808d0ec640448a091e3063209960b2826484db03740ae810d0689045e1658093010a030c08b80dd04320ccc183823b05ae023210cc55b0125045e049855b06660c6419881730476047a049c0170126045c1b84203875211e2049c11702ee030c049820304ba0ccc1ce83110629080e20e9249030a036c0ad8b19060e09b20a5c5130629024e061804b06660c640a581d100b64e1c3b8881d0f62080c12e85070126457c91e812d019611049bc42038096056c0d882390b5a091419682030139052e18c80c3013e12ac9c387710f1e4204007948f16fa09741fa8390822f005c08b814b04320dcc1d780c30096056c06d924902ca0a1c205d39103bd0ebe9c8839783be0d4e100850b062330ac8d094e685af105408dc11b0689052e08b80c304320d4c1cb824f096205a41d783f9007a016c06680dd083a0e9c2fb93910c8a0e2422983111856242c0a582d725d210e43b980d507161b043f885350b090e5e1a980c327220e5c10f839da72205a402d81d329ce42bc40d43978c8a10741cb42d78482150410b8669290e0b5a1cbc03d00b6012c0b08245013a0fdc88b87590fc247743db846d0196457c118435386a6030a1bdd159151d0d4e9c89249030a059406d815b0096033420e828703b609b2143c05b050e478a148c51303a509b6322804b048a448c04e8f730905086608b80c3082a0f1402d83a708fe050c06680dd06820d142d383c507561b8408d848502fd046e22b8caa822f005c10c80c3022e046c061809f018e09b404884288237058402587b9048a19140668385072e02741f883f7052207ec88b87e10f6e046c0d14117822e030a136c0c70122064c0894117a70e1dcc37d87710fc60584025805b022e12f4127835322bd09a61d3906e8433016c1ab83c522821dc41d3942b06ad06d60b0851719c9044e28b84f515f5030e00b81130666044c185840b0226030c1b880390262016c48287670df601cc10387632022027c04280c10c8a4e441988315202e144c12a91b7138d030e061811306e1030e23281130816016c9c88331233a097425d81310072030c0da87590f3201cc10383150a2611640d68165043106d620e9332818716bc02d93910662467412e83a902620cd458c8307069200e42808459062a05940b8816f0dc206d40398207043206b43cc9011014a095425d8645048a057c0fa82a5018600b406f83a10746281210cc64516320c1c1cc824502be0a944a5825504d209b400c802d01be015c17f821903a106d63ad87590ebe20743e68491202225cc26984ad014a06b42248257073a1df4429815f036a0dec4a54465822605da205c40b02260c2a205c11305a70f1c18c4113822646c41bb4113a362044c171809f027a0a7a089d1b1053e46c4260939103e21074322845308ca0964089840b272207c4322846504b212ec20e8453054e00f499987590fc24b443db83bd0776081c0c885270882013412087bf227a0b4a205c50108fa1224162834b0dc2102c0c882390fcd102e153804d0a82085c120840b0a9e0b4a089d1b109821914232811304b111969c881f1083a12c4250881b29ce0b12089c41d272207c43228453076200f425d8113266612543f0812d0f6e0eec0c884410a821192089c645007a0b1437084a90882044c2d383f7189a12140c84113883a4e440f88453222e044c3ac87e109d64e743db834b025a064425185410d5e102a254c4a90775131637081d2892b10749ce84950eb113068e28305097b0e9c25bc4ab0a5e4e1a259c23b20310b6603290110fda40f480b845d05b112a641091ce89430ea43e585a7222d126632a94b6892b4ccc2039116890b08e4691448387ee0ad2240c655213d0d8e1b1832688ff0eb423cc5af0871023612e808d066111de0af824b171d11c61829199044d0de6421837888c740dca73446182ca05a47fe83ac88b3452c8f144538b861322228c0cb03eb054c0ac826303e903ae0b480330f3603aa214c1690851083e1c4913b049d01c61078070889b452c5af443f8a66529221dd00d014d10e69058771228904fe20d813e856b0acc15a40d78102035a18bd391062d0e460ae8390886f0104652437da7220df2093c4d5024d0bbe17382ee869712f4992429d85660a720d4c34b035109ee20f827a886b24aca52442f8b6a097c0d8842b98ce029a214c173044d0e1e1c390da884f0ddc8cc824e884b06448cc8230881b41c40cf40018002440a205c00108190e7e000839e88130004353440180021002202c0011b71100e0008db087ff00047f243fb800234621fcc0011b650f7e0008c8487b3000472043cf800232221e2c0011c7d0f0e0008da8876f00046d243b1800233a21d7c0011b590eb60008dfe87570004721439b800236ea1cbc0011b550e560008cc2871700047bb438980023f321c2c0011fbd0e0e0008fe686ef0004781437380023e6a1b8c0011f090dae0008f9c86bf00046a7435b8002352a1acc0011aa10d5e0008e3c86ab00047f14349800235aa19ac0011add0cce0008fb8866300047d6431980023eda18ac0011f790c3e0008e96861700047764307800235c2182c0011e010bb60008f0485c7)) (q (ReplayFast.packedGroup 6 0xa82092c3a7004e00941ec84d90f2a1de448b80f5875a12ec2308b5e81df08d4117403f85b61ac45f24025a10603bc021802701ea101409284d525361d8c3b390110fda1bec01281ff23c60f449ce8a21268a018c99793a9262604cc0f79150804b009c01283ff024a0f9498282ed05ba028c01f824c804b009c077804325361da44b987632022021404f80c105ba4c14176812507ca07943238247014609d4126851302d206ac01292dc83cb009c1b540efa60a009c0f2824d05da03bc0ff916907fe00fe01f827483cb009c092930505da099496341e184be0f341a841dd84760dca092c037024a43cc0434125804e00dc02d85cf0501047e25684af0fe9046e31b8a5a822705941be404380860a52075c3ff00f20e2206ac3c5029a0f62069c3d900f2079a068c28100f207ea062c0c901a1030e20f8c548143014c0258176805700ac1f3864514be02842c58be4814300ac3228ff514be295a041c1b11fe21d141f985ac80af16bc42e40278142020c013805701de0802041c0830143030c013840a8107009c00b837300ae0ea406184bb010a009c04f80c500863fe496387630ed2059481b850b0a26473c220850b0dc208ec5b0852707ce049202bc0c30086020c02b939103b6151c82d40838142010c069804f07ce020a069c0650752044c050c09f008611cc02b408380862b5c03280a101060ec48ce822881430fec8ce82a68107010c03f8ff70185015e0ba8027804e015c02180c3002e020c201824f02d203bc019819707121dc43cd837707c221a46be805308aa01642ac83cb01423fe4293876b0ec61da41c182570a3a403c81b8513291e4d7495c80eb0356035406986df061a346a041c057004e0214021802b013e030404192c702d2041410f4083808601940778ff90ed61d8c3b488c5202240dc80b82550442144c370947707da020c12c823b0df1020e7fc87670df600dc0988073064a271a01fc4b10a261b84a3b93271036000c807948e804f015c06180850086005c04f80c1004e0fe402d808321f60dda013c043005600fc08d82eb05ee009c0ed411b807e010c0158083023e241408d8769088240dc8e7831703a5047e18b81f08237010c01f89050ed61d3408f93910236217c12a90a703d5047e482876912e605949c88291203500fe25d841d007e25740b292c6807f010c00b8083007e10244b0811f29821da40b28255206e0b148e78441023500fe03284bb007e241489c87630ece059480886fb0f0a405c12a81dd088204c403980f3040e191422841dd920a1d8c808901704aa019401f913902ca046c02141258796006411d815902a60d341a78b09161a2c4c2e594888237378c015841d07ce191408d801907d5046e25d815902a6098c1a682a880af015c08d8043002e00ac061809f02a2109c0ee82a704b20b1c09241dd808646641fd905a824b016c10181f08237015c021802b023604140f3411b80ca0ea4089c01708fe0f1202bc043013e11cc02b41118056416a02bc0430186027c0a180c100ae020e06d845500a612ec041802b020205747fe838f086224dc08881851ee6456419f834703e60a8a02bc1430106010c01580c300ae0d040fb85c12192378c092405785c6030c02183f70756027c00b83c50a26044c0b285af026200e402d80c1083a0f9c9c8864503ce0ea402b84410782473c40d881f05b21bec245917300e5015e061939103ce1914021802b02860fdc1d58017078a12ec20e8de310be05fc02b82550c5a0ae4317856b0ac61c2c38282ff0cd2037c9f286af1296098c1a781dc822704c422640c38226021404f80c10186046c00b83850226010c0f0845500a6027c10c816501b602140ae8cab11a204440d18347047a079210cd2c70225083e1d48ff083c3046c182809f022604c402d803f010e1d9c37d8073040e1d8c80880850182292c12a82730c8a0aac1cc84f5138d046e68781138086044c8f3811a82a310440fe80c718b5046e0898017013e0d5c1e281730956046c0c980c1270e228c297411b8086115406d815d195624dc0bf812d007640ca089c0e70086046c1f093110882044c23893870ee2207428383c7247a096208dc0170226109c23883c7096e0ea40f841138086027c23940e785c60f1c1ab40cda07609a2045c23b1fe2022a049c77904d101b60b282868087010c9c8809300da0c6404693870a321dc2036c093008601b400b805b20624e441c2406d80864e44036809f0126021406080c3832610a4089406d80860f9400b8093010a030c021841508322e2c16180e7097611ac6378d7d263a188400a806d09fe062c06680dd01b60d1417f9159059d039e04f80c30086039c08d80930086470c13980590965046e20c8b8b062d023600b83328087010c046864506e102362fb80c30126010c00b864502a2021420a811b01190546042809f018a13d428b8b310b2e164c2be858915fe2cfc59d8b390cde2c8a021c0170085045e09a813722b23dcc82340e782ba27a2046c21906e5010e0468371022e023404980850186105408d8043010a027c06280e7072e083a073c0dd01ce057425d8d33068227a46bc825303c226bc587826d0d5e0b5409b8b1116060e945b287391609046e02180dd02a20fe4692811b041d054606e815106b2077c08d8352822f023404980c306e2010c08b81df00ca) (q (ReplayFast.packedGroup 6 0x1c6049912080db02840058063801e457a022c043053e0114036815f00c501b60cf824b055e027c0634045808a0a7a031c2010962033ca47879500c60dcc26c800b00e5018e100829f0086027c2e2807504e60e7c6834045808a171403a83c704e501161b9805b07ba010e013836b004e01141ff80430502018c126802507b2092408a8070808b009c021828100c6093401283d90b5e079456a80cd0529010e013807d02fa018c126802507b20194021804505da08e40af806d052a111c5c7824506d501f6013836b004e018c126807d0502028c17680a7004e00944b383d8814f471414a40a3804e00941ec82410976013403f839b05ba492406d815b1a6605940c288a7052a0a1c0ff888506f501f60138063049a00941ec81730a0e016c1e3844d23460a6c1764071878e0bb2031c02700e2018a03bd4e704e901c601384b100e20a04032805b22c61dc48af800f210101c60138071004a0f6402d8755001e2df4013802507b2104c93e85af07fd01c6013807100860a0409d802507b2027c0c98507036901c601380638276018a021c01300e2479c021407180ca004c0b0802702fa1d1c1b5404580ca009c0be8239036212ec009844100e2115437a8295065a01141df407188820194013817d047216bc2e2801305da057c0368295085a14cc83d836b0db218d412290a325ad01b60138ad506d5001600280118ee22b2a002c25f00ca16a400987b1214e01b400290a70976027c02592490dea036c0ad8165030a0aec1968233045e06bc11a8537012a028c008892300e2031a008c1d1050e07aa002c01300ca097c3d890a70b5212ec0028191009a004411a829f02be085c03b852703c61efc0d7940302ad01de33594a50589004603280050cd6500416240058026019412f87b1214e01b403e85a90976004411a800503a2111c04c400582be01340028233065a055c0aa802d0196059405387730df6016c037c03900dd00160268005001200340d780a50ee61bec037c131232a041a008c01302be0194335825f0f62429c03685a90976475ca00822f001200440d7832d2102055c0aa801901c60594054877512e606541258b5708ee130c80d406d88222b54626819e80cb004c013807507fe097c2da807707120194037824f097601b48e483330ee22b5c98883770882026601c8131015901be013806f07fd019603a8077071201941d4802707fe16d400983e7066601b421c824e80ef01d401383ff04be016c052877512e61ddc42d846b082e16d469283e51afa156430a86ed00ee12ec1be84f902ca140480d80a306ed01de02d824f22be003c050406da35e0ddc025924901b6056c036407580ea01dc0f2837104be016c05287710f621dcc04f802704f2031c4588013200216d4209920b013203c465d907081e308c40f58af1235e064204cd0dd002a026411a840c80ef01d40138077052a009c00991b113660bb2050c16924160ce203bc0131366097c02d80a50ee21f8c03a80ed061600f41dd807501da0c2c1d385b500b610e412c825f014a1dc43e6803d0ee61bec3f187b1004e004c05082490826110422284c31bc603c409983bd00ee081c29382cb0c8e497c88c85ed045a521c0e6819081e34e74226811303e103b612f805b070d02b63d8807d01e6032c0068233065a057c0ab40a18492027c17e82eb05ee0bec328865b060e09f41d3805b08720fec08a82a70272116c098844716b101d6874801280e708048ce829e80c70bb48cc824c8027009403a817700c6009c1ec83df079e135402d8039026246741d680ad03ce0ea405084411556217c1e2817f002603b40398209041604040b2817102de03d43e880f110321e243c09313118a40443f6874507aa02940e081c5226d04068f1844d0ee2130c07c40ed8eb61d6403e9011020e2d7c0b280f480270ea401c805b01da0404039875b01f2004c26384c30392071c4b741018b52073c0e581c30e8a1d3c424902909b10286012806302620284012802707b2018c05681e700b646741d68131007203d407991cd0f0103d625d80cb001a0564196825f0b6a319c8e440ad804a018c02d919d075a04c41be80a182ca113428983aa80eb018c03a875b21b501d68d68063804a0b8c01383d900ea018c05091630759018e0128063078a18140bb802707b21dc41d3802501420ecc1d640a1804a12ec655810108c205fc196842e80eb115c2208075004a0eac2898063078a037401383d901420eb41e99162814300940a182bd097631fc08084610cd20cb4217817f03722c7a03ac02500c60f1430281770a4e01d422083b90fc240448b180f480eb00941d5807503ce11ac2898063078a03740a182bd11d60f9425c8d7d08c215d49f0844c80eb009403183c501ba050c15e88eb18fe009401383d9075a01be258816903c1018e012806300de079c0bb8455004e0f6442f887d02fd01be012817708aa028406e8143057a027c2358869232e0f84060806f1afa0f2c2ba8a5f0ae6128c1d591590c4e1c241ed4063804a049425883ad02860af403181e708d60df486e83e502ca062c037914716be4564358877109460eac40e80ac80c7009401e812509620eb4256802707b20f7c1e784d500c61f8c1dd87b7088232ac0bf4063807a016c3ad87710fde01d40319017268a0f440998261240d07be06d815d2246) (ReplayFast.packedGroup 6 0x2d42021d095005309641268029235e087a014d38f015900060028049015a096422391af043e46fc00082270052141c96083ac8053089c12c80ad0052010a024c005212a001402483a7015207c42da91bf07ca0c1497b850708ba507a024d0950152001e03c829e800b0dc402c81d1000e05dc0248295000a11041838b19017e01bc11180bd295601e41f8805f00520cc41778215263e501c8c4857727ad001e1b88049017e0a54042800680bb06dc0f7404980b2074458c80bf0092092c15883708093017412e808d000a11040bb823b006e012202ec08d00b207440028441017e0dc4037817700ba2502037c15f216d016602c837080bb1da481b91cf0629016605f803b00de097402e874d0ed6016418594ab26ae05da02cc06f04ba01743a6876b00b20332037c03b000a1104037830b0262450c3c08787201e1da404980cda6b205da049c0bf017a508402f406f817e00ec0028441295605dc11b80498296012202ec0bf000a110402e830b29564d3c0bb8319046e0c4a02ec00500b202fc0bb823708820c4c18c841f031212ec8df8277066201cc1994059817e02f403780cd06310016049830b00ba0c64002817706e20164066c0bf048a026c12e815f216e4cec57281d104720cca04dc507237a05b44db409386e200140bb94ab017d017602e80930529017602e8307163202fc1b880590ccd024e05f91bf01260dc202fc0bf159e220c02f409380f20cc2037c0bf0312026c567805f866201e414a405d800a05dc122837080b302fc05e8177000b0dc404280bf000a001e0a68006801f003c1f481448013021c44e9110800f03341994005852a001c4b080050ed61d8c185874d00b20022011c0bf0046062425d827703a1016604685af017e09bc655934f03a20c640d885ad065a1914a7484071886024a004c295000e25843b4903704ba0234a738314800f08ec04640058262285c14a808d12c21da44b987670f0a1dac3a680bf04de0cd41a4800900b2001c02f805d1542059409881a5020e0c0c00291d6804703341998371010a02fc0a68295047600dc04387670f0a1bec3b5874d04de033c12e814f278a00540118059065a16b4006823f195601ba067c0cd06660c5401b808708c61da2037c06f061503361b88017017e0a5403c8331017e01ac323831521ba00c2002c00526a903060028394817f001418740ad800a0942054c0050281029e002812a814b001409440a3800a048a050c0050241027e002811c813b001408c4099800a042a04ac0050205024e43f8330812300c41aa408f8a0e0e1203fc00501ed01f6378850d030101d600285270a661eec187404185da3e341824003810e000c020823122de068a039c01700c201e487d83d880e3093403c821e80db12bc1c9406586ee07c400b807905d9018e0a681fe80b705341404045817a42dc0ad845e8087431c40d900f237a0802014c7930052010c182803d23a1010e8e99095044d00a618c830b0f1a0972013c0050282111c1874025886a473a00fc01310a90066447873e80272a8c3258a9c801712c48d294e6800b0014012804300260d5c00f817b0956002c0f081e68017010c012800500320f14005801e80330094002801306ae007c021825f0b6a0064171916900e205da00fc025000a007c1e2801306ae010c07393870c0a1de40398176803f010c2d48025000a004c1ab8173075a12ac04f80c101ce4e1c06680db0ee205dc07c87cd02ba079c4518937232e0db49d040118b52046a002c01f008600140058064800b009c00f801100ca016c002804312ce0f7421240278022009c8d8825c804f007c26a8011000a010c12c800b00e9007e00880050086007c18282590a0e07e4162401f802210a400f92ad078e089a00fc04304be10ea00cc0ed0085004600280110032010c2da801f019a0c1200fc0430b6a097c1d3844700b602943b88993013100660228ad505a60c2a008c00502be011456a8245008612ec00f815302aa006419b809d07e2257400880ed0615004602180df00ca0b2c8d88011206a00f43f18191077a28c4a5c401f800a059400f804515aa0c2c01c81311649007e0c2818b000a011403282450596010c00f8447054e016c01e801107ba1f8c0c883bd009a149ca6680fd05fd007e021803d24060042002c04500fe027c02589b302c2091404e83f500c601b406d8157248e34cc196807d033201fc025804502c2091404e83f507ee01b492380db02ae0cb403e8d330596010c013809f000a023c01480dd092e02fc16a801e811f012c0b08245013a0fd469980db02ae0fdc03f810d06020424227833f0912007e4ad8c7f01b619a40f7801f03e6023c0dd82a50b12149203ec16500860d740d7825f0b6a10aa036c04300da002c234823080db093c032805b070a457c8a691a301962662031c04503fa26cc021806300da093c199805b074e16d421c406d808a07f4021800b04ba010c0228161048a0b442fc92ff0882149c00887e30771018e022804b02c2091404e82d107ea027c1c8802981b6010c0148004801701f4005806300f9011602185b5013e0e7c022804b00da036c0ad809104e612ec0ab80c700220cb404a87b101dd0246022809f00da1354063809080db010c2da809f073e01b4100407d896216a421c84d9000e1e54a47407580ca0c12039c5b504d1)))) (q (q (ReplayFast.packedGroup 6 0x49c04f82cb0d5e0064455801f0e1a1c4406081870cc61ff200fc0230bfe22ac358809f09ea145c25f86cd014e4214017809d003e1b8405e8b40803f008c04e801f029a039a017c0230d9a0b2c2108a530e0e15ac051401f80460f9c2c0800514a6030c06a401980461abc28b812709ea011c1f384d1017a105400c83d7000100660ce84e88023008c28b801904de4e0c008801f005e09d40ec8127090e126c1ff897f25ee16bc40d887f03fd00be0118517003209bc9c18011003e09ac1658267013e456403c805703a607c407581d9005e124c24d93110009015e0118517003209bc9c18011003e09ac1658267013e45641f292f708de11ec243803503b20b1401780050a924c440a68382803f008c1aa80d103b20f9424392f68023008c00c826f2706099c135825509ea145c323828300ae00441aa80d100b64b9c2bd815f09b5004601180790c8e13d428b805903a6027406684ab0de216a400f801080b3008c32386350596106c03592e707ca4bdc43182e101c2156422e816506360a24255917f0c2620a437887b10706429c0ca40578046006414786470c6a09bc9c1851704ea0a0402192e70af610f200cc02309ea020c31a86450c8e03c400c827507fe12ac3708043251602f417880d48087008c1ff81ff0152008c1d482750dc212ac02b823900de05f200cc0230106191432380f1003218d427a851700f2010c07686f1095603a426b80e3013a018c0668597017a004c02c82a281e3008c068879d00b503a6378802308ba13d425584e11052284440e80e9251602f47fc80d481d325fc04e40e38046191c32284f50a2e135c24e80d1013a110437886e115e6004c3bf40198046020c32286470c6a13d428b869d0d4a15ec2c986af01da4b9c068809d0dc2038c0738a9d0de2510c00c40e3865208741eb84bf0676029c09c40838046027c07680e90926121c071849b25ee020c06880eb024e01e404e80a981520352074c02309ea145c21981d901d249fc32586c515420bd417280170dd6005409c86890d1614e2076c02305960d5425580ed04ea108418b80bf03a60ea404580ef875602f4567807b830e01ea045c01701160e0a076c023025a01e40e98a3507ca059497b845d04fd03ae0e9812700c5020e988808281cf13d428b83ff04ea1b8461840e38046124c243834b0652027c1658421017e04e435789af018218bc3838116818f008c210821d0d8a170c31740638046018c04e405b8046016c1c240c3865e0272060c0230cd226bc2b18a52817f008c17482f5030602c205cc023013a0e1404783e51ff220c418f40a9895602a205ac02301aa220c068809d015b12ac0a680a99ff207fc1078762814f008c0c193e4814b169c15b40a38046275c05840a1804602f4420824107e24f2c071409f8046010c03c83810735026602180790735020e0118083017a0b2c1558ff5030e026405c409d81d6008a041c023017a020c04cc3f126e6000201ac03510ed025631b8b3c8107008c033818301690206061802280ff008c0c484bb083e257415f821303e901d687f80fb03790176040802280b308d402b403d806e0162013ccf111f9008e0118094801300dc2558008804701d400b80990dc2008c0138151017e00f402e80a30a6616bc11c884c80bb008c0138151017e00f40b0804b00ea005c04c80a101822df4125940907ea031c02e80ad29ce207c3f2846c80bb0b447fe8d331b9628c402e925a804f008c2898075002e026437080a9004e028c04180ad08e6356405f4027804e01d400b82390131009e013807f0145009e05481310046144c1258083015a11cc0af8027169e2e4c2468b8e810704c401c851328a20b7c10880be80ff02a409880390046144c03a801701321b8403f8473015a063416f407f80ea005c04c80bf004e10b2011c51300ea005c04c86e1014202747fc8037264e01fc3b587630ed20fa425584b10e9a25cc81b80a5015a473c20e844104760cbc0118b61020a149c04f806110be2d9c05180a9071a020a048c6e30a62177203ac0a700ea02740488ff9013a1dac46290cd0129024604c8075013a024405f808900fd01d603a80a681c728c415640db859a03fc1da40d983ba05d2067c1df04020a7c1d494b2819b13141c44097831e4ef202ac55100aa4352049c50701a1024609e807e808343a44d9804080eb01fc03a8099136601d404c82490826028406088c9000101d603a80a300fe090404880a101820b440b0821729324b34491854f026e04d40db81b9295a0bfc22783a10cd20d94365836e812301d405189670152471405f4075812202a403a80bf27461fa4462843f0129024603a80bf01b201fa03ac3e72622110403a8025012902362d7800a80bf123423d91ea8007206c412900f0eda000a02cd0c3218d01264e1833c808748340ed4041882600060028001238a02a2003c647012100060028001008247140218305237e001c0f840438956141c2da83a707de20ac14f8079017a3ea40f8404180820a7c00290f902e901060028001009217142fb804305c601947fc8763237e0102024c0ab029a47141bb40018002001402180a905da005c1bb80ab00920cbc17140498152005c05591f319ba00540af8096808747140024001800a00040148043212a02a2021c04305da005c1bb80ab065e0b8c66e91f3002a) (q (ReplayFast.packedGroup 6 0x2c04280c30166011c2008209038a14b468d822b02d6051a00cc005000200bc0058c6103fd004e94d800a80031914011809f059609bc009800103d2294c2b5827a8003008c165809f002600641378017000209ec109806904e208142b5802d003644f424093948037008c137809f0596004c000827b0ad6084c2e085c30032001400586690d5e4df42ce40018046101c1fb82cb013e004c00c826f083e0bd4179870b27e2063c010801510da13fc470847500020a740874019804600649f881e9002a333a00cc02304de107c13d821301620be40348205056a006c6674013813e0b2c17482e50d62086c009801d07ce168c5f285630031007601180130882086c13783a3054a08d400584ed0009004e011821b04de0e8c15282350d620b9c17491bf013e0b2c00b800b0026001497087670df60cbc1c49215273a504c096829d0655004e01186b105ca0ba420f83e717ca153400e8013199e53bc4d7401d80460f9c35882e505d209bc00887050056037489e802101ca13bc5504019804643241e0801c8027008c137862e801700640098635003e002c014803100461e4c0028533007616bc9984031804602f400882310f721e4c0c8800528a2144c0ca4029804652ac01187930061007e01180190026007c32280d4803f008c00f80bd0f724e940028011006200d410f8079005100d601180bd10820fc41fb8045003e1ee49d280050086012c04994510069012e01183a7159e13d40b292a9011a0b12022c0230d421a7c01f826f0c65010e01180bd10820fc404b91ed0f724e9400282ef04820b2c51882ff27ae0b2429389db23e60dd401ac2ed00f207c200fc01f004500c60028011049e42541bb401fa37e007a009c0190016008c05e8013002200c420d82ef059601ac057401f80ba008c42580bd0022010a009c023006a00c404f80bd0596007c9d2820d000a027401780930096514440d87b90025007e0118031013e02f41658011008a007c04e4045804600d405e8045009a1ae4002404d808e00bc02587e10f6d012e1d393e2808f008c0be807903d501160118031013e02f41658011003d00d60118031013e02f41658011070a00d4068801f88422b3c8f980b7003e019c17f8245279500d602e8023017a004442580350087013409f403580464a2c12a81a301ae1ebc02780048063008c04f80bd0596107c8f6809705de0bfc12283a30fa500be011801100e1002e00883ad00320f142d7802f03ce0ea400583aa805f008c00c938f01a9007e1749170803301041d580170082006400883ad07b200bc0b2803106ae007c975850d0de218d46ae882d10b64d342da85590046096c55184f68063008c00b8041237e0062017c023002e010400c8011075a218c00f91bf0045007e00b83d906ae00c403e840f232e0b8a00cc0d30045004e162897f0609004601180110312004c137864515424f14010833700fd004e01180110026006405e86f28033008c8df809d0976062420f80d5029a030c7fc8275000a1dac3b486e10a261d3481b84d30882217c13b817c8027008c00891bf0082034c01180110082004c03c8073269e0bb2009c023002246fc7fc8769206e191c0e985130112001401185c5048e4d3c1bf80648023004c00c80110c8e007c0938275075600f47fc84410ec62aac7c680048023008c00c803f0026004416580d507420e8c0178035008601142b692e6808b008c06a80ad00b5010e01180a305fe275c1fe80df0686029a01fc099004500d601183a30596099c145828d016a027c4eb402f80460b2c04e80b9083601ac142401980460044165842104de191415980bf003218ac2b583a305960e8417f4019804609bc32282b315820e8c017401380460b2c2258023017a0104008851705963c44009809f0032106c03592e707ca4bdc23781ed11060bbc32b8a6b0aca00fc190832303523594253804506110066011804109ea145c068809d0956006401a827503fe0ea47f8881b12fd00d601180790c6e074a00cc02301a2312402186f100f2074a009c023017a01041cc84f50c6a0a3414b80f125160894021800500f20e9c0e980cd21fa1bc444787428023008c27a85170022006431a86450c8e00d402380d10046010c03c81d3019a1bc400994dc808f008c02e80bd0596106c035920d25ce0f9497b846f08ce07b4535857f0af6129c195869108b6012c06d403580460064322864700b6035431a80110a2e00d401e92e707ca11047d540358046016c031807900850066011801109ea145c165809f00320edc1e18355008e0d5c01b8ff90ed61d8c3b488c50fda40dc00f801704de0c5c1c281fb0dc251dc8e78061065e0fb4220800510be0f9c0d1823b06d2129c2ee8091123a1174063852b023e0f541bc8c12803f008c1aa82cb01a2016c97383e525ee11bc018856d0a92007c01a404780460d5402080bd070a011c04a8280808f008c05e82cb084209bc56780bf00f50066011809f0022145c1658019271e4b9c1f292f708de15942b6801f0e263fd417f80350d6206a425386530882011c0ec803d0755011e01182cb008207b40509482803f008c16582e504d6127a00cc023013e0b2c00c81d309560ea403c8275084209bc04580bf01dd006604f801109ea145c165812700320764219864b093249fc36280c105ea1a2463c40198046) (ReplayFast.packedGroup 5 0x8431b8002806f00d400b8041006700ac0268032803b00740038041006a016a00ecff900ba002c01b87630ece1db43f686fb0fca00fc00b8605004200149ce83bb063a05e4097852d003a4d4c0368350807f1da481b87630752009c02f800f007e1294008405f804e539c001405d80ba06fc01b8021010e1d8c3b387ed0df62dac0028035223e4ea4510939d265e17142ae405d802e00d45b5800480b7479c002400180020202011c05f0045016600080ce80af0754011405380020362028c0010189013600092b50045012e4498022808f460c0114045962a008a021d1ed004500fe9a78022807745dc0114035804600040554033a5ce008a018c661004500be9b38022805b1fdc011402b80020322014c4210045009e0008372804300041b5401f80020d7a00ec00106b5006e000835880330174193401380020a7a008c00104e5003e0008200801b00040ef400b8002067a003c00102e9000e28580018046000c0088007049a005c127800b006e291c3b185af0002089c9c7887f043d000e003800f002e000c00c8280800705b426a800f002e002c0038037010a0044123801302fa3fe401980030a0e4d8c991876b0ec610043cd86d9001a1e8c80781ab21d60e6419683670582075c29390e6802712d40b6800f002e001c005801311ee0bb2009cb69001f004c000800f070a05b425a801b003a0ddc00f80050016253ca3e911e803f003c0098001070a006c00e837705a201440b6800b006e1154043808f00661d8c3cd900f23f1007625a816d11ee002a00dc0130002003c1c284b502da002c00d88f706ed006e011800f0716004c9c7802300260004007838500160e2400d800525361d8c3f68d5b0c8a0294997401b801e004c0008385001608dc0d889610ed61d8c3b487a3201e25cc02984550002002c01b8b670a4e075c160801a801f002c01b80870ec6403c009801d02da003c25a8422803b00040058037010e1da481b94e706a9006e27a91f88027002c01b800707fe021c3b4903700ed001e011800b010a00442fb814d0036001c00e8013049d0076011805d07c200440ea829308ce460c20d803f0596103c05d910b0a920d8c2f582990291004e011800b0036001c8c18085029a00dc00e8384800f008c0058085029a00dc0088013000e0e1400e824e800f004c003800526a6002a00ec5b5004d006e011800b0bee00bc042814d013a00dc2da802701a200660448013804646fc011800b000a000401b802f0026030c3b386fb0fca006403c921514424e741dd82ed223e081c0968133025e1104293867b0962110c00d824300e9006e202802f00261d8c807876b0e9a))) (q (ReplayFast.packedGroup 4 0x65c4d381a100150046004801b0221002e25881a7035a059c26781b303620d82004c0110a0e12ac00b8027003a004c01c8009000e4c9c370800280130074009809b001e006c1658411009e00a48be8ccf097e0062000c005003a004c01c80010082103c003802b1ff21d9c3c283e71556152422083c9007a45d400a80110076003a000c005004e008400e80130262008c004800b0822001c01581631ff2225c000876328860042005c3e7004e008400e8013026200e402a800b00661104012800f09621e348a180110f02011c675800c804b057c003802b007a00040084009800a0f9c01080090f764c442938441004a000a011c3e7004e0074009803900360b2c0178009009e10444b387bb262245f4005854d0a7e11ec02b800d07520184910800f0046012400880cb0956421a004c0210b52001c0158ff900121d8c0088047000200340cd800e805f0f9c01080270b52007401a8411000e00ac0b18ff900021d8c00887fb0956141c43f802f001900d61f38021004e16a400e8013026200e402a800b0066110423d8057001a0ea48d3800f0046004401e815f000d00ce01080272622001c21b8002803b00740068037000a00d40208037000a00d400b8032806f00dc1f1804523ce2d9c0158573166500de01f8037000900fe8b4804b004e) (q (ReplayFast.packedGroup 1 0x1c016803100060d341a786e100a62c4a003c0071ff21da481b89730ece1e143b1802b001a018400e8013026200e400f8051001e058c02c81390642) (ReplayFast.packedGroup 0 0x7400991c5000a000400b80270012011c008802b0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36876 : (runProg 6 (evenMask 217) (s36876,get4 s36876 0) p36876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h21 h24 h36 h38 h39 h46 h52 h68 h80 h85 h94 h104 h108 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4454,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z5399,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2813,Z6927,Z2813,Z2813⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1230,Z4616,Z1230,Z1230⟩,⟨(R u108 Z2256 108),Z6067,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2973 121),Z7092,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z497,Z4098,Z497,Z497⟩,⟨Z1394,(R Z4799 u8 8),Z1394,Z1394⟩,⟨Z2435,Z6239,Z2435,Z2435⟩,⟨Z3236,(R Z7267 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z750,Z4268,Z750,Z750⟩,⟨(R u27 Z1570 27),(R Z5076 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2681 116),Z6564,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3412,(R Z7565 u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1046 21),Z4498,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z2000 101),Z5735,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2843,(R Z6979 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z3982 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1247,Z4670,Z1247,Z1247⟩,⟨(R u108 Z2272 108),(R Z6100 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7137 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4138 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z4837 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),Z6287,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3270,(R Z7333 u24 24),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z787 16),Z4316,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1634 94),(R (R Z5105 u14 14) u36 36),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2697 116),(R Z6598 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3491,(R Z7679 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z4532,Z1133,Z1133⟩,⟨Z2117,Z5819,Z2117,Z2117⟩,⟨(R u116 Z2886 116),(R Z7014 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4010 u8 8) u36 36),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨(R Z2325 u110 110),(R Z6138 u104 104),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3123 57),Z7179,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z637,(R Z4174 u14 14),Z637,Z637⟩,⟨(R u94 Z1528 94),(R Z4887 u8 8),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u116 Z2571 116),(R Z6456 u24 24),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3287,Z7368,Z3287,Z3287⟩⟩,⟨⟨Z884,Z4364,Z884,Z884⟩,⟨Z1755,(R Z5145 u14 14),Z1755,Z1755⟩,⟨(R u101 Z2738 101),Z6681,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3566,Z7761,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1167,(R Z4563 u36 36),Z1167,Z1167⟩,⟨(R Z2193 u44 44),Z6038,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),Z7051,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4046 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),(R Z4747 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2403 u39 39),Z6194,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u46 Z3172 46),(R (R Z7230 u24 24) u104 104),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4214 u36 36),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1545 94),Z4995,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2618 u52 52),(R (R Z6489 u24 24) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3359,Z7522,Z3359,Z3359⟩⟩,⟨⟨Z931,Z4414,Z931,Z931⟩,⟨(R u108 Z1846 108),(R Z5174 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2790,(R Z6900 u128 128),Z2790,Z2790⟩,⟨Z3632,(R Z7810 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z992 4),Z4462,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u101 Z1902 101),(R Z5472 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2821,(R Z6947 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3881,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1234,Z4644,Z1234,Z1234⟩,⟨(R u108 Z2260 108),(R Z6071 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),(R Z7109 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,⟨(R u27 Z1398 27),(R Z4804 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R Z6247 u24 24),Z2443,Z2443⟩,⟨Z3253,Z7284,Z3253,Z3253⟩⟩,⟨⟨Z765,Z4280,Z765,Z765⟩,⟨(R u91 Z1585 91),(R Z5086 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2685 116),(R Z6571 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3418,(R Z7649 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1057 21),Z4508,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5749,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2853,(R Z6993 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z3988 u8 8),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1251,Z4680,Z1251,Z1251⟩,⟨Z2276,Z6104,Z2276,Z2276⟩,⟨(R Z3074 u52 52),(R Z7144 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4144 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R Z4855 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2547,Z6364,Z2547,Z2547⟩,⟨Z3274,(R Z7340 u24 24),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4328,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5127 u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),(R Z6611 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3510,(R (R Z7686 u24 24) u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z4540,Z1137,Z1137⟩,⟨(R u46 Z2136 46),Z5849,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7030 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R Z4018 u8 8),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨(R u94 Z1344 94),Z4724,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u46 Z2341 46),Z6160,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3137 121),Z7186,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4180 u14 14),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u94 Z1532 94),(R Z4900 u8 8),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2579 116),(R Z6460 u24 24),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3321,(R Z7375 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z892,Z4378,Z892,Z892⟩,⟨Z1761,(R (R Z5155 u14 14) u36 36),Z1761,Z1761⟩,⟨Z2755,Z6704,Z2755,Z2755⟩,⟨Z3574,(R Z7768 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3839,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R Z4576 u36 36),Z1181,Z1181⟩,⟨(R u108 Z2200 108),Z6047,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2945 121),Z7058,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,⟨(R u91 Z1381 91),(R (R Z4757 u8 8) u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,(R Z6202 u104 104),Z2411,Z2411⟩,⟨(R u94 Z3202 94),(R (R Z7237 u24 24) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u16 Z726 16),Z4238,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 Z1549 94),Z5025,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2626 116),Z6536,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3376,Z7529,Z3376,Z3376⟩⟩,⟨⟨Z935,Z4426,Z935,Z935⟩,⟨(R u37 Z1882 37),(R Z5181 u14 14),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2797,Z6907,Z2797,Z2797⟩,⟨Z3639,(R (R Z7817 u104 104) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1019 116),Z4470,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1938 101),Z5568,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2830 u39 39),Z6954,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z287,Z3888,Z287,Z287⟩,⟨Z1238,Z4658,Z1238,Z1238⟩,⟨(R u108 Z2264 108),Z6090,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),(R Z7116 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z510,(R Z4124 u14 14),Z510,Z510⟩,⟨(R u27 Z1402 27),(R Z4810 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R u16 Z2450 16) 46),Z6259,(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨(R Z3260 u128 128),(R Z7308 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4296,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5094 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2689 116),Z6583,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3445,(R Z7655 u24 24),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4518,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u57 Z2080 57),(R Z5772 u36 36),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2857,(R Z7000 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z335,(R Z3995 u8 8),Z335,Z335⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4688,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6113,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7151 u104 104) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R Z4152 u14 14) u36 36),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u21 Z1462 21),(R (R Z4861 u8 8) u36 36),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2559,(R Z6372 u104 104),Z2559,Z2559⟩,⟨Z3278,(R Z7354 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4344,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5132 u14 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),(R Z6619 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3519,Z7738,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1141 94),Z4548,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2152,Z5869,Z2152,Z2152⟩,⟨(R u121 Z2930 121),Z7037,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4026 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1350 94),Z4732,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),Z6170,(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨(R u121 Z3144 121),Z7206,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,(R Z4188 u14 14),Z665,Z665⟩,⟨(R u94 Z1537 94),(R Z4909 u14 14),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2583 116),(R (R Z6464 u24 24) u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3331,Z7395,Z3331,Z3331⟩⟩,⟨⟨Z901,Z4396,Z901,Z901⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5161 u14 14),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2766,Z6887,Z2766,Z2766⟩,⟨Z3579,(R (R Z7775 u104 104) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3858,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1193,(R Z4584 u36 36),Z1193,Z1193⟩,⟨Z2207,(R Z6055 u24 24),Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z7065,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4066,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1385 91),(R (R Z4765 u8 8) u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,Z6221,Z2420,Z2420⟩,⟨Z3219,Z7254,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z732 16),Z4248,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1553,(R Z5061 u14 14),Z1553,Z1553⟩,⟨Z2646,(R Z6540 u104 104),Z2646,Z2646⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩,⟨⟨(R u27 Z954 27),Z4434,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R Z5188 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z6914,Z2803,Z2803⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1030 116),Z4486,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1996 101),(R Z5671 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,(R Z6972 u24 24),Z2837,Z2837⟩⟩,⟨⟨Z296,(R Z3976 u8 8),Z296,Z296⟩,⟨Z1243,Z4664,Z1243,Z1243⟩,⟨(R u108 Z2268 108),Z6094,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7132,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4131 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2488,(R Z6264 u104 104),Z2488,Z2488⟩,⟨Z3266,Z7315,Z3266,Z3266⟩⟩,⟨⟨(R Z775 u80 80),Z4306,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,(R Z5099 u14 14),Z1606,Z1606⟩,⟨(R u116 Z2693 116),Z6592,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3469,(R (R Z7662 u24 24) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u21 Z1102 21),Z4526,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2100 121),(R Z5785 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2862,Z7007,Z2862,Z2862⟩⟩,⟨⟨Z350,(R Z4002 u8 8),Z350,Z350⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4704,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6129,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),(R Z7171 u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4164 u14 14),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u94 Z1477 94),(R Z4883 u8 8),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2563 u52 52),(R Z6398 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3282,(R Z7361 u128 128),Z3282,Z3282⟩⟩,⟨⟨(R u65 Z866 65),Z4356,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5136 u14 14),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6623 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3525,(R Z7745 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u21 Z1161 21),(R Z4556 u36 36),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2163,Z6033,Z2163,Z2163⟩,⟨(R u121 Z2936 121),Z7044,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4038 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R Z4737 u8 8),Z1357,Z1357⟩,⟨Z2389,(R Z6185 u24 24),Z2389,Z2389⟩,⟨Z3158,Z7213,Z3158,Z3158⟩⟩,⟨⟨Z670,Z4204,Z670,Z670⟩,⟨(R u94 Z1541 94),Z4970,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2594,(R Z6481 u24 24),Z2594,Z2594⟩,⟨Z3351,(R (R Z7504 u24 24) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z918,Z4404,Z918,Z918⟩,⟨Z1813,(R Z5168 u14 14),Z1813,Z1813⟩,⟨(R Z2776 u38 38),(R Z6893 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3862,(R (R u4 Z165 4) u36 36),(R (R u4 Z165 4) u36 36)⟩,⟨(R Z1197 u85 85),Z4600,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2252 108),Z6063,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z7085,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,⟨(R u91 Z1390 91),(R Z4772 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,Z6225,Z2429,Z2429⟩,⟨Z3231,Z7260,Z3231,Z3231⟩⟩,⟨⟨Z738,Z4260,Z738,Z738⟩,⟨(R u27 Z1560 27),(R Z5071 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2677 116),Z6558,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3390,(R Z7544 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z971 91),Z4444,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),(R Z5192 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2807,(R Z6920 u24 24),Z2807,Z2807⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4456,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5457,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2815,Z6929,Z2815,Z2815⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1231,Z4620,Z1231,Z1231⟩,⟨(R u108 Z2257 108),Z6068,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2974 121),Z7093,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,⟨(R u27 Z1395 27),(R Z4800 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2437 46),Z6240,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3237,(R Z7269 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z761,Z4270,Z761,Z761⟩,⟨(R u27 Z1571 27),(R Z5079 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2682 116),(R Z6566 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3413,(R Z7643 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1047 21),Z4502,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z5736,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2847,(R Z6980 u24 24),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z3983 u8 8),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1248,Z4671,Z1248,Z1248⟩,⟨(R u108 Z2273 108),Z6101,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7140,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4139 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z4842 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z6288,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,(R Z7334 u24 24),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z796 16),Z4320,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u94 Z1643 94),(R Z5108 u14 14),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2698 116),(R Z6600 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3495,(R Z7680 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,Z4534,Z1134,Z1134⟩,⟨(R u46 Z2122 46),Z5829,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨Z2889,(R (R Z7015 u104 104) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z4012 u8 8) u36 36),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R Z1329 u30 30),Z4716,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 Z2330 46),(R Z6140 u104 104),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3124 57),(R Z7180 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4175 u14 14),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u94 Z1529 94),(R Z4888 u8 8),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2573,(R Z6457 u24 24),Z2573,Z2573⟩,⟨Z3288,(R Z7369 u128 128),Z3288,Z3288⟩⟩,⟨⟨Z885,Z4366,Z885,Z885⟩,⟨Z1757,(R (R Z5148 u14 14) u36 36),Z1757,Z1757⟩,⟨(R u101 Z2740 101),Z6682,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3568,(R Z7762 u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1168,(R Z4564 u36 36),Z1168,Z1168⟩,⟨(R Z2194 u44 44),Z6040,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),(R Z7052 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R (R Z4751 u8 8) u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2404 u39 39),Z6197,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u46 Z3175 46),(R Z7233 u24 24),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4222,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u94 Z1546 94),(R Z5020 u36 36),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2621 116),(R (R Z6490 u24 24) u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3372,(R Z7523 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨(R u116 Z1847 116),(R Z5175 u14 14),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2792,Z6901,Z2792,Z2792⟩,⟨Z3633,(R (R Z7811 u104 104) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z1003 4),Z4464,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1903 101),Z5490,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2824,Z6949,Z2824,Z2824⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3883,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1235,Z4650,Z1235,Z1235⟩,⟨(R u108 Z2261 108),(R Z6072 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),(R (R Z7110 u24 24) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,⟨(R u27 Z1399 27),(R Z4806 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u16 Z2444 16),Z6254,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3257,Z7285,Z3257,Z3257⟩⟩,⟨⟨Z766,Z4286,Z766,Z766⟩,⟨(R u91 Z1586 91),(R Z5088 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2686 116),(R Z6572 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3420,(R Z7650 u24 24),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4512,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5751,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2854,Z6996,Z2854,Z2854⟩⟩,⟨⟨Z331,(R Z3990 u8 8),Z331,Z331⟩,⟨Z1252,Z4682,Z1252,Z1252⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6105,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7147 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z560,(R Z4146 u14 14),Z560,Z560⟩,⟨Z1446,(R Z4856 u8 8),Z1446,Z1446⟩,⟨Z2548,(R Z6369 u104 104),Z2548,Z2548⟩,⟨Z3275,(R Z7341 u24 24),Z3275,Z3275⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4332 u36 36),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5128 u14 14) u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2706 37),(R Z6612 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3512,(R (R Z7687 u24 24) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1138 94),Z4542,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2141 u44 44),Z5850,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2917 57),Z7034,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z406,(R Z4022 u8 8),Z406,Z406⟩,⟨(R u94 Z1345 94),Z4726,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6161,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3138 121),(R Z7187 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z645,(R Z4182 u14 14),Z645,Z645⟩,⟨(R u94 Z1533 94),(R Z4901 u8 8),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2580 116),(R (R Z6461 u24 24) u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3322,(R (R Z7376 u104 104) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z894,Z4380,Z894,Z894⟩,⟨Z1762,(R (R Z5156 u14 14) u36 36),Z1762,Z1762⟩,⟨Z2758,(R Z6709 u128 128),Z2758,Z2758⟩,⟨Z3575,(R Z7771 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,(R Z4578 u36 36),Z1182,Z1182⟩,⟨(R u108 Z2201 108),Z6048,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2946,Z7059,Z2946,Z2946⟩⟩,⟨⟨Z463,Z4058,Z463,Z463⟩,⟨(R u91 Z1382 91),(R (R (R Z4758 u8 8) u14 14) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,(R Z6203 u104 104),Z2414,Z2414⟩,⟨(R (R Z3205 u110 110) u128 128),Z7248,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z727 16),Z4240,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1550 94),Z5028,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2627 116),(R Z6537 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3378,(R Z7530 u128 128),Z3378,Z3378⟩⟩,⟨⟨Z936,Z4428,Z936,Z936⟩,⟨(R u37 Z1883 37),(R Z5183 u14 14),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,Z6908,Z2800,Z2800⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u116 Z1022 116),Z4472,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1941 101),Z5570,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2831 u39 39),Z6956,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z289,Z3891,Z289,Z289⟩,⟨Z1240,Z4659,Z1240,Z1240⟩,⟨(R u108 Z2265 108),Z6091,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,(R (R Z7117 u24 24) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z511,(R Z4126 u14 14),Z511,Z511⟩,⟨(R u27 Z1403 27),(R Z4811 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R u16 Z2451 16) 46),Z6260,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨(R Z3262 u128 128),Z7310,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4298,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5095 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2690 116),Z6589,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3446,(R Z7657 u24 24),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4520,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2083 57),(R Z5773 u36 36),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2858,(R Z7001 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z347,(R Z3996 u8 8),Z347,Z347⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4690,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),Z6114,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4156 u14 14),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u21 Z1467 21),(R (R Z4864 u8 8) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2560,Z6382,Z2560,Z2560⟩,⟨Z3279,Z7357,Z3279,Z3279⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4346,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5133 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),(R Z6620 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3521,Z7739,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u85 85),Z4550,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2157 108),Z5870,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),Z7039,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4028 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1351 94),(R (R Z4733 u8 8) u14 14),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6177,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨(R u121 Z3149 121),(R Z7207 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z666,Z4190,Z666,Z666⟩,⟨(R u94 Z1538 94),(R Z4914 u14 14),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2584,(R Z6473 u24 24),Z2584,Z2584⟩,⟨Z3335,(R Z7396 u128 128),Z3335,Z3335⟩⟩,⟨⟨Z904,Z4398,Z904,Z904⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5162 u14 14),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2768,(R Z6889 u24 24),Z2768,Z2768⟩,⟨Z3589,Z7788,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3859,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1194,(R Z4586 u36 36),Z1194,Z1194⟩,⟨Z2222,(R Z6056 u24 24),Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z481 u14 14),Z4072,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1387 91),(R (R Z4766 u8 8) u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2424,Z6222,Z2424,Z2424⟩,⟨Z3225,Z7255,Z3225,Z3225⟩⟩,⟨⟨(R u16 Z733 16),Z4254,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1554 27),(R Z5065 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2674 116),Z6550,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3385,(R Z7538 u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z964 91),Z4436,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),(R Z5189 u14 14),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z6915,Z2804,Z2804⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1033 116),Z4488,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1997 101),Z5689,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,(R Z6973 u24 24),Z2839,Z2839⟩⟩,⟨⟨Z297,(R (R Z3978 u8 8) u14 14),Z297,Z297⟩,⟨Z1244,Z4666,Z1244,Z1244⟩,⟨(R u108 Z2269 108),Z6095,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7134,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4132 u14 14),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1423 91),(R Z4829 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),Z6274,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,Z7317,Z3267,Z3267⟩⟩,⟨⟨Z776,Z4308,Z776,Z776⟩,⟨(R u16 Z1616 16),(R Z5100 u14 14),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u116 Z2694 116),Z6593,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3470,(R (R Z7664 u24 24) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u21 Z1105 21),Z4527,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2102 121),(R Z5788 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2867,(R Z7008 u128 128),Z2867,Z2867⟩⟩,⟨⟨Z352,(R Z4004 u8 8),Z352,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4708,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6130,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z7172 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,(R Z4166 u14 14),Z618,Z618⟩,⟨(R u94 Z1483 94),(R Z4884 u8 8),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2565 u52 52),(R Z6400 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3283,(R Z7362 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z872 65),Z4358,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5137 u14 14),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R Z6624 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3539,(R Z7746 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3824,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u21 Z1162 21),(R Z4558 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2168 u110 110),Z6034,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2937 121),(R Z7045 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4040 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1362 27),(R Z4738 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2392,(R Z6186 u24 24),Z2392,Z2392⟩,⟨(R u46 Z3161 46),(R Z7214 u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨Z702,Z4206,Z702,Z702⟩,⟨(R u94 Z1542 94),Z4972,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2606,(R Z6482 u24 24),Z2606,Z2606⟩,⟨Z3352,(R Z7507 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z924,Z4406,Z924,Z924⟩,⟨Z1814,(R Z5170 u14 14),Z1814,Z1814⟩,⟨(R Z2777 u38 38),Z6896,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3614,(R Z7795 u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3864,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R Z1198 u85 85),Z4606,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2253 108),Z6064,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),Z7086,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z491,(R Z4084 u36 36),Z491,Z491⟩,⟨(R u91 Z1391 91),(R Z4777 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,Z6226,Z2430,Z2430⟩,⟨Z3232,Z7262,Z3232,Z3232⟩⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5072 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2678 116),Z6559,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3403,(R (R Z7545 u104 104) u128 128),Z3403,Z3403⟩⟩,⟨⟨(R u91 Z973 91),Z4446,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),Z5294,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2808,Z6922,Z2808,Z2808⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z4458,Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z5465 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2817,Z6930,Z2817,Z2817⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1232,Z4636,Z1232,Z1232⟩,⟨(R u108 Z2258 108),(R Z6069 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),(R Z7094 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,⟨(R u27 Z1396 27),(R Z4802 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2438 46),(R Z6245 u24 24),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3251,(R Z7270 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z763,Z4272,Z763,Z763⟩,⟨(R u91 Z1580 91),(R Z5081 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2683 116),(R Z6569 u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3415,(R (R Z7644 u24 24) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1051 21),Z4504,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z5737,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2850,(R (R Z6981 u24 24) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z3984 u8 8),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1249,Z4672,Z1249,Z1249⟩,⟨(R u108 Z2274 108),Z6102,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,Z7142,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),(R Z4140 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,(R Z6354 u24 24),Z2537,Z2537⟩,⟨Z3272,(R (R Z7335 u24 24) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4324,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5113 u14 14),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2699 116),(R Z6609 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3508,(R (R Z7681 u24 24) u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1135 94),Z4536,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u46 Z2134 46),Z5847,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u116 Z2892 116),Z7028,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4014 u8 8),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1330 u30 30),Z4718,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u46 Z2332 46),Z6157,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3132 121),Z7183,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z4176 u14 14),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u94 Z1530 94),(R Z4898 u8 8),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2577,(R Z6458 u24 24),Z2577,Z2577⟩,⟨Z3317,(R Z7372 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z887,Z4368,Z887,Z887⟩,⟨Z1759,(R (R Z5150 u14 14) u36 36),Z1759,Z1759⟩,⟨Z2753,Z6701,Z2753,Z2753⟩,⟨Z3569,Z7766,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1173 u24 24),(R Z4568 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2197 108),Z6045,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2943 121),Z7054,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z455,(R Z4050 u14 14),Z455,Z455⟩,⟨(R u91 Z1379 91),(R (R Z4753 u8 8) u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2406 u39 39),Z6198,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R Z3180 u30 30),(R Z7235 u24 24),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z724,Z4227,Z724,Z724⟩,⟨(R u94 Z1547 94),Z5022,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2623 116),(R (R Z6491 u24 24) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3373,Z7526,Z3373,Z3373⟩⟩,⟨⟨Z933,Z4420,Z933,Z933⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5176 u14 14),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2794,Z6903,Z2794,Z2794⟩,⟨Z3635,(R Z7815 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4466,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1904 101),Z5493,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2827 u39 39),Z6950,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3884,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1236,Z4652,Z1236,Z1236⟩,⟨(R u108 Z2262 108),Z6082,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),(R Z7113 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z508,Z4116,Z508,Z508⟩,⟨(R u27 Z1400 27),(R Z4807 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2445 16),Z6257,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R Z3258 u128 128),Z7290,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z768,Z4288,Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5090 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2687 116),Z6581,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3441,(R (R Z7651 u24 24) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4514 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2067 57),(R Z5760 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,Z6998,Z2855,Z2855⟩⟩,⟨⟨Z332,(R Z3992 u8 8),Z332,Z332⟩,⟨Z1253,Z4684,Z1253,Z1253⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6106,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7149 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z565,(R Z4148 u14 14),Z565,Z565⟩,⟨Z1447,(R Z4857 u8 8),Z1447,Z1447⟩,⟨Z2551,(R Z6370 u104 104),Z2551,Z2551⟩,⟨Z3276,(R (R Z7342 u24 24) u128 128),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4336,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5129 u14 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2708 37),(R Z6617 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3515,(R Z7733 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1139 94),Z4544,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2145 108),Z5851,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2926 57),(R Z7035 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4023 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z4728,Z1347,Z1347⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),Z6164,(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨(R u121 Z3142 121),(R Z7203 u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,(R Z4184 u14 14),Z647,Z647⟩,⟨(R u94 Z1534 94),(R Z4902 u8 8),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2581 116),(R (R Z6462 u24 24) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3326,Z7389,Z3326,Z3326⟩⟩,⟨⟨Z896,(R Z4384 u36 36),Z896,Z896⟩,⟨Z1763,(R Z5158 u14 14),Z1763,Z1763⟩,⟨Z2760,Z6884,Z2760,Z2760⟩,⟨Z3577,(R Z7773 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R Z4580 u36 36),Z1183,Z1183⟩,⟨(R u108 Z2203 108),(R Z6053 u24 24),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2947 57),(R Z7060 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,⟨(R u91 Z1383 91),(R (R Z4759 u8 8) u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R Z6204 u104 104),Z2415,Z2415⟩,⟨Z3211,(R Z7249 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z728 16),Z4244,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1551 94),Z5038,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2630 116),(R Z6538 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3380,(R Z7531 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u27 Z941 27),(R Z4430 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R Z5185 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R Z6909 u104 104),Z2801,Z2801⟩,⟨Z3642,(R Z7847 u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,(R Z4476 u36 36),Z1026,Z1026⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z5616 u36 36),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R Z2832 u39 39),Z6957,(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨Z294,(R Z3974 u8 8),Z294,Z294⟩,⟨Z1241,Z4660,Z1241,Z1241⟩,⟨(R u108 Z2266 108),Z6092,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7128,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4128 u14 14),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1404 27),(R Z4826 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2455 16),(R Z6261 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3263,Z7311,Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),Z4300,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5096 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2691 116),Z6590,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3449,(R Z7658 u24 24),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨Z1095,Z4522,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z5778 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2859,Z7004,Z2859,Z2859⟩⟩,⟨⟨Z348,(R Z3998 u8 8),Z348,Z348⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4692,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6122 u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4160 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1470 u30 30),(R (R Z4865 u8 8) u36 36),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2561,Z6393,Z2561,Z2561⟩,⟨Z3280,Z7359,Z3280,Z3280⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4348,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5134 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6621 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3522,(R Z7740 u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨(R u108 Z2158 108),Z6030,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2933 121),(R Z7041 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4034 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1352 94),(R Z4734 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2382,Z6179,Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7210,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z668,Z4192,Z668,Z668⟩,⟨(R u94 Z1539 94),Z4959,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2586,(R Z6474 u24 24),Z2586,Z2586⟩,⟨Z3337,(R Z7502 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z906,Z4400,Z906,Z906⟩,⟨(R Z1789 u36 36),(R Z5163 u14 14),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2771,Z6891,Z2771,Z2771⟩,⟨Z3591,Z7789,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3860,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R Z1195 u85 85),(R Z4588 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2250 108),Z6061,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2951 57),(R Z7067 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z484 u14 14),Z4074,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1388 91),(R Z4769 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,Z6223,Z2427,Z2427⟩,⟨Z3226,(R Z7256 u128 128),Z3226,Z3226⟩⟩,⟨⟨(R u16 Z734 16),Z4256,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1558 27),(R Z5066 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2675 116),Z6552,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3386,(R Z7541 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z967 91),Z4440,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),(R Z5190 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R Z6916 u128 128),Z2805,Z2805⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u68 68),Z4490,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1998 101),(R Z5710 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,(R (R Z6974 u24 24) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z298,(R (R Z3979 u8 8) u14 14),Z298,Z298⟩,⟨Z1245,Z4667,Z1245,Z1245⟩,⟨(R u108 Z2270 108),Z6096,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7135,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4134 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R Z4831 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2511,Z6285,Z2511,Z2511⟩,⟨Z3268,Z7318,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z783 16),Z4310,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1625 16),(R Z5101 u14 14),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u116 Z2695 116),Z6594,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3472,(R (R Z7665 u24 24) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z4528,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z5798,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2873,(R Z7011 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z382,(R Z4006 u8 8),Z382,Z382⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4710,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6132,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3117 57),Z7174,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z631,(R Z4168 u14 14),Z631,Z631⟩,⟨(R Z1499 u85 85),(R Z4885 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2568 116),(R Z6453 u24 24),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3284,Z7365,Z3284,Z3284⟩⟩,⟨⟨(R Z878 u85 85),Z4360,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5141 u14 14),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z6626 u104 104) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3563,(R (R Z7747 u104 104) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u21 Z1163 21),(R Z4560 u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2170,Z6035,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7048,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1367 27),(R Z4739 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2398,(R Z6187 u24 24),Z2398,Z2398⟩,⟨(R u46 Z3166 46),(R Z7228 u24 24),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u94 Z703 94),Z4210,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1543 94),Z4979,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2613,(R Z6483 u24 24),Z2613,Z2613⟩,⟨Z3353,(R Z7509 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z929,Z4408,Z929,Z929⟩,⟨Z1815,(R Z5171 u14 14),Z1815,Z1815⟩,⟨(R Z2778 u38 38),Z6898,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3616,(R Z7796 u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3866,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R Z1200 u85 85),Z4608,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2254 108),Z6065,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2955 57),(R Z7087 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z492,Z4090,Z492,Z492⟩,⟨(R u91 Z1392 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,Z6227,Z2432,Z2432⟩,⟨Z3233,Z7263,Z3233,Z3233⟩⟩,⟨⟨Z742,Z4264,Z742,Z742⟩,⟨(R u27 Z1565 27),(R Z5073 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2679 116),Z6560,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3408,Z7558,Z3408,Z3408⟩⟩,⟨⟨(R u91 Z977 91),Z4448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z5341,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2810,Z6923,Z2810,Z2810⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z5469 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,(R Z6931 u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3880,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1233,Z4640,Z1233,Z1233⟩,⟨(R u108 Z2259 108),(R Z6070 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),(R Z7108 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,⟨(R u27 Z1397 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z6246 u24 24),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3252,(R (R Z7271 u104 104) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z764,(R Z4276 u36 36),Z764,Z764⟩,⟨(R u91 Z1584 91),(R Z5084 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2684 116),(R Z6570 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3417,(R Z7647 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1053 21),Z4506,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z5747,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2852,Z6992,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z3986 u8 8),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1250,Z4678,Z1250,Z1250⟩,⟨(R u108 Z2275 108),Z6103,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7143,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4142 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R Z4852 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,Z6362,Z2541,Z2541⟩,⟨Z3273,(R Z7338 u24 24),Z3273,Z3273⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4326,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5115 u14 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,(R Z6610 u104 104),Z2700,Z2700⟩,⟨Z3509,(R Z7685 u24 24),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1136 94),Z4538,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u46 Z2135 46),Z5848,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u116 Z2898 116),Z7029,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R Z4016 u8 8),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨Z1331,Z4720,Z1331,Z1331⟩,⟨(R u46 Z2335 46),Z6158,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3136 121),Z7185,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z4178 u14 14),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u94 Z1531 94),(R Z4899 u8 8),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u116 Z2578 116),(R Z6459 u24 24),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3319,(R Z7374 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z888,Z4370,Z888,Z888⟩,⟨Z1760,(R (R Z5153 u14 14) u36 36),Z1760,Z1760⟩,⟨Z2754,Z6702,Z2754,Z2754⟩,⟨Z3572,(R Z7767 u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,(R Z4572 u36 36),Z1180,Z1180⟩,⟨(R u108 Z2198 108),Z6046,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2944 121),(R Z7056 u24 24),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z459,(R Z4052 u14 14),Z459,Z459⟩,⟨(R u91 Z1380 91),(R (R Z4756 u8 8) u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2407 u39 39),Z6199,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u94 Z3193 94),(R Z7236 u24 24),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u16 Z725 16),Z4230,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u94 Z1548 94),Z5024,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2624 116),Z6534,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3375,Z7528,Z3375,Z3375⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5177 u14 14),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2795,(R Z6905 u24 24),Z2795,Z2795⟩,⟨Z3637,(R (R Z7816 u104 104) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,Z4468,Z1016,Z1016⟩,⟨(R u101 Z1937 101),(R Z5550 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2829 u39 39),(R Z6951 u104 104),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z285,Z3887,Z285,Z285⟩,⟨Z1237,Z4654,Z1237,Z1237⟩,⟨(R u108 Z2263 108),Z6089,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),(R Z7115 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z509,(R Z4122 u14 14),Z509,Z509⟩,⟨(R u27 Z1401 27),(R Z4809 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2449 46),Z6258,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3259 u128 128),(R Z7291 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z770,Z4292,Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5093 u14 14),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2688 116),Z6582,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3443,(R (R Z7652 u24 24) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4516 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2074 57),(R Z5770 u36 36),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2856,Z6999,Z2856,Z2856⟩⟩,⟨⟨Z334,(R Z3994 u8 8),Z334,Z334⟩,⟨Z1254,Z4686,Z1254,Z1254⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6108,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7150 u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R Z4150 u14 14) u36 36),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u21 Z1461 21),(R Z4858 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2558,(R Z6371 u104 104),Z2558,Z2558⟩,⟨Z3277,Z7353,Z3277,Z3277⟩⟩,⟨⟨Z830,Z4342,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5131 u14 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6618 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3517,Z7736,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u108 Z2147 108),Z5852,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2929 57),(R Z7036 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4024 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),(R Z6166 u128 128),(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨(R u121 Z3143 121),Z7205,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z656,(R Z4186 u14 14),Z656,Z656⟩,⟨(R u94 Z1536 94),(R Z4906 u14 14),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z2582 116),(R (R Z6463 u24 24) u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3327,Z7390,Z3327,Z3327⟩⟩,⟨⟨Z898,Z4394,Z898,Z898⟩,⟨Z1765,(R Z5159 u14 14),Z1765,Z1765⟩,⟨Z2764,Z6885,Z2764,Z2764⟩,⟨Z3578,(R Z7774 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R Z4582 u36 36),Z1184,Z1184⟩,⟨(R u108 Z2205 108),(R Z6054 u24 24),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2948 57),Z7063,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,⟨(R u91 Z1384 91),(R (R Z4761 u8 8) u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z6214,Z2418,Z2418⟩,⟨Z3215,Z7252,Z3215,Z3215⟩⟩,⟨⟨(R u16 Z729 16),Z4246,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u94 Z1552 94),(R Z5058 u14 14),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2639,(R Z6539 u104 104),Z2639,Z2639⟩,⟨Z3382,Z7534,Z3382,Z3382⟩⟩,⟨⟨(R u27 Z945 27),(R Z4432 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z5187 u14 14),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2802,Z6912,Z2802,Z2802⟩,⟨Z3644,(R Z7848 u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1028 116),Z4482,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1995 101),Z5634,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,(R Z6958 u128 128),Z2834,Z2834⟩⟩,⟨⟨Z295,(R Z3975 u8 8),Z295,Z295⟩,⟨Z1242,Z4662,Z1242,Z1242⟩,⟨(R u108 Z2267 108),Z6093,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7129 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4130 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R Z4827 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R Z6262 u104 104),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3265,(R Z7312 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R Z774 u80 80),Z4304,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5098 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2692 116),Z6591,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3463,(R (R Z7659 u24 24) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u21 Z1101 21),Z4524,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2096 121),(R Z5782 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,Z7006,Z2861,Z2861⟩⟩,⟨⟨Z349,(R Z4000 u8 8),Z349,Z349⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4700,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6124 u24 24),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),Z7170,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4162 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1476 94),(R (R Z4867 u8 8) u36 36),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2562 u52 52),Z6395,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3281,Z7360,Z3281,Z3281⟩⟩,⟨⟨(R u65 Z859 65),Z4354,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,(R Z5135 u14 14),Z1712,Z1712⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6622 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3524,(R Z7743 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3822,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u21 Z1160 21),(R Z4554 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2159 108),Z6032,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2934 121),Z7043,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z429,(R Z4036 u8 8),Z429,Z429⟩,⟨Z1353,(R Z4736 u8 8),Z1353,Z1353⟩,⟨Z2388,Z6180,Z2388,Z2388⟩,⟨Z3155,Z7212,Z3155,Z3155⟩⟩,⟨⟨Z669,Z4198,Z669,Z669⟩,⟨(R u94 Z1540 94),Z4960,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2592,(R Z6475 u24 24),Z2592,Z2592⟩,⟨Z3341,(R Z7503 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨Z1812,(R Z5165 u14 14),Z1812,Z1812⟩,⟨(R Z2774 u38 38),Z6892,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3593,(R Z7790 u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3861,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R Z1196 u85 85),Z4596,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2251 108),Z6062,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),(R Z7083 u24 24),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4078,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1389 91),(R Z4771 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2428,Z6224,Z2428,Z2428⟩,⟨Z3227,(R Z7257 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z735,Z4258,Z735,Z735⟩,⟨(R u27 Z1559 27),(R Z5069 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2676 116),Z6557,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3388,(R Z7543 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z970 91),Z4442,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),(R Z5191 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,Z6918,Z2806,Z2806⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1044 21),Z4494,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1999 101),Z5734,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,(R Z6977 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u14 14),Z300,Z300⟩,⟨Z1246,Z4668,Z1246,Z1246⟩,⟨(R u108 Z2271 108),(R Z6098 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7136 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4136 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R Z4835 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z6286,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3269,(R Z7319 u128 128),Z3269,Z3269⟩⟩,⟨⟨(R u16 Z784 16),Z4312,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5103 u14 14),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u116 Z2696 116),Z6596,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3475,(R (R (R Z7666 u24 24) u104 104) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1132 94),Z4530,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2112,Z5812,Z2112,Z2112⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7013 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z4008 u8 8),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4712,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6136,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z7178,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z634,(R Z4172 u14 14),Z634,Z634⟩,⟨(R u94 Z1527 94),(R Z4886 u8 8),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u116 Z2570 116),(R Z6454 u24 24),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3285,Z7367,Z3285,Z3285⟩⟩,⟨⟨Z883,Z4362,Z883,Z883⟩,⟨(R Z1737 u38 38),(R Z5144 u14 14),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2734 101),Z6678,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3564,Z7760,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u21 Z1164 21),(R Z4562 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2188,Z6036,Z2188,Z2188⟩,⟨(R u121 Z2940 121),Z7050,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4044 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1368 27),(R Z4744 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2401,Z6193,Z2401,Z2401⟩,⟨(R u46 Z3170 46),(R Z7229 u24 24),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R u94 Z705 94),Z4212,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1544 94),Z4988,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2616 u52 52),(R Z6485 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3355,(R Z7510 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z930,Z4412,Z930,Z930⟩,⟨Z1817,(R Z5172 u14 14),Z1817,Z1817⟩,⟨(R Z2779 u38 38),Z6899,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3620,(R Z7809 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1228,Z4612,Z1228,Z1228⟩,⟨(R u108 Z2255 108),Z6066,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2956 57),Z7090,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,⟨(R u91 Z1393 91),(R Z4792 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,Z6237,Z2434,Z2434⟩,⟨Z3234,(R Z7264 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z744,Z4266,Z744,Z744⟩,⟨(R u27 Z1566 27),(R Z5074 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2680 116),Z6561,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3410,Z7564,Z3410,Z3410⟩⟩,⟨⟨(R u91 Z979 91),Z4452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R Z5381 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2811,(R Z6924 u104 104),Z2811,Z2811⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36876 ok36876)
