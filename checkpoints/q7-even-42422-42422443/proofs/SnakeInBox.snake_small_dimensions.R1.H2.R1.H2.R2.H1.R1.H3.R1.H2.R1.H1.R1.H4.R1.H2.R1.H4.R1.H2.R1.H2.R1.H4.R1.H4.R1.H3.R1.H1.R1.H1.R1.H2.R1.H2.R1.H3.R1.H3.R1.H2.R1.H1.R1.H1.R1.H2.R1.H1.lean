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
private def s38538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 837756401773658142) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758931085) (lf 98416223453204) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 1062946278613024782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17985282052) (lf 3539313) (lf 17985282052) (lf 17985282052)) (node (lf 97318524493969) (lf 837764099160358956) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852233) (lf 135802975027270) (lf 16711852233) (lf 16711852233)) (node (lf 16980549861) (lf 8781532965983954173972) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 107214464581684) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 9298023803242437673012) (lf 3825639449) (lf 3825639449)) (node (lf 8657838161) (lf 135804584968272) (lf 8657838161) (lf 8657838161)) (node (lf 69827243532351) (lf 96768030146596) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 122606218076303) (lf 1008911876090257472) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 76973800390668) (lf 17114325167) (lf 17114325167)) (node (lf 15503794345) (lf 1071953477733564428) (lf 15503794345) (lf 15503794345)) (node (lf 3490067) (lf 1071965570347876412) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 1080962876280012852) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6107619411) (lf 1112479278249050138) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017742) (lf 891790796914212878) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 148437156880390) (lf 3277179) (lf 148437156880390) (lf 148437156880390)) (node (lf 8855234388183685070992) (lf 1135009371148746810) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1007707) (lf 108863664209980) (lf 1007707) (lf 1007707)) (node (lf 1693423836756623476) (lf 738675005310926874) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 204823) (lf 1144021518340046878) (lf 204823) (lf 204823)) (node (lf 16711622825) (lf 9371954901322555981888) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 1071986465699643500) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 8781541981979301953572) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 158336117375006) (lf 138551888470140) (lf 158336117375006) (lf 158336117375006)) (node (lf 581699) (lf 1112518859728715788) (lf 581699) (lf 581699)) (node (lf 1117024664285675688) (lf 8191246158425383026700) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3277089) (lf 891820486949388356) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 138551888052348) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 1062947928685772826) (lf 14295916693) (lf 14295916693)) (node (lf 16175194289) (lf 7231817312605183361044) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 107213659177000) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1144024267119116318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 191323345518682) (lf 16576938044) (lf 191323345518682) (lf 191323345518682)) (node (lf 16980599019) (lf 891797393312808986) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 109964250415148) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 8855446078252865290324) (lf 35738222026805) (lf 35738222026805)) (node (lf 125909316706469) (lf 666609714691473420) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926084087873) (lf 130853695766588) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 29140078370853) (lf 1144037459110920259) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 135801498353678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126030764565946594) (lf 666610814203101198) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3309867) (lf 8781650087062056714310) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3539303) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 6862963498122637312024) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038103) (lf 135800692539428) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 96766956011540) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 136352529252472) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515687) (lf 963880282963492908) (lf 1515687) (lf 1515687)) (node (lf 140202833862863) (lf 108859637760070) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889492541) (lf 891797397205205018) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080595983) (lf 109964250480692) (lf 2080595983) (lf 2080595983)) (node (lf 4362592315) (lf 1112467182681440268) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 693631317019148300) (lf 16040911075) (lf 16040911075)) (node (lf 3227913) (lf 11812208720) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855876) (lf 774702708455473176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 78073915924494) (lf 745539) (lf 745539)) (node (lf 139104396091565) (lf 8781343811501069385742) (lf 139104396091565) (lf 139104396091565)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 810742500590780460) (lf 11879653541) (lf 11879653541)) (node (lf 16040714439) (lf 1062930883168067604) (lf 16040714439) (lf 16040714439)) (node (lf 13503584177088541573222) (lf 891790796243042318) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 86321394720901) (lf 3473779) (lf 86321394720901) (lf 86321394720901)) (node (lf 132503030849681) (lf 1080958479038808108) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101141145) (lf 16577331280) (lf 15101141145) (lf 15101141145)) (node (lf 16443547829) (lf 8707754996888236507156) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838725143) (lf 116561320050772) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 9371954894725486215220) (lf 8120705081) (lf 8120705081)) (node (lf 1843422) (lf 135805524607056) (lf 1843422) (lf 1843422)) (node (lf 140204578824415) (lf 999889283538452516) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 855771350710796430) (lf 1080971125838446656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592317) (lf 891811141905858572) (lf 4362592317) (lf 4362592317)) (node (lf 16711983305) (lf 76971183144972) (lf 16711983305) (lf 16711983305)) (node (lf 3227925) (lf 130849266335804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 1080966174814896186) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 84666422288410) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 891790800135438350) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 131954818383984) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 16576544828) (lf 14967070931) (lf 14967070931)) (node (lf 2040053) (lf 8191093043734633545754) (lf 2040053) (lf 2040053))) (node (node (lf 10268893333) (lf 878307491728326696) (lf 10268893333) (lf 10268893333)) (node (lf 4228358203) (lf 9298276011418640646208) (lf 4228358203) (lf 4228358203)) (node (lf 64328745918533) (lf 6051171644292049518604) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023743073) (lf 1071946878650286116) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6644080675) (lf 1117009268907638868) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 1112519959240359948) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 999876089399083020) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 107760730112068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 129754184654988) (lf 1135030261064368224) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443416725) (lf 1112519960179884058) (lf 16443416725) (lf 16443416725)) (node (lf 811091) (lf 8781343814799604269076) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 107214061830190) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 8855446054063609479208) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825498701911) (lf 107760126132292) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 1071941381091983386) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 1080971124496269356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 9150666047623862812768) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 8191020978444014092300) (lf 16443547845) (lf 16443547845)) (node (lf 116061638501487749844697152) (lf 999906881227702340) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 88253503491431971867082756) (lf 1135032463510175844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468220762288046086) (lf 882803942785318926) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 68726792478821) (lf 8191020979543525720078) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457327) (lf 1071965571556163654) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 9297969744653746339864) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255893) (lf 1071946879254511652) (lf 15101255893) (lf 15101255893)) (node (lf 8121131109) (lf 96766956404756) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981059645284720644) (lf 878296495538143256) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1466535) (lf 9298122878036193493036) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 999907976914124870) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 84670985928730) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596055) (lf 1135014320561684532) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 806229005090111500) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 1071986465498316908) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 109961364504600) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 738671710735466516) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 7231862345302922264590) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244349)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 3959808045) (lf 1026915282704957484) (lf 3959808045) (lf 3959808045)) (node (lf 16040714383) (lf 1071938082557026324) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538450182190) (lf 1071934784022216718) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1135002774078980142) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 129754184122419) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1040503) (lf 1062930883168305172) (lf 1040503) (lf 1040503))) (node (node (lf 14429659287) (lf 138551552606332) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 9371954898024021098554) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 135805658841168) (lf 7181492323) (lf 7181492323)) (node (lf 1148555360443678942) (lf 882795692287361060) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999903581552427150) (lf 116561655914580) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806492703664705601592) (lf 98415686582284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081577) (lf 76974404370444) (lf 16712081577) (lf 16712081577)) (node (lf 3162395) (lf 122054381387836) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 7315234829) (lf 1080969473349779520) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 891811142845382682) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946257) (lf 78073916162062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574514024582) (lf 3178881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 1135030261869674592) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 135804584968252) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 882802294323183642) (lf 8389615723) (lf 8389615723))) (node (node (lf 50029859659795) (lf 1080971124227833896) (lf 50029859659795) (lf 50029859659795)) (node (lf 8254906427) (lf 1135030264822464608) (lf 8254906427) (lf 8254906427)) (node (lf 13134604257418382426180) (lf 7305550241306580729868) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926889590881) (lf 8781713118765142343716) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15235063971) (lf 1135024766928781398) (lf 15235063971) (lf 15235063971)) (node (lf 1459221260487139394) (lf 806225706689396750) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 909419) (lf 8707863078881247084556) (lf 909419) (lf 909419)) (node (lf 3375401) (lf 8781713136357328388164) (lf 3375401) (lf 3375401)))) (node (node (node (lf 882795696851353733) (lf 3391845) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154436111) (lf 1144046256412147824) (lf 3154436111) (lf 3154436111)) (node (lf 52232641470535) (lf 90163980427300) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 7305649324896429572116) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 107215269789760) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 8264952087519248678956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418591) (lf 1062957276212330564) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8191237158922709663770) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86321998758028) (lf 878307492130979886) (lf 86321998758028) (lf 86321998758028)) (node (lf 68723839311917) (lf 9372063005305799114848) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079461) (lf 6051225687487578062860) (lf 134706081079461) (lf 134706081079461)) (node (lf 3252619) (lf 108863462965318) (lf 3252619) (lf 3252619))) (node (node (lf 99517413531813) (lf 1117024662070427760) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 78070694699022) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429613) (lf 6051225688587089690638) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506485) (lf 1071986461069115472) (lf 3506485) (lf 3506485)))) (node (node (node (lf 145137145528324) (lf 3211631) (lf 145137145528324) (lf 145137145528324)) (node (lf 1071953480082833550) (lf 8855392002071987912728) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711950551) (lf 11812134972) (lf 16711950551) (lf 16711950551)) (node (lf 8389566549) (lf 999880487445430292) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023615) (lf 9298276000423524368428) (lf 2023615) (lf 2023615)) (node (lf 9371950412022486253726) (lf 1062958371697426502) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980590828) (lf 1062934183045595162) (lf 16980590828) (lf 16980590828))) (node (node (lf 17044242358287) (lf 1008913531397734458) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575611) (lf 738667312688955404) (lf 12953575611) (lf 12953575611)) (node (lf 16711999717) (lf 8781388846397831544844) (lf 16711999717) (lf 16711999717)) (node (lf 3326221) (lf 107757508788284) (lf 3326221) (lf 3326221))) (node (node (lf 15503515811) (lf 86871888756766) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 96766956331028) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 8707601871202370748430) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 7181131823) (lf 837768496401563700) (lf 7181131823) (lf 7181131823)) (node (lf 184725470445649) (lf 81372451364884) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203773485287) (lf 8191237152325639897102) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030800529) (lf 1135006072613863476) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 11812208691) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089207) (lf 8781650059574266019860) (lf 2089207) (lf 2089207))) (node (node (lf 14429708439) (lf 963877533244899358) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 8412724209487914467392) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 16576938064) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 882795695508586532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092313) (lf 125357748936804) (lf 6510092313) (lf 6510092313)) (node (lf 12953567408) (lf 999897532962947084) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664420122792) (lf 8707745985290935238668) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3293467) (lf 891820483728162884) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 117661167124566) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704818709) (lf 98416626106394) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792662171728) (lf 1062927585975828494) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 96766755192972) (lf 10470162571) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466515) (lf 1135043456009207928) (lf 1466515) (lf 1466515)) (node (lf 8389353557) (lf 130853897093180) (lf 8389353557) (lf 8389353557)) (node (lf 8255266875) (lf 1062946279418331162) (lf 8255266875) (lf 8255266875))) (node (node (lf 1270064574955216914) (lf 878297596391964716) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 104466155454618) (lf 1117024662405972080) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789637) (lf 8781289767206029213708) (lf 15369789637) (lf 15369789637)) (node (lf 70926889394241) (lf 108863462883388) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 29139809902627) (lf 1080987068958376032) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 806229005224329230) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726115) (lf 1062926486464200716) (lf 15906726115) (lf 15906726115)) (node (lf 3162411) (lf 1062958370958999622) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 61026049777679) (lf 810733705034629144) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 882803944261713956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056419) (lf 8781388850795878055956) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 123154966773827) (lf 1220629) (lf 1220629)) (node (lf 417831) (lf 8264979109117012951084) (lf 417831) (lf 417831)) (node (lf 12913288357932669026334) (lf 1112519962998456388) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 68727732019261) (lf 891797393983979546) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86321998758028) (lf 1116999921649516590) (lf 86321998758028) (lf 86321998758028)) (node (lf 11658900736126696767532) (lf 9372081028500401651824) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 693631313797922828) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 108863463358534) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 1062927584633184270) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 7305604285601620901902) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473719) (lf 1071978765695696990) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155211) (lf 3375473) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1134993977985957918) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868569) (lf 107763951657028) (lf 16711868569) (lf 16711868569)) (node (lf 7852433461) (lf 7305793440084505690132) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309074) (lf 107212988186654) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 9371954891426951331886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 794719) (lf 1112519963132674118) (lf 794719) (lf 794719)) (node (lf 70927023824959) (lf 96768029753380) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 52231030431759) (lf 1144021520219095098) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 96766419460108) (lf 12819325103) (lf 12819325103)) (node (lf 16175128777) (lf 891809492638416908) (lf 16175128777) (lf 16175128777)) (node (lf 3260687) (lf 107760730013756) (lf 3260687) (lf 3260687))) (node (node (lf 1384489) (lf 13423050896) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 891794094777851924) (lf 1925315) (lf 1925315)) (node (lf 69826572574827) (lf 882802293517877262) (lf 69826572574827) (lf 69826572574827)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 1008893187614048286) (lf 11342766245) (lf 11342766245)) (node (lf 15906480269) (lf 81371847065620) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324327) (lf 1071953477867782158) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 147337511018500) (lf 3359091) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030849705) (lf 109962706780204) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295834777) (lf 11811815475) (lf 14295834777) (lf 14295834777)) (node (lf 16980549845) (lf 882786899415564308) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 107214867234874) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 1144024268595511348) (lf 8120639541) (lf 8120639541)) (node (lf 794705) (lf 129749620490291) (lf 794705) (lf 794705)) (node (lf 69826438225983) (lf 882795691481989156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122608365592731) (lf 1008913531800387648) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 882782497342382092) (lf 17114325151) (lf 17114325151)) (node (lf 16712081637) (lf 96766419533836) (lf 16712081637) (lf 16712081637)) (node (lf 3522835) (lf 108860241657916) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 1135006071808557108) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5839151123) (lf 96767358427162) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017710) (lf 8191246159524894654478) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 148437157003279) (lf 3375485) (lf 148437157003279) (lf 148437157003279)) (node (lf 8855301943827497320592) (lf 1008911880117026880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745499) (lf 5369200691) (lf 745499) (lf 745499)) (node (lf 13872528070710259515448) (lf 7231862351899992031258) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 204821) (lf 878296496611885096) (lf 204821) (lf 204821)) (node (lf 16711622809) (lf 9150666030031676768320) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520133) (lf 130850474541107) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808625) (lf 891802894763343908) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 158336117375000) (lf 139651399639166) (lf 158336117375000) (lf 158336117375000)) (node (lf 680003) (lf 1071933684510515212) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 8707754992490189996044) (lf 1925227) (lf 1925227)) (node (lf 3293473) (lf 999906875724660804) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 96768634421388) (lf 139651399680126) (lf 96768634421388) (lf 96768634421388)) (node (lf 117112149942421) (lf 1071941381091909658) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177905) (lf 693635711844433940) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 94567664214060) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 8855446048566051340318) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 191323345469524) (lf 891820490371940420) (lf 191323345469524) (lf 191323345469524)) (node (lf 16980599003) (lf 84667764539418) (lf 16980599003) (lf 16980599003))) (node (node (lf 102815008776339) (lf 1008913530458210348) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 8855446079352376918102) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413)) (node (lf 116061638510497148659695712) (lf 11812208700) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 55528357437477) (lf 1144037463741677664) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 78069352521742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 7231790287708884205582) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 999907977518104646) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 7084324427007554584600) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430036119) (lf 999897534573559844) (lf 14430036119) (lf 14430036119)) (node (lf 1728691) (lf 999895884232376340) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 138551552508028) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515671) (lf 1080973873275338796) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 135802974240838) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067517) (lf 999883785980477466) (lf 8658067517) (lf 8658067517))) (node (node (lf 4228112411) (lf 1026927929504596020) (lf 4228112411) (lf 4228112411)) (node (lf 4362592303) (lf 666609714087493644) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 792723703766220812) (lf 15504007367) (lf 15504007367)) (node (lf 3260681) (lf 1062971569662165086) (lf 3260681) (lf 3260681))) (node (node (lf 2751782947) (lf 783709907710230552) (lf 2751782947) (lf 2751782947)) (node (lf 876611) (lf 98415821193230) (lf 876611) (lf 876611)) (node (lf 139104127590605) (lf 693632416530776078) (lf 139104127590605) (lf 139104127590605)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 864785696119324716) (lf 12416524453) (lf 12416524453)) (node (lf 13893165199) (lf 1062947928283119636) (lf 13893165199) (lf 13893165199)) (node (lf 13503521126143666995246) (lf 78070694772750) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766697) (lf 1135001674567352364) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 122057602613299) (lf 16711950489) (lf 16711950489)) (node (lf 16443416757) (lf 8781541973183208931348) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 125357413072996) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 8265006138411358617658) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 130849266335795) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824383) (lf 1071946878650122276) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999886538786652302) (lf 1116999922857476160) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575999) (lf 891789700019830796) (lf 8657575999) (lf 8657575999)) (node (lf 16711983273) (lf 999876089398919180) (lf 16711983273) (lf 16711983273)) (node (lf 3277077) (lf 8590590012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 1135009370343440442) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 98416625942554) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 999877188910710798) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 434227) (lf 139651399778430) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 122052099407923) (lf 16846151899) (lf 16846151899)) (node (lf 2039993) (lf 8707601877799440515098) (lf 2039993) (lf 2039993))) (node (node (lf 12416393365) (lf 109964250382376) (lf 12416393365) (lf 12416393365)) (node (lf 4094124059) (lf 9372062987713613070400) (lf 4094124059) (lf 4094124059)) (node (lf 64328745918501) (lf 792711609138135052) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023743041) (lf 90168544067620) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 98415686975500) (lf 1728707) (lf 1728707)) (node (lf 893035) (lf 1062926485121794060) (lf 893035) (lf 893035)) (node (lf 3260709) (lf 8707863109667572662340) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (node (lf 129753983254668) (lf 1144037460319125600) (lf 129753983254668) (lf 129753983254668)) (node (lf 134704470204565) (lf 84670985691162) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395718072385586) (lf 792723704303091732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 82814444134824463330082835) (lf 107214464483380) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 9371954888128416448552) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690001951) (lf 135802840023108) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 84670985764890) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 1116999921515298860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 9298240000213807661152) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 8707529812508821061644) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 1062957276011003972) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 1144039662764933220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229558381068294) (lf 891790796242968590) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 68727060930661) (lf 8707529813608332689422) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 1062971565098647632) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 1144024266716463128) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150857) (lf 98417297588260) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 882786895388966932) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339626131) (lf 878307490654584856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466519) (lf 8855446056262632734764) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 1112511167039520838) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105000128748) (lf 8707863086577828479002) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228112399) (lf 1144021519816441908) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 1112473779751305228) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 738667310071709708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244301) (lf 129754184286316) (lf 3244301) (lf 3244301))) (node (node (lf 11745435815) (lf 1008889889079164952) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 1112479277846396948) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 7305649321597894688782) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277117)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959791651) (lf 1080958478233501740) (lf 3959791651) (lf 3959791651)) (node (lf 184725470445649) (lf 1071955127537877012) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203907735783) (lf 78073915998222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 837768497206870068) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 129754184212588) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974951) (lf 1071938082557263892) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 139651064234110) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 1080973874617516096) (lf 12416622761) (lf 12416622761)) (node (lf 106993846205060452603936802) (lf 8590590003) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 1148555360443678910) (lf 8191237164420267802660) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4362330137) (lf 117661167542358) (lf 4362330137) (lf 4362330137)) (node (lf 106115624272048) (lf 76973800554508) (lf 106115624272048) (lf 106115624272048)) (node (lf 16174882985) (lf 7305793435686459179020) (lf 16174882985) (lf 16174882985)) (node (lf 3195163) (lf 1071986461069115452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 172037) (lf 3539287) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 1116998270368809024) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 891797396601225242) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 8707863079980758712334) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 97316511015053) (lf 3309953) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482931) (lf 1144037461124431968) (lf 1482931) (lf 1482931)) (node (lf 1126021967331868826) (lf 129754385449020) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615707) (lf 891809493577941018) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738740763) (lf 1116999921246863400) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 1144037464077221984) (lf 8254873627) (lf 8254873627)) (node (lf 13134604257418382426148) (lf 639588118269378572) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590849) (lf 1062939680603734052) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1017911383462019235) (lf 1144031966183538774) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1459212463387459588) (lf 666610818162524174) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 876643) (lf 8781650055176219508748) (lf 876643) (lf 876643)) (node (lf 3408169) (lf 1062957272789778500) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 1135043455203901560) (lf 4228243471) (lf 4228243471)) (node (lf 12618104422856248672326) (lf 98417297031204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007219) (lf 738671708118220820) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 13423370384) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913288357932669026390) (lf 1062957272185798724) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2072701) (lf 8707745992987516633114) (lf 2072701) (lf 2072701))) (node (node (lf 86321998758028) (lf 109964250431534) (lf 86321998758028) (lf 86321998758028)) (node (lf 68723570810925) (lf 9372081019704308629600) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497435301) (lf 792718206208000012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260675) (lf 999907980739330118) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 1135039060579942512) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 98415820800014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 792718206342217742) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 129750962896976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 145138219270148) (lf 3260783) (lf 145138219270148) (lf 145138219270148)) (node (lf 1071961176731410574) (lf 9371900836136794882072) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101255833) (lf 16577331260) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 1062930883168141332) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136348821) (lf 1116999920173121560) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 1144024268192858158) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 1112518863621029958) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 96768029589540) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 34636696870927) (lf 1080971125435793466) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 1112479277309526028) (lf 12953575599) (lf 12953575599)) (node (lf 15504023753) (lf 738667313292935180) (lf 15504023753) (lf 15504023753)) (node (lf 3162383) (lf 999906875724562492) (lf 3162383) (lf 3162383))) (node (node (lf 11745419399) (lf 98966516662324) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 98416223289364) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 8781388847497343172622) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 864790094165835828) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 184725470445649) (lf 738675004706947098) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203773485231) (lf 8707745986390446866446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 864793393506025530) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 12013928576) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 8781713109969049321492) (lf 2023655) (lf 2023655))) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 8855446067257749012544) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 1062971569863491678) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 891802891542118436) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 158333969612824) (lf 126457260564582) (lf 158333969612824) (lf 158333969612824)) (node (lf 106115624272048) (lf 1062926485121556492) (lf 106115624272048) (lf 106115624272048)) (node (lf 1080990369708572840) (lf 8781532961585907662860) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3326235) (lf 8191246189211708604484) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 123158725263456) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852433429) (lf 84670381948954) (lf 7852433429) (lf 7852433429)) (node (lf 1657395039200723024) (lf 1071934785230585870) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11812348046) (lf 10470162499) (lf 11812348046) (lf 11812348046)) (node (lf 1482805) (lf 1144050655263965304) (lf 1482805) (lf 1482805)) (node (lf 8389402709) (lf 8590426163) (lf 8389402709) (lf 8389402709)) (node (lf 8255135803) (lf 1071953478673088538) (lf 8255135803) (lf 8255135803))) (node (node (lf 1270064576834289691) (lf 878300894926897196) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 137451705688242) (lf 1144046260170244208) (lf 137451705688242) (lf 137451705688242)) (node (lf 15369789605) (lf 639588121490604044) (lf 15369789605) (lf 15369789605)) (node (lf 70926621089889) (lf 11811815484) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 55528088969251) (lf 1117015865977405536) (lf 55528088969251) (lf 55528088969251)) (node (lf 125907840311429) (lf 806234502782550030) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846266603) (lf 1071933685718958092) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 1071965570347958342) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 61027123585039) (lf 109961633005592) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967038163) (lf 90165322604580) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 96766955847700) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 123158389719136) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123072213014) (lf 9297996777246626889772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913288357932668993566) (lf 107764153057348) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8389615677) (lf 8191246166121964421146) (lf 8389615677) (lf 8389615677))) (node (node (lf 10537304204) (lf 1135014320159031342) (lf 10537304204) (lf 10537304204)) (node (lf 11658900734477227950124) (lf 9372081032898448162936) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 61029808365639) (lf 8191048000041778364428) (lf 61029808365639) (lf 61029808365639)) (node (lf 3383707) (lf 122057602613328) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1062947927880466446) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314358828) (lf 693632413309550606) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506487) (lf 1071986462277091436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1171595) (lf 3441009) (lf 1171595) (lf 1171595)) (node (lf 97318524526737) (lf 837761900137103400) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101239497) (lf 108863462883379) (lf 15101239497) (lf 15101239497)) (node (lf 16980582645) (lf 882786896194338836) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230218758660702340) (lf 107213659275304) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 70925010329681) (lf 122052099571763) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 999895885306118180) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87421577519247) (lf 109964250579008) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 135801498337292) (lf 12819325087) (lf 12819325087)) (node (lf 16175128745) (lf 96766419140620) (lf 16175128745) (lf 16175128745)) (node (lf 3326223) (lf 108857020432444) (lf 3326223) (lf 3326223))) (node (node (lf 2751782949) (lf 123155772473440) (lf 2751782949) (lf 2751782949)) (node (lf 1925339) (lf 891811142442729492) (lf 1925339) (lf 1925339)) (node (lf 62129856929839) (lf 891809492772634638) (lf 62129856929839) (lf 62129856929839)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 109962438246440) (lf 11879653543) (lf 11879653543)) (node (lf 129756131000460) (lf 135799618797588) (lf 129756131000460) (lf 129756131000460)) (node (lf 61030076833839) (lf 96766553751566) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 17985536013) (lf 3391859) (lf 17985536013) (lf 17985536013)) (node (lf 106114751783057) (lf 954857689472204844) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 12013928528) (lf 16711852185) (lf 16711852185)) (node (lf 16980549813) (lf 891794095449096212) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 107215269888064) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 8855446060660679245876) (lf 4362543145) (lf 4362543145)) (node (lf 1056865) (lf 129754385449040) (lf 1056865) (lf 1056865)) (node (lf 115457138711704186634747966) (lf 891802890870947876) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218043535) (lf 1026927930309902400) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371810785588751483038) (lf 882803942651101196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16175112393) (lf 882782497342455820) (lf 16175112393) (lf 16175112393)) (node (lf 3178773) (lf 122052099571772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 864793392700719162) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 98418103107610) (lf 6107586579) (lf 6107586579)) (node (lf 8855513644349823500462) (lf 8707754993589701623822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8855301943827497287824) (lf 1135012669683630144) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255168603) (lf 12013142076) (lf 8255168603) (lf 8255168603)) (node (lf 1693419988264583224) (lf 7305649328194964455450) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825410069) (lf 878297596123529256) (lf 3825410069) (lf 3825410069)) (node (lf 9150449853405299277976) (lf 9298239982621621616704) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520101) (lf 5460875833932270125068) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808609) (lf 999889283538616356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1335331) (lf 139651400097918) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 1071955127001006092) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 8781541968785162420236) (lf 7449976939) (lf 7449976939)) (node (lf 3326241) (lf 1062957271447371844) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 129754184655012) (lf 1080987065535823968) (lf 129754184655012) (lf 129754184655012)) (node (lf 16443416773) (lf 1071955127940530202) (lf 16443416773) (lf 16443416773)) (node (lf 132507124990128) (lf 8191048004439824875540) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5570207763) (lf 107213927612460) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 8265006128515753967656) (lf 101716973625493) (lf 101716973625493)) (node (lf 191323345518676) (lf 107757508788275) (lf 191323345518676) (lf 191323345518676)) (node (lf 16980598971) (lf 999883785980313626) (lf 16980598971) (lf 16980598971))) (node (node (lf 6862900449933387776138) (lf 1026927928967725100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 9371972933313251541088) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 7305577262904345001996) (lf 15906676933) (lf 15906676933)) (node (lf 116061638510497148659564608) (lf 891820490170613828) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 55528894308389) (lf 1080989267981631588) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 98415820636174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722712165) (lf 7305577264003856629774) (lf 62129722712165) (lf 62129722712165)) (node (lf 3359023) (lf 8781713137456840015942) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 9297933715856727310360) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631495) (lf 1062939679261089828) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1062946279015677972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645284720658) (lf 139651064135806) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 2023609) (lf 1135017068803883052) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 999907975236206643) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389566573) (lf 1062934181703188506) (lf 8389566573) (lf 8389566573))) (node (node (lf 6375596059) (lf 1080971125033140276) (lf 6375596059) (lf 6375596059)) (node (lf 4362592287) (lf 806225706555179020) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 738667308729532428) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 1071978768916922462) (lf 3326217) (lf 3326217))) (node (node (lf 3154452519) (lf 810731505474502680) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 806229005626982420) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 792723703900438542) (lf 139104127590573) (lf 139104127590573)) (lf 3178813)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 109962706681900) (lf 12416589993) (lf 12416589993)) (node (lf 16040845519) (lf 1062930883906732052) (lf 16040845519) (lf 16040845519)) (node (lf 13503584177088541573166) (lf 999877188910546958) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390276241) (lf 1008901984512376878) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711753881) (lf 122057804611678) (lf 16711753881) (lf 16711753881)) (node (lf 9298276040562678857908) (lf 891794098670321684) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671562903) (lf 131954482839664) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 1144024268998164538) (lf 8120639529) (lf 8120639529)) (node (lf 7181475939) (lf 130853897093200) (lf 7181475939) (lf 7181475939)) (node (lf 140204578693311) (lf 90168543903780) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 999903581552459926) (lf 1135014321366990912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575929) (lf 1112497969007476748) (lf 4362575929) (lf 4362575929)) (node (lf 15369576617) (lf 1062926485121630220) (lf 15369576617) (lf 15369576617)) (node (lf 3293461) (lf 1062971565098647612) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 109964048859200) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 882803943590625306) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 1062927584633421838) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 483379) (lf 1080987066341130336) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 122057803939900) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 8781388854094412939290) (lf 2056315) (lf 2056315))) (node (node (lf 101165338640532) (lf 1008913530189774888) (lf 101165338640532) (lf 101165338640532)) (node (lf 8254890043) (lf 9372081002112122585152) (lf 8254890043) (lf 8254890043)) (node (lf 59930162274341) (lf 639588116927201292) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023611969) (lf 8707863092075386617892) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 811043) (lf 1144030866671910996) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 135799082319884) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 1071933684510752780) (lf 7449960547) (lf 7449960547)) (node (lf 3309861) (lf 8781650085962545086532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1117024658647875696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098995421161226388) (lf 84670986248218) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023669) (lf 738671706776043540) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 102264245608506) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 6862999537914772619308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825498701855) (lf 999906881429028932) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 7305793443383040573466) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539877081226) (lf 1135014320024813612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 9372026976508780085344) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369543845) (lf 8781316788803793485836) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 1071964475265761348) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 1117019164512288870) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 891790799531458574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662957) (lf 8781316789903305113614) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375413) (lf 1071978764487606352) (lf 3375413) (lf 3375413)))) (node (node (node (lf 891803995751956615) (lf 3342701) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 855780697969049742) (lf 8265096191712208519192) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150809) (lf 11811651635) (lf 14430150809) (lf 14430150809)) (node (lf 8121131061) (lf 891794094777925652) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525670547) (lf 109964250251288) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564839) (lf 9298167914032467279916) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 1062958370958917683) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105000128748) (lf 8781650062872800903194) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375596047) (lf 878307492936286266) (lf 6375596047) (lf 6375596047)) (node (lf 4228243487) (lf 738667308125552652) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 8191093036038052151308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260685) (lf 130853695914094) (lf 3260685) (lf 3260685))) (node (node (lf 15503532199) (lf 1080947483117223960) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 96766955773972) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 738668409583337486) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 7181131821) (lf 1116987275252531244) (lf 7181131821) (lf 7181131821)) (node (lf 22549364817) (lf 1071938083161489428) (lf 22549364817) (lf 22549364817)) (node (lf 132507192058031) (lf 7305793436785970806798) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751733905) (lf 864790094971142196) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117010369560772760) (lf 130853695766579) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974935) (lf 81372451045396) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 878296495940796446) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1117002671636545600) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 12013535312) (lf 15504023779) (lf 15504023779)) (node (lf 1148555360443547838) (lf 8707745998485074772004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6509813785) (lf 123158724870211) (lf 6509813785) (lf 6509813785)) (node (lf 106115624272048) (lf 135799081926668) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711753897) (lf 882782498147827724) (lf 16711753897) (lf 16711753897)) (node (lf 3244315) (lf 129750962896956) (lf 3244315) (lf 3244315)))) (node (node (node (lf 303109) (lf 3178845) (lf 303109) (lf 303109)) (node (lf 59927477723173) (lf 1135012668878323776) (lf 59927477723173) (lf 59927477723173)) (node (lf 5704933445) (lf 1112497969947000858) (lf 5704933445) (lf 5704933445)) (node (lf 70926084186193) (lf 8781650056275731136526) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731948684) (lf 83572547936280) (lf 9731948684) (lf 9731948684)) (node (lf 1532083) (lf 1135032460892930148) (lf 1532083) (lf 1532083)) (node (lf 6510305365) (lf 135805524607036) (lf 6510305365) (lf 6510305365)) (node (lf 8389615675) (lf 96767358664730) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738707987) (lf 1135014319756378152) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 1144039663100477540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604253569890156580) (lf 8190993956846249820172) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926889525345) (lf 1071946879858491428) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 1112470481350590478) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1007723) (lf 999876091680899084) (lf 1007723) (lf 1007723)) (node (lf 3457321) (lf 1071964472044535876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 122887) (lf 3506533) (lf 122887) (lf 122887)) (node (lf 7449600047) (lf 1144050654458658936) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672278) (lf 90167939924004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 8191093040436098662420) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 116561319952468) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 7084387488397454164012) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913153249393756520478) (lf 1112518863486812228) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 8658067579) (lf 8781532969282489057306) (lf 8658067579) (lf 8658067579))) (node (node (lf 10537353364) (lf 1008913530592428078) (lf 10537353364) (lf 10537353364)) (node (lf 95509714830349899919687724) (lf 9298276037806919712880) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134705543946405) (lf 7231817308207136849932) (lf 134705543946405) (lf 134705543946405)) (node (lf 3318163) (lf 1062958375522631750) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1144046259834699888) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 78073312182286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429734148749317144620) (lf 693632411967373326) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408183) (lf 130850474541136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 145138219417606) (lf 3285391) (lf 145138219417606) (lf 145138219417606)) (node (lf 1071961176664227982) (lf 8855446045267516456984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868617) (lf 107763951239219) (lf 16711868617) (lf 16711868617)) (node (lf 7852564565) (lf 1071938082557100052) (lf 7852564565) (lf 7852564565))) (node (node (lf 6641530511650192507012) (lf 1134990677303123992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 8855446057362144362542) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 1071965570347876403) (lf 6510338129) (lf 6510338129)) (node (lf 16980541676) (lf 882802294994272292) (lf 16980541676) (lf 16980541676))) (node (node (lf 52228882915343) (lf 1116999922454822970) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 96766418903052) (lf 12953575583) (lf 12953575583)) (node (lf 15504023721) (lf 96766418976780) (lf 15504023721) (lf 15504023721)) (node (lf 3211535) (lf 1062957271447273532) (lf 3211535) (lf 3211535))) (node (node (lf 15503581351) (lf 102265051545658) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 135799618633748) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 738668412804562958) (lf 1957999) (lf 1957999)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1342130966160048162) (lf 109963243552820) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839167571) (lf 806234503587856410) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 8781532962685419290638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7084346957107568115856) (lf 1008908581582143546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 778331) (lf 11812208759) (lf 778331) (lf 778331)) (node (lf 2023639) (lf 1062930884510711828) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 1080971123556745246) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 9150593972437638709312) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 1071978769118249054) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841393) (lf 8191246171619522560036) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 158336117096472) (lf 131954818703472) (lf 158336117096472) (lf 158336117096472)) (node (lf 12953518256) (lf 1062947927746248716) (lf 12953518256) (lf 12953518256)) (node (lf 1117019166727536808) (lf 882782501369053196) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3178785) (lf 8707755023276515573828) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 131954818285680) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 135800021450778) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194349) (lf 6051225691885624573972) (lf 16175194349) (lf 16175194349))) (node (node (lf 11812348044) (lf 13087506576) (lf 11812348044) (lf 11812348044)) (node (lf 33538661720085) (lf 1144052854287220860) (lf 33538661720085) (lf 33538661720085)) (node (lf 1567320846489043028) (lf 12013535292) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 114248139091603012690067514) (lf 96767359057946) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 1270064576834265106) (lf 878304193461829676) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1126004372998078618) (lf 1144050658216755320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681093) (lf 6051198665889813790732) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926621089857) (lf 122057602613308) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 29140078338083) (lf 1135030259721961539) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167502018) (lf 96766553120782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943843) (lf 6051198666989325418510) (lf 16040943843) (lf 16040943843)) (node (lf 3244331) (lf 108860241739846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543626759) (lf 3457383) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 1008892088639291416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 98417297195044) (lf 14430134471) (lf 14430134471)) (node (lf 2056371) (lf 882802293920530452) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 125357412974692) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515699) (lf 8265006130714777223212) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 108857020432435) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658067573) (lf 8707755000186771390490) (lf 8658067573) (lf 8658067573))) (node (node (lf 1302559) (lf 878304193998700596) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696718380) (lf 98416626425882) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 61029808136231) (lf 8707556834106585333772) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178761) (lf 129754184122448) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 85772108693528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 1112518859862933518) (lf 1646791) (lf 1646791)) (node (lf 139104127639781) (lf 8191048001141289992206) (lf 139104127639781) (lf 139104127639781)) (lf 3522871))) (node (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 783720903631814700) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 108863665078342) (lf 16711950549) (lf 16711950549)) (node (lf 16712114405) (lf 8191237155624174780436) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957683957892) (lf 107213927710764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 9150422829054728552500) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 122057803939920) (lf 6510338129) (lf 6510338129)) (node (lf 70927023726655) (lf 1062946280089419812) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 122606218076311) (lf 954870336271843392) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 76969840893964) (lf 17114325179) (lf 17114325179)) (node (lf 16711999689) (lf 999895883695505420) (lf 16711999689) (lf 16711999689)) (node (lf 3391763) (lf 999907975236206652) (lf 3391763) (lf 3391763))) (node (node (lf 3825541157) (lf 131951865495664) (lf 3825541157) (lf 3825541157)) (node (lf 8634058124478226382986) (lf 891794098066341908) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574823) (lf 96766553358350) (lf 69826572574823) (lf 69826572574823)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 783720902826508332) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972615) (lf 999897533499818004) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 882783596854083598) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 147337511018500) (lf 3424627) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607919) (lf 1026915283510263852) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950537) (lf 11812134992) (lf 16711950537) (lf 16711950537)) (node (lf 16443547861) (lf 8191246162823429537812) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838659603) (lf 13423370396) (lf 5838659603) (lf 5838659603)) (node (lf 4362543129) (lf 9298167918430513791028) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 129750358917200) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 90165322678308) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 891789696731340812) (lf 1581121) (lf 1581121)) (node (lf 16175112361) (lf 891789696731414540) (lf 16175112361) (lf 16175112361)) (node (lf 3195157) (lf 129749620490300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 1008908580776837178) (lf 4094009381) (lf 4094009381)) (node (lf 14430150867) (lf 96767358984218) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 8781541969884674048014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827363070096) (lf 123158725361760) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 7986610236) (lf 6376087579) (lf 6376087579)) (node (lf 1693423836756623416) (lf 738675006653104154) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 466969) (lf 878300894658461736) (lf 466969) (lf 466969)) (node (lf 1531963) (lf 9372026958916594040896) (lf 1531963) (lf 1531963)) (node (lf 55531981545509) (lf 5682236762817187397644) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808577) (lf 1062939679261327396) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1071933685114978316) (lf 1614019) (lf 1614019)) (node (lf 7315742819) (lf 891789700623810572) (lf 7315742819) (lf 7315742819)) (node (lf 3195173) (lf 1071964470836330564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 1117015862554853472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295802005) (lf 1071941381696372762) (lf 14295802005) (lf 14295802005)) (node (lf 958563) (lf 8707556838504631844884) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 95667175841838) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 1144024267790204968) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 107764152664132) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 1062934181703024666) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043492070650799079562) (lf 1035935128222482476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 8855473106447699329120) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676901) (lf 666609716033650700) (lf 15906676901) (lf 15906676901)) (node (lf 116061638510497148122693696) (lf 107763951337540) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 55528894341157) (lf 1117018065000661092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 882783596854009870) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 666610815545278478) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 1062958372301406278) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 7822203197156533583896) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1071946878650048548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 1071953478270435348) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645083369476) (lf 107212853936152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 1144024268058640428) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 999907980940656710) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389500989) (lf 1071941381092147226) (lf 8389500989) (lf 8389500989))) (node (node (lf 2080563215) (lf 1116999922052169780) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 666609718650896396) (lf 4228341807) (lf 4228341807)) (node (lf 16040911015) (lf 7231862344203410636812) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 122057602891870) (lf 3178765) (lf 3178765))) (node (node (lf 6912548903) (lf 837753103238774808) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859970) (lf 738671706172063764) (lf 181426532859970) (lf 181426532859970)) (node (lf 139104127393965) (lf 738668408241160206) (lf 139104127393965) (lf 139104127393965)) (lf 3195197)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 1008900884195442732) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972559) (lf 1112518860265586708) (lf 14966972559) (lf 14966972559)) (node (lf 13503584177088541540398) (lf 1062927584633257998) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 1026916383021891630) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 122057602818142) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991351) (lf 999880487445594132) (lf 991351) (lf 991351))) (node (node (lf 10268893319) (lf 136352529350776) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 8855446063959214129210) (lf 8120639513) (lf 8120639513)) (node (lf 6778806307) (lf 130849870561360) (lf 6778806307) (lf 6778806307)) (node (lf 140203773386943) (lf 7305793448880598712356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581552459918) (lf 1144021520621748288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 76971183071244) (lf 8657575997) (lf 8657575997)) (node (lf 16712081609) (lf 1071933684510588940) (lf 16712081609) (lf 16712081609)) (node (lf 3326229) (lf 1071978764487606332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 7315365933) (lf 1008911879311720512) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 891797393312735258) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202605) (lf 1071934784022380558) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7600842271574581174410) (lf 3473791) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 417827) (lf 1117015863360159840) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 122053777408060) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 96767358500890) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 1026927928699289640) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 1144030867007455316) (lf 4228341787) (lf 4228341787)) (node (lf 64328208785445) (lf 7231763265011608305676) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889590897) (lf 999889285820432420) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 666610813599121422) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 76974404534284) (lf 8255299691) (lf 8255299691)) (node (lf 3326245) (lf 999906878006476868) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1135039057157390448) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 98418103189540) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7231862348601457147924) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 107214867136570) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 7084360466799689891884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451359) (lf 1062957271447273523) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846119099) (lf 882790194729222170) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1144021519279570988) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 9298276029010826690656) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079493) (lf 666609719254876172) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227907) (lf 107763951730756) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 1135033563021803622) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 1112497969141694478) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 666610818766503950) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 122054381387856) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188972293469028356) (lf 3162479) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1071961176731410598) (lf 8486457120597125791768) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255881) (lf 12013928508) (lf 15101255881) (lf 15101255881)) (node (lf 8389566565) (lf 81369229656084) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283283) (lf 1008889885857701912) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564823) (lf 9371954890327439704108) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 1062958375723958342) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980590836) (lf 8781713113267584204826) (lf 16980590836) (lf 16980590836))) (node (node (lf 6375858207) (lf 109964250529850) (lf 6375858207) (lf 6375858207)) (node (lf 8523341871) (lf 806234502648332300) (lf 8523341871) (lf 8523341871)) (node (lf 16175128805) (lf 8707601870102859120652) (lf 16175128805) (lf 16175128805)) (node (lf 3293453) (lf 891820483057057852) (lf 3293453) (lf 3293453))) (node (node (lf 11745419427) (lf 1134990678645768216) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 98418103058452) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 8191093037137563779086) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3326269)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 3959808035) (lf 1135001673762045996) (lf 3959808035) (lf 3959808035)) (node (lf 22549495889) (lf 81372450807828) (lf 22549495889) (lf 22549495889)) (node (lf 140203907735727) (lf 882783597659455502) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607913) (lf 1008905283047260212) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 135805659381870) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040055) (lf 8707863083279293595668) (lf 2040055) (lf 2040055))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 1144024269400817728) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 8590909520) (lf 15772459235) (lf 15772459235)) (node (lf 1148553160883421374) (lf 8781532974780047196196) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6510092319) (lf 123158725681248) (lf 6510092319) (lf 6510092319)) (node (lf 12953567416) (lf 999876089398845452) (lf 12953567416) (lf 12953567416)) (node (lf 1117024664420122824) (lf 8191237151226128269324) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277083) (lf 130850474541116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 59926403915789) (lf 1144019868133081152) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852433477) (lf 84667764465690) (lf 7852433477) (lf 7852433477)) (node (lf 1657395039200723052) (lf 8781713106670514438158) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 96766755192972) (lf 107212585435160) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466531) (lf 1135039057962696816) (lf 1466531) (lf 1466531)) (node (lf 8389402715) (lf 130849266171955) (lf 8389402715) (lf 8389402715)) (node (lf 8523833435) (lf 999895884635029530) (lf 8523833435) (lf 8523833435))) (node (node (lf 1270046982769172498) (lf 1144021519011135528) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 138001528610971) (lf 1144040762612105318) (lf 138001528610971) (lf 138001528610971)) (node (lf 15906676963) (lf 8707502790911056789516) (lf 15906676963) (lf 15906676963)) (node (lf 70926889525313) (lf 107763951239228) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 24741763391523) (lf 1080987063388209219) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953940565910645915652) (lf 693632411363393550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 8781713105571002810380) (lf 16040960235) (lf 16040960235)) (node (lf 3522857) (lf 999907975236288582) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 7449468943) (lf 774704908015599640) (lf 7449468943) (lf 7449468943)) (node (lf 12618104419007622332438) (lf 135800692375588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 8707601874500905631764) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 123154967126112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 900822191598682156) (lf 516147) (lf 516147)) (node (lf 105785658228184424664186910) (lf 1071964470836232243) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 8389615725) (lf 882790197950447642) (lf 8389615725) (lf 8389615725))) (node (node (lf 10537353356) (lf 1080971124630487086) (lf 10537353356) (lf 10537353356)) (node (lf 11658900736126696767540) (lf 9372063014101892137072) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9003074083391570215076) (lf 7305604284502109274124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326211) (lf 1071965574777389126) (lf 3326211) (lf 3326211))) (node (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 135799216144398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 7231817309306648477710) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424567) (lf 8781713150650979549278) (lf 3424567) (lf 3424567)))) (node (node (node (lf 145138219417604) (lf 3309935) (lf 145138219417604) (lf 145138219417604)) (node (lf 97318524526761) (lf 774706007795662878) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430052505) (lf 107764153450564) (lf 14430052505) (lf 14430052505)) (node (lf 7852564533) (lf 81372450881556) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822122132367603810436) (lf 1135014318682636312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023575) (lf 9298167915131978907694) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 1071965574978715718) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 891809494249029668) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 1135014320964337722) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 98418102992908) (lf 17114341567) (lf 17114341567)) (node (lf 16712081639) (lf 882802293383659532) (lf 16712081639) (lf 16712081639)) (node (lf 3244303) (lf 1071964470836232252) (lf 3244303) (lf 3244303))) (node (node (lf 8486285992611741450374) (lf 105563586428992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 882803943187972116) (lf 1794243) (lf 1794243)) (node (lf 62129856929895) (lf 96766553194510) (lf 62129856929895) (lf 62129856929895)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370924) (lf 1008905282241953844) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5704933395) (lf 738675009270349850) (lf 5704933395) (lf 5704933395)) (node (lf 140203773255855) (lf 882783600880680974) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 148436083138566) (lf 3219847) (lf 148436083138566) (lf 148436083138566)) (node (lf 8855301943827497320616) (lf 1080966175620202554) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 745555) (lf 107764152565820) (lf 745555) (lf 745555)) (node (lf 2039929) (lf 792723704705744922) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 1135014319085289502) (lf 1677910037) (lf 1677910037)) (node (lf 12416524441) (lf 9298167925027583557696) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 1071986461069115443) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 8707755005684329529380) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1297089473536049176) (lf 136352865214584) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 565315) (lf 1062926485860220940) (lf 565315) (lf 565315)) (node (lf 1117024664419893416) (lf 891789697402585100) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3211553) (lf 8781541999571487998020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 136352864796792) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916741) (lf 999897533902471194) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 693635710502256660) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 107212988088350) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 6862963501421172195358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 191321466421332) (lf 8590909500) (lf 191321466421332) (lf 191321466421332)) (node (lf 17114833147) (lf 882790193923850266) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421711769747) (lf 878307491996762156) (lf 87421711769747) (lf 87421711769747)) (node (lf 137451504287898) (lf 1144052857240010876) (lf 137451504287898) (lf 137451504287898)) (node (lf 130307497681061) (lf 792714907673067532) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926620958785) (lf 129754184122428) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528894275619) (lf 1135030264486920288) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 98418103009294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 792714907807285262) (lf 16846282987) (lf 16846282987)) (node (lf 3260715) (lf 8707863110767084290118) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3506535) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 6641602569237720039448) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967038151) (lf 90167940087844) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 891809493175287828) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 131954482741360) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 9298023798844391161900) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 108863664291910) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067565) (lf 8781541976481743814682) (lf 8658067565) (lf 8658067565))) (node (node (lf 2080595991) (lf 878307492533633076) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 806222408020246540) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 8781343810401557757964) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211529) (lf 130853695766608) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 711652313672171544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 1071934784022142990) (lf 1646789) (lf 1646789)) (node (lf 139104396091621) (lf 8707556835206096961550) (lf 139104396091621) (lf 139104396091621)) (lf 3391803))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 810742501396086828) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 108863463284806) (lf 15101239449) (lf 15101239449)) (node (lf 16712114357) (lf 8707745989688981749780) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957885309060) (lf 107214061928494) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 8265006135112823734324) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 122053777408080) (lf 8657838175) (lf 8657838175)) (node (lf 69827243663423) (lf 1071953479344177188) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 98415686418444) (lf 12819226783) (lf 12819226783)) (node (lf 16711999657) (lf 1062946278478807052) (lf 16711999657) (lf 16711999657)) (node (lf 3473683) (lf 1062958370958917692) (lf 3473683) (lf 3473683))) (node (node (lf 1333096278779019300) (lf 138548935262332) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15906480325) (lf 81369229582356) (lf 15906480325) (lf 15906480325)) (node (lf 62129856897071) (lf 999895883829723150) (lf 62129856897071) (lf 62129856897071)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p38538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412c0ff5161876a457e81885d4a2bb456c20b47658fe21d928adc81b228602028acc6e70981455e02d90dca01b0b6c325900d0fa9078610582f883b3078400d81d8815b01ec03282690159455634086f2a2a710a4259515182f60be28a7c00d0279453686a85d8a2971d543cc47dd85b61fdc3ee4793913e1e4a836c02701f520de8368836a2931e7c0d151478cf61bb289dc07b095a060489d51458ebe450e44f8768a2830e9c02783c0a27f1b7c7bc50eb80fa43aa7f7c2b51fdd44f64c1898f0e4a262a41dc83b10ea1ffa89dc147004202aa88cc6c906711ee688c87b8867b0ad41bd833ca1d31b9c87451398116234289bca37145e1c9451951358a0a1302899c2b506791e463c880e3113a1e12898c54d03b944be37385d690b7225c42d5121802a4482896c4270cc944ae36f8f8a910b221432550e9a1d22a92894c13d001a0882893c045029e033c07e512586563ba2891c02303b5448601181d6a23f12fc432d0f310351e1e432889f103501de44f878680eb01dc0008074a23b1db43d081a28f13223c3c4511b818604f288cc89d0ff120b644b882c86770ad419d51178f2222743ce47a58fe21e9288ac3fd222716fc2de8664a1df01ec87751118f7e443e3cb813aa21b077416282f8a217048c019910981860382883c11d01ed441638784eea2071b1419d5101875a19923f3c89f0fcd43fe27b84c0a1fb0b1407d50fba052218a87cc4f9034143de21984c28fd721d43f550f586560d623b8c7f10ee11e8643a87a0a1e7227c41b50f1a0421302877c0bd015d43b61d38401009215341e050eb819e12b40a350e995be022c51a50e78062020a872c69d0d3213c2871c69d0d3213aa870c3ef07d2159486fc6410c4943760188072a1b708c404250a7a19a030c853479790ea1e5a7facff50105436622380cf009a03da86bc5d721ab21ac41e50d385720adc0164ff59fea175a868c56507b60f52867c8230829428e01e90a2a19b00e404050cb83ce3f72864c503083521ae424886aa18f100404c5061809e0f0a38ac69906fa418219cc6990e290b3e15a82d1059e0ce402581cf019e00b2862c2b301e20c5416850b9856a42e20e5c1a703951dce3b9889d0eb907de2b381f6902f205c1f350c38ff6206a860c03d217f020c85ec41521771dc43f88822a1730dec19c4761911e1d8285bc89f10c942d623984f0866b0ab419a50b385c60b7c0c450b1894e05d409c50af818604e2856d0a1010542ae3ba87fb913e1fea854c7670101429e09c90a59ff61d9a851c081076642863b887f11005427e404888f0eed42762518138a137210444e8818a133018404288a79ffe027a3fac7f50fee229a84bc0df05811a9e34786a6a12b0dfc136509385de04b2848c5370cc9423e084841d08ad42360c782c0a11708a47935071855619b4347830320e141f632d86ee872b0e04312429786320ddc14b839490531a3c3358ff30d4a41f4414508986ee0e5a843c2b30d0a0c54167500b83fe0b6c80587b085830aac16050858d321afc388508385660c4434282d0a103055c07b507f8d061bba83ec8a911211f4e347907c8f6b21fc3da475b85b61f4c3ad907d91221a9283dc5e10de1225644b8894a0f317b483bc6810ddd0b5615982d4a0cb0ad483250758f6a21fc44c507385660c4416850718d4a0afc0c7c7cf1125062e0c582ef031d41be3b4906d913e1e7a835c6850ddd41a634290528eb31d643fa506786ee0e6a832c3710671418e417885d90fe2172441c75b1106192a3e7c8a50f9d41863658714a0bf1d6c3e982da90af22a442b500fa01e3fca43ec87f10f922e603d8079016a01f403c81571171417632e82f8a0b7159c17c505986ee415e3558396a0ab1a641c087150e2e197413082f8a0a71afc3775051856a1a643658664a09f0acc16742d385660b4a826c1c303fd412e42b88a90f61412611890478b56175a822c8a9105109ce35f871284e309c41768272a08706bc0fb50418ffe1e2e43a878a8deb0ad419d865505f10b3615982cc8de31bd432786f0a07f0ad4362833ea07b0ad419c439d8d061bca1ccc39d05be0e6281dcb21169a1cf45a84b5596462d543908b56a0730ddc38a503780f20114049503588be0f4a819c0790482100c0238094a063219c3fec88f0ff9116634a84589fd701247f547c784ba0b6c3e388970fad0f561d483d4a05f01e40248401012940b611d80948f9321fc3e4502b80f602b2814c89d0f711d46041876b0ea21ff41da502786220e5a812c4c120471db4810c8751075407e1cf852d07691f061cf852d00860ed23aac7550f8140762db83fca037010c1cf83b5039a20043d6c8490f59406625486648f77227c3dd501781423fde7fb87baa02b12b41fe41cb8076072c041501389721762808c455201f192c415900d914a2212402c89d10091f3616d87cd201722a43e95009849e18b4150500782460672802c7b9113a1d9a801c061014140061c186bf1fe13ffe3b38ffd913a1dca7fdc89d0f213fe63c98ff7913e1dd27fac86b10921dba0e5c1cb0ed61ea644787a89fe7107422a4ff18d32138c38a4fef86fa1b2c19e4fed882202c27f5c4010781187634c861d1fd307d42b64fe78a1614ca7f2c08b02b53f8e17e82ab038e0d3415f4fe1841a081417c4fdf85fa0d041c84fdd8a16157a350c68f0d41) (ReplayFast.packedGroup 6 0x49a629083b4a4cf1f6c4215265874e0ffc1fe52638b621f6a930c1f900e5497e3ae925d9ffa434292bc3ff24ad458e2db84090c7a458a92dc0d10861496601381daa4af154c8a0509fa2da0b4207fc3cb213e400a07cc0ff003203e292ac4af0cc9494e02d80310ece1dac40287610ffa0f2c8ab83b50766494628581e70abe19d442c88490a65493e1d092431cde033c76184a30102491c3b3524d847a0824925c04b03b6009c07b524986f22132923c5b10fad49168a28080a41316dc11e9208a48710e485152418ff61d8491fd1f521cd48f637786bf0c4d48ee0ba809ea47308a487392378ece3ff48815235812a48ce11f8f3a88530e9c1e083bf07fa14f42a7842909561992918c43901c522763b787670eaa3ff444e522f88720eca916c7752457450c04252298e964882913c545244b0f7c7f55223847e40ba910c767010d487e1ed83c0a123013c2a983c48e330df436587188a87150c848521d87021c4a90dc3a9073e0f7444391af1f0948661ee8886a42f14cc429880ea42b0fa41fa85eca42721743ea5211809a1514907c447078948361ef83c0a41716dc904c63f0bd9481e3cb83e6a40b16dc31e85eca40747b4900c5bb0b7247fe21f84450cc947f6251813ca3f7127425f51f9900647de3b88080a3eb00f48ab91f383860ed28f8c54703b547be32185470bd945f60d2917ca3db0ffc32185450bd947ae024840107b615341e051e9808a03f28f3c0470476024287dc52d034e176487d821ca3cb10ac06b51e38226045c01651e19ffa027a8efc7970ef2027a8eec62d03f20a928edc0a523b33fdc10e51d7834e0872895c80110d644ac2ec51d58cbe155a8e9c56507a147461ed8feaa39f0aec8935015881a40528e6c24f0141472e22f83d0a39316ac0d391c78eae205a8e2c5ab0fb5460e8c183b4a38703dc34481d5062a413a8dcd1b9043947063eb91bf906a12fa8dec78f10d946ee12b81a70a5a087487d85d4a3731f0c40b51b788020124049453b836214ea8dac85110b146ce12b821ca363103c2058f851ef6227e24e889ea35f127440b51ad8816019c12780b0a35706bc01651a9894604ea8d3c4430cc9469601c8086a347159c31251a187ca13022a0c5410aaa19928cfc439076d46762b09050a3370f7c1de5185a30a0be28c8cffb0946464409c5199893a1f6a8cbc7831159465624e87d6a3273fec251813d2323003c3eb518f8946446a8c6c0cf028d462e0188080a3133f8415251878b561f5a8b4c40922c71594312513b80aa027a882c267015d14ee29d85610a3d440e02a90d184ae0282865c0550141423e2058067016140d6365837d067540b60ba90b11fe7001c04f4fdf87ba0f527eec56507a922ce03387f69153102c03380aa914b095c7c448a180aa1d9c7fe80a0913f0e843eb489d8142002410e48978062458a3a8c03d0ea1223e1cf9168911b1034882488b8d2a423a444c6932195221e2039034910b01e4816487f8d263f722afc6930abd0ece1cf83b2876f0e7c1db43b1873e0ec21dac39f0769114e34a845288ab1a5422a48758d2a3fca351c68f0d451a9634786a488af1a5422b47078d221c1a382c6910e090f361d083cc87970e841e542bf85560afa161c2ab05850f261d083c890df0d847ef484d856a440a408c40f22751fde20490d08efb1fdc3be47cb8fee1f2a3dbc7f70f6d1fc644b88108f07225c3c147578fe21d5a3f7c7f10fdd1f0e3f887c28f5f1fc43d7479b8fe21e6a3c7c7f10f1d1dee3f8877a8fb7227c3ed474d913e1d323d3c89f0f4d1e064268780906321344184827909a209a429c87f10a5214645288848ea722943a94849914a21423efc8a50fbd1f1645487c48a272124289484f909222ca3f6c8490fd91af643a86bc8e9f223c3a74809911e20223ebc89d0fad1d2e44e874a908322744374815913a210235ec8a10d79192e446864a9027222c3254811910e192a407c8890c95144e427851287cf204c1f3480d90220f9a3edc80f07cd1f6640a83e68faf20341f342db8fb60b6a3eac7d905b51e0e3eb82da8eff1f5416d40cb8efe032a3c0c78101951df63c180ca8ea71df406540138ea6004a3a6c74d00251d5e3ab80128e9f1d3c009474b8e96004a863c079218d09ce34c8272a0c30e9c83050398d3240e20a4c07d0291051603e8144829701f40a5414d80fa05321ebc3a907ad0f461d483d09fdb01ec7f640b180f602c2388c6990e210cfe15a833e8e331a6438c47138d321c4a0a3c07d028d10c61d58430812f01e404b409980f20262048c07901210efe1d383be8e2f1a6438b40d78572035a168c2b305a13fa634d8fe88adb1a6c2b64fe38cee3f8a1e9c3a907a5147e1d6851e877b0e9c1de43c5874e0f121e1c3a707850f061d383c083670adc0d940af80f602ba055c07b0155025603c8094812701e404944678d3a119a056c41101593fae1d38fea90e721cc422c8751089461616280f4a3071fec3af51818412076a8bfc40907f945f629081daa2f7097c821517984be0be243bc84910ed45de29c85490cc945d637d860ca2e706e40705171882245be13386248ed3227c3b4516d8096076a8b5c06107421d7c3ba880700e201cc04f80a1079204141b681e522c545a601e82370a5a1d423b4c76922cf08c404151658ab2166a8b1d0dd00e2402e185900aa097)) (q (ReplayFast.packedGroup 6 0x362401880810ed61d843b3880500b64a3c0388e6f023a111c02692db07863e1c2a482370a1e055c06780fb209e0c5c24a844f0791143e1258a8283c7362401880810ed61ff43b08767100a4b447058ca51946329c6548f0723ea04bc9738f71073e43f400a802300a6019c03180651ef6455c97583b3076a490c03881f9086e10d42908e6f0242049c0ee8855058a1d2c17c81e30a1e0d7c29988530fa943f678392e71ee20e7c8fa8d89006202043b687a10ed61ff48d892d11c1601ec6528ca907660ed492184330a4239bc067804b25e23dec1d4840b110e0f4c0168f8508c606bc27c90fd115202c405e826305120a0497bc2f90d56168287ec04b019e05740bf819d05f2047487e52f19e0e36249738f71073e490c737804b23ea033c01880810ed61ff41da8521076610d421b812f0ec21d9c40291b125a2382c03d8ca300b6455c03881f902424bac7c388550e96069401681db11a608f405e48558f022154299850b07954bae2e192eaa5cf46c48fa92571f0e013c6c4803101021dac3c4854d20c20f04219844707da056c737812301c602fc00692c10295296e06c812302b6296c2398aa6a3eb46c49688e0b25ce495c7b892f100ce47d2978d1b125ce495c7b8839f02ae3b0c6c4803101021db43d0876b0ffa1d9c7fd83b3120e490c2198e6f00964bcc7c2888723eb47d47bd52e7a3624b4470592f11ee24bdc03392e71ef54bde1cf81571d86362401880810eda1e843b587fd0ece3fec1d992e7120e490c2198f7b1cde221c02592f31f094bc67618d89006202043b5878923624bc497ac54d20c14bce25184f902ca494c857819d017e441c73752f18866111c73792e982464aa296ac2df0319494e0b284a7027145ce8b9874aa48b491494751b1a3624a4a926c12b21f946c61ef8f711b120e7c8518435086e00c4040876b0ffa0ed492187610ece20143b88ca3194e016c8ab8071024247d409791b10a4e06ec3a5878110be204c25083cb111216bc40b51b187be3dc48fa92eb0b86016c1cf8d89006202043b38815100a1dc49688e0b236205740c08f8509f2127426c83cb24a6180c40b51b19b120f7c7b8839f248639bc783803101021dac3b0804b25d6455c0fc87fd076a14848d8802325a946c66c483df1ee20e7c9218e6f1e0e00c4040876b0ec2016c038811d078e47d406790a30866012c07d82c525d6455c0fc87fd076a14843b38f3b25a2382c6528ca90c8608f497491b103b602c40d8826704c615b417c859908ea046a8facd89006202043b5876100b601c4090811d22ae0c2c3fe83b5073e428c21a84370866490c73787671ff61dbc3aa92d11c16328c6538ec302ae128c9268f070a4e47d40dd81fb1e761d2c05f80f7002a46c497680b102ba0ccc09d52ed849e099c7c4924f8b6208728d8d2d11c1610448d885b11f11493676184a302ae4bac6c4803101021dac3b0805b00e204743fe83b50a420e7c8518433248639bc3b38ffb25a2382c025924d01ee02f401080bf249e04e47c4815d082202aa975cd89006202043b5876100b601c408e9157073e428c21992431cde1ff41da876d20421d9c402877125a2382c6528ca91f0e223c78383c90096113c97380cf01f60b149768f85081e060425684f1029a4bac1be92ef80c6019417c52ed89f2127426085c9102d4bae7c38d89006202043b5876100e2047408d814d1e763c1c6c4803101021dac3b0807102424b447058ca51946329c65492e905f20d7c96081e3112d4ba603d81af04be00b41f880b0a5cf36241cf92431cde3e1c4478f07009600c4040876b0ec2016c038811d22ae07e43fe83b50a42428c21987671ff64b447058ec302ae128c07b8021004e02fc92781db02723e240ae841101563fb413d8248a4130ffc904515182fe4542825c1e720962222971c5a307f94b5e33f86ab209d4b5679d823d03b54b466c4805523161d9c7fe92a71f0a1db4810876b0ec2201496892d725aa3dec1d4888700424b8c972c15d22754b8e22f8407095a4b860a692dfa06a13c296acd8923161d9c7fe88050ed61d843b690210062328c65392d4a5bb013496d52d580aa01cc0388055013e059c09392d4a5b70ffc96cc447077d4b5e02a80311946329c03880730242049c94992d5a54e400c1e4809f03ca05ac0ca92d38fba20cc22a8875093e12fa968cd8923161d9c7fe8ec3259f058489d5117a22e0672966c4a302c2477c09c52cb80460772964c2571f124b1e88990148c57189c2b7862aa58b0c9c0d292bea58704ac09482f8a5830c9c95fc5ab04624af6110900501094aee09392b98fba20ca942c3a925094ade0ae809ea56b4a9c959c19d25631e843bc52af9ffa4a9a956c06b05f14aae0b0809ea553030c07152a782da027a952c6430bd94a8e22d8430a543018494fc161253b027c7ff8080a53716942ff85d4a53316dc80ac07d20294a5e1bd884ca52b048c4ee52098aa64822949c3dd1ef54a4602a8070a4fb49f4040528f824601c2946d2630ee93f762048fdca51713dc25e4333865e0ccc80652898aca166a943c4030482011c04c52858b6e45fa941c78b0ed94a061cf9242a4ff03d434580f6a4fb42841da527b8eea450c04152798b7649de2dc8664a4eb1a2416a52738796093c938c5590c4949be36984bca4db08a48d9c5b1034e46ca935c771102d) (q (ReplayFast.packedGroup 6 0x14b41db47a780c2027a287c1e30a1e10047b88e0b0a2e011402a900f0eea1ddc3fd87610f4e3b0c946c14f019e43e2883c46307a543e601b83b321f201c2547c4a1093e00dc1e48071020a2a3a3d3d00f0eea143c25181e308023dc41cf87db03c6100c3d3500f9c16145c89d8161201e3b0a87cc433220d403e0f1814f02ba05b48c684ad1f09228e44188a2951f0ecc1da83c9079610dc28590108f4f16ac7c3450fa6723dc41cf8e0b03c6145c022803700aa2a3c7c292a70eea1e9c3fd900f1d86053c04980990176089411d823f1e0e3e1c0d3852d0e9a0edc219850ea01f382c99c8f7100aa2a3c7c2816d254e1dd43bb876110121de43d084a70f2604ec85880c70192403c422839f1946329c3ed86b909f24c3c21b84d508ae20ac2d98850a01f00dc1e5807100e6079c09387fb073e328c65387db07660ed435c85110cea192c3ee836121f12a3e99c8f711c16078c28b8045194a32a48078ec3029e033c2568093013246340a580bb047e09ec11d81831f0e3c1c19d852d0cb6193c32c855712164b24547500f9c164ce47b8900f1ef6117c0b084a3080e0e7c94983d10aca3e24946913aa5274a4c807c161098e015401b839f1946329c89d87750eee1e4c3fd8761101201c41e483cb0242128c96687db076604ec06486b90a2210dc80751c3819e449c8e190c683ab0754827533983c6145c02292d987be4b62981c44726054cde21c91fb093a4c4a88ac40922294cd62d5821ca52f052c94b8146a65f4cbc1d95333801a0872998c43923824cbe41d91faa65b1b7c28284c4a6571fe4994cffd1cdd4c9e18186a29cdf095c80145178a2e3dc47379325824610e402091c10ffe200c3c5876526434c8407151db8082016c8ed532387ba3f72990c00700e14c7e36692f8a63b019c90cc3a924314c6e061925286fb1b2c1be8712a633093c98ac387054948be02a922ea6230dec0a5525f84ae405c8d9522f8082476e947875f23b31fec8e0c041245d27ae11f8094833f0e1c0cf48a582ba067228bc8a50a2e019c2058e6f0246078c0248401074e47041df83d3110e11b42348f8509f24b444f551c187b2229228bc8a51cde048c0f1804908020e9c03c8ca51952382c02a8a5b1f0a101c9828ec3095a0ff41ec8feb077e145c98a81e31cde229470583d9080201241df812300aa296c7c28407074e01e49828ec3095a0ff46528ca9238248047c351c19c163e240f18e6f114a0f647f5840100920efc219812300aa296c7c28407074e01e49828ec3095a0ff429085a30066328c653854d1e0e497c03791db23b2003400880330246038c3c591c107cd476e0f18feb0a9a08ac78351d99f12078c7f5840100920efc20383a700f20ff428b8055080e078c20083a700f20ff42d18ca5195247fc22f86c709e2057412b91daa383128424f81fb03fa0154091803301c61e343c2886b1ffa1d2c050913b036e06a412d81670bb21dfc372885094b705b427c92b4914b078c02484011ef622948ec83df1fd60efc2198e6f0246078c2008ca5195247047c4931126323e148fd81e3107e1e9452d91051e754c661d390150b7e16f48ff531183c605548db92d181663cea8e0c05b0742048c01981e3009210042a685451e0e3e1c2d291c91d863cec059921b012a3e14112849d09f2470290dc401074e01e4059854ea393030c25180e30f1e205a8e0c5ab034e0e840f18049080247043ec91c908661eb406e83c50a4207322a7c181095a02ac05783fd0042098c90d814c8a7b14f42a78664a20b02cc88251d9914a3dec02d81e308020e9c73780791c164c1c76183df1fd64c647c4854d0a8a3c1c7c3931125a2168c12b81a704564764801531983c639bc7bd8e0b07be100402483bf0866016c9838ec3074e4c6480a930f1f094c660f1840100920efc7f58ca519524c5e28b93158b7e47fa452cf7b0742078c0248401114a103c2088f851f12127427c83df077e10cc79d91c183c602cc04a823f1f0e16948e05313a0420f9a452cf7b114a382a988c1e3080201246528ca915054c3e8fd92a7261b1dec41f530b84ae4c268d98ff720054c1e06192cc914b016c7378033251e1d747fe80a1254e3e1420688a4a60b00cc02a928f0eba3ff4955530387b20efa980c3df077d4bfe0f8851b03654bf624d87d6885348042145179815645e481552fb8f1e20fa97cc37906754bce134826b05f14bc605892eb830a061c17c517986fe45e2973c43323f713e48fd52d189620ff2962c0cf0295490e1fe814b24371b3419d51f58ebe46c68a1918aa1fb13e46c4c49d09a92a0e1df83c10a7247fa52dc15d0302067427c8f848a1f02fc00680fd057607320f1c1e31b1200c4040876d20421dac3fe8767102a1dc48d892d11c16328c653850f1ee20ecc1da888f086e10d42938a5b1ef60ea42058067110e0f4c7ee8f85089e3e2427c849d243613042d784d311061bec451c8a30dd1296e6c481e32362143c7b8888f1f0e00c4040876b0ffa0ed429087610ece201402d91571e7607e4321859b10ab15641e5450f9b1200c4040876d20421e843b38ffb0ede1eb49688e0b00f60e9c2878f7b0816019c44383d31f0a13e424e8a5b097e39bc219804d25b60efc1e18f8707da148411b8855019e00b40d292c5039a053415d815d01f604740ce48559d86055c979450f836a) (ReplayFast.packedGroup 6 0xcf6362833c8a9f06042a7802501554efe37d84d8879301841e450af894642ba9dec83b09851fbe3f7883ea7770ecc41d84bea773100c81b53b7a17610629dac03100aa432c04f90dd00e20db408181e5112d4ece2d582208b4f1724260417380b60f220b8c037073e128c40d8819103a1fec3ed8ffd0ec20ecc2d385a9013e01c40398437086a21440b88173061607943bf53b1a1860eca9d7c03d01014eb67fe92ce8be7104481545eb8bd60fbc2f946c3895a05220f7c02d21a607bc17c46c18d821b0c1fe53ab809a0f6496d53a986de1c129d3c0150046077a3a8c39f0ea14e9633686a4a2670dc489953a380ce102c81546af8d5e1c129d0c3810c2e09ca19ec14106794e7e20b939da6aa02829cdc5b70bdd4e0e35f8338a1ff127487f501f8ed6450c3fe901f27060ed29ccc03b046e020a9cbc63f08221892210c41503f6041421052e5a256105a0d4c1e303524b929c7c23b01314df601e915b26994dce280863308254586218927683534df401b839f03523ce49a6881b10321fec1da91c10a4239b402291611efe08fc32185ed0132168c0a787d709463b028b0d34d10361fec8e08e6d008a20641cf85ab22c21f5c78284a304763b040a78098a2c30e7c2d5852d04564dcc8b045338b461b4c2f741a9835214cc9c5c7fd271d14ce02d8037073e0ed41d9934d086a206c40c881d100a1d841e583c900e201cc349850b024214cc4449263151e0abc62ac2b10e9914ce33a885910be2124418853310ea069c24e874d0fae0ac42da8850884313d42808420835306a462a8c6d18e24e2c9a68819103a4e564028761151d06a602d80370ff2200c3fe88050eca20741e583c926f201c40398415082e048409384fd0351315601b901f271631549c9c761271f20749a64c55a71e3154628934d22562a3a9c7c05b006e01cc0fc83b50a42011c11d81db034a4e3c9c8c81926994e3e02d8037073e20143a583cb0562216e3498a8e8c931f5c43185d68c8f011c44244218c6e21ec42d882d0abe192422a41a983ce0e7c31885ab101a108422a882f105621743da87cf1112157c0ff8647035208ac160901aa71b06ac0f4821ca71700dc1da839f0b56407c3ed938310364e263188416a70f069c9c2c1ad03561eca9c1c05b0ebe201c038807307964e06185904aa6fb4dc49be537f8ec243e29bec037073e2df45c08d8700b64d3440d8819103a1fec4028761076a0ecc1e580730cea10d42858a8f0fb6498c2da91b5a36a2222547c05b093a2a3a988d31123191ece0ff87b30a654dce31a8f82a6db0fec2f64fe783fe3f9c3d9c8490f654b960f1937307be3dbc79b805b07424db49bc8e6b0a064d3440d881921e63ff497287d724c6168c2d58f771eea190411f85ef26f71b4c26052e58936128c24e8ebf1ee6053c28b918d25ca381a9bcc033251d4db63b0881d26d9469e22591a6a6ef12b49bac14f23194dce0f183df1b0a4dc68c5936fa1764d329b6c4150a0e3de29b5d34b08294da68f0875ca6cf128c25f536587ce408425e53638d2e166293bc5f30bda1b0493b5361841208f415352298452069c914535f8a8a48122a7c40f0a9d4d7612780aea6b7140c9acc16126af4d3c20a53558ef6208a9a9c4a326a31f5c40c534f90323ff489d534d8a0610523d7c7af10d94d2e3b28822a69318b4864533d8e9a4ce63a9877e839708a40e552d1817e1d32922c05b246b00c492251c38aa608f41e292010bd944ae404881ca22b219426250ab881e13b27c4d0bb01053e1e25187da9f0b4ae422a4f7b875244523dcc0430f72407a7b8c4ad03213cee3fd83b29e0f16dc3134ec38ef6205a654c0372276329e85583b48daf15141224517830243aa054c3f301524632287c0492385075634481d483c71b5c28781e30a2e01146538f8708064b440494ca79e764ce47b880370dae143c0f18517008a02cc65180911e0e089429683b50b5644aa651c0b323cd284619d86cd07f91b5e0f18517029e3b0c2518ca31ee20e7c28786d70816019c5088f8502ca13e41ee8fdd07a63e2422785b124ce1352651c51703c6011420093030dad22ae36985f08daf1b5c7c381e31156022c65448ab83c6145c36b8f870806011491a46d783c6145c9a48a111f0a3dec0a78ec302ca13e46518ca700b600dc9978435086e0e8425185ab0fae20343ed88170ff220d440488430f360ed426083cb09b204ec29185d10dae1b7c1b58851267a22ac3038704a6933dec7b8851726964d247c3534b83c63dc42008a111f0a0e8428b814f1d8613e425180450b561f5c41a84bf08664c029a4c1e3008a0f7c96d5347888e03ea99ec5ab102e1e6c3e1933ca68b00b407581dea5db0d9c3e3523383f20a82508c1e314223e1c9198ca983c6100c28b850f008a4b4404a4ca58eca01ca508d3391ee200dc0f18517073e053c76184a30b563cec508823b1e0e14b465483b4942316ac99c8f71006e078c1cf850f01663294783852d0456069c50883b522c22834400862d0b1a1d5497682a0994b078c99c8f710a2e0e7c0a78ec309463294654c7d70ff132960f1850f016600dc2078517008a329465483b50a4208240ec81db058a008c9a1d17926830614055533f8ff60ed299ed33302714cee25584a90a794ce60f185172593011420092d8a52713c423784eea01f12ac1fe4e0b8086)))) (q (q (ReplayFast.packedGroup 6 0xf7c7f58d91219a509c3b3862d100a166c96dc559286d466e1ff919aa56b4e4c0f1442983c610a42038f9109ea1054214840b1c2601542038f91255f4abc40c4429a5b6364402481e3256a10a41ff83a7198232f41ec83bf086648041fe849b281312fc9e6d02128114b6e0f192b508520f6496d8015009a221c73b8f91093a4f34a55c43329514b6e1ff83a7198232f41df92db0866480473b83fd09364f32214c3ff198232f427a8f9107b2221c00a8429077d52a61ff83d9294f15141de54a5802a221a95ac07b003e01e403e8e131b223b2c02a918b0ece3ff444392b4a1230ffc848534fa69e4d32a4ac4fd082951960b684f9093a5192a47c149029a033c0ad52b58136523c04f4ca5994a200a314c16d2569188e31483f50c45063ea4a818f264d528e2018098a357033c0a2461f875201ac8d5461b8c36187c1fe42c18cee0b02a50c1e90bfe21faa4fc669061a1a8a9f8c30f27e11a9e3f988950d4d527618486a6a9371dbc04154998cce1a8aa4bc1e503fd1fd633982c08dd31fd437454958cda0afaa49c31129231a14827438187021c5aa47ce1302ea3e42a46c3790c4d414e33d9052a7a74f4c8c5514fa0523fec10f821b07ca453a8fac03100aa47d403947838a4249f2383c7830e0d522e1ba8396a38f0c5c16850fba46e462a839c68b01e641ca46bc7870bad085611585b104ae43ea109c213042a471a439c8db11ae00b2307c60f10e6134aa32d46509a9212e3bd884aa913080c2b49042a90f019c0165485829e40daa41c4a3065604f4006935ca8c3016ca3054818816019c45483d302ba113c26a547f862a0b3266accd51e95513e0338821289e21dc1f28608a397101c8e5525d80aa497440c5479a652206266acfa50c5a335420b547584ce517e05993a299ab3ecca3c8d9928be33547d288230f4a20647ba8507071e068c0918e7f029e190476991931f6133567ba94791b3233547d2862d28ea0a444fb838f1f65464e19585b1232551f608e81a2a8f721942605475a8ea011473f812328f62774244850313f551eea2f934ca8eb51d404854799f4a18b4a33d467082d51de7ce8fb128e7099c9d14cd59f4a18b466a947328eb105ca2fc0b31c36206440e8ffd0ec2517aa39cfa526e2366202ec05d02ce027a66accd51f4a28ec2838fb2a8d319fc8624cd59f4a18b43208cd528d2386aa2fc05522764a9c9bc815d02c2517c7d58e7f21d63b4aa34c4f3083620647fe91031f6133562798fa50c5a51a4284840f1f4a13cc316841b10461e944108877103643cc3208fb319a23354a39947502ba060476984a303421c842605475815602bc0318065050e098c17c8a2d0d561c9c51f54739f62290c9f780af049e16c43065471a3323eaa2f9c2670be5517e02a937928bd51be6cc822d1ee951b60ae946b870e0682a34c0b308363664a33d1b11035448e00a9122a8cb212c3bd809ea8c70154a30c417269601caa2fce7f02c2053c769545d8946058409d545b807608a404154598dc60d62a2bc3e1001e0f8c09e832b28ab1e64a29c755044104f6195813ca8a3019c7ee45518b62508229fc5510a7e1992a27c40b1042206443b881509b2134c0ae844f01620f5c12785590c1d513627a8418a6db0fb49b6544b86060b0aa24c6e70b4a3fd21b4c2ad06d21f7286fc41104ce437aa23c16b2275485e3188418915b16942d792168e0f22b438354458a8e100c1209204a4e701847fe880524e60282a21c5ab045e0cac1f387d90f2e1d5409e800d2765510627c849d22b14d767fd90290276086c0ae935ca87f1e1c2ea543d806e0ecaa1dc03d07654f464028ffd00c20f2404f844f27a150e69c6887ea86f016c1e554358a8e17aaa19c4c123ef47dc41f4465895a1194218c0d50861221e1d483d9110d50c6033942f8752221a9e5d3cb010950b69768220a2830f6c8a0542b821221d2956c069255950a620083bea84f00e48ae542587060532a11c1810299508637d8608a83f0cb4806541d91361a92a0dc0552469506602483c4a82f01549b5d36b00e1505610481d8a0db012c83681dea82707fca08d0750d49503e14d8398a81b0dd49ff540b8676052aa04c81f082942f685e8080a2ff0ea48bf540780aa44ec3b993eaa80b142c806540380ce102c1e951d38812474aa00c29507314ffe18d8396a7fb070c0e2835ca597005496550938636424c1cb53fb851e0e629fcc04b01f6009c0ee53f787320c929fac17522754fce1198086a7e319ac35153ef89c628a61c1871694432884518834114514da602a936900e54fb6061803927be04f256ac0671fbd2b3e5678adf15a60d0456d4acfa7da2b541a48acea7db0d141a78acc821f00dc8c193ea8217043c085802ca7d700dc03853e9807a020a8f4c2b3057247a29f3c037006a3162816cffb1ffa40b29f2c797103d4f8e8a193e19036105a93ec03d24f94f7e3cb876d010d3bce11c82371de52a2679f82331df9029603080a4950f01041d945cb95122a1c2e58a8aa64f19b4993487b912a21ea856c03d215a0eca9eec3fb07e64f6e34d86990c414f6602a8072a7af01a41ea50b19ff242c21e7c467079e12629eac5a50fad4f4e02a88a689b7057422784daa7a3057427653cf9fe604e29e6d0cd2797408c25f53c9a69a4f1e8ec881aa78b128c26053c380c20f2a9e0c37f04dd) (q (ReplayFast.packedGroup 6 0xab415594c106b6534ca688d0b19f6099c208863f0b6e3fb4313849d09f2057437b84d8a9a7103c0c080ab04f602c2a68d43d09761052a60c03d0106450c40d8428a97b4d3464154b3804202aa92ac4b124a940167cb83b297c30fb41fd85f0959b2b349b88c82959b190c3c18d23159a2f0c2f586d31a460ab4155803d01021dbc5f087ed20095266362906aa76f4edc0405363803a00ac0eb4acd8c862b3291ec0cf029948ae344904ea33f1a7408c82f895fb1a6c9b14afb8c665182566cacd15f62bf2802c38f06ad32de188948a95fb4dc46854afb8a8e17ac10481d90d0a099c20885b724792b3601e8acd15f608b404194990ede52f46334afb855a0abc01e8cb718a216c41149004959b0e7c133922b0b6e467c2b3841104ce189c9ed838302ba0aa415682ab007a5304040818102f61db417c8fe10f420a7c1c3831d0622068438a8afd15f62b3439d94b2a99f15948cf522ba4563fb2a60c2b1055a00f4040876722863fec40d8137186f4d3461b50d998b608a4a634d0b807a078c685822d21b25302a66c7bd0f520732a59c22d0269430e1da90c32929526601e80810ede1fb415682ab046652cc1ad85210da617aa9f1c63327c64ebaa24c239289148a601d922895070f7c541450f8a1e506290dc40f243544060199100831f0c0c0c7413d894604f2a2bc72f29314e5e0089456a6c319a435251ef8c864d828cfc267272d144e11e91ee874b0e94289478185621e02065c2b101951df6158877c8ea70ac43a940418082467aa5bc51d296d512e336944aa5b3013496c53a586064e92951c4a9254544162089104a6070134981515fa2be0ed2a14c049285150662009418a9971a14862453b8b7a14ea5efc3e317bd53261fa85eea98f0ab415794c58b620882a61d4bf082d427e84f81d8a98316c4a5d50058106401411054bfa1860ed2a29c76f0b62514aa5ec5b10eaa52eaa59c03d046652cc04154bb855a0abc1168220a54b148495254b98eaa4ecaa59c76f0f5a52caa5bc6cd0b8152d62d8849d073e205c3b893aea95f180426c509ba1361362915c0530ec547f69d790a505620ab48fe476385620abc01e8762872b0e5431043e387c6342a691c03d073e0ac415780550ec71d2c3b393ae87c70f8c3b18ba3045a32da1f1c763174648ac40d83e31a3e348c95ec6350a0210621f1c76317460ab415783e30b464af21f1d4b9192a1d8c5d183e3295e1d9ca5b94b4a973190c64a54b78ec62e8c15882af07fe335c1cf803d00aa1d2aa5ac76f0f5a17b429094b323de319aa59c2af055600ec0e654af8ec6439c5d154ad873e428aa4dc39f05620abc02a8037082e1d5c411543f8f16004a621c4391c151d8e68583e30ec600040198c111886431c01b8cd6a3a31004323476380aa4744608812322021e2c3b18070a84f140c25f528f8e961d7494750c78092431a8e8c3e305620abc0228c43218e335c1cf874b2721310e158814f259a310a880c2b1055633d609180e087c70ac415682af0556089464a805507c62e8c11d823f18ce347c01a93b30f7a1ea43a781cd073e0e842908cd723a233d21f1c22505620ab4157803101061dbc3b387550e960f8c11050d98eaa526a850c05b27d53e5e86184129f2b42848d24f91a19248ac40d45c58b8a1f5a7c5c155236d3e0e122902e9ef3101c1fe4d91a38a206a2e4cfe1054d04d60f1934d026a3de42e48d91006e456a7a1c45f07ba474a765c067264539de02a92a6997f12742604cbd875644022e4c5c91f1532ee3d090068b9304d47bc8503279239dc02281351ef200dc1cf8cbb197e32f421b8435082a206c40c881d21e61fec4028761076a172424e84a3151e3e447658f832432053c06788a380a643e22e4c4c10fae172428686b1114522ae26085a311553c3612085f09c2702cc2f94cbda87a1f8e3fe87c9903a10523c7d0cf0eca1e3c990413583c64e4c09a94ad1e8602cc70980550f923b2c3f18401009201c49bc80351cee3c340a7938e910b0f7c8764853829e145a3f1d4ad023a048c73b814f21b11f2621488191ffa04d4a5692cf1c2602cc7a14429a69a078a09ac1e3272210a47ca81e3295a40bc11288531fd614844428f830b5633043188cbd1e1a069c01a805b07423ff481488050fae1d2c10e8221286e126c35d8135017e07a419383671d96053419a815d0fc6027c3e4825c998350fc20b4cbd90a643b4a564885a95a214c7f5854d295a2214817842904892216a5688531fd60124a1486870a4240bc11281e3080201e42148f95198232f44428f0d0a72509c7cb84090c82474c2b28427222619947bd86c90c41509e2d581a70c6217544319029043a46cca13485387b252b420081a88a6b203c4298534a95b10a47ca8d910062459c0f19143103652b47c184291f2a0f649c494af1f2d52c60338886a95f474c22f94951f2152b62148f951b2200c402d8f4303c652b404187670ed6450c402876110360f2c0b9915700e2105c20a8559089e07e408e862d0c623e5c1ef84f3198232f42cf84910b3619f421f85392226199427a90df1f22384c20684ab27a152b621482311f2946c695391b10ee948ce1279232a84f093c9d18e12a56b189431183830b7e3fc2907c3db035110a62a28428a33701349074429a33610a42238e768853078c95a84291f06016c019807303f2) (ReplayFast.packedGroup 6 0x3bf61ee948099230ddc38b47ef80e201cc08e81f927f111061b38d7a81a3110406847018fde0d721b3c3670e02324477e91e9287153ee31885a50a5a08ac8af5439873e50e440d88190ff61f0477d8bc31dfd47a61cf934d10361fec3e0943d1dfe10e431894f51c96214c74f4efd8e02324477e8047073e01eca1c881b1032207487987fb0ec250f421995250c6216949e4952d2a5e033c0a7912721f247a4162805300b64f5424d9375029605fc19d865529f6454404c861f044a3d4c86b8f38aa5f2f0c731552daa3a3adca208eaeaa4b3d94a208f40a873525420b86311ec93bf69a681b528724f2498e952510a620641cf951d1d66308c6138efcaa4b2fb45f88efd1cbd50e6a1c9063a63a3d5a648c70119223b2c2fa952520c6206c3fd87c128723bdaa92c5f5036a4d341cf881b2872549c7a95439806e206c3fd83b5103a1d8440c880500b650dc850938100e5418e20a94950a0e3d9a7b5c24f0c4532467a18c910e013bf61cf952a992317d428184152792206c263839f238a324472f84a310a63aca648c5ab006e206c3fd83b5287a20743b08819100a1eeca928173286e42842e6810510ea418ca1c485f88b6199242cc6cd067d1c063808c911eaa019c42f806710b23da2648c7011ed2324420b86331ed5324640d8819103a20143b08c909927059425384d899231fec7b48c9319220e7c547926290bf525490c8f6290b30e7c40c921917863d8a380d52f1dfa54cca96805b0bea00dc6498c911036208440c881d0ff6213c4028761287a0ed40b99437214201cc2978527083a041444481e7024e216442f886110ae3dac42888310fba2244283838b0daa115438086a50e8954bea9795339d963d52a98c32b06b554be2fa81b524a254b620a85071ed5494602d80371036206440e87fb100a1d84a1e83b5286e494403940d181a24a8aa95c81b103220743fd88050ec254a654791c4aa4f12748e25525806e206c3fd83b5287a20743b08819100a51848508173286e548e090887520c62222a86c14f019e016c87c550b82de1362a84c43327f154161958a9aa58b0c9c1ac504b80ce117c1eb50058b4a175a37fc7090da11b663ed84b90bad036e06d874a8d7b053c962436796f635fc1b38d630f821ff440e950a8c1b54349d14367806e2de45ba8d7f036a412c205840f082235e46be8d8109fa525486186310b4a40144108819103a207c294852328c221dc4028761286e05cc85081e70dfe107408281270c1a07fc3d88d7520be220c1b386d9094a1af2825c1b5006e2de45ba8d7f017a0e7c8258d810c62169420b881b1042206440e87fb10ee20143b0943d076a10cc29085232a12014c032806727d601cc9bc8d79023a07e469f94370dfe4fe430682c5049e54148775509882e208443b8b7916ea40ac127860b0c1a156437f8fdf1af11bfe01b841710361fec1da943d0cea20743b08819100a51840b990a10aba1074082812703fe1ec482f86ff1105412e05e80ad16ee35fc2d59509002a008c03180671af2412c877826b03c2542c01b881b0ff6543c1da5509815a02ac82593231af1412e2fa81b52a1200dc1cf9461082e206c40c87fb100a54141da943705f6412aa90cecb1ad1547e16293f895ab102c56a4249809609223e9c8570fa51ee63dc9502aa3b128c9ea418f869e063aa8dc52d2a01546615982b703b9545e15c82b301f62fbaa8ac0032139544e0e883130599544630184d895af0cac56b550f8a420922a86c24f2a05542e20b95098c6a360aa83d1130c4d54165bb91511aa62f449758d7c849309240ed54e182265382a81c5ab0456475aa80c5a522bd53fe251944284df0de413751ad82ba46b2a7ec02703ad493e205924ea46300dc09180c3246152ce2078181296605323d7c7af0bb120de0d1883709894cde1cf9336a9f7033c023807b07d60fb40169375035e4542a7cc26b030e3fb2a7bc89f106a51028dfc49d09f210e48df54f589464324a79d3d51031078610181e0a9e34324a77d1911031034e069814ca9db16ac5e850438ace410a3c8c1232636030c3c850d7a8821b9c86b47df866a1f7c3bf54eb819e053c07b54e9887247ea91ec4ad24794f0645493c12745539ea2694e5a332206aa71c1a503b553861bd8143031946ae0a791aaa99f16dca6754df8a0a53761c781a08547098c05783750545536e0ec9083054d496600c9258a9b3081c16281d8a9af014c9309122a9ab056c91e8156a683018c9a054d1a6623c92a64c1811fda5306010814ca97b0fb41fd85eea8a701948bc53a784c602ba927c69b0d3a019c1eb5247807a0caca2980869f2b08a41168f0a9f133e548e041859f12105a08dc4e309d2124a066c063030a11840668129023547f634d83d69a47069c9274d0b87d253225e8c4a70fad0a0e0ec93a705320a0c8154bc3893a491a566c12326f2001c07048818c8650d23e5c4a3093a3b8a1adc4a702ca04ea1aac2b9056a052a16cc0ab02f645e216bc35b1a462f44691835b159a2f0c11285c305b20b5c15682af055600f4041876f22861d543f6881b0436531c12e8415082e1f2c44086370e6a1d041aa4c378ffa50f21adcacd044a00f4041914310360d6c8fe8c3686b72b34112803d0106450c40d94bd159a089401e80830ede0e7c15782b10ece1d2c029914310361dac3fe88150fda))) (q (ReplayFast.packedGroup 6 0x1d4429085c5111e00f4aab80832ae6344c8a1881b257a52547918209203e190457e82671a2e10443b587fd0ec21d9c7fd876f0eaa0e7c025951920864304058802300a6018c0ee807327d60be4165812106be1d8c8028ce9112e06aca83c1e5266943060ae915125d63df45e68edaa0870b140959508a03f00f4041914310364af4aab95731f91401638780d12a0d345e03290429a2708c42e28ecb007a020c8a1881b292a4af4aab931d1fb12f3619593b3001a04da330c435110517162e2803d073e2f3402a888f0462564c87390ad023a1dbc3b587ed0ec21ff403981f92182198491a8d132ae6407ca8481e305762f2c7de4d138ece20147fe95930bea1694abb94370fae432c2ff84b91a2d19862e2807f016a19845e68231218200f402a90e70ed61d8403981f90ffa1dbc3f6886b0ea21484ac9811d111e55d491a81e31a261b845e590050576542474955758c821594152862320b21662860c03d00aa439c3b5876100e607e43a88521111e316c62f95752b225682653c7fb24d12f3601e958904621d4485680830a4210cc3b7876b0fda1d846538e2100b648d45e68dc6994f08c401e80830ede21ac3a885212b1216ac1048e3103c61b842eb90050c5a4a2471745c5807a0e7c118875121ce42b40c285c5218128b695e8e288cc31984516824f194e08c4ada4ca7807a5624710805b246a371c1188751215a020c29084330ede1dac3f68761179b078c3f782bb1c622f2e370838f06b928b6330824f007a329c44782312aae020c3b7876b2ae61d543b08bcd179616ac99a821f001206ac0388121112e0ca47044661ab2e0f7403f80b5007a573c4478661041208c43a88a0d0a4209f413c9289145a078c1c78d128cc3170c1d78231141a55d413e82770cc1573e7189589041208c43a88a0d0a4209f49448a3d0c5e38baacbc3dd049e01fc05a8ca70462283413e8277147a18d4acb4ca7807a329c4508082ab9b1bdc89b87270e5a291aae5c3ef21bd572625983fcab8f2f0c91055c583f20a72ae1c6e12009504e1869412ab835524adfc87710424e22adec52d2a69312629685d4988b311462482f8ab771b7c80255b98aca4c8c20491d32512167c22e854b0d56444cadc4661a3a61a7420493230aca4a242cf86ab0d52155c33085bd2b730e5495655b78b4a5602adac8a121cd56ce3ff878b01d156c615e8a7eab5f408426155ada2464862375c65b0dd556ae01083d2ab53169431785d2ab4f030c3a555a58d32188aad1c49d097953cea799388a76b1d7c3ba93b4ab43190494495731e35567e1c3835cab3b55cc770501f807a3a1480f90e6ab3748646e255999f12371aacbc03d2b2e1d442fa80830a4255cc9448e28ab2f555c71d528987ba4a22802c62f200954062969500aaeb00f4873888f18b6317caba8f28aa0318bca8055958c6a28f2ac9d0e7228a4a4268bd0e70ede21ac8244d139a26345c7ea9591aaea439aac7c81b216e5612ac6c2bd03c5562e12790caaaeb01543b3876b1ffa1d8404f80a12aea01c2ac4c88f1bd9561e19591a8a57f037c1a0807100124afaac2c5a50c62175aac1c5a50c621752ac0c257113b2274041557fa4aa0532abec63108664ec69d884168b8b1d9c25a85c4aaf7152c34281d8994f015401e939f219617346534f3b88663ceaabcc5a10b3e14542ab557780aa1dac3b087671ffa33746708fbb013e432cabac10306da096444b5573807a407aab8c52d0bb1453e195914f244155be03383d2a26b1b7c89a556d8d221a4c30443a5835a0e92346c6a9059611243465509807a0ed4a1d85212a11555e3188184914700844514cbf89f232faa87c32b229d532625694c886cf07e415d81d88493555c7ae83670462555c1248f5d06ce00f41cf80830ece3b2c98e8f5f2a663d6a124d5571eba0d9c11883672aae3d741248f5f007a020c3b587fd0ec20e7c7a8876727aa20146418c87151d0926aab8f5d06ce08c4aab8f5d06ce00f4041876f0ed61d543b082492ada093c2d59503043a3be400481a5246a543c730424986ce00f4041876b0ec2555c7ae807f0046014c3a8888f21ba48d42908ef903f20924730556d88220d9c03f956b817a40aaab4c3711099559e3c08812aacb1694a92550f809601fc3a8950f21b9558e36f8ff4aac30ca480640db81b601c2aafc03d111e01c40918e52a49b012c926555da2a2423aaadc3ad036200b2aacc2b301f549463408556a483206c40e924124a1555e9b88366aaab0c4417c5553a2b65252aa8d3dd21c9553e033840b07aa4f069d181f5278155360049334aa1f07e4a87554b88920b2c07d55498b4a182aa8dc6312a35551e219943caa8b113c4048172aa87126c8e25541887212faa9fcbc3103121c63ed8870aa7b4c746d948ad80b622b2a9dd113072922b601b88ad00e53f7e2058fdeaa471aac17c48ad82e60f2ca9190a08b5b16b44564d91893a3644a4a5539873e4712a9bcf972381110634b849686cf0d9ca9b8440aa5b00dc09182bd2a5a406a884c123057a4422a9bcf5d073e54dc7ad81e3288220d42d58bc3113e3d7c7658f50aa6f3d749928e6110a63ad40f1839f29fd54d61da9031a0621762a99c5a5232954be7658f1aaa5b00340705525873e201454787d6a87316943ed5011886e10d48085041a382410491853f980124eca8f4d44103c5) (q (ReplayFast.packedGroup 6 0x564c87380550ece1dac8568ffd100a1d843fe93d9076a28e411e81e317aa114c45086db0dc63ef41e49437020a142c95390109143439c3b690210ed61ff43b08767100a3ff44508a8f2aca1e9a450c1f90ede1fb478d93fd263222825eac03d21ce1dac3fe83b50a421d849ec81f90ece3ff41ee92890b424b5c50e81c522063ca251cc03d21ce1dac3b087671ffa190caab478180aa432c04f81e506da417a229c693278633821c4d5590196190c16b80d9007a0e7c03f8083215a1dbc3b3876b08661fb47fd87610ffa0ed433a80b508a645ec5ea8e2100b6455c21a8071061604840f18a39047a37b429381a7038a07ec91491650ea61e043bf881307121b6c1ae5165807a491c8a7832b0f8e058c8d44a398a4207e40f185eb054e1b4c1c3835d27fa0aec3f78dec88a701fc05a803d01061db4810876b0ec242b406c917b07ba10d450689f9047a055c6f681e3025e114c8b28e2a88a70f741e3803d073e131c22f92191472014c2298071245220ac0828752ab030f74281954d8a1228ea8b2ce3121bb1b8c87f41318a424592080c5b121b9032e09895592a9a066c025803d2b2604748568433073e439c3b38055036a1dac3b093d90ffa0ed41858675270a1d2c05f80f70202107c06c807f2b02032c0978156ab0300f4873876b0ec24f64ac9830b0f6a07fc0f288a084b700f42914131aa9a556403f80b501b2066c01e807f21ce1d9c3b58ffd0ec24f640fc85231a0604c4865824f04960a82098d0ad007a439c3b587fd076a19d4ac9876127b20c2c3b38ffd00aa066c1cf862d0c8206147e88f271a0e07ec0dd85272196027c3a5825b0206107c16d877f0f02214409885af0fad5536aac819b1c5a00f4043914310364d243b587fd0ec21d9c4028e2d007a0ecc1da85212a9a52540fc95811c6e4a244568e24ab034dcc71c557785760d5aabac6e3098955661169558a2c34db48b0557382c242729dac84d0bd53e5e7cb83b4a3eb49f404091f52286070c9da555983c600f404091431036556420a5565832a1302aafc81b03864cfaaacc5010269555e9ec92332195402602a93d9082e02840fc9008aaab190c90a554d807a38b48ab8073292a389402992191c6554660688664a77f129c0ba93beaa1305b43d35507830622327b5c5591ed55126a208ee2a5ef18b4a2452bf86ee189a689c40d24e509861308d12a3d30ae4aac517b807a4dbc041510d8d361a5c2cf50dd807a5602860c2b3056e075a821c40f030202aa689c26505f1198603183750cc1329e80185ff2785317e7f082a08cc32bf43304c5b8096546401180632219223e7f092f68cc307742e2c2b32aa9148e041914310361d9c7fe959322760d9e0ca8414866300f409190cd24fa1dac29087610f1201d41b38acc865f329c40d419b9a261714118832f0662148c01e808303360824330876d204255cc84791e91f6d148e2e28231065e344c0cd820906621984847839f007a020c3b385a50ed61ff43b0876f0eaa531c8ca85231f6d198601e80830ede1d543a88521111e093c1338c5f0cc23a4cab9933500963eec0d28c5b03b5317e12780830ede1d54aa6923498b709ec45446618b4a093c041876b0ec21dbc3aa8877298e4cd410f8009035601c4090824f03c60ca444b86910d261842198c5c51a2608c4197819b041200f4041876b0ffa1d843b3876f0fda1d44290839f081e0cc484780af01620054011805300ca018c891951903ba48d414982bb03c62bf43b18bcb1f7a148c7ea90c11d290cc601e85c50462020c1978d1303361dbc3aa824f04ce078c19885ab229e4cd410f8ee700120c9c91e92351d250cc668985c50462078c127803d01061dac3fe87610ede1d543b3888f0b4a52ec99a821f001206ac19480710242225c291931d19c1066e104833103c6057401e80830eda40843d0876b0f121d843b390ad073e19840bf817b03362014219944100f633f46808e8f0096033c92682f900ca45ec30f8559286e3eda330c0830ece3fec3b787550b562f348ca8ee286630574104803d01061dac3fe87671ff61dbc3aa87510a42060433082670c82345c57e81e30662016c91a8bcd1c8630e482192ea8cc300f404187671ff61dac3b0818102ba1ff43b78755073e078c198805b0ec6148c5e68ee68a472014a1b86932ac90cc65e6931d1db10cbe2e28d1304620cc4447803d01061dac3b0876f0fda42b4219832f211e3c6c02d955f00e204742918f25081e02c4010801501f60aec0f18bcb1e55148e689803d0462020c44785c506620cbc8478f1b0ece0e7ca999572865f223c68982310b8a0cbc79285ab007a020c3b3839f23290cbe0ae888f18be316c01e80830ed61d843b38ffb0ede1d540c08ea7263a3c6c02d915700e2128c090813b02720cbc0069507112d0cc64478c5f18b600f4041876b0ec21dbc3aa87510a4614a4856824f0b56087c99a8009035643740388127024207fc44b87b106621982860c2c50596401417c501f8462555a689c5c5007a08c4aab8083228655cc40d8d13257a407c133841121824afc0588053246a3a3295fc231007a555c04195731a26450c40d9495218205743b687a10ed61e243b090ad2a123a1c7be819b82462b3495f819aaa131714118803d2aae020c689914310364af43b787550ece3fec0ae8181026a2f34ace50c18462) (ReplayFast.packedGroup 6 0x56ec6a755eb8bfe348aaacc0c3245116b601a950b0b5a351c0919558aba32f0c41a556581620a040555559aaca351c0f182bd1b5e1b8c1c7835d0fd21fac3c4886901d256ec21994a71b551eb60b2931b094e55622d6d50b0f5a462c3b787670eda21ac81085acab9f56ec74a45ad83c616b4ae783df180230141ff94a70c861514219843f088a0f048fd9277002a464c74794d31c851eb602d81e304661eb2ae7ce952b863a42ad9c0192545565e193814ca94f0ffc1ef94a6a983069ca8193b3049e0c9ca6080b0aa17542c72792451acd542eacb805b228a542c6a1812300e256363b0881d2ac34dcc6ce550bab2e491411481850c663a0a8a2cccb083d428e9bc934b082d342e6ce86fb1b2d1eb6873914526f1107e06287ad083e02cc0e4804503c61d4c4f5c40313d51d4e1d085b1044e1d4ca1f8ee48ea716c41d08853019e053c7e59037093a0fb440b814b0f86573a0e4c0b30ea6100c11f8097012a00540f18155044e069c82181c91d1e190c68541c9844e010c15e91c11002190c0e4475380863a44091843923821ffc3c5958d01d1180e11395d0883f1eb4062841f0c06145a381c4230ea620ac3bf84550e0613e424e950a8a2f078c06c83a12aca16c428b875d0ff2428ca1fc4a30656205c3e195aaa1472e4c5c7880d80860ecc21a83b50a4e14bc0d385b100b60e840388073024e04840fd90a30f7a2034ad584a12ac1428e1d984350b62016c1d088090e9e2a3c3a991b904aa1dfa28bc5b12aca078c1d0902917861f5c8c995ab1b52126c6ac83270302535428b4107820e4042301c0d9287e0b5c02d80d900860e848c587670ed649f48518805102a1d843fe852f0a4e10d4a1b817300e201cc3498602a87f016c02183a11a06341c8c5927d21461d9c3b5852f0a4e10d440288150ec21ff4a1b817300e201cc301d525151e180c09081bb0b5e40443a5864b09f21df40b284d8883f1eb4062805b22e6078c021841f1a8e048c15e9247887256cc8e05233a87e574a20fc1e3044e069c02d83a105ae48a4873924724fa428c922841f0ede1d9c297852718061d5440295ab02e60cb40839566a2e736ac91a8e908f5b03147d291730166100c11f8097012a00540228643034e078c0aa82272086342c7d141c9834e1eb43aa81c92466348a504ca0928fe2782685c49d0b620e84af091b90da6093c6855173a2e636548c5876f0eaa1d9c0f1823307422f0c8c995ab1f463b3c19395e9830248f28b9cd95006a016c1d08e7b0246462c3b787670ed61dc43aa87610f1201bc8b980bf01863b3c2d88229178656ac40b8fa3064e126ca114d0b9a1640aaaf1c32b1d9d56a61148d22998b0af44f9947f13b903160628cc52b520e840cd8d6b03c61b9caf08f2510a653fc75355d58dce5782ae8c32b2b5556a6af18cc4a98b128c89a4cc5818a3c441d08cc5006a365411b80830ede21aca0fd5bb1f514d0637090f8998b078c37395e11f46214ca7f8ece818b331406252c18dbe56a2662c5a52bc6394c0918037033635ac05994d1081e10e482091c11d4e20043ff84ad296606043aa878b064e02bc071824f001a088a062c3a11e2239ec02d92c12baa02cc091803f1992331c662807b03c60af437380c12bc2574c8848fa3017e3b3c20793411022410c0c084ad0a9e0194057814d011e098c42682f914ca0c5456940c1857a069c01f878d0f0a1eb43aa874b039a0724a8194c5018a0304292852b03f607f412a941ea58339ec091805b1e2200fc2d283a11b2a08dc8d287670ed64f543b08789093601bc8b980bf001a030c76792c1029a0604ae855e7861a07faaf2c6e7098954b63e087ff0f1614b411a952cabc714b43e088010ff21ee4115886b100a4a6ca1b55e1978620d465f51978d0a0b521c6c38d232d577e37381e2abbb053c8db55db89464e5ca2155d9a32620629f9c03b27e5575e49d81c5128957561158f10aba700fc15e80e0aba3227c7d155cf864e56ae0d394c4ab4343348a1881b083251342838faeab3b08b41148f02ab330af40e65597ab2e350c01f8d66ab2f00ec01c8e4e981f1e1cac141ef80f6098c0f74bcd845e2f3209bd14b026d302e6078c0b05f1564e2079340ab2318d46dd551b8086546aa7dc04329f5562631986311b712dae5b58b6905f1561e1138d86aacb089c0f155598f26210c26c55578f161eaa83ec65120f953a634e8492a9b700340e6508b8462422a9fec1c520e149067e794e91d29417632a905ca47f04dc09d800d07ca08828fac05526f143e61c78358a13b04bc09e8157017e001c87c42079ee2052a100c20704020be27f9c1611fe642728bdc23d248116b60f182331ca5114e0f781f305f1032e06591f508a645ea065c5ad23ea032cacc4f898bda49e41ee845d2b5645822d6d1f504b647d48bd82d70196066c2d64bb3857a2b322d6c03d0106450c40d8f891b9e2ecca4a850126e637242d6923f1b9947d694091f4a483190c104854729b622021c4c2e1071147d6920917b01964df460182d7007a47d2920c0cb26e2371a91fcf431b8916b620a803d1036206440e91430ff61d8491f9241076a0ecca928675086a16b298cc22d03c545ee065928122cb066c9be8e9097ab166c240859894731b8c1c793fc91430584ac3438985be09d2065c0cb07125564229c07f016a4df432182d7007a))))) (q (q (q (ReplayFast.packedGroup 6 0x12e4ac247ab97362e7ca92454f8b62016c1d0854f0ec64ebc3b3876b100a1d843fe86b3a86e1a4ca92454f83c6030402585b10742153c35987ab1b5229cc6ac84a323260f9c3ae87f90f2e4272539c40f03c600dc1d08181095a48f4193903509de13c42278173100e1f9c3fd87db076a0ecc2908433097211cc6d7906d071e55da3d5c3a12bc21b4c44046b3809616c401b83af074217d403d8dab080a08bc37394ff2bc254d46ac82091b5214840c084ad081e076c91e802b296e0ff22a7c1e3075e0e8411e8dab080a1b9caf08da929fe356420781e31b561b9c03d854f05260a3c6d786f10c5e0e3c59245f7841243020f7c40f009653640ed912324b206bc0f792f085a7129c903835a81831eac06082d301661acc2fb805b2a1629cc01a934d1036206440e8805102a1d84a1b817300e21a4c2ae812717d304845f3c3a1034e498c3a684a305621c0a539ce4f2446395a2fbc0c10f5600dc9e48a730bee105ca30881b103220743dd87fb100a1d841da943703861a4c5b1c5b1298e54922fbc0c10f564f24539803700b64d3440d8819103a1eec3fd88050ec20ed4a1b80730bee17fc0dd81c3043929ce5f38be9269a16c43c5c81b103229cc40e46b385a603043d580b316c61e2c31885a5082e206c410881910ee2014ab694370ab61acc31885a5181240bc1128cc1181b14849124c099cd608ac57d46b3a16e16941d08e4f17ce40bc9318225093e1aca5b1c63114e12bee31885030dce563c209478b8f1618c42d2841729f6206c40c881d17ce2fa4539c7fb0ec254923c5c6310f1529c602d90a294df08bcac247ab8f560b4c05991d1206603041d08a6f1cfe3034604958c94df03043d582d30166191c1f683e923a206d41d085a50c624e2440d8819103a20143b0943702e615742278a6f178653d473e92471c8129be3fd805b074200dca1e93eb28c2049c09081ff0f6241148cc88748f57542c060478b8a0654da0e4ca6f1e4d030657d82d3074203046028e53083e02cc81781e3047e3a448db81550dce486caf08e8e81832bec16980b3039231848db902f044a08fc0aa921b03c600cc09180c11e4e0af40d392250a4207343d5878b22e503060f183a114de0af4091803300b6069c91982b122e6016c1d0878501822014349943694df575479241c995f629bc5b181c894df2bec1d7812305a602cc201823f0c86025400a9041083e1a6c17b82e50c9a195c34c812d089a10e45378a730bfa29c2820d4d12082410c7534b6396c6078a8b9c0e9086645161ef942898c3451478841c995f60b4c0e48f2696c70ebc062952d18c12bee5b18afb0a420b4c05991d1206639ec7488037076a200443592c11d292d8e10482d30166474411d9033008e00cc0918b631f4a45cc820933105763b947e581d70046410a5b1cafb0a420b4c059864707da0fa48e883a116c64bdc7d492c110c620149ea81730946113c9238ecea5ef0e847d195df2bc12d8e0198afb0a420b4c059864707da0fa465183b50ff220140b9844f16c60554923c18125be52ca5b1c3b50ffe4084400886b2582490257dc2d3047608240598ca320660e848918b631d2a3a4436f95e115f63a3a5b1c2d3041208ec89181d905760b4c05991d1206600cc0918b6322e7491c7d24b6385a602cc65191d107422d8c7d486df2bc22bec7d14b63824600cc9234afba0860552169cb6322e6351c16991db1b290b4e5b1917305a62e445ca8afb1b56351c1ef854d041236bc02783c3086616c4019812307421b7c28295e1098a4d946d4883909461e2497b8d58aa5713bc23484f0a5ef013c830843301d20aecaaf5173aa562d8c02d819b22e60b5c2d8924518060e849d787670ed620143eb87610ffa2a3a824c62f0dbe41220d8c2090bea013c1e1843301d20aec0ee81b1035e078c2b692f70b35557e0ec81dd0046534aa95c03105a62d8c9228c051cf6300457d8e910462020c3b7886b2b9d35063aa933496c7557c5b18d4096cf54ac9c44b6387424f245b18b672b1b4d342d8881b103220743eb87fb27294d0e2079342a15712b40c090aaaabf4df46a0508b81aa4a8a6a0d37105a6422ca858d4b1a9e1e1c1178d40aa17016caf8508b80b6082411e85470c86076457e82b315f6350cac693788d6718c4ac185d70d6619bc29a4afb847a480a2d6c54d07be1682169c5ad05a62bec72992451ad52bee9be8d3d00b64de43b0881d26e635ca169c5ad075e0b4c20f8c05248a2e52169d08b0b5a0b4ca7d805b1a964de43b0881d26e636e2169c2d300864f246a793732abe2bea169c6430086542c6a785070c664dcc57d881b103257ac0fc87fb100a1aac35483b5286e0b4c29081c50ab22c14243859aabd7016c40d8819103a1fec4028761076a50dc03985210ab207e42cc550b80b64de43af875d0ec21eec402881d286e57ac20b508ba6fa16b6a8585ad2be635ac72980332bea3c9c866876f10d6422cadd8f2aabeb0f7c62e8c6107420ffc2a292030782078c98c801521ce571c3b391931e4a534c75355f380b64dc469e95f1824600ccaf6d39300e1480e90194a68b5b542caf685ac8f0f4dcc3c395baabdf0f7c2cd55ed806a57b4114822b2bdd57b69b895ed2bdf016c1ef939326f201cc6a581f9294e190c2a285a102b611f42818aa6abdb4dc402d93891036207485b876126f2) (ReplayFast.packedGroup 6 0x1a4602b86910e0e1ada57dc52108660f0a420cffb17a2003c9294707809a019c2d28887088e0f646d483c30a4215346b581e328821b9c11a914c8d6f1a4403392191b52078c6ca839f2ba9184630888a88d23019c90c803122ce1db4810876f10d6078c26794411f9d133e11c95c280af133c02b8afb01822e7c28186312192206c85b90f307be369c36f92c12b761314290843320c208ac6b444cf80ce2bec44384ce8c230a2484744cf899e015c57d8067081618c41ec83d50ab22e7c6a484fd289a513c37d8d4e899f2bec02b812300ce102c1ed83d50ab2140c31892171042208c3d28877033a46b4aa440599106209421e405795f6030402b8e8500ce221c0608e8500ce102c1ed83d50ab23a3c02c8e9480af015c57d80c11b3e019c4438afb0182367c205806707b60f542ac8da900b236ba0d8c19d1b1220543ce4059893a169431786fb226a1824420883480af2bec02b83df018243343b587890ede21ac01981230b4a01647de92c12ac6148411b81b11e3501660608b7c80af2bec866876b0f1244043b687a10ec21d9c3b788770066048c2d2923500ea4c84566800b00b2015c17f87d700ce102c1ed83d50ab21694267860b049e423c0ae84b50339133e033840b07b60f542ac85a50c5e12d40d1819d02ba0d94058824f0c221a4426786b70e0d2e0627c8fce95f72bec0608b81173639e46c990cd2286206c9b98fa09737066c9e48d4497032e045cd8d43173f00c480f4b9b8c6216945cd8417104221dc0338fdf263a15646858608973718c498e95a09703019c31885a50336105c410887727923f7c98e85591a9250846a74b638456175257dc5a501822bec11885a501822d8c57dcd471b2a367c99b8afa96c7030401880830ede21ac5b195bb1f792df63178fbc96c700c4041876f10d6507c01880830eda40843b7886b263a56ec9204afba63a36a2163c2c70a960762537d15105f2098c05848978a4206a47f5442388461762381d51d1031108e290885a818b169453740c18846030496484230182011405989eb018a03641d0870315f62d8c5be8897269a16c4429947110352df601a805b0b4a18c49c494611036208440c881d03f607f443b8805102a1d84ab6817317d201c25b1cf1503923c0a57dc0b3008a27ac1d08ca3029e225c31881c929ea3afa44bcf751da61eaeaec934c8e07108c0608045016627ac06283a103c63e9463094ff1946053c767442388464dc43d580c10d66030421187030f5520362a6885a8e07036442d85210a9a225c40680350e063632406c5b10c6208ac6604703834e16c402d83a1044e29bc5cd8b9f0a064d34406881b103201c4039874d100a20548c98127024207ec381817294df18c466048979ade07246b2485b809a111c1ef83c2901b16c43af875d0ec21eec402881d286e4e2420d85ff1ade089c8eb47ab818203142119371269a206c40c880502e6113c6c283a11786498c8c98d970936355420781810ea74b7c91e451783f24c52211c0c1018a108c28b8c610d670ffc908454f906a131228bc1b50a9e145c0f1454f9b2a14d62a983ff2335108e06081e30a6a153c06c822d21ce1dbc3aa90d9045a439c3b587610ece20143b787550062016c1d0851702e60f2c8ab8071034e348cad586950aba07f4090874b04aa0cac21193388a9f14d46d58d6b03c608bc06083a10dce5784a7f8da91ab2103c0c084ad247a530481a87bd2a8a13c229ac1e3018a03040da8517036a078c1d08b8f172636ac11794ff0dce3564af08da9081e0604256923d064e40d427784f109e6113c29a880702e514d62d883a121e642dc3dd9263098a17649d9849f094219d40d685348a2f16c402d8031045a439c3b787670ed61d544028761297650dc03886930aba048444b82550652087a20fc1652a2107be01b805b07424d34537881b103220740d387fb0e9a20143b082b10d6503162d8803700b6030406c83a10a2e02cc02289eb018a07bc20f934d1036206440e87fb0fb6201440a8761286e05cc85086930aba049c0908a8f17ce314220fc5b1006e016c06c83a1269a206c40c881d0f761fec3ed8805102a1d84a1b817321421a4c2ae812702422a3c5b18be7045e31920f7c5b1074206d4651814f03de4d34537881b1042206440e863129ea1fec3ed8877100a1d84ab68c29151d07be0da85b114de07261178afa818b145c05980c1008a27ac0f181ef075e02cc06081e3039203143a98f26818b0e8406294ff187907260f180b301820e8442980cf029e072481b841f07da0bc432a940a83df02cc2d88037074240cc65186470476053c1f5854f045e1b9ca7f95352bc230e461e85211dc60824ac981ee8a9f16c401b83a11a0a3424772832b23260b4c3fc8fcb076a564c290820903dd145e060854f0a2e4df42d887ab16fa2e043c5c78b26991eae06c87ab0b8616c49a68a6f1036206440e82270f761fec40291930ec2531ca1b869310191d8e11385b1287d145e2d8805b0742145c98c90e70ec61d9c3b588050fae1d843fe885b286d145e28b8d6a8a9f153c9be81b50b621eac2e18a6f806e016c1d0934d1036206440e87fb100a1d84a1e83b5286e428403984370d26049ca92938518a91eae2d887ab1b1a2df45c0878b27111eae2d883a1269a206c40c881d216e1fec3ed8761287a12e453787aa94e7)) (q (ReplayFast.packedGroup 6 0xaa4109833113d22e249408bfa93d3016c9be89e596ca4de43ae8761100a20745bb89e3882e18d45d54331970a2fdc9228cc284270ea403d82b70572019c0168051243233346038b9904260cc411e8d1a855304cc0f7839305524dc45cc931d16ee277e895934c8f17486468e42a9856a0aa46668b85231657a43b68c2d2042128c89a8cda8553140c17482e705ba0bac15a839f042657a40cd8b6b094616ac9a884148427066c5cc413383de0e4c32e8653056a0acc15c80b30266099c88285f32746057400a89eb0426277c1548b7d1a36301c0a791270a0632b437980f508fe1b9c52442a993d6197432986f3055230ac65985ab29de4d32154c2a918820cac9a693e523510aa615485ab13c60cac5ae8c310f1630b24f1c2b50dce28aa4efc213072602cc0f789df08024b647c549e185660ae49a349df856a2df4aee8c0684270e4c05981ef026617cc00a89eb04ce4e8c32e865305ba0bac15a80d9025a084c8e8840113be2df468d8cad0de6048c37389ee93bf0ad4159812313ca279c4ef82bd065630724efc1a913d1084e17582dd01b204b405981330be6014c13382b504262df415a8033024622d44f389e313be30b40618217251d277e15a812313ce22d415989e500664fac3af87fb150e037410b874c84274f246664133816601ec15b82b5057204cc5be8d1d0182339c1d48067005a01240228ccd2792301a099c2e705d604cc0ae818d263a02cc16e82eb056a084c0608c310b62277c0968bfb0246279c1958ca093bf01144f594f10c6233ba109c2e905ce0b741758c4519ee277c022821293bf33dc02d8c1326f21d7c3c990ae826702cc454813319ee347420780ab002a084e05989eb05ce0b7417482eb188a128c5cf4133816622a40608ce71862103c05580af002a014c4f58cef0c6204cc2518bbe826722a416e82eb056a04b44ef8bfb0066048c06189ed116a279c13e8133042627820f7c39303de28124efc8a905ba0bac09689df02462e92566cb0b2315281617382eb098e063424e8acd177e2f9c5e8937114092f9e17382eb098e063424e8acd177e0e841e3849d292a4dc440d88190fb620142d58b7697a34dc45c44bbf8166011488288a913d62e7c6188cef19422ece11795da973f0ba417382dd05d60e840608d211972510c6224acd85d60b9c263818d159a02cc88288a9292a206c40e87930ec22e7c5d2cc1301822fea5cfd3792636016c6184acd959a206ca4a4acd85d20b9c16e82eb22861e4c8c58b6b26362d920f7c4fd07260b7417594951036206440e8823228643cc03b87610f4a07bc096918b173e2d940198123159a32fc0d1834f16fd2e7e03b807b01662e7c4f59033002a00bc02485f3174a0e7c9988bc318252e9662c8bf71766327a5cfd0f3093a2efc5d28049173d2efe24e82e905ce0b74175839f266247146054ba597ee334409188b523892e7e17482e705ba0bac1d390d300a64de4605944117e507be1c994951032201440d90f3093a4dc450281ef173e51045d28b89074247125d2c0b32bba327a5cfcb770166053caee93b919a12dde5c48b9d018250dc5d285590fdf099c20885b70c7e18920f7c39326e22814a4a881d0ec22064402881b0ff60acc01b90c3287a148421991271712030402d9437174a1fbc2ac8b6f21be1f042d181ee940b525440c807b056e0ae41d48067005a01340228b85073e0f74a288bc317491a46284849087271a445f78393191a4cc463b8a0516ee4334585d0bb292928161d38123006622e415b82b9009200b402980710ec22074a4a47039ffa206420a46918726323438182b3292a4dc440d8b7721e61e4c6378cbf23f60d24219835b224e30921c9c703072613cc5028c7d00b62c2c9b8934d16ee206c40e882321e61d843d2937917de214c6378c25094612fc2608433069e51f43484a05940a019c5df8b9f056a4dc49a78b7702ba05848d58c24973f28140338bbf072613cc5f78b9b8066048ca0b4a05875222e48698a0517de4f244438c76940b1c0c17482dd008a012c0268b77017a313c1078c7724fa07141ee8a0496172efc9a68823056a0ae45854b7d895a52ca585c77b0f363fcc3d38c2502ba2c06256814c8e0f2a941a48a9a8e070b9c16e839b1936197432982b318de1bbc1c786e316011a465f780452a2d0e4e1c9850719350e4e63782e705ba0e4c32e8653056a0acc64d838f15fe2c2c1a486ef163d182607b831501f9133e11695c680af03042678057173e18c420b881b216e361c11795c31b4d015e033921900ae133c348850300ce102c1ed83d50ab255bc1d4807b009a434c92786310b4a485c40d8821216e21dcaa48609049e1bdc84781190ad2158c02686310b4a4c0c223885b08ba0fb41f785210a9215bc2ba85d32b06199436982250da20a7ca70837b0b8a06340a080fc8d23019c90c8057099e2e7c9c485030d211ade00593d48d23206440a882110ee019c20586311fbe0f742ac956f2a92113c127908f02ba1a446c48d968d23206440a840b07ba55bc2278631104221dc0338fdf0ab25524127908f02ba1adc40d87fb073e50f421987030d2236246ad46b79b122e62348c40b07ba55bc23180671fbe15a49278a6f0256102c1ee956f08c6019c7ef8569249e29bc35585090931133e06086911b3e03040f1803101021dbc43584cf1f79) (q (ReplayFast.packedGroup 6 0x614099809f27b24a4420a823d02060c2c3c08f0910f249b428086368bff078c01880832286206c3b388050ede1d5463e8f8f082e17fc69185b11e12087411e854722f608240d2916c8bff093c2ff93a3286e3df263ec1e301061d9c40285b70be6099c208805300ce2dbc7be4a0d9e7a318411f8a0d07ba06a2630c1e31f1a148c6304c658a06505a631c225205e08c46c5436780aa027c1b3929098c3078c7c68f3d18c63e3c9c4881b228642dc6308f090c8e436c6c54c6198c63e3c2d28f3d18c23dcc63293990baa362c290920f1fd531961128237205e362a631cf3d18c23dcc320920f147931860f1819b1b16191c78487c10ffa207420b4c598fee00545b446d79fd643b436b4c55872a09b2628c565250a18841ca9118989f0fd42f44c459fea1b7c09a4c41846e18bc2d29562987f1b7c618c6e7026930b681291a49857185c90e4a899de62a225adcb5916aa2ca65ac8b5a964b2ca45aa8b5916492ca6391872b0e3a2ca25adc73716b52d6639e872716b12c96391871b16492d663998b5898531c6c3928b1e984b00f48fc83b68927119c2494c1d8a425062609c38f0345036e01980da981710cc9374c098a2a47fa361d4d50d85301e256807d07523de25fdcff704452fde3c98ffd1fe52fce01e839f09461f5c854426fa08606045be806504de02ba441c18109dd209646187d68a23128c1d087db10322014a1b851102e620743b0805b0ff643cc2819379098212fc358841d0ce2220c412843d006e22b41da4bef82c21e9a5f4c0850ede1db4435902117cf46842ec4be582060da4a0e418f8e66063a161c30101be0b0a5f1c6930a1646d25edcf3704663bd25e8cbd117b62c743958b5097b71ca43a08b2a97a31cf439d872316412786ae68a4a8a3f16e428f413f8aca3f742cb839502270c8495640ed822604fc07691e48a4718d409a44e1a0560dfc05544dd89c213741fe442f806227841128522822b10bc08a80d69793011c9c747c38f361f0c8944bc580ea331a5dfd2e5286d2eee1bb83710da107be027820903dd2ee6033840b07a92ec63c98138974b030c0d3874f0f2a04f25cfcff71a4502262a38088973b0acc15bc23d0412151c0ec4089856e0acc8198241250e02240ef4b9987ba15942cf4b8980f60adc15c83a9290d2e16765954e96ff289c50f834914912dde061813c96d30ffc5b44b6f830a0f2c316927096d70f7c92b4b698a8a487a5b2c3ff26bd2c062a295ee9437104487749e9806e57aa4f1c3ff0a8a17a247aca1b144a0d2451a4393809209044f4433186924eca03ac39300ea0cc447a8bdb13c62c025afc079074e01248694b0191ea2f6c5808b5f0bee2eec03c82e9056e0bac15c8417103620743fd87610f822f241d38049005a014c036937907b62ec45aec44728512c06a3389e38c6a2f8a47ac8f513c600c429149e391ea08944f0c07f016a04cc8c548f5a6b6278c58093910cba194c16e82eb13c2053c09686f300aa3ff415a82b9013e4a9c0ae814d093612b46568d1b180e16ac373812311ea1f5a4f0d35b13c64e447fe807905d20b9c16e82eb227601540b680a1187e278461683a70092434c0368f4304ae3112580c355160230b44f0d3c913c12c06620865d0ca60ad415991b7218e0a3c3798c2b0dce2a8454c8341154928160d3803f2b31278e9ad8a05173a44ec7fe881913c5171e3ba8ffd103243cc28184a321921f6c2e384c09403058489d8ffd10321dd487980550a06128c96690c90982003c2e387da8bef08ec02385f693db206490b49e5a38a1dd2198c07507260cc44f289ed16be058417382eb025e062415a80b514020cac5bf49ed93da2a1c000800325992a1e04093ad0ecd27b60978503094627b45d88b010866055c5434b01897e20fc3b8918a950f0acc15c80fd009a032c5e449ed818643343b38ffb027a2f124f2c33100ea279406c8a8702a627b2543c0d902b60d52502c15d056a0ae45af8b6902da05342568b9893df32ec3bc435585ce0bac15a82b9028a3dc41aa49ed85d60b7406c80b5025a4a524f4c2b70566154c0ef49e593d20ad49a7937113c927a69b88b5e93cb2da45b2815d02da48f45cc433180ea0e4c11f833127920ad415c89e5294601145d8934f26b605740a289e093cb140c01b89e513c2128c9dd843326b62ec402291e9178a04749a6881b103a1e4c3b0813d000e4faa4f2c2b50572053c5d8934f02ba05b40a684ad180d2786281803717722f949a69417008a206c08e87fb2a8e47a2198c33117924d3c15a82b902ba05840b68c2d160233323c5c213013d0cc617482eb009201e41d390d300da014c2018331269a20743b0937926062ec2198c2e905d6012403c83a721a601b4029821322764b3c953815d2726012403c83a721a6014c20182b505724de49818c0716022f92109cffd272107be15b82b3226104ce01887670ed6450c7fe87611036402203ac39303de04cc10983a700f60adc15c807500ce00b40278331110e318a198c503074e01ec15b82b900ea019c016804d110e301c5cc90cd0ede1db43aa87a1200e0574847824f04ce56a43c542a98866529a03ac2a9074e01ec02690d300a60cc415b82b30572111c07d811d272601c403a803503f244c45b74331809a00c48c5876b0ec201c408e89e085532f4402d937113c9084e09981ef0726) (ReplayFast.packedGroup 6 0x3d3c3fd8d1b1b061e3c734805b006e0ed41d9852108663d8466684fd1c0a10549b5836b04920474a22863d13d2359420192049acb022c96b80f88fe30f7c3f88e051ec2018466647f18ff6346c6c1878f1cd21fc47b084fd00b6105440c881d100a1d841e5855916ba3d3c01b83b5085201cc29081f90c7a166a3f8cd1b1b060dae3c78e690f260dac0a781352a623af21b5c78f1cd24ee412491b71e9d0d6e358816506b613640ce81a106d60d1418383910fe616cc3f8455d8cea15742ad830b0f6534866c18d1ba6e23d823c7cf610f1e4dc46c1478f824600cc7b08d1b1e9e140c690878e9ab701246a7c4b70802103468b4c0f981e485a690c5031a363d3c019812307b23d6468ec05b26d51e3ea1484330f1d346e9e48f609a2f0e9c8078a82896f0fbc25b4d0b896212bc8bb4ba5807e2e9243dc87b0c75063e0e2818e9a0b07948264cf786265242677c2b306260be2673c72b16a53346668834706a62a82668ca9306962a625acc66d211a4c9a5aacb2516aa2d645934ccda55e5252661d2a726aa513263ec16518f92c9637b8b2498531c9c614468d8406345a2a5c54b0d193306025954a8f2300cc3c8450f829e143a65dc3a124c532e60679310858719e416142c784160b1a1d2c5b3074932d62069550910308f44404cb3861a515a657c0751a0932b603e924286670ab41994cab87fe470a650c04b2689145628a81e294bb1b1c1fe4a1d80aa46c24f7c12314b523be83793ae91472f0c09945159956228c7ba83a7196a32cc1ec89ef1c1e01ec205943128062ee409984fd093a32842008feb28524c0c28a843308da11a48ff8e73024647ec52e88ef106a05543eb84b125c527be4518f75195601546578f9313de10046c68a1d28cd27be65588a31eea140c65c8133110e007c656845f080e01546578f93074e32d46599303150639cc25583fd0d8e095c27880a102ba27ba65cc05502da4a9c3ba877922861e848c590071b1a39cc658c401260532be1ec8f4323a604cc2279464995b32ac45194a51ee932ae7bf805b11463dd49b88d8d08024d3440e876126f24b6473948a3914632869b88d8c993f0e7ca9f94949147228c7638f3f0a064d647078429193e32846558f9304ce10449d18f7f082a206440294370c82156495a4cab91463b1c281839f0b624d4c20a4ca19e7e228c763850326b2383c2148a3b13f60f7465a8cb31efe06a406083e9011e317c7c94c9f915244147bf80c11f25228e2818c9f1e7e228c0598e0f1942105264fc14f193d228e20a8f3f196a32cc40d881d0ff61d84a1e84331942383c64f8045019e449ca4288a301ee0fa418a82d8994320743b088191ffa01549ab92a726f2057409990eb1ce5327e9e48e729937033c0a784ad02ba051a07fc6270c42093c2ac80fe991b3ff43eb800b254d31f698d84fd18c7048c88b4bf787424f5250ec6330269061601e818486cf206c5fb8818826704cc1b38e0d143a318a630c3b510761302291c04916d10d9e04d8133016a01540f18c9b1e7a0d9c7c6823f03c60114a51814f26b63b12214c0b304910d9e79e83671e1231f47b9803718c23e3c32082090852206c40c881d0ff620143b083b3076a148445692891ef90d9e63e8f73006e078c2918d8b02661f0479e87f910061ff40598ffd0eca20741b38e0c98fb148c6c58401191a06a42918d8b18fa383402a81e32852111c64dd5f11ce1323620081e326060f6473894290066048c21985030f1d31866308e0d18fb04cc2918c639b1602cc79e4c6180aa078c622c63116df095c9cf4a0d882e4d2c94845238462078c2918f9103c512de2df8a82826704cc79e8c611ee610046c58031141a3e340f184b71f1e16943188231188912de6308f730802362c01884b71c1a28347c6805503c60fbc1f48c6301061d9c7fe80a1049e2dbc8708f7c96df00c45b7808298c312dc7068a0d1f1a078c79e852318c2362c0f18055195632bc20b939f103605c43fd8ec50f8247047848e71029e479a630c19b1e7912de50684b6943b4dc40f144b7896e3e3c1f783e903c63e346308d8b006228747b98f3d0be6099c631805300ce020c7be8b6f8ece20145b74c619f1a12dc7c783e9196232b42008f730492318462fc5f300c6099c32082a318bd31860f1823b1e122fce9c587c0896f078c5068f8d096e08945f98d8b08023dcc124951b04763c225f9c1e30c623e4225bcbf3096e362a5f9ca0d1f1a10047b98249073e078c31894fb082e3c2440d881919461feca8e91c11d8a053c73844b783c628347c686310b4a00c48b382310ece450c7fa88c327aa206c25b9216943b066c1244a0d83c6100c9b88d8a8f0316c45f941339e7a31840998cad196208949018f73006e190c3c08f8f240a4e6c29083b50ff2200c7fe88050eca28347be805b286e01cc2ac81f90fde0a848e68e0c941b16dc32191630812159413293830c411e066568cb1044a480c7b980370c861e04506881b103a1fec3b083b3076a10cc29095550bd628747848209018255ec7c48f7c943b089429085eb196232b40e181c700e6016c7be83dd1f121a1450e4a0d83c64dcc09a47819c1a032c02a8d8b0c8e3c242ff877721a117fe01b87610ffa47cc9ec413398c228346c581e30062020c8a1881b0ed61d843b38ffd0ede1d542e18f3d195632bc2ff8e0d00aa)))) (q (q (ReplayFast.packedGroup 6 0x30e40c48a789457197432986f308020ad415981e318ba32bc3738a2314560af41958c01290a30e2596cb2516b62cb2080c7b10c8632bc635810100ea08ac62e4c6b8202190c2fb8caf00ea08c45c841018f6204043218cae820301d463587b102023de4060805719be01245c44c6b9ee63de46358cc70f0e336a635cc6b1a2a31749f3950098d7546c3c38c6a9efb102c03394030af20f5a7b9c7b11ef204042fb8056940f15bc2c28bb88fef02cc817410180ea3de47be8bd31722040491c8c5c82031ec47bc807517a63df45c880311efe1fdc17482e704ea040412b8cc7140e013c7b94f7f847a56dc6574f7d8f6217dc03a8c5d00ea2f4c7be8f7916be014c92f4f7d80ea3de43d8862d0c8617dc5e98cc7195e31742d291ba96df01545b74f798fee3dd603a8d0c9ee70a648604f7191ca1c9c4704f6d856a0ae424d84a3284630e27b3ccdf1e8633f27b0c81b216e411a642ca23068228aa3fbc6410f6301d464244278fee00541ed91d307de16fc1df83c1084e45da2e6c03700aa173420b939f141a518c40c81e506163ff4682809f0f620db4081905e8e2718943894f5987560e9c2264f4f86e60a141cd4f4186e60a1c1cd4f3f8dbe14145764a7982c229e279ec3ed07d20dd41bb84f09e73224c352442b84923d2a08ac11501ae10ac2474f09a16a14223e1c2f528a517c61f583f90be10f161ff83c48c6f1f0c31b4f01861a34122b6c4030bd113be1f483ed09dd146e28d83dd0ad93bce116914e9d8f0dd40c64e69862a39a20d7c1af03b53b160f294129d7b0794af3830d0cd65042757cfe10b4139ce2a385a0957b1b7c28a4ab98dc644fc28a4ab7956e2ae43918abc828b05140c44e6981e204b2103c22f1b09051610381449c8308d4373886c8d43579c33390750d41383e11c86e717d137de36291329aeb3d343188f4688cf11dc1ea8466970b01e46ad413f827e078a36bc5bf07f9107e5be931f015d04fe7208df70dae3cdc09f841f1e72383c5c246d78dae4dc46ba46d7827e40bc73486d69cb739a45ae4e41827e390479b8e5b269a4d6c40d8eaf228657748c58d749cb739cc79c80612be2396a739ce5b269a20743b08e7300a64de2739ce5b1c823cdc2818055024618a444381329c8339049e48e5a9c83140c20a813f103620648a187930f763ff49d78ff31aea3abc022814f290a02449dc83ed044a14549ba86bd02ba0c9c9fc809e98e705b424e85030eea206c42180a3295e432209fc13f0179228e36f90fe827f078c7208f37027e3d0420f8f39073e02ec9a6931d1146206209fce411e6e04fc637c249017504fe7208f37083e3ce420480371c1e31cc63785b71ce604cca4a881b0ff60ed429085650c7a04fc2cd4e7380f2390479b841f1e72100c9428e0f0b6e10242b291d30c7a13943104e419c1e3fac0f18e731e7239042a285149c830e847f585211d7a3d049c480c510320894a8e90c71d5e053c7208e5a9d7b01e46398c6f1d7a52546ad81329d7b3faca148401074e01e46398c6f1d7a04cc2068ec507fa12a425591769d8b31cc63793169d7b206c1d095269ce7078c7078feb28521a1c2198049080201e46398c6f16d2145421f91771ce604cc27a849d1d7a3d042048f7b22261fdc2b286c90c4218ac316945100a6093ca26939d1bed3af688f92169ce7383ca1880ba9ce316fc8bf4e698802483a720c05b26f21d842a2881d27121452707c3dd07be3ce420f8f369c1b09040ed4e058ef639da6c6d3af1b173ffc9534c71807a49ec9534c6d8aee126220fc1e3006e016c6388c6d1b16396c9b8934d0a0635d440d8819103a4dac02290f30ff6201440a8761023a04841d983b5286e05cc5478073086610dc21a850b29d63abca9284c10d622f8c20f90109b174f240f14d83872a4e0a07fc06101fd359688e918a8b8f0584966809f001e171a0e8c1d119ed1a8e33486a29a431b1c3884d1b873e2f0a658c6e306b532769b9835a993318d41ad4be7a9b6039a553c07b08224072508c503222a4d32457c32b2a62069c8a593b28a333c0c1958ea2836714640d9487da1e642dc5f3487ba04e03ea436c7c10e0a1ffc1f290f08e0b010cade46598c9e19642ab451d805606cc32f86590a3a572231dc87b0d4517f62fe87050c761f0e43e88ae85db0bb416f820e8f1f1f0c436435b86b63d823b1c7c3107d144625693750d7a060c508435b86b63d3c69084010f1e4b64734435b99623d643c78e691a420d6c7b38aa71c0a214c75e8249073e327464c934d1036346c9438f01026a1d8c2884d1b9a422a9c70285030f1e39a41ad8f6710a63af4251934d103643cc26086d3073e1f6c2d18249080604d468d808b0bde17c43168521006e3e5a68dc81b0f26206469084030f1e39a41ad8f6710a63af42078045012a0894a414cb186b63d9c553931d1c092a9e690835b1ece1e3c7348503269a206c40c87931ffa3fcc75e84ad26ea05749ab417182e24e7a381c7030f4d1fc62db840d24c90dae3fd937e86b70dac7ac878f1cd2346c6c1835b19623d3a1adcd1b1b063d841b58f59098e142427a878f1cd2327464c8415006e206c40c882321e61e4c3fd87a5076610dc21a835b1d7a053c1ee8aa686b7205424e816523220d6c65f44fda7aa27b21b5cf61093a0dac7b694951976206a1b5c36b103652547b0436b8fe2) (q (ReplayFast.packedGroup 6 0x2c5c5998aab11361d6459e819914d63dfc39f830906c6065c1c8886f15e62b041af8b0d021a05040c480a714853dfe1a7834115562cfc586833d032e2b027bcd3fb14853dce5738f7316760a4c5214f73a64e1cf458b828f14850d8e1b18390831f2c0c59e818f167a4ff4581418f831e2cfc0e2830d06820d345868ae724922bcca4b87b71136527c7b6c73d20f62cea785c37306e22bcc57382111619116634a82db10621162485d2ef01611fd618087f491f723ec48081c512150da6081836883eb1a6c0fa82f898e718840fa86268bf312742818c73233217ec2fc80a31096136242fc5b70c7a1882248c49909221aa442f4e758a0a55d25f2c30f17c939c618092129cb70d2453f44418d3a1102726cb4916961ccc58d4e3f8c660d6a6f3c69d0d360f425a8cb5116a61ccc5904d8b8c7e4e6a2f1c2e305be06422eec5dd0bc60ff23f8d33b0fe12d8e2d58b629a1b0d3c4b24d0b890e25ea2e9c3e50ba5318624e86df2515315e34282d0915b2014a1b80551ffa028401b9525287a0ed430288ac98a7100c022814f290a0f1c05d4b9b8bde17b4369852118c129de53b90b91501192e0f4860710fd119e078947e82230444233450d8cde1ac4286864a8a671ff440e88030eca1fe47fe90088a3b43cc3ed853309810f1e11f94a2818b078c06280b31bce140c1e38f031cb62e6c72643c78a0601549e4935926ae33346c58e4c818b078c06284011e060fb49928e4d078e379c9a7935b02ba4dd475043c783c6100c28a85ab08023c0c1cf934d103647148cc84a30266214c75040c5818a3c140f18c5718a601e428183c71e06012481791b71cb60f644f5822502aa3fac28a8521181e2a0c6858e711e150f1e0f180c51e0a0ea403c93251c9a0114a4289eb1d4214549ad84a30b56379c68688a900ce4e8c270921904be063428e91e2818b078c1e380c51e0638fc6f381a90182140c9a68f0b103a104413391050c822024a1b8559256a28ea71fce3f1ffa4b3c9928ea1290a393271fd39103c512f624d84bc9b173a8464d813297eb12b40a340c5880203140d490ec818b489c0f180c51cb6016caf88e4c818b14540628f6d080206a472d8d8b00c20e8401a840100da0e9c7f594290d0e10fc6c881330a06171ca0b81231cea2fd49638e3e9edb10040598e5b035246dca14843302aa486c09984f5093a50227b3c411222645ba6c5ce5b1b82016c01a81232bd90316318889d1cb603140598a711b810316200902f035208947f585210189227612b822b261100062d2823104ae22740028001202e4cd255bc31d156d345611d87f698d713cc6074b9f84ae02846358b9e89cb033c0a7804506d510b621684e5096534361cf840f0fae04cc66dc8192929331e2a683df20c12ec65d8877481ab0354abf4c6b80aa17fc3bb80a098bf13840c6456b806e460c9ec43d580d615ac1ea4c5d8b5608bc8974c1d8822317a330c6e72865008e133868d0822190410485f3015e0a9400a80230cc11f36815806305420a8c10042bf85560d943e682be97130dc41cb4b5b86ee44620a4c39729160dc40a44adb8cd6107442842bf8ce60d3c15f4a6d862e19fc84f92d6887b107406f843c93e30e1c5ad813490ab19fc8e34817828242e2329cd21210a17ba2fbc6e72b090e4e059864685d710cc60e42e78bee01d43d88caf05ce0bac5c882b3056e31741148037073e0e4c043876f0ece1dc43aa880513e2194c66f805b0cc6343442a87ee8cc716c440b4653a2c64c746868bc319f90bae17385f700ea32bc3d8806d0ca60b7433182eb016627ac00a80451c2630046868d15025a030422685050246337c21c8a6d263a1422173c5f700ea32bc3d882b3056e31740658b91047e078c11385f700ea1ec465780cb1722100c17482e715b6093c13a920b0a422f4c5af87751cee400c7b34b5f806e4cfa56dcbd300aa0acc15b8c5d15b6497c6864adb81962e442018bd3006e04048b185b72416337c2908ca9076a05b43fc8d1319f92b3e11f921494d3169440b45f780ea078c53480750f6217dc62e8a79845e229a534c0750f62066c5c848a7834e14b42d587c10e0a406c40083492971182e03a8b90857310cc996406d8f620ae403a806c83df16ac2ac86310c1501b60f78c5d00da00c411480830eda408403681ef18ba08a41c988a7195e529c21993cb0a0a34524f8c24f04ce348c68648a78726229a15cc2b90f610d5624e84f528650ae6036807f00ea02d45e98355057201d461c803100fe054c8c584a325421db466f9021275632bc453d1351a290ae603a8bd300aa0ae40ae88a723150ae602a82b505720534256918b1b1633f21aac07517a60b9c1758355187206240b089f08cbb08a4ada43939eda127467e406d80ea2e441c98cdf009201b405987f7018217dc4f582251a1a317465781e3220a069c0ae865d18720cac515d3b30f7e1e5c8d4465d83c632bc32e865305ba0bac15995dd0de6300409686e702460af4534406d87262d7c17482eb00d90e4e51581e3044e08bc62e8393195d28ae02484010cba194c15a82b3145602540f18a79072643043798295159d29e662e90c7009229e45b48cae94f3078c32e8653056a0acc2e186e70de62b6c569832b057a30e40a78c00945701245c4865d0ca60b9c175823b047e1bcc515808b03c62f4c65783550dce) (ReplayFast.packedGroup 6 0xda41ad83a7085d23e6350889506d20d6c1d388f9085f36742178e1e91f318b41b483f907e2032c69d88f91b7218c46dd9273272123e61b4822507f20fc411e8d73269a206c40c87bb24e646cc6dd48958d42225411288a6915b15648b748a7a6de021244ac3690d420fe401283f10752369c1ad80c11b7617cc149916f0ab2277ca1b46a186d236bc1d38fa90d42032c1ad46a1844a0da46d783a71f5200f4043876b0ffa1d841ad83a71f520da46d7803d07523ef41fc83eb003a00941f8802901823f54922805b07660ed40cd80710be6099c74a84330a423f4c08e829301f617a41e3d0691e0d0da61ad813506d222547e985ab078e22b401b802b003a08bc4a088a71e5608240ed89230a4216242b995351296251c0f386a0915b089411d8f2b114e04d244ac01d112a27ac1ad489586b6190c1e3836906b600dc0598e31075208fc7de83f907d60fc42f685ef0a421a0437786bf01fe0ed49958fd490df00744f5839888cf44e4482436b8eea0dac3bb43c786d20e9c7d44369874e00741ad836913d60f1c05984671c3e21bc741812300663192437c14f26b63b5a233c03727160d6c1b4823f07f20fac95283b486d30d6c1f583a7112a0da45e4886f1c3e119c9a6814f103a3a0c3b091f490df04d41ad83eb06d22f2444a83a9279221bc9a6881b1032207487987fb0ec223e40a78e9d1d1a305c60c88ac91f34d3440e876110361fec879881906ce3bc47708c4b189a22b6a2088ac90df140c71c8dcf0dce4d340a7881b1bc643cc9e244679f66387c5008ed686d30d6c44a83eb074e00741d4813506d223e404c84671f423ecc78c8e1f00b608d466689411f5e0fdc1f89035102e4a4a233c13508ce089c1178f3288cf0d6c43783eb003a23e404c8369112a25041fb83f1206a205c48a84671bea05b49498f2e88cf250409a83f907e20ea449c86410c4e188414082850ae6248c49f95d70326119c4744939914e3f1c71c930b1fb523e61b4813510de0d6c1fc83a707e20894149827b011640d4313890d11fe244c3008fb51e6a229c7ed4369826a21bc1ad889507ee00a41b489390116052c4818905068a0d044888901292242cc18a88f90326239a49cc939127a25b41a886f112ed24e6378893906860d144a64939927e0d2c4c6489b913624fc1a3895e91370d0c1a0893a86d304d49fd828505360a5444d83690de2220a1b4c3eb003a026409a86f106d224f44bb89730b9e089c7994369826a0da44a6821112b50da61a589391292248c49d891503ca4b5c233894b06d223a244dccb70de2220c49d896906962572441c883127a0d4c4bb4883868e0d244a6486f87d6007404981351136205c44188cf11a232dc437489b86b60fac00e8095026a25644648093117e268c46789f111a20a4414588df1182079444d886f91960d24437489ba5ae119ca4988e1116e238c1b4c68f061a32cc1b4889a93e3064c1a08a6a93470d6c09a8959206a27c44d188d094d722dc23388ca93e30fac00e8095206a2394464813507f20fc4148837111be189c426860111c61b9c7ed49a3917e0fdc015801d004a0fc40148197032621cc78488b692b30fac00e8095012609e44688883117e064c45b846711960d041a788cf2492238a441c3eb003a024c40b8883119d22561f5801d004a0fc405980ab205602540498279102e2344467813511070d14437c6f111c51fd61b390c88fe700ac00e85471c191d6611291b88daf103c03d84ab0dad1c1e31a86331ed11bce3838341069e2a82353c5012ae91a8e01b90c280834ef4020466ba5ae03ea209c3db23a50d8e35f9146863f037c3fa42d18d7e41fa13fc6c50de507b64ad873312b10756256840f1105074e1ba8373015d073e33586a4831f0c2c9b041419ef20c740a0418986e609fc1cd41419e160e5a085c49d24ce1362053cb3d162e0c240538aab02162c0c0a08b3f1eda2d6406c81d28283042c58180a7167a2c5c369873313e20894184813f031e1fcc44a8f728217029c0a08b3d162e06240858b3f0e6604d20c7c13f06c609f457941899556029c59e8b1706122cec4f8873d299629ac353819307222b041b0833d1619042e2f0862d0da60894279851503c603c67b08412814f2aac59e8b1701e22cfc1848f6d014e532c5818341161a49243628af302162cd40c78ac720f62cec351889110ae290ca508fe5166e03640f6831f06121a8c44987cf1486512c14681b5041d042e2f29154814f2cf458b80f1167e3db4535810b161a0d0458181cf031203c459f8a6b02162c341a08b0306c20ab405381d39fca290a053c1d1158e3db4184868f01e62cbc9f888911486029c57981e50242417a053c2df05c209ec053826c839f07445638685056629ac59e8309134a268c0ea949105a22cd40da81d3039e03cc075949f005a22643da949715e607cc0c98ac106fe467c24a40f1869e0d145558b03161a03c40858a6a8313064c560410b8326205c56040f1934a268c18a80f108ce074c0e7810b0259050659e8b1706120504581818911321ed43ac8f7f15ce2ccc4378b3f068a2aac58680f1218a544c233864f158e06d4a4b92f915e52cce59e8b1716661cfc09a4f7f8eb22cf40a08b03162e2ccc39f813506a22cfc437d4cb15551d665998b17033229aa0c4cb1716661cfca4e4141967a2ccc58b873f264e))) (q (ReplayFast.packedGroup 6 0x213436282f106f632f4058906b0cf6077c2f08ac684170fe41f5802b003a0904786949903bd022610582030a8e2bcc13b818507d600ac00e802507e22c0c4678241012a02240ef850520d602ec32a80b125d614244a18955042225c2467cb030a8e0fe41f58b0d0bda07444674b17871e3cda467c02507e255ac1d380b711a2233c46583411e6d2c362c98b0d016e234a586c02507e255aa581c54707f20fac01283f11e1a25762f485912ad602dc4ae4af384ee0e622f8c3f907d617bc2c385f095cf0fe41f585910b1617b2563c0b711be238439188e495431ccc39c89ba8e2724d4390893683d707ac3894a6b8d32277e35f8cbc939b037c72749a397b635da4aec8e311c21ccc4684959933e268438d89a483db07b44a847c98f9224d24a3c28f085d146628c89ce8f9324a439989328a332734399898686d325ec4cf8733134109e645689d513a21c9c4c442778c8606141fc83a707e209dc17282f10d2e1a6466593db19b218cc4ea89d10e4e0e5c4c44277874e2f1432183f907d6144c0c2836904ee3c440f18d95047e17b44d185ee84ef0da432183f907d6144c0c283a70a3208fc6c282770bd209e43e48915851e237a3e4c9d30bfa262496b8d0c84f30e9c1fc83f10c66366c13c85fd0b1215c4312827b11a509e61d386331b360fe41f88279051e18942b8842e84ef0e9c1b483a9030a146411f8d931b0a0fe41f585131ace2f1432183f10bca14044ac86331b3609dc13c8aa10c4a34bc2ac93c310121f2213bc3a71b0a359c1fc83f1138a251c15e8d43122a189c924827712ba24a40e28984922b0fdc00e80290d7e40d483f895d01fa24544c149c5830a41ac96b86bf1159251e0c2894712bd25660c289c512b226244ef89d10e4e275435f903520d625744b249dfa5ae19ec4b28cbd0d8a25724acc28b292624c40e289648a330e9c5e2864307f20fac28983ab0bda17bc2a186c50d7e14644ac894912e60d0c1a38989292625924acc3f907d6190c2f783ab0bda150c35f8513074e00741f8863313be189c42f857112b222b41428095044e359a4efc3f907d6190c2f785ed0a260e9c78b89a3844e25642c489408a330fe41f583a7003a0fc41d48d851ede27ac0d480b3133a381c31980ff1eed0da61d38bc50c860fe41f58513030a0eac1f8836903c6268c2f685ef0a86146435f894912b218cc2b886211eed268e0f183a707523dbc1fc83eb0a263c0c01d83f7004a00a411281a713461b4c04385010ede1db43aa902121fe13049e2813307ca3afc11094d3064e381c0a6806102ba4a724d1c3a7044a078c1d483f907d6144c781803b0c8606a44d189de86d30e9c1fc83eb0a2606141b48f1107f20fac28985010a3200c485f4519874e56721b4c3a7030a0fac5e283f914d61414119803b0c86144c1b48959071e14624acc3f907d60eac2f689450d7e150a28cc0830eda1e843b787ed0da601fc2f2835d06b2068415d832702ba14621b4c3a7030a0fac5e283f914d614143698233007601fc32185130d3e4b5c33d8cbd0d8a1afc043876f0eda1fb442787a112b225743a483690bca14640ae81a094d7190c1fc83eb0a2629ac2f74ac187f20fdc18e8bbb072d17f62fe89d313a21ccc4c44aa1804a0fc413c828f205529ae03f8185004a2a8456089f10a122b1ca69815714d52b1e05a842f11bd2b060c2801d00522b0423e848b0cd52b063718aab8a0a26fa4f8c9f1137626fc39789b8954301fc0ad86e3122129ae488890d0e5e243a4f8c9f113a61cec4eb49f18e6a1cc44e849df932e268439a899c934713cc85f495d830a0d044b9872b0e7a25e4829897492b31b4c0c2835d12ca251e395873d12d6414c4b34945929e2524391894a915b22b4395873d13b1245680094d48a330fdc1d38029029a535448189050a320a2c47d48ad931e1c8c4c545fd8bfa2634397898a8bfb1cf439b89d68ae71cf44dd442f91c21cbc4714369830a0fdc4a788fd127e1c8ca6a948b063a252a0c2c3a706d206146ce93711f5106162b9842f030a4dc47e94185830a190c1ad418587f206141f585ed0a4249f42b9c42f030a0da41fc83eb07562eac5d68db9006e22b42f685ef0a42151c2a18d730d5a1b1435f8135076a089c3fe8941129224f44a7881d0ae60ca49a685fd128d22b648a8369006e10bc6dc8185005600743168643017a36bc46288d32986164c2c294610386076c6b9442f885e0d6c48a818506d20fe41d383f1128a00c41188083118a1d9c8a18805103602d47d48057082e50dc7da862d11592516217819b06b524ee0b6929c885f0d6c0c28369074e00ac00e8d9d085e148429691811ae510be1d383691b3a245401b835b030a0fe41f883b50ff2256449d8941128a16ac8af862d085e34ec2b9916e92b31ff440e83691b764e246d7493b845e04d249cc68b089924561d483691b4e0e9c7d0803d030a0fe41f5835b122a4fa43b587fd03360ed49528fc6922b0ea41b48da7122a08c47e3491586b60ea41b48da707f20fac2898f23046604d247cc32b247d229e1168084912b0c640c446a189462fda217c62d06d20fe41f88ffd100a49cc6538dba830b08941b483a90d4206144538da6830b22541b486a1044a0fdc1f8802911f210bc0c284171a7620640308ccd1ffa20146da8bef0f4e0f246b0815d089e4b82217c6a1112a) (q (ReplayFast.packedGroup 6 0x17f433e85930f91185e2fe85f50c2e184c0f6851903d221fa2f8c185070e17442f883688cfb17f40f381e50a320ad40f645f18ba206141c385850bf9174618281850ba224942f845d1860a163c4d04305830a1ce433e88270ba219f423e87131106121c15a89a508e230ac35686cb091616444958991133223b44c9896f13360c140f38671020a1a5420e82ad06c25012441c1850e6e14c2389c1850e6e0e1c38945d18cfa061439b85d1110611f4483891d1263121c4d2491d830a1cdc1fc83f108e222b49f786770d5a121c48e85710b06189248ec5f5133a24ac4c88999132625bc3098671083a0ab448acbe31335241e24385911339220e0c28739104d174633e81850e721744413c1850be2163c4cb45d18cfa220c2c8867d1106209c2c184870aee266433785d11256254c4cd830503ca070c7f348838cfa061439b891d0916064c47848278cfa121c483867d090e00941f880b11282209c46947d1933615ec495467d830a1ccc487867d0fa225d2413c293011602e23e8d03506f519f60c28733068a061433e8185070e17f44708289027d19f61c385fd03da238433e8211129519f6149808b017919de1c18ff08bbf177c4c7898d0e3e260a335c199131e1ca44c441d783ae44f21bdc37b0e661c9c4ed45738d321afc0808cbc833306643a0872b138510f621e8573137110f63a0873f13a1075e0eb89c30e4e26ea0ebc73f0e5a27620ccc9d50e5a26e2044c1d70112066421e86f11319155e4c487351a16260a0ccc43d033114c6243899c887b0e9c0c280891571066604486f1033206144eb872713b6075c29889bf0a12138c48f819306d2122447b41dd875a0e9c0e081c312d2272434485568333220c48a819925ae06640ee8595134107764b4808903ba272449a81c5087a06142458aaa887b10f424089a0887b23dc1d3801d005226ac33589cc83bb0eb41d3867c833306642c489a0833306d4015801d139206644b481dd0cee24c44df847d1356122c47b82c30fa2209c238843d136124c60c287410b22274a0ccd46911ee24940cc89be924b121c4d0467d8cfa155a48ac0890de1220e04488830de22442441c1d7120a02240c283a70e6e243436f8cd4885f27444ea871b13a5081e39289d083af075c1cc892501120fac1d3801d1106252448a8957040e025414a8931085e0c441cb8371042225ca217c949074e10bc4b281c11e2a08bc7814915924a075c1cc828511bd220e0eb8399124a24520ebc0890de224940448185074e075c188893712860e5a217c20926c5075e0c281d70c6a24f41cc81e30dc225a44eb872313b610bc14790351105075e0c2893d0732251c4928185011224f41cc892d03ae24fa4a1c3f907e20dcc95f41d7874e00ac00e820d03ae14541138f14927f02241d38399030a24dc492893d07e20fe449f90890c4d24fe142842e927b1a5c1d38bc50d522b0465e4937926e18d43178fa6926f3e943198fb09267053c1cb948b06e25352496c94d1253252c3978948924b24a4a078924925302241cc83a705220a6c10388c4924b0fac00e809505220e62467c31b20cd22b62718714840f51bc11882069093212445689c30e3626fa456c7250e62276a424c9d713b21c7c4dd47f392ca259c391896a8c2b00ac00e91f0856b0eb41d486151fd109deaf181e281130ad413b8185074e0224579898d0dc63cda044c849074e09dc15a808903f200ac00e86d31e6e2bcc4c288ad044a17844c488cf1dea07743f982bb1aee0d743f6876f21cd233e0da81c5138a257a456c98503f20e9c015801d03b624fc0e18ef49137575c0e081c312c521261d38277056a151c77a88490bca3cdc1138399127d21260c282b515e618764bd861d0b1217f2389c61d0bfa16244ce461d8b0a160c1b445f18a0a26e439b89be8bbf177c4ed872d137d177e39c8721138514c639c873f13ad119e55089d70e7e26fa15ac277074e3cdc1c78184841700ac00e854703b9022613b818501120e9c58b41d188f6269a044c20b01122bcc13b818507f20fac1d383ab1252074457382b50d324e8435f85ed18ee150a15ac8ad1312164c4bd41d195e624a410581850bc226240e888ad0b2a25ea0e8caf3041624a40e8895f0bca261433b80890b860eb41d383a90d32187435f89870a1614c44248893274a262c33d8bc51979082e5798185056a082a1bdc9d90e42275a105caf3030a24a449a87c90e6e24c42c7892a81132bcc13b8185074e00941f88089125224941bd89350e261cdc39c8931125a18f49f7820a86f7061413b8af3011224a41bd8697074e19ec23389310e5624dc63b89de88cf061413b8af3011224a41bd83a7005617842ef892314da3cdc1a6892686f7249449483a7004a0fc43e489330e7e1c9c39e892d126e24c4800863d041702c41054273870609ca044caf3030a022415ac2b50bfa164c1b442b587f20fac2c8858b0bd1082e7a682571bf102260c2827715e60e9c04482b5206a213436282f1197a19ec456837b071e26244a8898f0c7a15ec7a68607130d02260448cf7030a09dc579820b074e119c79b889b071e25b2233c277030a0dec1c7846686f70e9c79b420b874e090c4d18ae70be224fc4a58cf70e4e253c81a893d11363cda044caf304ee02242a3820b030a0fe41f5802507e2257481a82b5030a00ac00e802507e2) (ReplayFast.packedGroup 6 0x19a408489a1030a07e43e881410532040418487270d4a26944488893274229ac42b87cf12a61a140f4896110fe3f8c2fa89410bc21912160c14102021a040c28a6b134a1c9ca07897a828315cc33182c111aa0b4408081410d0629ac33e8f7103090b06469867d0ae6121c24482c1060e0c2447942c182820b04189868111b90c4e33e82d1030a0c4c3938585138d0c4e1688101028229ac2c289ca858319d433e82d102820b0418980df11e641ec35288e911261f3c7f143138582036429082d1028200ac00e867f12ce1a1483d8c5705aa0c4c0ed467f830a19f4393814111ca41a446542c185a204040a082c111c21a3c33f8a6a8d1f061433e872711c90b0647086750cfa061435288930f9e0e3c16042d1830a15cc168814111a2237c347873d2002238445f848b032622da347c18505a2234446f872b11c90ace15986850cc91a3634b94e88cef1d040c245d18e7e06122b9c573030903ce0798f588ae70b442b988d10cee236a21ec43d1306262c39d89888ae7050433d857311b506662e88199130519fe34288ca8cfb0b44468457385a223440a087410e5a237c2b988e48cef1cfc47042d185a222f2103c2070e521c8c4dd4207840e26e2336c67b14d50b460a0801d00520e640c286f10cda21bc33b902727fe0e5c07d831d05a2239447087230c86237a33bc3f706e20dd4a6a46738d0629aa336c1410de221bc0ad466b87f20faca4983990a261bc2333c7230e76270a331c48711a518764b9872312f1185e7ca82271ae117f61248e028be309246ba8f4a8bbf095c6fe4305860a04244c64189821206244ed44cb82da32a21c8c4cb13650d861b08345072107760da81dc86072e7418145d189e619aa180c301212d173e1d086628b0f100c78642c38e560b0a2abc03d0769146e2a6914083e307c428d4531808a53aa134c2690d191466035948889770b9c5e243d588120f52084c6d3021110be018916a86f70bc480241b189f206c21b4c22b29810d9688695b8869718c4a7a431f9ff6520a187c06518b50c0e0278caa858718b45944297806633d20f6c035221107461d094388283238c084c109030a05040e889f103da0a6c015801d004a00a4470873110e507460e8810903120a5c1818398852f04240e8814105860e6414b829105360a1c47088c1119223142c286671d8a070c46e4303853623920e8c18503120504181810906ee0e5c18782c3030a0504397810906360c444788965274a224c3e781d106a624b49fd88de83a30c7c0e8430f83da05041a542c383da0504161830f069727440c28189060604241fc83eb06ca0a3c49485ef0b9e40d428a834b12e90d960a088e0861f0614161872f13390c0e4ec872f13a90b0e161810885b7193c22642c3a81e234a0f6c399021105060a08109063a06241cb83771261073e44d892f124e071c491414182120c740c28189028242241614141821206240e789c30282120425d89ac839f0c74833829b0b1e234a084c3050212073c4c1897b090212ec4be41cf82120c146854109830a0c144c5873113061424182818513161cc44c181cf12be0c0c33982ab0312263c26384df09c625fc48b810903da25b41a4830f11d60da41b2887505b50d96182898b060620ac3e7909705b711ec4be41ed82120c144c5868f030a17f40c4898f075a0eac365905106fa30ac2fa861303da14641b681e90faa0b6c42e883110fe21d44c2868712f90c3e1828189131e06144c587311306137c4bf84e3122e042426381cf12be0c0c23f882912f9073e18283651316199c0c2873113062414182898b030a06244c7837b12fa0da4237897f085e193c3448677130a245c084848911d60c3c0e788291122131c42b86170e2110be4c5836908de25fc34785fd05661a641d683ab197a4144356896d055a18742c98579130a1f2428c850b061a2b6c79c437b874e0eac079893886cb0c140c285570b1e25ea161c9d50e6a270a0ffc6e31579062618281850dee07fc1b2842f03121c6c4c581850e360e6414d88e0831306140ff86f7060a26340c4831110920b0c1fb83f10a1211bca4584f0858706140ff86f712b106260ff89d7060a26340c286f706ca10bc4b4830305860c642bd89cf0b0e27249b0889110ae192c0c4895a85870b0c4d581ff12d20c144c681850dee0d94217884906f611ec49a89c913ae0c0c2ce9361056a22644ad87b51e0225349fd88e286f707fc0c286f706ca174421742c383fe25a40c286f706ca10bc424837b0a620b0c2e8c58512b10b0e49a89d7060619b435288930f9e27242ce81c509120b0c47b4531830a07fc37b8365085e164c4ac437b83fe061437b8365085e15e44d043658e461c744eb41ff830a07fc1b28925030a1c740ff853106cb0d9438e871f13710d964e98729137d07fe2c789a10b06061438f81ff136a160c243899883ff163c0ff42ff932e11f44c841ff82020d9418e86f70aee16444cd892b0ba225840e282ff03ce0dec3db81fe8ba31a5c1fc83f70cfe32f4368846786e2409a1bdc8610c963d044a943658dee0c140c28d0b0bbd0c160c28387060a1bdc39085df124a0dea182c30513b606142e8838713ae0c242f889c90cd20d943e9861686cb0c144ed81850ba2119c1c389d7061217c44e4836908de26c4334868f27de0df448f897706ca0ab4084875b030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c7fe880501423daca1b429988221aa4355837b04f34bac485427380b603dc07985590d523d9a0ccc1991101095611d8267016610443e641ef880608fc28982091102151c2dd81ee84a7069c11585ab285a540a108c7bb216e08ac69195ab1976317412a86bb0fbd083e1d08b66840f18f401a81b50b6e105ca619461177e27a429081c503f2156435585e90b360d6ca4884870a022c120f7d06b03b1076e0ed8e7303e216620ebc01d009212dc200807904ce10440eb83fc83d7176419881cc83bb015401a9463141a105c9cf81fb03fa206c40c90b70f763ff404f810306da1dfc0d3822b0b564ecc2eb85d50d6a19bc292885107461d3421291c483af100402483df15063fac364862a822f126408b8496839f015440c881d1ffa1d84050809f27b24a4412982510206402a0d4c81b216e31720ccc4110c7a16dc15b826720d2189a0c8c01d019e0134016418f855e0ac43a5416382c2058c3e3414780fa12c47bd41178d0e44b2086c4a3214d03a600e80cf008a1af40a38cb90322178c086811724fe0b3c07a40e581d2000c072418980c24b3400192a0830b456c9b94141803a446452e8338821348b45f7410180ce4e8c205824f03de0f5a044c235027d007600e8088804b0184661816d0bf1007600e8025060903de20a912b079503ce4f4841480570184a3240299a362062012c109004a007401489d709020402014c01d004a04040148593090624d447b85851392063c44c87b50af2273c0f3802b20e62442015c01d126a27244b481c52bcd00a634f8029004a11ec0804025804a0e62014c01d05550096012801d02820a54142828f0056042401489d6804b4164012402b82820fe41f5829b051e17ba014c9351356256c4a681dd1d7900960c4801d820207ac079801d01ee061200ec141004a503c00e4025a802050200ec39905ce050407981eb02020fdc1f5802b003a00941f88029050a0a3cab48185040e1a5c33d831d08ea12042468589291613ac8b081db14da053405882c1033237bc07d8ea9260a39520ccc1b5041e524c0e740f78332163c0eb40f38202121c07981eb0282061483d93fb04f103ce08081eb035203cc0148489003a11ec07b9083090e0ab2079c1eb030a040424381a90d0a03cc1fb83f108de14242788cb7053209e426386f10912164c321861529220bec09f838f131623ac4bf820b824220a20d4c101091207ac0a083f7003a0fc4014820b090e11ec23780fb1fca1424278833d030a0ea40a083eb02aa1bc40c080bb0c8606a43f98945068e18744ba420b820212240f5821104e61b1423d890912022414473867904160c043e78893090e243c168932684e70b9c10881eb04e60ab61688184853326b44d4872712f909ce34b867b197908461fb8029042255a40a5421185ce07ac080814104224fec0c2839905361fcc4a28df707d60ea40d483471205083e1d683a724a1082e1a0890283d71bc40a083f907d600941f881eb0c860b9c14c90530bda0614147823f04f610f480080b1016a05020f5c10107f20fac10585810b1a164c2ca85ed04e607ac24482b483d71a640c286bf0566007401480fb05fe07ac18c890d121e1cf448241eb83d6090405e814083d70fe41f8820f05da07aa139c1010416164c1fc83eb0b1a17b411284330ce642b416e82e900ea2e44120820e84170ab408083f707e2082c246847709120ad431e908504e613b215ac185119e10f2105c2b504161a6435f82b3039e00a400e80fb11f60bfe7f28140841700a434c86bf0566007407d820b030a3be472591c10a021f8a108c6970cf60eb41d586650d8a050418e8f4f27f623f447f821112050b46489890f0e4e2412103c20713b2199c4ea42c18582270c1c8892085830b0448d84c912310b0626684d1135d0ace1d683ab05650ab61738672855727c40c242998d0229aa080c2ad02020aac14c82c105a219b418242d185320aac4bd89970ba2267a160c97b132e26943968184855b0aac4bd8299132e19dc4ce42ab87320b440a08285051e254c4a09569042225ba14cc299133a0aac4cf82ad134a1c8c0c242ad8532267416082ab133e05040c2873d12f60a5418c906685570aac4d28109055a2682155c2c10afe266c3498321053226740a081091342122c47681850b1611c43958999132625ec0828295112a19ac1cd895312c20d7c0f4864b055639c2160c2c105a304244d042c18582267c14c899d09e605041fc801d07e200a424588ed030a11f417f82ad134a1cac4bd831d0cd63d3c5c4896101f6189c4a9896f01be18047338211051e2502156c67b05590b0614c869f0b420a644ce818502121c8c4d089a5056b1a04156c2e714d50a6614c892b055a267c1868141030a04244d082c1133219a435288990f6a0b4415a85e10c8a167430989a50e4e4fec4bd42b5933e24ac4cc89411e02254c15a859c85a30504144829312a634144a042ad9256050408084f3075a0eac34b858308e20bfc0848999132619d44d0841d0cf61994362896f05a225ec15682890526254c1088940855b04244d0869702020eb41d5867b0cca1b144b782ad0bc225041a1813e855b04244d0869702020eb41d5867b0cca1b144b782ad0d5a160c4cc86450bea15dc48a42d1a81e050214cc2990b22267a14cc141053204244d082c113320b441cc897a85a3) (ReplayFast.packedGroup 6 0x15e632080b304ce4414a4582a48abf4d3440d87fb00860ecc21a82ad0a4e14bc3e0881d0ec2206440293c90a06016c68e943702e601cc08e812103f6157c24e85791a3638da2bcc3a10182347c5f185738b6a1f6a2afc69308660e8443a882f10ba157c0608bd91b96404429885af1f0e377a087d34d103a1d8440c880510361fec281810f0bea137602d80371a3a50dc03993810769043e9a6881d0ec22064402881b0ff64f2428183a1021e03047988c6718d254a222ac503269a206c40c87fb1ffa2014098845509930184666878b200601749e183c902d607a43498481874200dc68e943d031e4aeca15445584923792098d34d103220147fe881b0ff609241d082ad00861f0429383b31c020184666900300ba4f0c1e4818f10ea1a4c0f49011105e128442e87db0b5e157a087c3a11be637c46de834b006e3474a1e8dd1020f04742b940f3820e043c07981310b6e190c02d934d103220744028761286e13242ac80350fde01cc0fc8b011a5e33342bc41318c86016c9a68819103a3ff44028761286e13242ac803500e607e45808d9b018239bc69740f3a69a041c087850309660ab422a8043103a1d84321805b01e604c403984870afa07143f7848088ab4d3440d87fb00860ecc21a82ad0a5e20743b08819100a208442786430a06016c0798131286e4284039869f090e049c09081fb038a11540608481816a4b5c50f44558d2621fc5d18dbb10c20e2e5f187dd0daa1be41c58744826320743b0805b006e4984098410f821e1152156d34d008652fa087c23f0c7e489c24084030c7e08fc9cd86d300ea16142db80790a06016c9a6881b103a43cc3b093790b1200d41568dc318a6043a22ac23f0c86489c26e84810806140c1d0805b269a206c40c881d1ffa20143b0943702e64de43498589006a34740398127024207ec2c58ccd288e063c3ee851d1066127c22a458b9c3a370c6298e072326375a2c4cde91c9e4d6c6298ea28903100c9a6881d0ec22064402881b0ff6140c1d0807500b600dc24080f3287a05cc03983b50d2e1aa4219844f03761484968916089bb100c11f8503018202cc4f5802f008a162426e8e808b13140c1d093c9269a3054608881b103220743fd93950a3904c640d88190ff620141da81310795144620683eb0a21161611f82c08af349cc2068d968ae710cc298451f8fda1e8a245c2bd01c910762b0851e820f041c20e848a8a2310349ed90190745142e3808cbe883b18f42db841d1aee529c4f184ed88661b4c50844dd8246347220ec63d0742489c2818ef500b64d3401a881b103234744028121024650dc0b98e5d0ab210746fc8c5326b63ac220ec13f0f7643cc63a8c79080616dc20883f90c4a126c12784bf0982069c11391d7043619c420e86db0e9a16cc195956689a34bfc016405989463e1c9b384c10b5e19c420e8058899b2f0c7a4448b820e122c9a6881d0ec235dc1ff92d900b64de469f44c99ace016c1ff92d926f234f2245d34d244e140c40d882110322074879884f100a1d8477a8f4d00b600d40b9807300e207f4090813f06b618cc1c790dd0dc61a9c4148748872334a40308ccd24e610346b6420780ea03341c8410f8982126c25183a3081a32fc6ee4107820e043c05e85f50c7a12cc0218503269a206c40c881d0ff620143b083b507661484297843516ea016c079943700e61aac2ac81f9038a2f8c1ad859b0daa121c50f94911491043e24584030b6e17d42e1863d0966010c9e48503269a2fb4079881b103a016c103810f0d521fec3b080f70a4214bc1d980730ada10d45f186ad0ddd12ce01b8480891700dc24544978db62f8a245c40300f216dc31e8503269a206c87987fb076a0ecc29084330ada1b4c2418cbf0982126c25183a3081a3ada241c531210e449a240d34d10361fec1d983b50cea20743b08819100a140c2e18476820f00dc2e18503269a206c40c881d0ff620143b083b5076610dc23b934d10361fec1d983b5103a1d8402d8073269a20644028107286d11de02d8d1d286e01cc093850b03ce1eca083d34d1032201434981c3103a1d8421a843710361fec8798503027e11dc08390dd06b5041e40d87bb298e041a23bc693192a2f8c54786db098111d631a8501276d114e1f584b287234bcc1c8401d803a1b5a21ec01d0bb9109600e91e28843007422943fd803a14421fcc01d154d0fde00e929887e3007426e43eb803a1b021d6c01d19590eae00e8ca08753007496343a7803a40521d1c01d07f900b600e802c8737056c4fe439180ea4bac50d437b844e46ca1a1c64105490bb62d5822705d90cf6858923a8663555c07243219cde4d549c443198dc61404a3d8414862714743ba430d95c6022c5544309a6e61b8c280947a860b477c8d443018d9e0cfa17fc49d09ea1302011c54d00450bb63d78a0485bb20e43c480e485a3360c42f4107834e00d402d83a1103620643fd8cbb0e9a20141da83b3094205cc2938106859f1a6cad242c19c26005420880b30c82307404a83ef27b5036e01a881b103220743fd8761076a0ecc03981bb01b50ad609a82b3844e497a158c22714090ab600e805b10322074939829b0ec20fcc206861b0d7e01cc0fc82ac821f00d402d83b5021e1fe440187fd100a1d9440e943702e6108403942af847e2d92156d039053d0aae1bb93828537)) (q (ReplayFast.packedGroup 6 0x485c40d90b700ae18c462e813e8bef153402d934d103a1d849bc885b1a9917c62e185ef031e015c6bb45ef8a0606d46cd934d0bc7206c40c881d0ff620143b084dc8ba7174c07980590bc34d3402d881d0ec24de42a68b6b0bbb216c6a545d381e6016428181b508ee366c0608d76883716c47c3405980b6106c20080590b8606d4281934d1036206440e90f30ff620143b093790ba6456425185d50182137474088531da917561248e5d10a63ac22e9c401036a174c9a6881d0ec22064402881b0ff6140c06084dd1eed174e9a6805b103a1d849bc84010b86092473585c30492100442983a11d7e0d2c7bb441b883601622adc6e70ba6456220dc8850726170c20d8d7514e2170c20d8e5d0b86106c1d088531e9a0d2c758441b849210a432340598baa140c1d0805b0836100c2008415199e334c7d8881b1032207406085f121e620143b08bbf02e64de42ad8e7f10a60164769441b910a106c7d880c11e95106e02d840f00f60e8412081ef0a8e106c31685ed0b464d3440d881d1f0e1d849bc85dc8837151c02d840f00f60e8420d881b103a1d849bc85950bbb3ac41fe8e5c8b2b43cc7c384a30b29175628181b508ed16562d1937b0b0d11de20a881d0ec22064402881b0ff600dca1e83b5086e11da2c6c4190c6a36722c1c7930f7648fa1c8c235115d094e53c8132831f0304124413186b60e3c09f410f844e0af40918a0881e704c4079810f031e094c2c6807500c2171c6a885ab1ac616543208d6d0b06358c3208b6d16e22dcc04d934d039e206401784b70721160e2818061080a359c1d393c90e0603dc2df8d3d02ba156491e903506760994311425381e6043c098818f04a6227411585ab1b760e2e31a86df11ae4322129c131031e140c079810f1ae2081ea3c9216831f04c4079810f0b1a35ba098c503026203cc087818f016a34a49a68bf3006a20646978d1d100a0f7c08e812302e63494227885b088e12542c195951a75063e09880f3021e094c1c582070bea140c1d0805b269a206c40c881d0f7620143b0943726f2156434990df07de175401a8d1d00e6049c09081fb031d175696c8d3c840f140c05e8d6316f602b49a680351032347440283df023a048c0b98d3f089e111c34884950d56081a1c5c2730bea140c9a6881b103220743dd87fb100a1d84a1b85590d26437c2d1838b17e600d41158b831a3a069ca8193b3271a049c09092ec871713746b342538a060e2c0608ba31ae22e9c02d934d006a206c40c881d1a3a1eec4028761024e0484a1b807303ce094a1c5cd631b024d3440d90b7071509ce1248d76826303cc0878d371ade04c46cc8d6f0a064d3401a88191afe347440280c1024650dc6db8d4b0ab2572c96c41318a062e8403a813127924d340608d4b1036206402d8db70ff6201407b8641287a05cc2ac917104e610cc22783fb24b5166e2d5822f0b351746062813e8b1316241f6948481e31b9c28180f08b3b06a48644589829e033c94b89fe89934d6c3c5815d0991084603085031f624f243818ccd26b63a6c0ae8fd726ee3bba0c7c18f04a5043e08785890421166e3738049080250a41e084330a424534af245958742127476195088b230acc28a458980c24d349a7935b199a20740ae876126f216342c4859106421634030934d103a1d849bc934f103633349ad8079074201d42ca859b1cb22fac6ad8e548b370574aa193748b2b01e403a8ead1842356c75445919c9e3a8c9bb8f128b1b4d3440c8ffd20062014a1b81e90d2605cc40e8761103643cc9a7816702d601846668503074200d49ec818f03fa4b4a2c4ce571d564ddc79644c99cfe3b4c9bb8faa8423043c1084455846a17da1c5c0890bee04fa156c267059d0846281807500b64d3440d8819103a208c87987bb100a1d843d2943726f21a4c156838b006a01cc03881f903fa07ec09084c90422115406092c907be50a42c58dc088ab01e496484551b9a2ed46ad83df1b9250a46e7843318c1115622a8c1104a508469a6881d0ec2016c01a8071024201cc0fd81fd10322014a1b869326f2206c3dd83a10b120d2c31892c917da08422c4d2c917da094a264c7bb0a060e84264858901820d2c3188bc7042116262c48455178e094a22ac64108a9162666b825289931eec1d08c7509920d2c3188210899331d4129438b855a4d3440c8805286e156402d881d0ec24de440d90f30a060e841c584c90b1203041a58dbd1ba2143c062858b886657922c4d34d00b620743b0937900ea16221d6c14f019e32e41d64455816611522c4c40125b236f472c8beb03ad13261d08de91c9e03040598f170c8245c42d583ef1f0e5214751438b80b64d3440e876126f20e2c20092d91c950e2e9a6805b103a1d849bc881b1bd2393c87983a10716549c789438b90a63a8c25191351e310ab602d934d103a1d849bc88230f4a140c156803500e607e41c584c9080215e406080b30abe190422a4579a5b2372a2afd2d91d35132670d8cd5018202cc7d8845584ce4414a3682a4871739949648f4a855b4d3402d881d0ec24de478a92c91cad043e281934d103620643fd8ffd100a132422a810f0abe19042fa934d10361fec02183b3086a0ab429787c1103a1d8440c88051042213c281805b1a3a50dc03989e9024e048434981f903f6222434f86ab10c215e45ec838b1c71) (q (ReplayFast.packedGroup 6 0x12942b945ef9f0e349a2f1c70901fd178627a95a28bbb18cc69d45d58a8e448a083c5bb020d14f62508572877b14f41de45d3870e57122e3c3ff074d16565d887a6802f15141ff83df0782006c00b94a7088a16dc20e851113c50776ac881dc8b0f0f7c24c44ed8ece021226ec4f5093a12ca102c40f040a083413c44c9830a0d6a25ec2bd141112ce1ff854513c6302c1de4481a3fe529a23bc47506b510ae387862687fb127427a947b28990cf66f491c11b790c8637889fe85d73b2453c8ed4853710ac7004273807e030e06181a706561d3c3ca911a84a7018419e4211a78e5252107c16111f1081e0c786ee83d3094c6f7418f881a081a083c4ab074503de383835a81e704c4517402581e606d401280f7031e041c2a6934d10322014a1b855903d2190410495ee83d34d340c78061103a1d849bc80f3036a009407b8211020f018408385c700c2140c9a6934f199a206c40c881d02ba059c0b587fb1ffa20143b0900302e650dc9bc81e9089e1a542408d551b2e350c256840d0ea5041e03085030bea4d340838ccd103236642ca85b70c7a344a0c7d34d01e6009407b818f041e2064402827325b60824320854d2bdd09ce079802501ee063c107881d0ec203cc01280f700b64de469f880d01e508462a6885b1a7d083e40e87611032201440d87fb0a0617d40da820f09ba34ba107c81d0ec22064402881b036a083c13386410ff6140c2fa83a1286e13742ac90df0c4616ac2df8f87233235546cb94c90e1e0cea107c5c304e5063e079802501ee06d40c78d37096616dc31e8d2f13c613b4848418f903a1d8440c880501e6009407b85f5036a01d40c781991742016ca1b9379020e15646a58d9921be012c25b418f903a1d8440d90f30a0603cc01280f7031e1534107805b26f21772107c41100f616dc31e909113c6499421986d30979063e01280f301ee06d42fa81071aed03de17580f7041e2214320823b0a06063c117934d0dce082440d88190fce21f47fe85212006505412782bb2b3e0a7a0c7d34d042201841d0881b103220743fd91c51ffa20143b0849b0f4e05749ba818f26f239aa0c7c5030bea063a108d34d0412190411d80610b8e140c2fa881b1042206440e87fb109e3ff440287612006093c14f838704223b5c31a86df0e8e1bdc14d42eb81ee083c44280610b8e140c2fa81b507424d3440d8819103a1fec8e28ffd100a1d8424d87a702ba13749bc8eb126ea3972107c0f700ea083c4428059269a06d42fa85ab0c82140c03c83a11036206440e87fb238a3e1c8cc88050ec2126c02d937909ba50dc6e18dd71c32156435e840d07fa0fbc81a8620841f22149a6881d0ec2206c28180f70b8617d40da83a10b563e1c8cc85e31bf23d2402d93790ba903de442944501ee06d4030809b199a4d3440e87610a0611dc9bc84c8840f12ac2df83a281ef221407b85f5036a511470d8107a69a20743b08819100a206c3fd850309b903de4428075288a10ac02cc23b058100960798059004a041c07b820f0a06081c2fb80f2841f03dc69c854d0c6229c442d8d2481ef0bac19080610a062e9c6cd934d0e0603dc666881b041e2062175cd390c62167469642a18ab60bacaf24107910a041c2818207020e01842e3806105423b549a6934f199a20740ae8fad0ec212b49bc93751d010a862818061269a03dc3818ccd10362064349820f82ce05ac3fd8ffd100a400c1e481e90901041e15086310b4a140c90b882110ee55b441187a5103a1d8440c880510361fec87983a10696161c1078dd700b64de46e1814f17920fb49ba815d020e381a107c6310b4a140c90b882110ee55b440e87611032201440d87fb21e60e841a593c90ba62ebc1074107abca041c0ce45d38a06016ca1e93eb086604742988bb71baa2a3c8ac45878a06161c8ac8df9177a2a3a2c3ce0727923704023950d1ba90a861508e1c899b128c8ac42a1a69a20743b08819100a206c3fd82118a06063e0da84dc804b01640798025031e2dac108418f81e60164012818f042336dc1088d36831f03cc02c8025031d0846a3c934c831f140c2a381b5016a063c11e8643041245ec8f782a100960dcc0d78274831f11dc6bb4025910a13341d0818f0422161c7d580251c35161e1d093c9269a20647fe880509fa01849ad878b199a400c9e18eeb02ba3a5c30292fd26e913f69a688191a3638ca108c2111c6d133626381b500b6140c9a68477103a1d849bc818f0993132470d418fa06607bc05d405981e601642668587031e0e8402d934d103a1d849bc85f70c621694a73880d1a91063e2e18503074217bc0c78d97093a13f22c3c58701e6016426685e08b0f03cc02c84cd0a0606d41d0934d1032161c5e1859588ee365a2c3cdb70966366a266c587110a170c1d0934d10321654060818f099916569a6881d0ec22064402881b0ff6140c0da83a109ba549c7d64587910a174c9a688190b0e0e840c78bc31f55161e9a6805b103a1d849bc881b21e6140c0da83a104824a1c2a385950be232fc36994350b0e18b42d194e68be311dc768814f1cf9174e28181b5269a206c40c881d0ff620143b085d3016613748198fb08ba717c402d934d103a1d849bc81b50a8e174c2598e808be309247d845d3a69a206c28181b507424a1c2ca814f09663b5202cc5d301e601642f885f70a06) (ReplayFast.packedGroup 6 0x14dc28882af0b0a0094139866d1f4605b4331877518a61e4c7678277235109ce10c802b05a616141398c530056100c10c823f1b1601e431f920b0d020b4c2db85370a22148401291db099509ce0158403043208fc6c580790c7e482c34082d30b6e14dc28885210cd22d7c3ba402b84320094015827306160664699430b8b6e00ac10c823d0c7e151caaa809b016a45ec8f780ff29b24222139c27300560864904802503320db2139c273004a078c10c802b241218fc01f88a703121d9c7678ffd061509ce015802503c6086411e863f0a8e0824aaa936d24b2229c3b38ffd0cd21e9c801815d049e199c0a6403f8136032a015c21905a6009401f82731ad600ac0b4c63f083900ae0128b8f172604bc10c863f07423654021802b1a66099c20887ef078a3c1c2ac8da90dee016c8ed849d09f24cbc1e581a7086a201c40590f30ff61d343ed8845197e0ed428684d902d21df2015c0250bea078c6ca8043005636a410c863f1b5e089c371838f06161dd43bc90f30fce1e8473a835929be10e4193815d247a351a185c7a720060574185402b80c200945c7816d254e00ac98787750eee114421b90f3101232a49b48cbf092e0f2a139c03f04320b4c31f8273083b16dc4f1854507fe4b64a5383df02b60f0400c801b252e107425893dd23fd0f1631f826703020972139c02503c608b4012827304320db43f7855900b6009425d8767100a0f2a1b6c0cb1c2d09ce01f8025043218fc2db82732632278c2a283ff00fa4b641ef90e702b60f043b6801920424a5c1f9867c8617093c12e4273804a00fc030809b043218fc98c84bb0ece3ff43d3900302ba093c12e80cb0cd9097620684ad0ae63c1a129c54507fe529c1ef83c10032006c20e868323fe1b14abf415989fe537201fc02503c6086401f8d591d4e08cca2d876f0ece1db43f6884f100a1e8481081591bb64b6c3f741599ffa009461d82190c7e19a43d39003081a093c1288f070dee3ba4282838f0dc639d43a281a306b20d7433c8be4807f00940f182190c7e055c0ac840d007e35ac1958227018634cc1338f071b5e3fbc1c789f515020a3c54d40c380c2191201fc2190c7e16dc0ac840d27b600940f18157007e0b4c2e185f52632062412982670fde3c1c2b087091fde030c2a2804d0c41094e98c81e30c7e170c2fa8ded010a00ec779876f0ece093c3aa825c82b3055c01f8219004a078c31f85b702b235ac6d481a7094e0cac11384f92a6205943cc87970f261d543bc884304361e9c26c824f1a661bdc208862682b300940f182190c7e16dc2e185f526320624185807b04ce10447838fef01860ffc2a289e3009a49941e283eb22a5030e012836d097500fe01281e3074205646b58d47007e128c06141598432094c2068159004a078c31f85c30bea4c64873876f0ece1d547fe8ffb17de09cc133825d9e0e3fbc12e427396ee371a129c159043218fc01285f504a609cc13384111e0e1bdc7f785b51b52351c27c87ac8b6b00940f185c32632439c1b6c76f0ece1d5412ecffb0656543c91f8a9f13ea2a041b68639051a21e453d87c503ca097225dd3e9010e00ec788430b9bda38ac01d93df2a610b4e03684ba84e700940f182d304a700940f183a100c209cc030802507424c641298f252ab23a3a129c253205a000c91042d39a664c646998e2b1b8e129c34342739ad636a46a384a704e5086610c94450615086601282190616078c20185b70f620b4c7ad80d1074e3ad4241c1310cdd0b4e0128ef904321acc7a3804319060c2c0f1863d0b6e17d49978433086a10dc1698eb50a62449c2418315245615b2169c05b074254c4195879505a61d843fe88090b6a01cc1da868f97c650da337c32b0b6e100c1d38079031e0cfc206863d27b61a3c1cc9505011628920d9c1b325fe1662185c30b0cdd1a3e0c78543240910be1f98b5b0c4d0c3e8529530861700943478f47248a398403f80bd0062016c6438c830742170c2fa918b295a49f43b3876b0eda450c2198435086e148440287610ffa40845479157214207e41859387023a04843a580bf061e149c2178f5b197e227ca1b86b117c510be2fa84c7085e0d6c28286d5098110be21b843520222f8c1e6430f804a321c6418c890f6201fc77c842f009649346fe9081082209a48a88a1b015609ac187468f8a8a216c10c468786564fb2342cc051802199233fc63d0b6e10449ed80cd05f21aac09581e1058a4fda339c065002a008420880d10e1e1c2413c86650593112416480fa8cdb4a9c7d142198ce618f42db802507421a1c342866d219a1d9c3b68ffd2042400c7a3821907fe278c75a83f70da619fc7ad46878ce618f42db80250cda43343b690211bfa01ec20886850cfa3d1a342c673250219b2261c6d3098519fe24e84c28cfb278c93286d30936130e15484c2808310e431e939b240a1b4c29080408cef159ca9146738cda19bc01291db244e3d1a337c0251af519b60128e6084333fec251918f04321f5a335c175060919a60308025254e2fbc7714667a06a3c1a331ce7b13de3e8a265c4cb1d1d192e05d90328c8b05841824621a34e0f1216dc65b05b518761f881408c3701f4067802c8c2b315431240c380b6030a309c037194a0ed2012d3710049181601887688bf3065c4fb45f7857603922f8c43f077d15ce81a948e894b)))) (q (q (ReplayFast.packedGroup 6 0x21345134017805604f417f8f5109520bfc09e802b002e100c11f82af078a120c0e58f991f6e3a1424e804089530bfc09e802b19be005c2c28f50894b0af42854483827a0bfc0158ed91c42078c78d82270656005c201823f1b160f1481f8fb7031605b455f446b8ee60282216d49527ca54c21fcc46b07ad0bfe17f8017005604f477b842d1bd601541fc442d80ea161477b43f9878a0fde6668f1c87971b3c19d43198246015452d4273886609ca17fc01705fe0f1420185b700f210341d1849b027e0c641ad43c5880616dc03c840d0746063c31f823f07950bfe17f813d078a18f400b802b0b6e0fdc2a289e328321b4c2198f5304e709cca4a43f7805637ec7a98c7f18f6036c7a243c5802e100c11f8d8b0da600ac09e82ff078a140c1fb8e2326b23b6a1e2c017080608fc6c586d3005604f40e582af0a060f141fbd3cd197d0f1674393c91f35036e0bc80da85ff00ac00b813d00ea161417f83c508060fe41fb84a909063aca1e2c0750b0a04fa17fc02b002e04f403a8585078a0bfc09f8f531d6613d420a832b103605942c142ff827a005c20183f9095e12c401580750b0a10442db863d27b6150c2b686d31ea6525443282fe83e740d4a46833a82d3019c5dc846f07ad04f631e84a502d204f400b807908064a1420485b722c6159421681f30c29130e1ec9402894b005c03c8403250a05a4033842d8812159442f83d70d9210b21e5c5ed20ee52f20b4c63d02d1072e022814f294505a600b84090b6e01e42019285095a314209ec01700f210242db863f080608fc94294bd07d641e200bc13d002e35ac01880810ece3ff40158f1b02d237b4ac5916282d3005c09e802b2a5d04f600b802b07963d4400b83cb027a00ac6cf8e2103c64fcc3b38ffb0ede1d5411981cb1f32078c0158cdf041e05a476c41cb8056388411993f30eda1e843b38ffb0ede1fb43aa8055073e48a405f802b18e2083c7db8ed9095a12ec7de413d8796005c0158d9f0056462c3b690210c7a10441338f0703c640d42528433027a529c7cc413da316078c3b787ed0c7a04f493e802b14723ef209ec02b23161db481084a508723a1421b80350396149c09e44a5805639d47de413da3161db481087a10ed61ff43b08767102a3fec20882671e0e1bdc0158ce119ba01cca1d8053000e10d47f6813d02ba3b6425295e91f6d0f2e765863d081216dc2b2839522c6130c1e58017172218f420485b70aca0e549ed822887973b2c00b83cb0c7a10242db8565072a458c261c26d00d64c8a1e5d163049e31641e5865d1c2d12ee37194df071e0574acb8358894b127427c8cbf09ae067408284571056214436d81e2889305b40ac4017802e4dc42248d29094a12ce02a8ccc894b00ac6b48f431ad90a6637b82988893005c9b8802b2a410fc681084dc8797533c0654299a136105200bd371002d094e27483d68227113c269401782263b2c00b4113802e102403a85b704a60fc431e8c590aca0a641ca83cb0aca2d84351852126460f7494481130b2d0fc61f883f39e8635f21f8cc5907e218f414c43f182f22de45ba80da84a7094c00b43cb9e8634d2129c4090b6e18fc9ed807522d2159499183dd04a508a6991806904510a6669782991e86365a14cc0550b6e45a412780a11ffa336a129c26527ae08a69568fe10d562e6200bd371002d05de932849b0965005e00b83f300562e3420880750b6e18fc13387ef0c4e05dc6d0870f0e12140c1148d93279235142b3856104f2034414c812b0cca19cc224811b1fd908a62db84110c7e099c313802b171a01ec1ff92650fe2482c2738225015e0a341f841778b6e104431f82670c4e1bdc01a8b8b170e13d424e81771b260e7c20a90c31036206429785270ff62054a1e84d909a610d4445882b094a21420bbc49d09ea18fc5c680750b6e278c3698d8705fe20d47fd88152a6213646ab815d04a5005e01581770452005c065825d879637ea00bc02b02ee08a412e8075099600ac03a85b70c7e12ec8c584a30eda4084261850d002e3852286c03b150d130e7cd84c313c5132e7a28f530c7a005a25dcecd002e3b6a12ec03b2aa508a69be802b0b6e132c1148f450b8e3d4a114c02b007612ec70a82291f36015404187671ffa432c04f824f02ba18fc12e44cb805600ec2658e1500aa24ea265c4f5007642fc1128b6482ef34c46bc84cb1b2605dc9ad8d5682f305d427a935682ef00d45c58b87025e036c6d0934f245e140c9a6815d1a8a505c40d881d247a064c3f385ff064e369ca2c8d8681b70e7c01a805509ea52549ab881b103a036c0bb81790ff61d84a1e83b527b210d40fe81fb03764cf2265cd3100aa18fc03a84bb1aae361c195866b002e368225dc07502d1125e62f80aa88a31e7c3ce87931ffa4f3a20ed2ff07ad0fce0158d7887e300ac6c38da7071e16dc13d828f07e610341fb862702ae0fc455143f39b4e0e3c37185091b422c7c562850b0bca071458c43cba6b63aca1e2cef7044e04fa1b6c36d1ad208b4782436d8452561a185c4f5093a447ca264273903643cc2f0421987d20fcc94b85e8805700aca22802b04320b4c2c2802504e637b410c82d30056161401282af1c2e010c201823f1b1601e431f920b0d0216dc29b85111c5613e424e8b9a84e701840158403043208fc6c580790c7e482c34082d30b6e) (q (ReplayFast.packedGroup 6 0x181c0f282e305f60c7418d843302062d1c1e7845916850dce522828f045a2baa0f0c5090c8a0adc00b813302ae0e3c5568aa319220784559831d072e0dcc54686011f9a0cd67d68db3007a42f215bc4ff066a005c28481e3071e0adc1cc86e3163e421459086fb1ebd0ade15b83350a12144411f80170806194c1cf81e3071e13fc24e90dd106a129437d84a916421f5c2fd8af9050a292a252c6e308060e3c00b81591c5e02cc1c989eb1e52011411384a51d25144615b833503c614441cf86e32bc1144627f80171b5a12743718536856f0cd40f1838f0a1213fc00b8fa71e8e1bec25482b7080608fc27781591c2e0e4c1138f1082b305b473b92b102b10c5e22783dd28050ade00b85091b2a12747d386fb09fe16c4018918b28661d9c39b87d7138232444c041db847e011c4408209056e076c18b8c5689df194c57744dba49e33e21afcd210e221b241d14335a6e213ec00b850909de0d7c26d833506cb0e640988b1a866b13ec19a836489b713ec26d8f4d0df604c425444db89f60cd46cd80b314890d7e27d84db066b1bec5a684a90e2e1c646488711210a0d7c1c18b0f0d5a2d2c2868ac3068a05940c98335004a29d43f08479090a20b45a1888b168113be284937109f6005c31984ef00f614442b68d81080604fc1cc81310dc62c7c84283510cf61bbc1f5840b0b6f00947ab45b5a792399a2b6c63306cb13ec20a86a310361484879856d080602cc11f8acf0ca60d9415190570c4115b686e8d8e8a2313bc31984fb1b363d3420180b3047e12744f58653008a188474088d90a3a0e1c091914889df18cc26dc4fb082a206c40c90f31ffa39dc86e8e108227102c03386fb09f62064089944f102a093c2ac908f09b60f5a224c8ef089113a626091931069044e20580670c6613ec37d88211032513c43b88150ab245d41eb83e5022513760128f4489532d346488b1a892301541594461a506122a217c6e3286510ae9f9902321b90f469fa884b277d0f2e587834716090d465e8835107961cfc3968b5687970d445e88b270e4a2c8a0edc54703b50f161ee84a90bc10bfe22e83d085a32c4c59c87271675078617f873b0e522aea0ccc6e3169503ce1e5903d00fa0e8a015c3e9189d005e00b82d1005619bc0f0819902620e642db863d01e609ac13494450cfe02f40ad89f684d71044135842a81e70784079801703320e62079c01703c20664a2280bd0c8a1424079436586ca1794526872514a10d965258a470e4629121a7d24f2ab90d3642c8510866f0fec21742e98e6e13a20f9c2e903e50bf62df84dc82d3102c0b4419180fa064215fc68d092109b6025908084b71a54808420785fa0afa101c3dd06c907ce17987c283c307cc1cc81e083e7078400b8547047a220415b9555069a409a0f0c1e116d6005a0f0c1f300560b4400b9445078a02dc206820706b6096c384863d04da15b483f866f0b6e4f6c38781e1040619ac30a8581066e179c45c84610c3a123a19bca0b14261cf450a425b8c7a217c2bf8482840f07cc2068017288a0f1405b802b05a218f40da85b7040e1c3c384826d0cd640d412d856d11721bbc835957b0bce187419b85c684b73ef46d38e2904b63e82136c7090c7a16dc20693db002e14eca22802b05a219bc829903504da1aa4a8c426d90aa0d3c3364207802e51141e280b70c7a081c241835a840f07cc206863d1e0e16dc6398017078a151c136909509de17a433d88b9040d13be20683ed09de11c433143378cce197451041f3866e005ca2283c5027e07cc05b863d06b6120c38a86bf20d6288432e85090ccd0cde00b9445078a07cc05b863d0ada0d6a0f9c017288a0f1431e81f3016e414c1ad85090c8a18820f9c6ab002e51141e280b70a8e18f42db85e907d207cc09f85090c8a0cda0f9c5b50a220bbc0f943c5802e511411e863d04120f12339c71506f2188a337c07519bd19b66c38f6f250239b2335c13f045a35e226bc4d7148119a6284864514750b463348f430c7a10242db856505a119a631e85b7002e151c44084090aca3b2c30a82032511199e5178a470e7a2912322c5050c8915ce5a485731695198e1bf870f09e115b62b686630e6e1cf4529466394661cbc51a45c78b8e2914526873f1461171e2e3865d8e821cec51946458a062e0231fd1372b9a278439f8a548c732d345a58721163518865178a450e56292a2f2c73b0e5229522f0d2ad220e0be22e3ca4720e2287a075c0eb0b0916d681a826c8b0b0064a7e45738e362d32241c4830ae61cf43958a548ae729343938a508adb293c526873314610cde5138a2f068a29220f9c1f30d960cdc639905c8a6f00f4a194511a06a523481e450d9c9a14345a7873d163d143639b87350e5e2c72274c71d0e6a2c82273c6f315262a641a28a9486932bb4568834915b1137625586fe89af28fc38d8a4289972d446148b4f0e422c72254c69d23f9120e5188a330e4628da1fcc37f27b655fc19b81f2878f019c1fc8bb884db31cc1368626869f23d46428345069e28621bfc38306fe189a1e2c2a7053e099c05a435399a22a2c72d8a8086a32f4481d8b490e4e2c6a1a6c63f04ca0f1a17fcaaf0e462aca161c7a5219d0abe5928b2d16aa0b0c3978b2a827b04f41578b07069a2c7a157c35306a22bfa09ecad115da0d3c56e4041943e283c1a983471492) (ReplayFast.packedGroup 6 0x370c27781230a06208c3d281a3071e387a0edc45509f618b43198537029e3c642fa821303b6386a29bc45509f618cc2b68f1889f714dc0a790c910323ff42fa91031c3613ec6f44537a19220647fe91030a6d084e10991028adb4a1c7d945379c364a1c6f444558c62147c05980c10a6e4f8485b87bb08aa18347b74537818202cc31885032192206c41190b70f4a14dc651814f18ba15ae7b78e6b11520574803453798ba3c0a28fc631099e167470345118456497a267c055188912f61f686bc8967127464644a5881209941ee8de6862712f41698299094a133c2598fb10a06190c201823f1c3a01542888ed509464b3c18992cc8a23314c7bb8e81044e048c15e8fb509ef1b8c1c781a30a3e0d72259c01709ee12ca132c6410aca102499182290042099433983950c460feca12450786561d8a25ec2d30532129425e84cf09ee3c5c70e8fb10476140c02a84030a0e3b5425187f5259a4b3c3168313801e0c4a283cc5309f7190c0ed44f7804a005c7a18f9c899f0b4c14c8025097a133c7a185ab1ede08bc27b44cf9eee16ac117838b1f6912f625284bd099e005c259ce1b09663eaa267cfad0966387225ec4a5097a12cc70385ab045e0e2c70f44bd826616ac117838b1f5d129605984a5004a12f498e8f9f099e441411581811d9a576c7b744bd8166009425e84cf045616ac27bc38b1f4112f60598503036a51cc27b8fb1047e27ac0228e8102463ddc11384bc89ef3eb424e93a3049e540c3df88451df9133e7cf801728ed12960598025094a009411d84cf05824c747cf44cf816640cc11d802528ee0b047d685ab093a3ddca20822f104a20d2252cf1728e63c3a14cd3710532133c252437da432117c256802109e20df40a644cf804a364c98e8d972ac213dc2678d9889ef00946c986310226367214cd3711b36005c6cc82991a5e16ac27d8d9709ea127427b8c8d103113ee0128d931e86366a27bc0170b1a366214cc0251b26094c14c8d9684a7099c8478067082219042b282530c450a660128d930a06099c847815d093a19042b282990c4513be9b98e1e89b3082410144cf8c86040c6ce44a98a06048c6b28387219a450c40d876b0ec21d9c7fe803900aa432c03790c9049e4772252cd2f00aa095c0508ffd10325582240c2090c82080a23ec6cf07450dd61b883752479116625686c28857176c2eb852107ca43dc1e14419a30e1d9c8b343f181da00b21e7c6f1149d0e3625195ae86df128c24e8eda814b1dec052430b804a3204024840100f20f7c5419429096210cc18586311eae104425b83a280bf13e424e944100be20d42d28c8c80bf05b424e9441106a20fc7fe8815191a1e94953805d014613642d481a100be4ea41b7838c879709242598d2a86e74b9c298434182ca53c217dc77501450ba60128fc68517127427c93ca84e700c4a1942438c4a0dfc82d421987ba15945cc859703f214842b541c787b6553a017c4f7038e1b4c01781030032127410c82250a8a489c42d8d7b185a398210cc103003200bc644806d0a8a0ffc03a85ec838f040c4f1802f003201b464480758b7216ec240402f89ee040c00c802f0df6005c17d854500ea2d144e081c7047a08fc0f182190516524c5658b09038a35ac01884ce84330d44590867b25ae1bbc58486c506822c420e3c0190206151400b82fb00ea00bc37d83ff23da13bc2dd8b6b038e41fca0c41c78a8a2d1483593191612071c6b540838d361a5c2cb402f80da005c688802f240501d62f581e3005e1bec3718b52805f08fc00b8dad002e08f40f1842b1e510066284802f00ea13ec08185450da6006452280bd04e6506203ac10313c600bc03a839713c6168c27d89b729cd00be00c8103002e18cc04186d3004a3d5c2918b691b0200bc1aa40838a8a17ac2db83ff0a46146c121401989f6040c00b854505f614240418b4d0df600641b985ea8107040c284801709f601d417486330033151427d83ff244e2daca5383df10b622e41b2815b20fe0f042dd86c507d600640418219153a363c1958d5e85d3005c08182fb0a8a278c2f582e9072f1514a5383df08fa480434d859686e72914147863886cb185c7ca8d8e85f7348484289e285d30adc1478a4b0e3a292215bc2e919ce2c7a041c54507fe0f04017808307e21db2081c2b702063d6c2838103056e005c2848f650c660d920f0c103056e3d6c0818017056e3d947a493e31af9066601b94c282070adc00b86450a12040c11f81991f4607840e58e8f0872048c099838f0dc620da0f0c7cb1dc607847478045026627ac37180b3098238ac9d6883483c3550497d9230833308fc0f081cb05f60cd43198133071e2c6c0cc8aeb21060f2c1b886c520ee4ed217dcfad1cfa18cc091841910461e94609813283c30784022813313d60e3c05982fb0c662c6c184828509462bd412b8ddc85f73bb49ac8e3483c308fc20182fb066a0e7c0f084a32792391219ad3c91d310bee7d68ed10c66128c4db81e18a3a206c9b941038c8a0adc0f081031f4636a401e93af0ede1db43f687a1204204cc3718e75286610e424d8e8f019e079611684ba820707842848645056e005c19a863302660e3c58d84a906e62e5c3718aad1696056c83e8633155a1bf41c78b1b004a4dcc52283091036208c14a8285093643cc3d28ac915ea24cc35394df0346))) (q (ReplayFast.packedGroup 6 0x368c02a88850b223c7a058cb6b1a6235a42488d868033043c06280b101b200640b783d902ee075c09a8dba85530f6c0bb416f8032462c018847529622c2c7ec401982de00620ebc3d9296205dc6d9401987b205dc00c8db682ef2ee4033807b0802012468a80b32852024c97f83f1115105be8c5876d2042140c205924f00f60b4c1ec94b12806113c0b781771fad05be8c5914310361d9c40a8503006212741aa90fd289a134c0b7871d0c6e1aba06cc0b1021e0314281802501b2369405992231f8a0ad47c040d98162043c06280250a060b4c06c8fc5004a106a06cc02509b601ec06c8fc1081e462c3b6902102ef190c1ef807502ed03668c5876d20420aa48fd40b1821e0314459810f018a036425483fd004a0b4c05882670c820b3c0eb8d571b4e5314810881f257902c601282670822190416781d71b420604a6480b1002a13bc25b8445087e189c8ce862487fb0b4c01282670c820b3c0eb8da7026b1b7c31a83fc81b3043c06284a9159a140c0188475004a0b4c06c918b0eda408477084cd026913be16783df0042005495184b70786189c384917681b303640c08fc281b3099c32082cf00fe10440588507004203647e1815b17e912a64598017004a33cc16981d7004a005c9b88da2882713d46c440c5818a043a00cc64316d2005490c8db3003236ea1e7c135003204ca14cc4f5292a2654a7240c5818a0b4c05a8299079e104c9b88055004a2ea46d28db707fe4eac6a68123260e296c6af8db3085701d46034413802e140c02a8025082600c42548a1d23161d9c94e93b71ffa05740b0862d2196093c167838b1d123b7427d8fbe8827005c012838b1b450f3e01283ad079e34e471b918b0ed61e249d583d91b9a495c0918df3295210cc2458e10879f009420983ac8533031405a829909de00941e78da5083700c423a8fc8879f4dc41e7437d880e0df21e7c41b1a9a0f6c02a885b1b7618d41e78cc30ade472c6d9441b87b60154019812314b636cc90c80151b76140c36f8635257a206c20d90f3216e089421544ef853201540628025016a0b4c27784130a06280427b8031143a462c3b3929d08ea4edc7fe815d0c5a432c12782cf1dc2141e7468fc309f7013442d840d247a12dc81a862a89ef00943208da7079f170c36f8635079d13be01280330716140c25481230c8213bc95e8da689df015440c881d10463ff43b087a5014201bc0d1824f0a2d109e0fc83870685106e02a8819103a208c7fe87610f4a028403781a3049e174a14cc0c505a60a64251841b1a7200c4213441b85a6031414c84a3004a104c69885030062106a228c50722b1109e28194330dbe38ea20dd4330dbe38a2209c2d3071710241ec8de70c821594213839504510a660128299071634e46e68e270a06462c026876d20420f6c2098df3046e384437395e515f62fa2209d2f50b1638421c5c02507164dc4698438b86c2349c8c5914310364af46f14299853234e4866914310364af471d429981b2009405a82991bb2054c281812313f627742398412853300941b08d31219a450c40d8a2c818b0b4c062829907164d6c01283ad08a238dc9d58dcc87174c142778c7d2a16005c7198e2517ba106a14cc0c514020e2c28180251c4e0a6470844ef804a389c281803302460f64a14843326ce4bec954438b89de1004012838b25b23712277c2d3071631f4a858e23179e2e121c5c2d30715106e1ec94291fd6100403c91cb031e30221c5c40900920f6c32085651bce08a425b8394818b100416980c507160094252841b09de39249818ede89df009420080171dba4c0c723441b80aa0094024812314b613bc20d8ede89df13bc5b48eee89df005c7a18eea894b378400b8dde87170e2c01284a5075a01542778fc518a63a2a277c401002e33cc744850f0866112c221930f07523efa252c04908020d845b4855e88ab38dc6298dcc88a3100400b93031b950e2e1c585032a16048c1d680550c52106c9138fc48837005c6798b851f7d0eb671380171c490e2e02484010a06048c1b08b690a3614547988227057a13dc7ed42dd85ba5792189c4ad0759031618980c486c33d0c25243138a060ad61ef859a85330f642cd40c58b562214062822b071604d20edc4a30b62180c1138755272e1f62087c3130532043c15a81da862f102c033846308be125a15ac0c10166025c18b84a3056a3e7428a88a90b620cac0ae90b9119a481c8d443179d7e07247694097847e100c4f58097008a055215ac5030b4a18c490b94f11036057487988a9298a3e820edc2990626043c0ed82b500aa0c5c96792cd0eea003c20d431785663afa15acdd71c0e128c1848e1e83b7147c28182b500aa076c96784a302c21fd4966877508a20684182819d0c66003c87981271f0e4d9c26083610b5e19c41a286e8856b386c6eb8de91c0e128c8c9883509821b4c44041db9dae18cc5b7410f88aa076c06080b3056a08fc81989eb0396005482183170b6213bc7b7810f1cf113be0d38503274622a4127815d09de401c2b58e7d044e127446191b889df1e8440f934c862f02cc4f58015208640cc0628f13093a0c2478c42b59f3a019c9d188a90b62410c127815d1f56127415a8e7f008a053c30d8091117606943ac42b582460c5c0d841db89f618cc0ed84ef00aa0ad227dcb6f09df115470d8e0718a6) (q (ReplayFast.packedGroup 6 0x32c09a80b5016234dc1ee86430bba28f2058c0b5016256020b7c3dd2a9902c609a80b502de131c1ee8643147a18cc9ad934f02ba02c20b7d35b269e043c6ae4143847a08242ea9218827b057408e9406826b000409a813d0336009402b8da4827b066c01b839f004a36945c38b8b1a6218c49c494c32762206ca7985cd216e29ca09ac001026a015c0cd85ab00ce0e7c90c8db329ca525209ac001033604d409e8d392b222e9c5d181b5006e073c20b413d800200dc09a86312712530c40d881d0a4242dc3b083dd027a535c90c80b50cd104f631885a5044a1e1c61885d6826b00040cd8135004a3694a7d8d68826b000409a819b006e015c6b8852d218654f209ac001033604d45d18ba71a7207746b84135806e0e7ca7d85a50c624e246948b6d16e2530c9d8881b0b9a42dc36c40d98d56161a03ac049080210241ec80d91fd6379c03a4133a37a0392089c0251b450406873812308c102deadf81008003000405b81130266137409a8025002e0b4c640813d170a3acc7aa8f53193216ac1a0413d802e3d5464082d306162e147a94135804a005c09a8d78826702dc00084dd000202dc09980251eae009428192271eaa18c490b881b21e642dc150813e826700946bc81331ead044e05b80010226137409e8017004a32041698b85004a3d547a98c99289a206c1ef8885216e3fac77b852116c504f608980b7000200946fd8f5700aa489c7aa88850a223bda089c001016e00946bc8113004a005c09acf55006211da089c0251bf63d5c87d8d7881e3128c1178450816f02dc76580f0816f03c405b8001263a3d347a4835b26e618cc08940f1816e00046fc8055026a005c7a18f4b01e23d2209ac0b7000237e47a68135027a05749a7413d9e9a0df47588367193904d66fc80551e9238fc66141338062132205bc001016e22cc205924f00f60b4c1ed8bb9280652c4281813d026610040248feb28522a0c2b8856f08d20fac1ad835f026904f61ed940308ba2ee42b1840b249e01ec29194a901ee02f4222926524aa0c5a09ac7070ae504ce05e81c681ef0ffc2dd9201077902de00080b681e7280475d40b781e602dc20080bb205e146c12240f38a4602de05b9371002e34ac6bf805507e603c664c8cc2816f02dc0798133006202043b6902101ee03c46e9850329564d9a099cd2b1aa6015450093071afe4eac69f410f82ba0df207bc0f722b902de9b880b681e32da400a888707fe146c7b292391df502de6958d810a0602dc0788d7f24ba485a078cb7b05a60ffc078842b1af903ce27a80f30062043c07b93b6821f03cc24e84f523161db481094ab097d03ce6958d5302ea4fd43ba8ffd0f262064857944d1a7e4eac07b40f184e234ac6c0910304ae16c43ba88c72331027e8a187932a2a020203ac5410aaa051a015c3890841006637383208003043c00c800100560aa4087801900560004169807481331b3423e407580ae102c033924f07b252c45dc9403089e118c04c80f102ba01d428a80f30ad2027c099918b0ece2c2c7fd8e97215e3baa099cd5d1a9631f46d8409f82b601ec0bf91510d5604cc2a4854d05aa4bfc125809f028603141dd802c82674d2475740f3903620648a188152316104c6d8407587b22ee4205924f00f60ffc2b194a900ea190c8ff83eb13c503c60ad83d92806118c5dc840b00ce493c4548611211e5594131828504f607d490185150d5616b4757854905aa027c192924908e6140c09e409987b22ee422393ab0a2a019c97a92ff03220262062c33b0d9a03ca04fc6f106a502669b8934d2bb23572015c0010056026404f863107b23fac29085032192303c40d90f3216e156c8f5822b0ba1027e200851b07b250a42198feb0a42100429185790a2a03146f840998056000416983db285210cc7f585390a4210040788055009201e45ae8133080e117c04f8de702aa2a0c68b809909561b1c1128c6b09d504ce31885032192330c40d813321e6579204fc5c30bea101c22f837d095a301c0ae85c10d8e027c2758ffd09e627b2078c0550092100403c85f507b6148c28d8feb285214542a4843316ba0b54281930f01e2101c44391cb08be15c409a8de71a2e15d40aa8a8307f61b1c1be84eb02ba060c23f809f255a1de419287a128d504d6024840100f246dc04c828f051a0a4c8868a8307d6345c36684e681e30acc796402b800200ac018901f000200ac09a918b2286206c9b980b507b203c471c4135800243ec015c0b5005634b409a81c91a6d04d669683d925ba495c0ad8d251a52048c662402b899e015405a85f5005656241ec80f18d66056c4fc402b80561acc321839a81b30f642f840b19ac20df46da402b8fea43246618d5d103236c47fe92b706f900061698001005618c402b87f7080208942818c0f01e2225a015c0c100560f7c28180b11a2a02cc9118b5d1fd650a478f85151d12148421980c582460af419882b08163368c6c386b3294e2dac6a2815b088a35a409182bd05aa296423f8a96805700ac03f80568057140c8c5876d204200c49db862d004a01fc05894a70a8a2dac219836d0516509c262849b0da6278c0159201072e438c67540b18062061417440018162000431890c9103642dc87980250a06133c69882a11c1100060588001046200943c38e2881634dc401280c5244e02c2062c0251c4a) (ReplayFast.packedGroup 6 0x1ee472c4185804a4f247454175873e0d2ca7d93c91c7904f601280b303920614651823b02aa04f40d7817500ce3b7a0d7c1af0a0603c62d580f0827b00941cf834b027a493c61a41c9881e0094429818116fa12b445480af206a49240ea84f1279211bc23884d71d19071e1758eac830b061401281af14f24c7479041afa63a3e020c2c39f069653ec0e48ea0827b00dc318938903322074290876129b2535c9a1410f821e0004169813d030a00942fa83ad002e06bc7a18e32835f005c01285f5075a1594320840917ba0e7ca4a881b233208a42d18394830b04f40878001030a0e7c0d78d91279237220d7cf43004a4f246e24185827a043c03e800105a600941cf8185035e364471141af830a19040d784d91bde0f742d58509053106be01b81b50a5a430c0f44185804a00dc2068f430a0606146f580d1035e1ff440e8a2c835f16ac29d820904762f3c320804507660ed421985211c12076492c81af01e20b2c6ec911307f24b0c2984185804a29e4704413d821e005c03e800105a604f40c281c7039f00949e48e88830b01540128017030a071c6668fbe830b009400b8177038e4d6c76e413d8002043c03e8185027a06d40e782d30901073e012803727924d345fc8bfd039d04f6012813d27922fcc72841c78aca102432083dd0432379c17f86a92a7608a20c2c03700aa00941698641030a06d410481c704064d346668ce919ca073a0e3c1b5006e00940bb8f4326b64d346198c2f039d061602a8025030a04f45f983f6827b00dc1698bf326b60d8409e4185804a05dc7a1935b17e63a920bbc03726ee0574a03913b023a1dd479d8530821f01f40008037021e05dc0c28e3509ea127486194950a42206c3fd91c11b9a071c71b8403047e314c0c884a4830b06140eb934d103620643fd91c11a3637220ebc23f080600dc629934d103620643fd83b50c8a14840c881dc830b0e7c0c281d71b9236446e541d783ae13f401b839f069618c49c493b1103643cc0f08ddd288237520f0d38910461e9440e876110361fec2198819029e04d42988bc90d6e04741f684b5114a46320eecd1b1bb9075e9a6881909fa0e7ca7d85a5232a37ba0c2c037087247049d887fd0c622074a4a8e3282ef00940bb8e27030a38dc9e4845503ae12920c8c39f082a064440d41d79c2201e42018407020e08fc1ee81431be60cfc1138ad6830b140c5f98df3047608240c241c7a1e645647084185804a389c01b8415103648643fd9269224505de0bb8185006e00941d7864327924d346e2959b103620741ee801500a61fec3b08dcf13d601cc1da8633061a050c0e1833c830b05dc0228c53030a27aa0c8d0f3094622ac7c34185847e100c012839f030a08242a385132246168c0c8935326990616321823f080600dc012839f269a206c3fd83b50a4217b42d18f871ba237646ea83dd044e378c319830c82ef06140bb823b0412071c31893c91b95071e01b80252762066421c85212246566a0bbd3c902ed061601b8025030a08ec10481c71c4a48649a6832f2245071e104823b008a00dc012839f069618c49c48199103a14843b094d729b206bc0c884ad26ee1af40be81830de9064690c8dd8830b00949a6881b103a1fec3b081851c4a486402981351bbe145425183091c710616012839f069653ec6f58dd12432014c09a41779b7a53ec6e5410f80fa0004087821300aa4f249ad934d199a3bb440d881d09ca3a6209ac0452519043e0008213004a04d49e4935b269e3a2c0878e48826b000403e8135042605dc321823f08062f7c2638037004a0e7c629850326b64d3c9a681671dbe311c40d881d08be0f743fd851d07660ed425081cf0bfe2b84293825a82ef4f249ad934f1d36326c777413d9836307c0e7934c826b2fcc09a823b022600dc012820927160ed48e0813d0a4256b4745413d841208ec01b83b3076a10cc2909123140205d49bb813d0a6105d690c8ede826b044c9e48a01269e396464d8eac822700dc1cf85a50c624e24a7993b10332526c40d8821097242dc43b95852ada1732058c055173d01f69b8800100fa02c40898ecb004a005c6d0849d292a206ca9c8da28227009400b82531b46094c0128da70c6a4af440d90b718ba361a058c07d000202c4000807d002e04d47a18112826b009401b8f431a622e2c5c3934d10361fec3e081ce8163009401b82d3016234c45c58b871b420336a4a80db039d02c62b284090c820e7c1b083dd05fe379c11483950a06168c88984150d52206c10c85ee80fb4dc403e813500020b4c05880cd075e190c0ba81e11b7505d6012931d1b4903360128037073e05d45c693c9269a351440d8819103a208c3fd87610f4a0ed42908185081e03340bb823d0412012ca6b85b129b206bc7c38a6f1aad061668d8da082ef1f9c6d385b10fb63e1c24d8d57019e361c1b684ba82eb190c1d7931d0a06078420a88191a3636d2058c0251b4636dc9a6881900ce486468d8db080fb000406580b117be009409a8001006e34e46d28db700aa05d46b8823d016a14cc28193c9269a4d6c9a78ccd07660ed4a0b8d4d103a357c0ae8db30866148408e804b0ec201f406784ad08ca48f4203845f29ae556c660905109e105d60128da5174e036c6d98dbb0a024d5c0ae837d26b2357a058c0010162032c0128d3116de18cc6d340b18002))))) (q (q (q (ReplayFast.packedGroup 6 0xf3e0008cfe8797000467d43c7800230021dec0011a050eee0008d58875f00046d743ad800234621cdc0011a210e5e0008d00872b00045eb438980023c9a1b7c0011f710db60008fca86cf00047e9436180023a421afc0011eb90d560008f46869700047af43438002321a1a0c00119050cfe0008c88867b00046d4433580023f3a198c00119910cbe0008fa4864300047cc430d80023e8a185c0011f510c260008e1685ff000473d42eb8002332a174c00118050b660008e8e8587000474942b58002351a159c0011d290ac60008c04854300045ff429b8002398214cc0011f4d0a360008fcc851700047ea428580023d6a13dc0011d9d09760008e4284a700046ed424580023b92120c0011dcd08a60008ea68443000461c421980023b8a109c0011dd108460008ed88407000475a41f580023eea0f8c0011f6d07a60008e8483c3000478d41dd8002367a0ebc0011ea1073e0008ce2839300047de41c780023c420d7c0011e4906a60008ef88333000479541918002394a0c6c0011ad506160008f2882f300046ca4177800235ea0bac001172905c60008dc682df00047174137800238aa089c0011bd904460008bd2821f00046994107800238b2082c0011c6103ce0008dfc804b218c01240e982c2067206dc15313b903360c088a8816f19048c440b1a9722002004c32b02c2160c3ba92ab0012001c09b8220811b08bc545407d811a2a2a014cd1b237d009611a8c48800302dc014800100fa31bc12480250a06105440d88190ff63ff48e080b10152398c73b8170816300dc3fd83b5075e09241cf80cd01b6374a054c04500f2053ca42809107da03a2012c249004a041c0c680a902263d0c2da40a9a7923992012c249004a02a405881771bf63d0c70140b1849200940588f4304b9036e879850309464d6c7c385a7053502c62fe80f31ed102a61248025006e0ebc16985f5015205dc9bb8bc11bf60a6c0ba818329f609c496185191bc902a62fa810f26b6061203ec0b7005200040588503082a206c3fd91c100fa02ec81980a901b605c2054c001005202dc058850300fa314c082813e80fb005c20a881b0ff6470440c807d1cc6346c2da407d806e005c20a881b0ff60ecc219881d0ec220642018025008a04fc08281cb0a62053c0679127026a5214120860900a602a4827861b0ca24bfc08883d700f9041600b841510362064082816f1d6d041687984a319621302058c017016e00a400081050b6a05e405d9033031a48bc0588e4a831b4f246df4179a63a041e01293c91cbd041600b80b70052000409f810518a6192c083935b1d7602c474f41079c06374c0ed8de4820b04144298025263a3aca082c13f00f2100c2078107002e0b4c0828179192e3bfc28180d1048214fc0c841798f5604fa082c02503b6418a066c105006e3adc6118c270199041602a81791916323c0828f62830b3ae40898eba82eb09241d7810f1c060a6cabe853081b7398c5f88bed01b6392a0b8cdff042236fa0b7cd1b1d75043e12483af073e0a6c2fe834b1ba504161ad863502e24af205bc029000202dc9b88d7d0796525400b88191a36360205bc029004a02f400093711af202dc1248d7f1a56044c7a18d80816f00a400b8d81269a20647fe80b7220634aa05bc017004a35e420393c1209501f67ab8d1b1ea5010610494e2805301f40878001006e0e7c1698025016e00a400b910528ea384c6768cf102ba014c0208fbf09ea1274a4a881b103220743fd853d0fb620543b083b30b6613549f58437086a204c082883108ad01067098063002a0084882802528ea005c67980b3015a099c01b81870302140c0e78edd09464eec21992c301f633bc2e28342805302dc012807d021e02cc00082d302ea00a49e4934d103201044f58045030a346c7434041804a06347e2402982ea00a411f80b311524e8c12f806708161384927816f02f6010416c416f80ce102c09ec4e1027a22a2014c175033200a40b7419982ea102c0598079008a0664651814f023100a69e4934d00523a5a0ccc0b30816019c9278079008a07540eb82d8831b009464f8fbe827b063417183c4808304f432183110c8a142402083ce82eb0094059931d0392025c28a8fc50f563b720b7d3c91d3504f632185c8816f01f4087800105a602dc02c94750a0605bc709806300a644140ae80b30822099c32082cf02ea05fc7f082a5070e04f20bac641004a00dc1cf818d1d8e0dfc15285a303f201cc309875f0a5a466478e416f9c26018c882815d0166061c1338641059e3f8415283870a0604f616181a0816f000403e810f027a02cc03c8175008e0e4c651823b07d202dc0cc814f030a0cd427a816e8333009408c8fc11dbe10b47c0411980ce22a418b849707a60f5c0f88424816f00dc012839f069618c49c481992762206c40e8521087243cc3b094d72056093cae08559016e053c56a8e87288239b205bc0ab004a125c2818119016e0dbc8ac8ec082eb000403e810f027a009405982d30352136c0ba81c700ce102c9d182d9049e06bc0ebc40b00ce01140a780cf0c12186c97f83c6838f00947e08f210a5a1a8a0bac02500f20ebc0ba81c7008a07547e08f2107223e020eac067081622a424b8119083a10920d4d4fb0c624e240d485d0827b01f4087800105a604f20bac175030a4e8c12781afa792) (ReplayFast.packedGroup 6 0xc340948e770c0a1dd2000c07d007e000400b80551b1a3d0c1b64001807e3d0c000809b00fa01fc05a8013831604fc0094001807e0f7400b807d00fe000401f84050812379c1ea8135095a117c60391cb285e186400a806909e2060c17380d1019e0ea417c92c3059104d603e803f03c604d401e80870ece3ff473b8284826b10246f382e704c904a600b832e807f005c01f4109825204ac9618261234500fe01f8355021200fc03e807f013602e40008405026a093454483bd873204c45054135807a03441de83f7195e04d423e43bd81a21ec419f81d7026a106a084c03f00fa0d541ad81e3021211241b64109846201546388284807f0ef403e8001007e0cbc0e38321046e4e6403081090ede1d9c3b680cf0fda3ff43d092a7061a12b418584bb03c50ef6169807d00fe000423d80d1007e0cbc1758231077a042201fc03f00f911ee03e803f065e0c34190816d04624262061c433184901f600b80c3000205e423d832f00fa1414185447b865e0c3410bc5ab01ff12cc41a944103c5030e00b80ff0186085c1af847b000201140a780cf26ee05741b58f4303ad120609884e4811302240d4447b9e86075c20dc20306b62fbc98694c4877b101409ac1350751030e07f8001042e106c2438245094605841de83f7006e015417380d1081a0e7c2fa8f430c820dbc24080c317de32a42ca847b26d211043bb80c907121ae4404852f0d1d121e20d80011e86121c244821081fb03f430484bf24562ad226ac32b045e2a02244cf4302c201540e494c523c220d2243c641006e0b9c068840d0902078c2438ca90f4e4da4290852d0ef207e43d08afd29be11ec0cc4487881a19040f1848105ce03440ae8161196a11ec1148e4109e6065426b447b847614ec10486652af6152a20dc41b00011086961918488374ddc0ae80cf029e01147a1841b06d60dba20dc6411e8612b435e937702ba033c0a7804506d6078c37381c90de214141c78ab1154a22b455b814886d701541b587a6874f2ecc114421781fe000420283d700aa0e7c264817505ce03441d383a90b460f5c1d786df026a13540c641358de2152a07fc01701fe000410b803703c604d41b6841b04321914078441b83c619040a780cf09c229e4290822f035e08ec5e485cb057f0fb494b413583c6015473b87750eee1e4c3fd8761026a0afca988244857f01540f18e770eea43cc3fd87770ec204d43dd879302da2f3420d42178002026c05d8217015204fa10bc0bb0152062c009420b873e46ba07fc055067a0f5c9538775073e549c19e40138a1219145014001802e0004197800105fe000407f80551e860c84983827b095a048c009820b0f3a0c2c28282be841710349e8401380aa3d0c19083a1024600cc279830b0dbe082c0d188370f3e1e743d087e71ffa02840f1822f26822f2c10b80dd00250afe0d1820b871e078a07fc0ff00020bfa07fc00106320c32000c001245e0d82000d22f00020ad404d80cb05350006917829b245e13ac7a181e9081a190424082bf04ba03fc1058f4303d2190415f825d095a103424080370bea4f4426b88630eba1fe409393d90f820ed41d981f90322148429484330a7608ec92c94152546000442a81e32af61b9c1178c5d1e7e1084578420b898e00dc279848908de11ec24382b308621b7c26e820b032208ac436420b8a76082411d80012af6078c1178a6515d22bc4093820a81ff48bc2758641057e03fc12e42bf9e8607a420684a309b620d4a6282b281ff10347a181e90c8212041e38037095a03fc9e884d70ff204743e083b3032210cc29d82be81ff190401b82b30dbe137421980ff0b4613d426a819089eb08ec0f186f1045e2b9207fc40d1e8607a4240927301fe1d743fc84df21421f04218811d0322125429d86a90001137626e83b289df1b7c0e444d7881a428426b875c89d74c9416c839f093a279473b44e583c61bc41cc90e889c31b9c2d5822f2a69137641d932c85a30b0c0f1952d0309029e05382d10e561c8c58a430190b20c041d144db87421f5c2d1927289b3194437544d7a7a20fec93944d584561c12267c65123a9114e22983a289930eec2d58440897f03f43049490821309ec0848320895f0ff4146818503c60e4412044a985b24c1410c44a590ba5282248d0212989122e078827a890316fc2f1407d83c61b9c078822f04f612b422b814f019e162494b807c88af103418940e982c2027c3cf80e8827f058422b4133827e022437382bd0266176223ec36f2542091216ad27505aa1a2ca0c4477a56644ea23ac15d064e1162239d5e5045e350441e446b8a5a4b021dbc83b076d028e7fc80a288d3095c54844419f0e1dd4955411988160462121c2cf0485075603d81d484cb3d0c132403b807631020a3c65b028d0df67a1837c805f131c01741f385c207ca218c4af0861045e2208116828f19540a34279881e09e2232d0d52581118624581e2810f08e40434009801209ea1a2ca6514c60d14530445782da086222ac46b23e911460c89305045110b680b837a885746cc0d4400180021a12212c0010bbd09de00082768843000431d441d80024c6220dc0012891105e0009124882b000468744138002341a1fec0011fa10fe60008c3c87ef000468441e38002078a1f9c001171d0fc60008dac87d700045c943d7800236aa1e9c00119f9)) (q (ReplayFast.packedGroup 6 0x1ddc3bc90f30f761f9c3d084c10936128c1dd8177019e000c1d781e30dc60e3c02e801f0a0a012c1eb86b302f2004c1f88143034612eca6f811d02ba48f41938357057641b42ff818c80d7000c009910307e1017600183af00960f5c35981790866078c73a8c371071007e00183af00960f5c35981790a4200dc00f843300d6078a00fc00300960f5c1d7805d03ba026c05a81e30dc60ebc0f1838f08be101c29080d102ea182c2a3854324320f742558021002a007c8e580fd087a15c40ab8a35092a50341be405d8a42000c02583d70d6605e400983f107e60fac2638547031a010c0f1806b086a4cfc02e406b876e39d202fc4a302c20292025c0030096017c0ee8179088e004c1f88cc7113a063202fc00302f2111c02680d102ea182c04d845f110e4c0c1ec80b500d6472c1e1857122ee15bc24a83af25863cf438684828097000c0ca84a3077605d4305804b03ba117c1be921907ba05740c1806b255a44ec96186ab0eea12541d790f30571012e0018037013602d40ca84a30776127c2e1801307e20fcc1f584c700ba1fec1d987c108660634025805e80bb00dc02a875f0eea201c038805d2006511c1e4812704b23e120cac39f0026000c1f885a50fae20d4534879b0ef61d947f983bb227605741be81e303ba45640ca90a0841f08d4ab841e7844a087a044c1e301121b9c15e85d910ce1e243d48be68287000c11e837b031900f68cf86ab1d5d000e87d80030002004c1f18415048e131c9d787670ed63ff44028761007a07d43d383c92142455ca23805d286e52b4a15812703ce4ae201ec247002601540018001275e050c1fe921900421db43d0876f0fda078c11c803d04a1050e0098247000600049d7876f0eaa1d9c7fd8143030a4864010876d0f421fb40f18233041e094613082408313004c1a541438026050c1a54003a836004c1288241058606240fa93ab07fa000c14542518026091ca0d82c3095a078c067918b0eda1e843b787ed045a0942130c4ad04a312ec145403d807a4a7a052c257014a173a061c0c301f5091e0188247246e0202123c0130062015449d828c8443127c250880e842f141426541e58c5e45d20d0c15d06f9064e1ef83f507de2a0c1df86c72a55063e21f908a8003000414c418b87fa03041b740e987fa09141c484a30656444430140db87ae015c1f84087810e408c26640c987e203040ee40c7851a03040f840b9845a089c0c6409f817a036a04ec40f04dd0136026804502f1021603b87bb2666038a036c709007301b41ef864122ee00e433b8eae807301b43208fe122ee57ba00cc5ab0c91004e042801706be004c03f8085013602e400b800123161db4810835b265a10cc03f8231198e091c1de40138026000400c809d1e86073c3378b8480330064000803900920f7c04f403980c20e8400c8038813f00045ae8061018e027c1e393070441031e1fc93070561027e00080791a9e004a04ec08502ed024e2569506810b021404980010026005c0c58413048a05840c4809f021a0dbc3ba879f06c20f6444391cb009a111c0298559078602748c585210ede1d9c3b6836704a20e947fd90210a0a55cca2e93c501d2068406480c70dba0c1c199418b8126021403f800100da026c05a818b27a605841c5821083170004030818923161dbc3b3876d10d63ff48109003049e084c28286df226a0f940c5825d0462108a0c5d18b0ed61d84018812300de109c6b240038946141436f9135286620d40018ffb2ae5021604980010026005c25681e3032602141b7918b110e1dbc3b680210fda1e840f28366810b004c0f1809300fe08e4042876f0eda1fb43d0818f075a064c000806d0315064e049807f0026078c00b819323164f4c3b7815d0fda11641938367071e1b8c116835883270184049807f0026078c11c86e7010a42643b7876b02ba1fb43b08459064e0d640c9803100e1063e9a0847529bd062e13281c881270004009840d002e00640c580790802063c0f192d90802012403c81550126431c5e4828f05aa0c04273839d2289062e00c800100da062c1c581dc831701841d08039802e13241eb401980260064000840108ae12b4206818b05624394871815d09e600e20c5c00100eb01b45c24019802e0004009809b016a0064026844700bf0f5c0f186e7019e0ebc378838f146a0dd49ff887a8033026c05a801700320f5a01cc12308ed004e02f807f013602d4009807507a6005c1b6839700be000401c80cf23161dbc3f6818b02ba078c373823910b614e42a485212afe383c193819706b1062e9e9805e828f0e848c3403980ea00e416c401982b600640f140398136017c0918055007202043b5876100de07e43b38ffd00fe02d4865824f050a190415283870c8a359203aca1d00bf000402f92c9067a005c10b83d680bf04d4000818b07b250a4219805f095239dc3ba90f309f20c649b3825c80bf00040c583d928521114200801703c6017c16c836d07a61b9c03a814705aa06bc1ce8235057a2b4c5118fe51531062e00b81e300be0b6400b836d0dce048c0f88001009210040c5843304c206bc11a82bd05ba03943c687850fda3ff41ae81970f4d0986442800083174c04000405f863205641b082e90542017a09ac2b506320cf203ece05041501a6118918709d900fe0ae836a800300fc7a1807d0002) (q (ReplayFast.packedGroup 6 0x16940018005003e03fc19e40078b4a0792002c00b00020014003803e800b00340058005007e01540048001110a1444228400d800a0034917827a801b002c26380050012000412e800700e1002e00280090002002c16c825d09f20f44159400b800a04fc00590af06320862005c00104ae028a002c00500de0002002c00903c6001416c8159056500160f1803f0dce00042d280050012004400982ff04ae08bc10a8037001a06443dd9535008e08ec0054013807e00140f18001002601549178511038d004e0008257007e0044023823b001a08bc37385a5216e1eec2ec800ba66a1484020400580020f7c002400983c6002402280110002002c2d286e700aa004c12b822f0a2202841d387750476479c85b87bb14fa176499a828122f9004e004800b008a033c02a80010b4a01ac3738011002608bc28881af04762f2415f8a8a80270b4c03c80010026026c5fa84ad030605f40a292970676195401584688017012c01f836d09f205b473b84770eea0474879837300150026025814f0012002e1228161065601541824009800216c412b814f045e1b9c02a80a10eea42dc3dd85d9266a14840d2800b25920022005c0010dce053c0088079042a0e9c11d820922460eaa003c0070016010c003404b802208fc0f181cb00aa000412b842d00aa170c00082570b6202843ba8793114208a401f8535043201f413d4011800216c404d84250022011402580cf029e018414284ad029602ec006832701221eec0f340618022026c02584c7017602a2025c0010b62026c212804b0405001e25185a5088229a4003879b2ae5004614d801100c101c601f82d880c3026c05d8061036a0a6c0f1835f2a5a3e0c1aa406ba88212cc41a406183c60d7c00085a5053606a404d803302461094117800d010a10e4442835480bb16c4105404b80e2002c021c00f259900462e1804b06320a12000c0130696004c00883fd00020a3402e824100060fc411f81cb00c100462d58013000203fc14640018026010c00183f1007e0004008404380260d2c009805d0482010c146806b058601cc0098003110a0fc2039d325053101ae009800307e208ec256804700f20e6c7ba9377019e053c65c815d02fa431c14c836b03ea187c21040438026010a030c3190585017ea62828a80bb004c052404383c605641454001803e010c96480008087004c0c2803f0b56010c120807303c5010e01f8013030a08ac0d380430a5a007c256805d0d7a449c19382bb299a4eca02ec03f0026061411581a7095a007c219805d088e1af414c83270162382a02ec03f003e004600982c3030a078c16886e705da30340004005800a00363ba9102800b095c01f85a5003e1eec00284ad0d7a0c9c02e821e800b00fc02e803f000a42dcadd82b2800b007c01f90b704ae1eeca81805f00ee16940f186e718ba08bc2ec862f266a087ca638521000a003400881a5035606b41968329238a127c0cc804700c20aec0ef823b00d610e41aa406181ce038421c843b023e0494198900c80bf16947f5852100ba30fc2ec405d845e078a01fc01f0026012c1fe82570b6201741b7806100be091401f8e6f065e1dd45ae942906c210cc035c033024601aa02fc01300be0ff2030c04b00ba0dbc03083a100260ff42d8801f07be0cbc01f844104890176025801307fa095c02a80a10ef21e842d8805d06fa05741b394df03c5017602a8245259a003c038403fa3b60d840229377019e053c01f404b809601740c4835504ae015405087750f761ddc04d801304e202ec463801f206616c42018f87012a02d42ff91b2816b08a40f08c5323b6064204ad219002a0254112842a80bb012c009805d0532004c00f823f245e0b0c0e58241014b078c0b0832b28ba3fec3ce94df051501ce0d3822706565154a2e407182c23e1c17d405d84ae007c11f804b00aa02843ba879300e2072c02e827b04ee517202ec5b104ae01540508775003e08fc0e587bb03c60dec06887770ec21fec009805d05a6100c1cf8037088208a41da80730a4207e40ec82cb24f2144a038c25700aa02843ba87fb009601bc17f80370766012c03782ff073e16c402a844104ba095c05087750fb600dc3bb87610ff61eec009801f00ba08fc2018433086e12d48458071024e0ed403981f90a420b4c321938724ee17ac10e957b03860642038d0a108ee06840f4406f84ae015422a406b8f7601dc07280e3010a0034111834703c5017611f809b05ee0b9417882f50c9a195c1758275073e015422083f903960ac4096844d024610e4533404ba44e007e001804b02f2007c00983f107e60fac26380550066048c98383bb00d607741d0805d0866529c66383d7031a029405a806f03f607f405f815d02d6059c03887dd01c220cc3c68785285621ac7fe88050e960f3405081b703764a6a05fc7a708ee1dd425a81d0816b1d7c3ae80771ffa0a5c89d815d00e102961d0803300aa0374052806f0ebe07443a684b9096a06fc0de887c814b16940e281c103721d2c3ab8863202629a202ec003003e048c02e800300260fc400f806b03ba015498383bb024600cc03880e326521e12038c4ad017e00340a6832704ae16c45fd8e6e80d7000c00f8055260e0eec091837d00bb057423b8505075d012e00f804b0ebe47d2025d1d9003f000c15a83af0a0a078c371806b0eea) (ReplayFast.packedGroup 6 0x6203bc03100f101ae42090a88003000403e402b8062127405d40018a0a01ac00b81e30de20e3c03b80870002028c06580908003078c1c7806b002e1bc404286df010e028c09180a500022f2c15e8097047629948498ade800301ac00b8085012a00043f6883d265a228c0158b850135029600b822f0109021e0f1850500d6005c04286df015202448c58031286608e4043876f0eda126c05287ed0f42033c25d40a983c60e3c282806b002e021436f804501520294067814f15622a9428484ad06ea1af49ff846701e902a6035801701e20212050c6e50a561762035c0a100d60244054918b01221dbc435904900f902a6042806b012200c4040876b0f1202c40548b6b07be4b74a538097014610cc091846080d701ac05040fd84020a9a077c0c502fe0de405740ed8b8614d42a98303212208f402582830866048c2fb40e7858a03bc26840e583ae080c14d83a12b4d038e277836e81c30dc406240dd830e4e9a066c12b2a3d032e0918d64809f1534027920c816b13e406340b1819601da046c32b016900de0f1808d002200dc10184a3002e0d2c1ad86e30a0a13a2008c011244e0234201840f0626004a008c1e30162489c026801706960a1465880108163489c201823f0396004a046c06b002e0282035c07700d6021404681ef012d02360358085011a314c05281db03c502360358085047e100c04a80012406004a035c06b012e01dc10480b100d6025c03b81e30dce02340a78bb3014902360f1823b17920fb404681e30b8655ec13f86bd09aa0292058c06b012e22140519325015101ae05880a300d602a4621880110d611ac03e40b183c6169403580a90dce083c43387a9046a007c21988630a5a00d40d39193039a473c052406b87be50a4219806b001a01f2007d441106a20e400787892ba5003e007953281170554651407b88fe11b48554079a3ee47ea037d24f039d004e0268013264a028a030c64300f1004e026801300c24c9403d82d9263a01bc0f4407b893a13e42d8839f07ce211414d80c101663bf40f4406180c20a6c026928102ed018602680130116170c2fa807b056a012c8c58767263a0182045c24900ae4c941b04013809a01ec00980a280f74c9402640138586005c1b0824903360ad4214801314f2078a037c0c105350136037804d038e02c40bc80470532022c21980a900f6078c1aa8ca3072602cc060840301c20c8419780ed00ce4e8c0169219049e069418684f908e501be02681c7178a02a4037805903c604a41178129002e1202037c12903c608bc045843301c605e2026c08b086602a40f18355009a0af409180dd01ca05e43c2878901663fec41c80e102ba42bc13d80cd23f60c32026c1e306aa02a417f80e702f2013405989eb01c20cbc11381a702ba01bc9d987bf0f2e40848d4944104f60334186406f864e01bc13b40e783c6022c219823301c7439c3b690211cea0c2a06ec2330201022e1aa81e3016205e406e80e7016205e40f180e305fe022c18680fd047e08ec19781c7057a1b9c285838f061503f6058817901ba03840ae80a901c60bfc0f1812301160c341758bc501fa09ec0bf817b09f203fc40b8105038e40cc100832f0b56510486b883f0c5a1e940cf82a6820b078c0da82bd020a297c8cb82cd06220d12082ce690a122b4207fc1e305fe02a46518a57038e51fcad840fd816205e406e80e102ba038c0f1812f0656055453b40f389f24c6c0b28c6281c70d54058804d01160c340bc82eb178a02a406e80e113d6078c19785ab29ee13e4190848b0816019c0a780cf02f618248bc408b8116038c14c408b81160bac5e280a906aa037460e40e381524c74071835481cf08bc113832f2066071a070c0a9220a22a407040e381820c82066c0a90302033488280e18642030414c408b81c6038417f80b102f202a41aa80dd0476078cac981c728fe04b415e89f305be022c81e82771431038e11280a9081e02c40bc885304f60d5411f80dd04760cbc0f18277038e0c7c0d384a30dce122c3f293b321ea1efc0cb910e81c30bfc09180a9081e02c40bc807b06aa03744ee808f01160c0413b89e6811712b40c0840f00f6023c045841f0745037605480b3016205e205ac5ab18ba128c3c740b186aa01fc05480b500ae02c205fc00f07c204e205dc081117649aa058c0b1065d02d614c81290176439c3b6902103c602d4a20830c817708c409440b581620cbc1aa807f0152015c14c8231006202043b787ed04ce0c2c05a827b29920c9c9a081e2816b02c4197830b00620204248876c81630d5400b80a90532030419080a900ce190c18592190205000600083948153000418440a58002094a051c00102e10286000816e8137000409b40978002044a04ac00102210246000810e810b0004083407d8002041203cc103066901de00080f280e71bec27f87ac80e316ac0d381ea80df12f4a42406b800214842968feb061101861618d1b05b1017612080c104210156250825a80970d840f4801701820b0a021c05703e9010602b828c807f02cc651814f092d00de0598096805700040b884390611007e29690311c15004e14d8647032100461cf95e0801b1194996400b800a21c2004c8b10e8500164e090851379000e251931329890006001800500120f5c00f833d000204d473b86b30ef601740bc40098002)))) (q (q (ReplayFast.packedGroup 6 0xdc8c5876f0fda002c06080070515002e0008005263a462c3b787ed006e0724003c0010302078c22c838f045a1b8c96240058a12001c00280110c86002c017828b075e01dc8c584330ece529c68d804c8023000400280070c8a010406d849d0022078a00cc097000100460188661085e0d9a002c001000e0014322850905a6104400b82670c820b3c05783370022188c313856707de008c16f831100321bc40f180c527f62dfa014c36703360eba011c00105a6454417c837129aa052200cc2df06221bc40f180c50692107411783d68023000445c82d304ce19041678411015e005c81c871506ee0aac0148fe102820c4420281e300120a3c1a480b90a9a0762004c00104ce19041678c1d0046092a003c0011172001416980110166001c20882670c820b3c70982c1015a02bc0e9833700421bc42e281e300121c540a0808f0295002600084110c8a142431383ef01c22dfa003c00101660044002850905a63244003809d0012102c0338ad507ba500c23182a9115207cc0e991790ac600f418d831d022e196424c803f05b5002600080110c8a1424063809b093a002400c828b03ea0e848c388351145006600080c10c5e0722004c001018e2d3400c86fb01820722003c001016600441c386450c5a0a1c14880ff27461fdc00c804d01820e7c0e480e317861bec4588746800b00043228509000e00243208643008601140638001003203040e480e30df60014af04045800222e405982d30816019c9278ad507ba500c231845d055245e42bd857709320c94345844d008a039a021c00100121904321804101b6001c284804300ee2b541ee843318d9010e00080410086030400c40098002001c322850905a6027400483cb079e0cd4034833d0062462c3b787670eda21ac40290210016005c133826506da07c436f9135265a016c0cd83e50866013466383df035e08c434884990bb202847fa844f0196149411083cd094a2bda005c001066a0b4c063804115aa0f74a018463020615a42a2800b010501a60008335002202cc1b68069012a0a32034c00101660b4c2088267220a02bc07a400980020274003850905a600247658ad507ba500c23185630ad2002c38b8fe105f2020c35581170932193c219806906a201dc1d7406980020b4c00882a9014655e2005c00105a60b7c131834e8013000404e82d30012072424e83a101820a2c208826700d202bc07e4009813a001c322850905a600bc00483510a1a421426c93830d7e02c41778683092500260008509005e027416986a900121c540058711067202c40bf865f01a9002e00083630e2a1aac04e86450a1212c436380a920aa00a404d800b0dbe02cc524400b8002026c005805701a500a600086c705a610448b8870b0ace0292005c00107be15f402691710176036a004c509005e191437882b70c71001e00085090012099c1c08007001600a41458351005e11e424683fd1146500c2d58835113e07d2014c0010a1200241338381000e002c13182d304be027496180c100de07240f480eb06a200a4242848d28520132037c0010a1200241338381000e002c13182d304be027496183dd2806118c236847901060d441598029009a1514a14805706cd002e0008335018e0d441ee84792805001e000800904ce0e0412f8263049e1424321827d00de001c19a80c715aa15dc3788216800f000406086430c8a142404881c90136038c24e86fb0b4a002c00340918002190c31682d30816019c56a83dd2806184450383c50ab2113c0ae8315050612746c4860f10861bec3dd83672a060662037c00100120a24321826707021424145828d00322b542bb863e8013000432280910c82190c07f800905160ff424e86df00324e8c059827301b500661fe81f50b5653dc0f1400980020244320864301fe002431686450a12030403780f10df612740678f7d0156026c02180e30b2602cc0028019053903fe00080c728be0102067c6fb0002113c322849d09a6210c8a190f3019e4e8c059918b01b5033e451809a8157000432186410c8a14247be848f018e026c21986fb0dbe318400295d08013000404886410c8618b432285090d2e1a7c2bb858f01e22b54063809b0dbe1bc406989bd0df654cc00440918002142404e80f101fe121423c80cf091a500c04880c701d600bc060809b0156036a07fc6450a1214341a89085002e1bc2078c00105a60cd424e80f10516104413280af03920e8403480fd875e02cc88280f582fe02da034c01700d20d9a078c001023a03040e4908f07ba0574a01844f036103ae0e4802f00850246a14809081a7191428483fd05161b7c59840cf8002121423c8431064602741698411015e04b435491130162189c38581088197000420891470d7e16fc31340438002010c04d4041800201041b640bb8336026a058c0010cca444c2b09170815f000417182ef02f6242a055c49d231607d40a38766815300040bd80d2814b00048a8890a81470004059864704760fa415180fc813b000403780c1055a0e6a04bc06f01820e6a048c001012202cc16982a51fc205fc04b80ae8137062c0004091800202cc048809787d2521400940838106223a04ac62f14890246000806302f602aa043c09d000102160008181095a0cec0a6407da49603ac13640798b861bc461f824d073204c456f4019844a) (q (ReplayFast.packedGroup 6 0x1dac3aa87890b6201ac063840f001203b4020860303c50026000931d0002000c0268007006201fc002802f001202ec3b587610ffa002c060924522ae42841d982c324fa07e408e8127024210cc2908675094610d4008823d00f9004620a802f00121d9c7fd876f0eaa000c03f80bb05ae01041b281fb0376149c199821b02c604ea005c04d000e00bc001878103e900269d78002800f1904000809d05a6099c003800904d645c42b3827880130004169809d000e002c1338017001209e4102806504d207dc2b3802700224a8c2678bd480230004133809d05a6001c00482790ace08142de85bf0016013400186650d521e0c2cc4009800216f42df83fb07de0b4c04e800700160024133840f000a1c3ca7c81870042005444684f11e12116c23784710cca00442d0829510b20e12008c04d0006148434480c30025002e000800b29f209ac00a84b680170004133840f04f2081448582f300ca07dc121801b096d001e04e82d305c60b7c355820d000e002c1ef859f1d5e1584008400b8002001c219820d04ce002c14f8225000642b4026400780020834133800b053e089498e809d05a6005c001807f000e01349f4876b0ffa066c2ab836f0a4249148b280cd0495001e00086ab05be0b8c20783df1d5e152400e8007096e56cc889401d80020f7c35582df05c6099c0028709007203449518021022a138c7f6400b8002083435582df05c60b4c04e840f27fe002c1ef859f1d5e15842a4801101b2125422d84df2226001a008c00123fe0ee400e400b8006013400584332959002e169809d00120a3c16f93ff0622002c026800300fe001410686ab05c20b8c00b9065083a06cc0088021002a03ec0ad916514ae2a1406f8a7e80230004001807f002e00140f1809d05a6099c2078fed0236001c2df801f0022444c37680d102a20d4a008c00300fe0014328801101ad007e45c800300fe001401680510023055c07c400b800208343558267081e0b1c2c2912125463fb4889811b000d0026000809d05a6099c00b840f000601fcac980dd03e617cc13c8c1d016e0834112831104960024965804d0a421d42003c00104ce189a001c001000e002c00f80030166008c008802503c500463168005045200440f14025804a4e8c3208034804b00042d5862d049e09f4a8187f720520094026402380020e240d38005048a02cc25181e30052089c195841126ba0d9c3f281ff21f1007e00080070016007c32080da803f00040118641003e026a011c62d0002078c169801100b200bc00fd31d003d0046117808c8017001c00180010166002c0028011081607cc16980670279007e45c800128ea02cc002803c8017000400f8011013a02cc169800b23a20954026809b005e127405a8043106a45640f1400b8002007c008809d01660b4c0028023013609141c48411220a384c05681a70016018c17c82a306fe08942d181e306565154a9840238002007c00880050046078c25780c1007d010e1cf94ec808300040c280c103c1008e0008011013a02cc16980050822099c8828e13015a0574005806305f23b1c1518383054a0894311857f03c616040538022807f08441c881e0803f0004008809d01660b4c002836d003e031c13391051c260954056800b00c606bc17c8ec707060a94311857503c616047f58a790099007e45c800101660014a3a801f007b011c08c401f80024e8c12781af03aa1ee4024804c8023078c000801f0166103c0f9809d05a60374ac982f9000a00448e8823b01160804162804d29b21614890924d0a4210cc90c83b1013600bc3ff86e70719004600f800500520e9c0088035800200bc11a85ab034e0cac9d987bd20521e2443181ed007a030401a82c2807b07a401ad2c90dce083c026402f8002001402e4029800202cc002809b11520574074401f800202cc20781f3013a0b4c06e9593000a099c8828e1328ea09540ae8021002a014c0f182c1016e08949ff85c50046007c122836f07120e845d2804b01f610cc3718505063e153a00fc0010166103c0f9809d05a60374ac9826704aa078c002910502ba384c160822500461b8400a80b70b8a4ffc1c3834d004216ac014832b045200d437882fd005e0d7415e825d01f610cc00f804d0896110c058402f8b561b843f287e90fda1fac81487a9107a21a49968071041e10cc2909419009900a61ac87e51ff640a49d98bcd034e08a2011c367082e066410981a71455000e00283bb000e0f5c2d5802303ba0e8400183ae804700040038ecb01b5002e17192d4800f00dc1d78017006e001c00283bb07e2008c0ae8029067a002c51484ff0df618b4649884710ee15442d88559000205a44e0810a8053000400b8037263a001a011c001002e00dc0038005077618440058011a63a0002005c01707e20cf4081807307fe4c0c15a400781920002002c8b9000200142078181095a001c00b82670c8244147f694c90042002c02684050132038401480850e1e024c27886f108e20aba005c0010302099c7f6801505a612b420790e5015e19040c781930c4e09ac036400780020014207931d000e026c00580b316fa204407786f103c630fc047822f142d002e000931d013612b40c0840f01b6015c05d918b051601343b7876d0dbe14143aa9021098a10cc66383690309001e0008005263a00dc0648001000a) (ReplayFast.packedGroup 5 0xf40084001809a0094011801f0032048c000800500121004003802902a6462c45a80030ece54cc009400987be0094011801f0032048c019804f001200c4219800d0022128c3c892a900261e140218bf70015003601185a5001a001c01480770006004a006c01f0032048c7f585210095001602683df0046003c7f594290a4210cc006800480030f7c01180250b4a007c00c80330002003c4428feb28520024290843300a5003e01185a5000e00a48c5802b0ece004c021800300161a84008400187be008c01285a5003e000420080070052054c8c580030ece004c40a849d09f2227c017800a80030f7c01180250b4a007c00c81230066013c0048031086611b402b800b0742472400880010026003c0f1403180460094a1480070076001200fc01f001600d40268039006e00d40268039002e00c201ac03507b60104964885b005215bc51e4035808a00d40264045a756011401280230c5e001201ac039002e00dc018c029008e00d200fc01f000e00dc01c805e803f462c030800900621d9c3b58771100a1d843fe805d002e1acc011804d21420ecc2ab81730242149c00f94b500aa173a02ec061001201fc012823700b9018603081b50062008c04087670ed620143b0880d009a00e493e94ad22ae4284a1b85c30ab9018600b8039101a013202fd2c90099000e001808680bb000c03c400180f6000202cc00301c9015e261800080a7000c04440518006027a025c0030265011e00193c1000101164598000808752c400040419772000201fd593000100f68218000807300040018248806b2b54000402fa9020002016c811000100a600180bc804f1044000402580060d7a011c003069500860018342803f000c1a0401d80060cfa00dc8b907450066001829a8027000c14240118006080a005c00303ad002600181a8800f000c0bb400586b6000e0008009000a002c1208017048a000c01891670ece16ac00382191d96227c10840098016004400b8019051a00245b5818503c6005c00193f30ed61e240f686b305850046008800700260db400cc1e300060c3c8c54013800600c404087671ff600440098165017e129c20c4013800e000c01880810eda4084a6283348023000c018800b07fa02043b6902100bd002e000800300fe00142fa80570016004c00c80110489006600088b907b20014261831708ba52c4205801905a60ffc07b92650a8a114c2f4829317c1004600080030016004ca58807f00ae00c4008836c80270004001807f00ae00c4002800900260db4008824480270024030804d296a000a008c5b100d5002e00080030bea00bc03f805701360064018918b0ede))) (q (ReplayFast.packedGroup 2 0x17e400240098006007403a4005894606740d1815f098206ac0d382068007004c27c849d002e009400f80190066000c0038c3f2865000e00f801901e6004400e82d3080201240138a83096e12c400d4001809a007c00c8033000200dc1ff80070052462c3b5878907be529c2a28433078201dc97480150026) (q (ReplayFast.packedGroup 1 0x10c0048029007e00140ad802c800b001c8c5876d20421e843b587890ece00a4005805b003e0064091803300420144008815300b204b418d810d2216) (ReplayFast.packedGroup 0 0xf8019264a0134000801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38538 : (runProg 6 (evenMask 217) (s38538,get4 s38538 0) p38538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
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
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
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
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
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
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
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
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R Z4772 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1938 101),(R Z6202 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2815,(R Z7115 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3832,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1233,(R Z5090 u14 14),Z1233,Z1233⟩,⟨(R u108 Z2263 108),(R Z6460 u24 24),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2977 121),Z7255,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4140 u14 14),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1397 27),Z5606,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2449 46),(R Z6612 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3227,(R (R Z7511 u24 24) u128 128),Z3227,Z3227⟩⟩,⟨⟨Z765,Z4527,Z765,Z765⟩,⟨(R u91 Z1597 91),(R Z6059 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2683 116),(R Z6980 u24 24),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3408,(R Z7703 u94 94),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4834 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6240,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2853,(R Z7137 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3870,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1250,(R Z5136 u14 14),Z1250,Z1250⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6498 u94 94),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7309 u94 94),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4252,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u91 Z1429 91),Z5737,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,Z6702,Z2541,Z2541⟩,⟨Z3268,Z7537,Z3268,Z3268⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4584 u36 36),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6092,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2699 116),Z7004,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3472,(R Z7740 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z4866 u8 8) u36 36),Z1140,Z1140⟩,⟨(R u108 Z2147 108),Z6282,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u116 Z2892 116),Z7178,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3988 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5276 u36 36),Z1330,Z1330⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),(R (R Z6532 u94 94) u128 128),(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨(R u121 Z3136 121),(R Z7344 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,(R Z4332 u36 36),Z647,Z647⟩,⟨Z1501,Z5798,Z1501,Z1501⟩,⟨Z2577,(R Z6906 u94 94),Z2577,Z2577⟩,⟨Z3284,(R (R Z7641 u24 24) u94 94),Z3284,Z3284⟩⟩,⟨⟨Z894,Z4671,Z894,Z894⟩,⟨Z1761,(R Z6124 u24 24),Z1761,Z1761⟩,⟨(R Z2748 u85 85),(R Z7042 u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3524,Z7789,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3792,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,Z4954,Z1181,Z1181⟩,⟨(R u108 Z2203 108),(R Z6372 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2943 121),(R (R Z7230 u24 24) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4040 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1380 91),(R Z5465 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2416,(R Z6571 u104 104),Z2416,Z2416⟩,⟨Z3173,(R Z7369 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z726 16),(R Z4432 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1554 27),Z6032,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),(R Z6931 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3353,(R (R (R Z7666 u24 24) u104 104) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z935,(R Z4736 u8 8),Z935,Z935⟩,⟨(R u37 Z1882 37),(R Z6165 u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2794,Z7066,Z2794,Z2794⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1028 116),(R Z4800 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1996 101),Z6221,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2827 u39 39),(R Z7119 u94 94),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z284,Z3839,Z284,Z284⟩,⟨Z1237,(R Z5098 u14 14),Z1237,Z1237⟩,⟨(R u108 Z2267 108),(R (R Z6464 u24 24) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2981 121),Z7262,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4156 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5637,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R Z6620 u104 104),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3251,(R Z7517 u94 94),Z3251,Z3251⟩⟩,⟨⟨(R Z771 u80 80),Z4540,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1609 16),Z6066,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u116 Z2687 116),(R (R Z6984 u94 94) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3415,(R (R Z7710 u94 94) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1101 21),(R Z4845 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2096 121),(R Z6249 u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R Z7144 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨Z1254,(R (R Z5153 u14 14) u36 36),Z1254,Z1254⟩,⟨(R u101 Z2313 101),(R (R Z6504 u94 94) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7315,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 Z595 108),Z4272,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1449 21),Z5750,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2558,Z6887,Z2558,Z2558⟩,⟨Z3272,(R Z7544 u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u1 Z840 1),Z4612,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6096,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2708 37),(R Z7011 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3491,(R (R Z7747 u104 104) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4887 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2159 108),Z6288,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2926 57),Z7186,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3996 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1349,Z5399,Z1349,Z1349⟩,⟨Z2388,(R Z6539 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R Z7351 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,Z4356,Z668,Z668⟩,⟨Z1507,Z5847,Z1507,Z1507⟩,⟨(R u116 Z2581 116),Z6912,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3290,(R Z7647 u24 24),Z3290,Z3290⟩⟩,⟨⟨Z904,Z4688,Z904,Z904⟩,⟨(R (R Z1787 u36 36) u39 39),Z6130,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2758,Z7048,Z2758,Z2758⟩,⟨Z3540,(R Z7796 u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z4989,Z1193,Z1193⟩,⟨(R u108 Z2250 108),Z6395,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2948 57),(R (R Z7237 u24 24) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4064,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1384 91),Z5486,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,Z6583,Z2427,Z2427⟩,⟨Z3180,(R (R Z7376 u104 104) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z731 16),Z4464,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1565 27),Z6038,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2630 116),Z6950,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3373,(R Z7685 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4741 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6179,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,Z7085,Z2800,Z2800⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1044 21),(R Z4807 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2000 101),Z6225,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2832 u39 39),(R Z7126 u94 94),(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨Z294,Z3858,Z294,Z294⟩,⟨Z1242,(R Z5113 u14 14),Z1242,Z1242⟩,⟨(R u108 Z2271 108),(R Z6481 u24 24),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7269 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4184 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z5692,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2499 57),(R Z6624 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3258 u128 128),(R Z7523 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4556 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1628 u24 24),(R Z6070 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2691 116),(R (R Z6991 u94 94) u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3441,(R (R Z7726 u94 94) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u21 Z1105 21),(R Z4855 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2112,Z6258,Z2112,Z2112⟩,⟨Z2862,(R (R Z7151 u104 104) u128 128),Z2862,Z2862⟩⟩,⟨⟨Z352,Z3887,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5176 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6516 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),(R Z7333 u24 24),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z631,Z4300,Z631,Z631⟩,⟨(R u21 Z1462 21),(R Z5772 u36 36),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R Z2562 u52 52),Z6892,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3276,Z7564,Z3276,Z3276⟩⟩,⟨⟨(R u65 Z866 65),Z4644,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6102,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7028,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3508,Z7766,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3776,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u21 Z1160 21),(R Z4900 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2181,(R Z6357 u94 94),Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z7206,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1356 u94 94),Z5436,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,⟨Z3155,Z7357,Z3155,Z3155⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4380,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1515,Z5851,Z1515,Z1515⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,⟨Z3322,(R (R Z7652 u24 24) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z920,Z4712,Z920,Z920⟩,⟨Z1812,(R Z6137 u104 104),Z1812,Z1812⟩,⟨Z2771,Z7054,Z2771,Z2771⟩,⟨Z3569,(R Z7815 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3820,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R Z1197 u85 85),Z5025,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2255 108),(R (R Z6451 u24 24) u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2952 57),(R Z7243 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,⟨(R u91 Z1389 91),Z5506,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2434,Z6591,Z2434,Z2434⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7396 u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z735,Z4488,Z735,Z735⟩,⟨(R u91 Z1580 91),Z6047,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2675 116),Z6957,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3380,(R (R Z7689 u94 94) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4751 u8 8) u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6187 u24 24),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,Z7092,Z2804,Z2804⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1057 21),(R Z4826 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6231 u128 128),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2843,Z7132,Z2843,Z2843⟩⟩,⟨⟨Z298,Z3862,Z298,Z298⟩,⟨Z1246,(R Z5125 u14 14),Z1246,Z1246⟩,⟨(R u108 Z2275 108),(R (R Z6489 u24 24) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7285,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4224,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z5732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),(R (R Z6628 u104 104) u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R Z7530 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z796 16),(R Z4568 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6082,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2695 116),Z6998,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3447,(R Z7733 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z4860 u8 8) u36 36),Z1115,Z1115⟩,⟨(R u46 Z2135 46),(R Z6262 u104 104),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7171 u128 128),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z3978 u8 8) u14 14),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5190 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2335 46),(R Z6526 u94 94),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u57 Z3123 57),(R Z7340 u24 24),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4316,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5783 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u116 Z2570 116),Z6899,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3280,(R (R Z7634 u24 24) u94 94),Z3280,Z3280⟩⟩,⟨⟨Z885,Z4660,Z885,Z885⟩,⟨Z1755,Z6106,Z1755,Z1755⟩,⟨(R u101 Z2732 101),(R Z7035 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3517,(R Z7773 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R Z4908 u14 14),Z1167,Z1167⟩,⟨(R Z2195 u44 44),Z6362,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2939 121),Z7213,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z459,(R Z4023 u8 8),Z459,Z459⟩,⟨(R u27 Z1368 27),Z5447,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2406 u39 39),Z6564,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3167,(R Z7362 u104 104),Z3167,Z3167⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4412,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1524 u14 14),Z5871,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2594,(R Z6924 u104 104),Z2594,Z2594⟩,⟨Z3339,(R (R Z7659 u24 24) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z931,Z4728,Z931,Z931⟩,⟨(R u108 Z1846 108),Z6157,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),Z7059,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3577,(R Z7848 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3826,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1229,(R Z5071 u14 14),Z1229,Z1229⟩,⟨(R u108 Z2259 108),(R Z6455 u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2956 57),Z7248,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z508,(R Z4124 u14 14),Z508,Z508⟩,⟨(R u91 Z1393 91),Z5571,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u16 Z2439 16) 46),Z6596,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3215,(R (R Z7504 u24 24) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z744,Z4512,Z744,Z744⟩,⟨(R u91 Z1590 91),(R Z6055 u24 24),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2679 116),(R Z6973 u24 24),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3386,(R (R Z7696 u94 94) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z989,(R (R (R Z4758 u8 8) u14 14) u36 36),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6197,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2808,(R Z7108 u24 24),Z2808,Z2808⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1019 116),(R Z4777 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1941 101),(R Z6203 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2817,(R Z7116 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3833,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R (R Z5092 u14 14) u36 36),Z1234,Z1234⟩,⟨(R u108 Z2264 108),(R (R Z6461 u24 24) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2978 121),(R Z7256 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4144 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z5616 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R Z6617 u104 104),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3231,(R Z7512 u94 94),Z3231,Z3231⟩⟩,⟨⟨Z766,Z4528,Z766,Z766⟩,⟨(R u91 Z1598 91),Z6061,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2684 116),(R (R Z6981 u24 24) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3410,(R (R Z7704 u94 94) u128 128),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4836 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2080 57),(R Z6245 u24 24),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2854,Z7140,Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3873,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1251,(R Z5141 u14 14),Z1251,Z1251⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6501 u94 94) u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3074 u52 52),Z7310,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z4256,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u91 Z1430 91),Z5747,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2547,(R Z6709 u128 128),Z2547,Z2547⟩,⟨Z3269,(R Z7538 u128 128),Z3269,Z3269⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4586 u36 36),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6093,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,Z7006,Z2700,Z2700⟩,⟨Z3473,(R Z7743 u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4867 u8 8) u36 36),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2152,Z6285,Z2152,Z2152⟩,⟨(R u116 Z2898 116),(R Z7180 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3991 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1331,Z5294,Z1331,Z1331⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),Z6534,(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨(R u121 Z3137 121),(R (R Z7345 u94 94) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z656,Z4344,Z656,Z656⟩,⟨Z1502,Z5819,Z1502,Z1502⟩,⟨(R u116 Z2578 116),Z6907,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3285,(R (R (R Z7642 u24 24) u94 94) u128 128),Z3285,Z3285⟩⟩,⟨⟨Z896,Z4672,Z896,Z896⟩,⟨Z1762,(R Z6125 u94 94),Z1762,Z1762⟩,⟨Z2753,Z7043,Z2753,Z2753⟩,⟨Z3525,(R Z7790 u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,Z4955,Z1182,Z1182⟩,⟨(R u108 Z2205 108),Z6382,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2944 121),(R Z7233 u24 24),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4044 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1381 91),(R Z5469 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R Z6572 u104 104),Z2418,Z2418⟩,⟨(R u46 Z3174 46),(R Z7372 u104 104),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u16 Z727 16),Z4448,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1558 27),Z6033,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2623 116),(R Z6947 u24 24),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3355,(R Z7679 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u27 Z938 27),(R Z4737 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1883 37),(R Z6166 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2796,(R Z7067 u128 128),Z2796,Z2796⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1030 116),(R Z4802 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1997 101),Z6222,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2829 u39 39),(R (R Z7120 u94 94) u104 104),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,⟨Z1238,(R Z5100 u14 14),Z1238,Z1238⟩,⟨(R u108 Z2268 108),(R Z6473 u24 24),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2982 121),Z7263,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4168 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),Z5656,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R Z6621 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3252,(R Z7520 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R Z772 u80 80),Z4544,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1616 16),Z6067,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u116 Z2688 116),(R Z6987 u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3417,(R (R (R Z7711 u94 94) u104 104) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1102 21),(R Z4847 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2100 121),(R Z6250 u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R Z7147 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5156 u14 14) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6513 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7317,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4276 u36 36),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 Z1455 21),Z5751,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2559,(R Z6889 u24 24),Z2559,Z2559⟩,⟨Z3273,(R (R Z7545 u104 104) u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4616,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6098 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7013 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3493,Z7760,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4888 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2163,(R Z6289 u128 128),Z2163,Z2163⟩,⟨(R u57 Z2929 57),(R Z7203 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z429,(R Z4000 u8 8),Z429,Z429⟩,⟨Z1353,Z5402,Z1353,Z1353⟩,⟨Z2389,(R Z6540 u104 104),Z2389,Z2389⟩,⟨(R u121 Z3144 121),(R (R Z7352 u94 94) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨Z1509,Z5848,Z1509,Z1509⟩,⟨(R u116 Z2582 116),Z6914,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3317,(R Z7649 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z906,Z4692,Z906,Z906⟩,⟨(R (R Z1788 u36 36) u39 39),Z6133,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2764,Z7050,Z2764,Z2764⟩,⟨Z3543,(R Z7809 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R Z5020 u36 36),Z1194,Z1194⟩,⟨(R u108 Z2251 108),(R Z6398 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),(R Z7238 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z491,Z4080,Z491,Z491⟩,⟨(R u91 Z1385 91),Z5490,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,Z6584,Z2429,Z2429⟩,⟨(R (R Z3205 u110 110) u128 128),Z7389,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z732 16),Z4468,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1566 27),Z6040,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,(R Z6951 u104 104),Z2639,Z2639⟩,⟨Z3375,(R (R Z7686 u24 24) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z967 91),(R Z4744 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z6180,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z7086,Z2801,Z2801⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1047 21),(R Z4809 u8 8),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6226,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2837,(R (R Z7127 u94 94) u128 128),Z2837,Z2837⟩⟩,⟨⟨Z295,Z3859,Z295,Z295⟩,⟨Z1243,(R Z5115 u14 14),Z1243,Z1243⟩,⟨(R u108 Z2272 108),(R Z6483 u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7270 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4188 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R Z5713 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2511,(R (R Z6625 u104 104) u128 128),Z2511,Z2511⟩,⟨(R Z3259 u128 128),Z7526,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4560 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6071 u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2692 116),Z6992,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3443,(R Z7730 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3724,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1112,(R Z4856 u8 8),Z1112,Z1112⟩,⟨Z2117,Z6259,Z2117,Z2117⟩,⟨Z2867,Z7164,Z2867,Z2867⟩⟩,⟨⟨Z382,Z3891,Z382,Z382⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5177 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2325 u110 110),(R Z6522 u94 94),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3111 57),(R Z7334 u24 24),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z634,Z4304,Z634,Z634⟩,⟨(R u21 Z1467 21),(R Z5773 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2563 u52 52),(R Z6893 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3277,(R Z7565 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R Z878 u85 85),Z4648,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6103,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7029,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3509,(R Z7767 u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨(R u21 Z1162 21),(R Z4901 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2191 u44 44),(R Z6358 u94 94),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7207 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4012 u8 8) u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨(R Z2403 u39 39),Z6559,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3158,Z7359,Z3158,Z3158⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4384 u36 36),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1518,Z5852,Z1518,Z1518⟩,⟨Z2586,(R Z6920 u24 24),Z2586,Z2586⟩,⟨Z3323,(R Z7655 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨Z1813,(R Z6138 u104 104),Z1813,Z1813⟩,⟨(R Z2774 u38 38),(R Z7056 u24 24),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,(R (R Z7816 u104 104) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3822,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R Z1198 u85 85),Z5028,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2256 108),(R (R Z6452 u24 24) u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2953 57),(R Z7245 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z504,Z4112,Z504,Z504⟩,⟨(R u91 Z1390 91),(R Z5550 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7501 u24 24) u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z738,Z4500,Z738,Z738⟩,⟨(R u91 Z1584 91),Z6048,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2676 116),(R Z6958 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3382,(R Z7692 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4755 u8 8) u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z6190 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,Z7093,Z2805,Z2805⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4827 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6237,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2847,Z7134,Z2847,Z2847⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1247,(R Z5127 u14 14),Z1247,Z1247⟩,⟨Z2276,(R (R Z6490 u24 24) u128 128),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7290,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z560,Z4228,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5734,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),Z6678,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R Z7531 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4572 u36 36),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6089,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2696 116),Z6999,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3449,Z7736,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R (R Z4861 u8 8) u36 36),Z1133,Z1133⟩,⟨(R u46 Z2136 46),(R Z6263 u104 104),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7172 u128 128),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R (R Z3979 u8 8) u14 14),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨Z1307,(R Z5191 u14 14),Z1307,Z1307⟩,⟨(R u46 Z2341 46),(R (R Z6529 u94 94) u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3124 57),(R Z7341 u24 24),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4320,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5785 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u116 Z2571 116),(R Z6900 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3281,(R (R (R Z7635 u24 24) u94 94) u104 104),Z3281,Z3281⟩⟩,⟨⟨Z887,Z4664,Z887,Z887⟩,⟨Z1757,Z6114,Z1757,Z1757⟩,⟨(R u101 Z2734 101),(R Z7036 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3519,(R Z7774 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1168,(R (R Z4911 u14 14) u36 36),Z1168,Z1168⟩,⟨(R u108 Z2197 108),(R Z6369 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),(R (R Z7227 u24 24) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z463,(R Z4024 u8 8),Z463,Z463⟩,⟨(R u27 Z1377 27),Z5452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2407 u39 39),(R Z6566 u128 128),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u46 Z3168 46),Z7365,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z4416,(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R Z1525 u14 14),Z5872,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2606,Z6927,Z2606,Z2606⟩,⟨Z3341,(R (R Z7662 u24 24) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨(R u116 Z1847 116),Z6158,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2779 u38 38),(R Z7060 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3578,(R Z7852 u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3828,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1230,(R Z5076 u14 14),Z1230,Z1230⟩,⟨(R u108 Z2260 108),(R Z6457 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2973 121),(R Z7249 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z509,(R Z4128 u14 14),Z509,Z509⟩,⟨Z1394,Z5594,Z1394,Z1394⟩,⟨Z2443,(R Z6609 u104 104),Z2443,Z2443⟩,⟨Z3219,(R Z7507 u24 24),Z3219,Z3219⟩⟩,⟨⟨Z761,(R Z4516 u36 36),Z761,Z761⟩,⟨(R u91 Z1591 91),(R Z6056 u24 24),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2680 116),(R (R Z6974 u24 24) u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3390,(R (R Z7697 u94 94) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z992 4),(R (R Z4761 u8 8) u14 14),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u101 Z1901 101),Z6198,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2810,(R Z7109 u24 24),Z2810,Z2810⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1022 116),(R (R Z4789 u8 8) u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z6204 u104 104),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z2819,(R (R Z7117 u24 24) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3835,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1235,(R Z5093 u14 14),Z1235,Z1235⟩,⟨(R u108 Z2265 108),(R (R Z6462 u24 24) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2979 121),(R Z7257 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4148 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z5634,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z6618 u104 104),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3233,(R Z7513 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨Z1603,Z6062,Z1603,Z1603⟩,⟨(R u116 Z2685 116),(R Z6982 u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3412,(R (R Z7707 u94 94) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z4838 u8 8),Z1095,Z1095⟩,⟨(R u57 Z2083 57),(R Z6246 u24 24),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2855,Z7142,Z2855,Z2855⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3875,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1252,(R Z5146 u14 14),Z1252,Z1252⟩,⟨(R u37 Z2290 37),(R (R Z6502 u94 94) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7311,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z577 16),Z4260,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1446,Z5748,Z1446,Z1446⟩,⟨Z2548,Z6884,Z2548,Z2548⟩,⟨Z3270,(R Z7541 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z830,(R Z4588 u36 36),Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6094,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z7007,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3475,(R Z7745 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4885 u8 8),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2157 108),Z6286,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7183,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3992 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1347,Z5366,Z1347,Z1347⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z6537 u104 104),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨(R u121 Z3138 121),(R Z7348 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z665,Z4348,Z665,Z665⟩,⟨Z1504,Z5842,Z1504,Z1504⟩,⟨(R u116 Z2579 116),Z6908,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3287,(R Z7643 u24 24),Z3287,Z3287⟩⟩,⟨⟨Z898,Z4680,Z898,Z898⟩,⟨Z1763,(R Z6126 u94 94),Z1763,Z1763⟩,⟨Z2754,Z7044,Z2754,Z2754⟩,⟨Z3536,Z7794,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,Z4964,Z1183,Z1183⟩,⟨Z2207,Z6389,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7235 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4048 u8 8),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1382 91),(R Z5471 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,Z6581,Z2420,Z2420⟩,⟨(R u46 Z3175 46),(R Z7374 u104 104),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u16 Z728 16),Z4456,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1559 27),Z6034,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2626 116),(R Z6948 u94 94),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3359,(R Z7680 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z941 27),(R Z4738 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6170,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R Z7083 u24 24),Z2797,Z2797⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1033 116),(R (R Z4803 u8 8) u36 36),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1998 101),Z6223,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u39 39),(R Z7123 u94 94),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z289,Z3841,Z289,Z289⟩,⟨Z1239,(R Z5108 u14 14),Z1239,Z1239⟩,⟨(R u108 Z2269 108),(R Z6474 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2998,(R Z7264 u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z544 91),(R Z4176 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R Z5671 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2493 57),(R Z6622 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3253,(R (R Z7521 u94 94) u128 128),Z3253,Z3253⟩⟩,⟨⟨(R Z773 u80 80),Z4548,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1618 16),Z6068,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u116 Z2689 116),(R Z6989 u94 94),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3418,(R Z7724 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1103 21),(R (R Z4849 u8 8) u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2102 121),Z6254,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2859,(R Z7149 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5174 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R Z6514 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7318,Z3105,Z3105⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4288,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u21 Z1456 21),Z5752,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2560,(R Z6890 u94 94),Z2560,Z2560⟩,⟨Z3274,Z7558,Z3274,Z3274⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4620,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6100 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),(R Z7014 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3495,Z7761,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u94 94),(R Z4898 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2168 u110 110),(R Z6291 u128 128),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7204 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4003 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u94 94),Z5431,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2392,Z6550,Z2392,Z2392⟩,⟨(R u121 Z3149 121),Z7353,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z670,Z4364,Z670,Z670⟩,⟨Z1511,Z5849,Z1511,Z1511⟩,⟨(R u116 Z2583 116),Z6915,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3319,(R Z7650 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z908,Z4700,Z908,Z908⟩,⟨(R Z1789 u36 36),Z6135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2766,Z7051,Z2766,Z2766⟩,⟨Z3563,(R Z7810 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3817,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1195 u85 85),Z5022,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2253 108),(R (R Z6449 u24 24) u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2950 57),(R Z7239 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z492,(R Z4084 u36 36),Z492,Z492⟩,⟨(R u91 Z1387 91),Z5492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,Z6589,Z2430,Z2430⟩,⟨(R (R Z3206 u94 94) u128 128),Z7390,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u16 Z733 16),Z4472,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1570 27),Z6045,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,Z6954,Z2646,Z2646⟩,⟨Z3376,(R (R Z7687 u24 24) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z971 91),(R Z4747 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R Z6185 u24 24),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,(R Z7087 u104 104),Z2802,Z2802⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1051 21),(R Z4810 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6227,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2839,Z7128,Z2839,Z2839⟩⟩,⟨⟨Z296,Z3860,Z296,Z296⟩,⟨Z1244,(R Z5116 u14 14),Z1244,Z1244⟩,⟨(R u108 Z2273 108),(R Z6485 u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7271 u104 104) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4196,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R Z5714 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),(R (R Z6626 u104 104) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3260 u128 128),Z7528,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4563 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6072 u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2693 116),(R Z6993 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3445,(R (R Z7731 u94 94) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3742,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R Z4857 u8 8),Z1113,Z1113⟩,⟨(R u46 Z2122 46),Z6260,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨Z2873,Z7165,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z3975 u8 8),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5181 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2330 46),(R Z6524 u94 94),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3112 57),(R (R Z7335 u24 24) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z637,Z4308,Z637,Z637⟩,⟨Z1470,(R Z5778 u36 36),Z1470,Z1470⟩,⟨(R Z2565 u52 52),Z6896,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3278,(R Z7566 u128 128),Z3278,Z3278⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨(R (R Z1735 u36 36) u38 38),Z6104,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7030 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3512,(R Z7768 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u21 Z1163 21),(R Z4902 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2193 u44 44),(R Z6359 u94 94),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),Z7210,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u94 94),Z5443,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2404 u39 39),Z6560,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u46 Z3161 46),Z7360,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z4396,(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨Z1522,Z5869,Z1522,Z1522⟩,⟨Z2587,Z6922,Z2587,Z2587⟩,⟨Z3326,(R Z7657 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z927,Z4720,Z927,Z927⟩,⟨Z1814,(R Z6139 u104 104),Z1814,Z1814⟩,⟨(R Z2776 u38 38),(R Z7057 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3574,(R (R Z7817 u104 104) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3823,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R Z1200 u85 85),Z5038,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2257 108),(R Z6453 u24 24),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2954 57),(R Z7246 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z506,Z4115,Z506,Z506⟩,⟨(R u91 Z1391 91),Z5568,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2437 46),Z6593,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R Z7502 u24 24),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z739,Z4504,Z739,Z739⟩,⟨(R u91 Z1585 91),(R Z6053 u24 24),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2677 116),(R (R Z6971 u24 24) u94 94),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3384,(R Z7694 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4756 u8 8) u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R Z6192 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R Z7094 u128 128),Z2806,Z2806⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4828 u8 8) u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2067 57),Z6238,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,Z7135,Z2850,Z2850⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3866,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1248,(R Z5131 u14 14),Z1248,Z1248⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6491 u24 24) u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7291 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z565,Z4240,Z565,Z565⟩,⟨(R u91 Z1427 91),Z5735,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2532 121),Z6682,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3266,Z7534,Z3266,Z3266⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4576 u36 36),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6090,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2697 116),(R Z7000 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3469,Z7738,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R (R Z4864 u8 8) u36 36),Z1134,Z1134⟩,⟨(R Z2141 u44 44),(R Z6264 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u116 Z2886 116),Z7174,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R (R Z3980 u8 8) u14 14),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨Z1324,(R Z5192 u14 14),Z1324,Z1324⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z6530 u94 94) u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3129,(R (R Z7342 u24 24) u128 128),Z3129,Z3129⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4324,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R Z1496 u94 94),(R Z5787 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2573,Z6903,Z2573,Z2573⟩,⟨Z3282,(R (R Z7638 u24 24) u94 94),Z3282,Z3282⟩⟩,⟨⟨Z888,Z4667,Z888,Z888⟩,⟨Z1759,(R Z6121 u24 24),Z1759,Z1759⟩,⟨(R u101 Z2738 101),Z7039,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3521,(R (R Z7775 u104 104) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3789,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),(R Z4914 u14 14),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2198 108),(R Z6370 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2941 121),(R Z7228 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z469,(R Z4028 u8 8),Z469,Z469⟩,⟨(R u91 Z1378 91),Z5457,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,(R Z6569 u104 104),Z2411,Z2411⟩,⟨(R u46 Z3170 46),Z7367,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z724,Z4424,Z724,Z724⟩,⟨(R Z1526 u14 14),Z5891,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2613,Z6929,Z2613,Z2613⟩,⟨Z3351,(R (R Z7664 u24 24) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z933,(R (R Z4733 u8 8) u14 14),Z933,Z933⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6160,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2784,Z7063,Z2784,Z2784⟩,Z3579⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3829,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1231,(R Z5088 u14 14),Z1231,Z1231⟩,⟨(R u108 Z2261 108),(R Z6458 u24 24),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2974 121),Z7252,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z510,(R Z4132 u14 14),Z510,Z510⟩,⟨(R u27 Z1395 27),Z5595,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u16 Z2444 16),(R Z6610 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3220,(R Z7509 u24 24),Z3220,Z3220⟩⟩,⟨⟨Z763,Z4520,Z763,Z763⟩,⟨(R u91 Z1592 91),(R Z6057 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2681 116),(R Z6977 u24 24),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3403,(R Z7700 u94 94),Z3403,Z3403⟩⟩,⟨⟨(R u4 Z1003 4),(R (R Z4764 u8 8) u14 14),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1904 101),Z6199,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2811,(R (R Z7110 u24 24) u104 104),Z2811,Z2811⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,(R Z4799 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1995 101),Z6214,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,(R Z7118 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3837,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1236,(R Z5096 u14 14),Z1236,Z1236⟩,⟨(R u108 Z2266 108),(R (R Z6463 u24 24) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2980 121),Z7260,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4152 u14 14) u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1400 27),Z5636,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2455 16),(R Z6619 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3234,(R (R Z7514 u94 94) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨Z1606,Z6065,Z1606,Z1606⟩,⟨(R u116 Z2686 116),(R Z6983 u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3413,(R (R Z7709 u94 94) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1100 21),(R Z4842 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2093 121),(R Z6247 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,Z7143,Z2856,Z2856⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1253,(R (R Z5150 u14 14) u36 36),Z1253,Z1253⟩,⟨(R u37 Z2291 37),(R (R Z6503 u94 94) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7312 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z4264,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨Z2551,Z6885,Z2551,Z2551⟩,⟨Z3271,(R Z7543 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4608,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6095,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2706 37),(R Z7008 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3489,(R Z7746 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u85 85),(R Z4886 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2158 108),Z6287,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2916 57),Z7185,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3995 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1348,(R Z5381 u36 36),Z1348,Z1348⟩,⟨Z2382,(R Z6538 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R Z7350 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z666,Z4352,Z666,Z666⟩,⟨Z1505,Z5843,Z1505,Z1505⟩,⟨(R u116 Z2580 116),(R Z6909 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3288,(R (R Z7644 u24 24) u104 104),Z3288,Z3288⟩⟩,⟨⟨Z901,Z4684,Z901,Z901⟩,⟨Z1765,Z6129,Z1765,Z1765⟩,⟨Z2755,(R Z7045 u104 104),Z2755,Z2755⟩,⟨Z3539,(R Z7795 u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,Z4970,Z1184,Z1184⟩,⟨Z2222,Z6393,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R Z7236 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4052 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1383 91),(R Z5472 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,Z6582,Z2424,Z2424⟩,⟨(R u46 Z3178 46),(R Z7375 u104 104),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 Z729 16),Z4460,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1564 27),Z6035,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2627 116),Z6949,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3372,(R (R Z7681 u24 24) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z945 27),(R Z4739 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6177,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2799,(R Z7084 u94 94),Z2799,Z2799⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u68 68),(R Z4806 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1999 101),Z6224,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2831 u39 39),(R Z7125 u94 94),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1241,(R Z5109 u14 14),Z1241,Z1241⟩,⟨(R u108 Z2270 108),(R Z6475 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7267 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4180 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),Z5689,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2497 57),(R Z6623 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3257,Z7522,Z3257,Z3257⟩⟩,⟨⟨(R Z774 u80 80),Z4552,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1622 16),(R Z6069 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u116 Z2690 116),(R Z6990 u94 94),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3420,(R Z7725 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R u21 Z1104 21),(R Z4852 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2106 121),Z6257,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2861,(R Z7150 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z350,Z3884,Z350,Z350⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5175 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6515 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),(R (R Z7332 u24 24) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z618,Z4292,Z618,Z618⟩,⟨(R u21 Z1461 21),(R Z5760 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2561,Z6891,Z2561,Z2561⟩,⟨Z3275,(R Z7560 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z6101,Z1712,Z1712⟩,⟨(R u37 Z2714 37),(R (R Z7015 u104 104) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3496,(R Z7762 u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z4899 u8 8),Z1148,Z1148⟩,⟨Z2170,(R Z6354 u24 24),Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z7205,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4004 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1355 u94 94),Z5432,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2398,Z6557,Z2398,Z2398⟩,⟨(R u121 Z3150 121),(R Z7354 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z702,Z4368,Z702,Z702⟩,⟨Z1513,Z5850,Z1513,Z1513⟩,⟨Z2584,(R Z6916 u128 128),Z2584,Z2584⟩,⟨Z3321,(R (R Z7651 u24 24) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z914,Z4704,Z914,Z914⟩,⟨Z1799,Z6136,Z1799,Z1799⟩,⟨Z2768,(R Z7052 u128 128),Z2768,Z2768⟩,⟨Z3564,(R (R Z7811 u104 104) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3818,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R Z1196 u85 85),Z5024,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2254 108),(R (R Z6450 u24 24) u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2951 57),(R (R Z7240 u94 94) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z495,Z4095,Z495,Z495⟩,⟨(R u91 Z1388 91),Z5493,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,Z6590,Z2432,Z2432⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7395,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4476 u36 36),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1571 27),Z6046,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2674 116),Z6956,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3378,(R Z7688 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u91 Z973 91),(R Z4749 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),(R Z6186 u24 24),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,Z7090,Z2803,Z2803⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1053 21),(R Z4811 u8 8),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R Z6229 u128 128),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2841,(R Z7129 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z297,Z3861,Z297,Z297⟩,⟨Z1245,(R Z5120 u14 14),Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R Z6488 u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7284,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R Z5716 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R (R Z6627 u104 104) u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3262 u128 128),Z7529,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4564 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6081,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2694 116),Z6996,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3446,(R (R Z7732 u94 94) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3743,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R Z4858 u8 8),Z1114,Z1114⟩,⟨(R u46 Z2134 46),(R Z6261 u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7170,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z3976 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5188 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2332 46),(R Z6525 u94 94),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3117 57),(R Z7338 u24 24),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4312,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1489,(R Z5782 u36 36),Z1489,Z1489⟩,⟨(R u116 Z2568 116),Z6898,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3279,(R (R Z7633 u24 24) u94 94),Z3279,Z3279⟩⟩,⟨⟨Z884,Z4659,Z884,Z884⟩,⟨(R Z1737 u38 38),Z6105,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2729 101),Z7034,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3515,(R Z7771 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u21 Z1164 21),(R Z4906 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2194 u44 44),(R Z6360 u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2937 121),Z7212,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z455,(R Z4022 u8 8),Z455,Z455⟩,⟨(R u27 Z1367 27),(R Z5444 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2405,Z6561,Z2405,Z2405⟩,⟨(R u46 Z3166 46),(R Z7361 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z4408,(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R Z1523 u14 14),Z5870,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2592,Z6923,Z2592,Z2592⟩,⟨Z3327,(R Z7658 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z930,Z4724,Z930,Z930⟩,⟨Z1817,(R Z6140 u104 104),Z1817,Z1817⟩,⟨(R Z2777 u38 38),Z7058,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3575,Z7846,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3824,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨Z1228,(R Z5058 u14 14),Z1228,Z1228⟩,⟨(R u108 Z2258 108),(R Z6454 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2955 57),(R (R Z7247 u94 94) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,⟨(R u91 Z1392 91),Z5570,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2438 46),Z6594,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3211,(R Z7503 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z742,Z4508,Z742,Z742⟩,⟨(R u91 Z1586 91),(R Z6054 u24 24),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2678 116),(R Z6972 u24 24),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3385,(R Z7695 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z985,(R (R Z4757 u8 8) u14 14),Z985,Z985⟩,⟨(R u101 Z1898 101),Z6194,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2807,(R (R Z7107 u24 24) u94 94),Z2807,Z2807⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4831 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2074 57),Z6239,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2852,(R Z7136 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3868,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1249,(R Z5134 u14 14),Z1249,Z1249⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6494 u94 94),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3052,(R Z7308 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z566 16),Z4248,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1428 91),Z5736,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,Z6701,Z2537,Z2537⟩,⟨Z3267,Z7536,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R Z4580 u36 36),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6091,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2698 116),(R Z7001 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3470,Z7739,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,(R (R Z4865 u8 8) u36 36),Z1137,Z1137⟩,⟨(R u108 Z2145 108),Z6274,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2889,(R Z7177 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z406,(R Z3984 u8 8),Z406,Z406⟩,⟨Z1329,Z5210,Z1329,Z1329⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),(R (R Z6531 u94 94) u128 128),(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨(R u121 Z3132 121),(R Z7343 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z645,Z4328,Z645,Z645⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5788 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2574,(R Z6905 u24 24),Z2574,Z2574⟩,⟨Z3283,(R (R Z7640 u24 24) u94 94),Z3283,Z3283⟩⟩,⟨⟨Z892,Z4668,Z892,Z892⟩,⟨Z1760,(R Z6122 u24 24),Z1760,Z1760⟩,⟨(R u101 Z2740 101),(R Z7041 u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3522,Z7788,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3791,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z4953,Z1180,Z1180⟩,⟨(R u108 Z2201 108),(R Z6371 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2942 121),(R Z7229 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z475,(R Z4036 u8 8),Z475,Z475⟩,⟨(R u91 Z1379 91),Z5462,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,(R Z6570 u104 104),Z2414,Z2414⟩,⟨(R u46 Z3172 46),Z7368,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u16 Z725 16),Z4428,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R Z2616 u52 52),Z6930,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3352,(R (R Z7665 u24 24) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z934,(R Z4734 u8 8),Z934,Z934⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6161,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2790,Z7065,Z2790,Z2790⟩,Z3591⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1232,(R Z5089 u14 14),Z1232,Z1232⟩,⟨(R u108 Z2262 108),(R Z6459 u24 24),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2976 121),Z7254,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z511,(R Z4136 u14 14),Z511,Z511⟩,⟨(R u27 Z1396 27),Z5601,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u16 Z2445 16),(R Z6611 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3226,(R Z7510 u24 24),Z3226,Z3226⟩⟩,⟨⟨Z764,Z4524,Z764,Z764⟩,⟨(R u91 Z1596 91),(R Z6058 u94 94),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2682 116),(R Z6979 u24 24),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3407,(R Z7702 u94 94),Z3407,Z3407⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R (R Z4766 u8 8) u14 14),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1937 101),(R Z6201 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2813,(R Z7113 u24 24),Z2813,Z2813⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38538 ok38538)
