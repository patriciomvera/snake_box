import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s28771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12081004596) (lf 57349) (lf 57349)) (node (lf 163834346455074) (lf 9372063005305799114848) (lf 163834346455074) (lf 163834346455074)) (node (lf 8120967253) (lf 738678310154043418) (lf 8120967253) (lf 8120967253)) (lf 8389615675)) (node (node (lf 11543879812) (lf 774711505085333528) (lf 11543879812) (lf 11543879812)) (node (lf 134702859460773) (lf 103366106808380) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206689) (lf 1153030366996463686) (lf 15101206689) (lf 15101206689)) (lf 70926084087873)) (node (node (lf 981886983818403986) (lf 9150539910550412492830) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11658900734477227950108) (lf 1062963873282097232) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1126030764565946594) (lf 9445795918614033694780) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309873)) (node (node (lf 10773132748219717271556) (lf 1135009372222488634) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15302459524) (lf 8707754990291166740488) (lf 15302459524) (lf 15302459524)) (lf 141303419363565) (lf 3424627))) (node (node (node (lf 89070240841860) (lf 125356405981236) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025420) (lf 846751500763291656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569883) (lf 7305703371390492999706) (lf 14698569883) (lf 14698569883)) (lf 68727329366109)) (node (node (lf 3557007379) (lf 1117002668952191000) (lf 3557007379) (lf 3557007379)) (node (lf 1564823) (lf 1112485875990003748) (lf 1564823) (lf 1564823)) (node (lf 7315693667) (lf 7674692301558441803812) (lf 7315693667) (lf 7315693667)) (lf 3227907)) (node (node (lf 103914386186381) (lf 6862999535715749363752) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 6493884492663606050824) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104127590573) (lf 9445804936808404729936) (lf 139104127590573) (lf 139104127590573)) (lf 3440961)) (node (node (lf 125906229502117) (lf 1117019162968784998) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 7305604284502109274124) (lf 114912455614601) (lf 114912455614601)) (lf 111830139851395718072385586) (lf 11274838056))) (node (node (node (lf 2617319431) (lf 136352327729216) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 806234502648332300) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103053766813) (lf 8117504225823265783834) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196)) (node (node (lf 14429708439) (lf 900812294920142876) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 1062947930162167856) (lf 12953526441) (lf 12953526441)) (node (lf 7449927751) (lf 7674692308155511570480) (lf 7449927751) (lf 7449927751)) (lf 3293453)) (node (node (lf 10805829787) (lf 1035937876733116456) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 8781343808202534502408) (lf 12819325087) (lf 12819325087)) (lf 132507192058031) (lf 3244369)) (node (node (lf 15503515811) (lf 9150539925943575281722) (lf 15503515811) (lf 15503515811)) (node (lf 1513271053890756686) (lf 7674584201973245181964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9224480056518695862450) (lf 131951596797976))) (node (node (node (lf 9740061028098481635332) (lf 138553498501216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8855301943827497320616) (lf 806234503587856410) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698602655) (lf 891809493980594224) (lf 14698602655) (lf 14698602655)) (lf 2105473)) (node (node (lf 50031738724379) (lf 9297969746852769595420) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 1112518862949941308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120999977) (lf 9445723854422925869104) (lf 8120999977) (lf 8120999977)) (lf 3178789)) (node (node (lf 123708011454617) (lf 8855464068462118993960) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 8781388844198808289288) (lf 141300197728433) (lf 141300197728433)) (lf 8657969263) (lf 3309929)) (node (node (lf 3825541129) (lf 1117010368754810966) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 9445579719443640451084) (lf 1744981) (lf 1744981)) (lf 1040503) (lf 123155906297886)))) (node (node (node (node (lf 155655) (lf 14228488276) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 9150666049822886068324) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248285167640) (lf 936836693758705690) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 16980599003)) (node (node (lf 1294470) (lf 8855193843688383250456) (lf 1294470) (lf 1294470)) (node (lf 1098979476296319140) (lf 114359947362355) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 141302345474209) (lf 1153035864554602576) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904001)) (node (node (lf 4093878299) (lf 864785697729937448) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 1112519963803762768) (lf 106115557187741) (lf 106115557187741)) (node (lf 1639378441600868458) (lf 8781587036667273412678) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522869)) (node (node (lf 10773348927599102173188) (lf 126457260376166) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12027736550504854511682) (lf 8707800026287440527368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 141303419363505) (lf 3449251))) (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 1112497968739041288) (lf 7449485359) (lf 7449485359)) (node (lf 53332555767837) (lf 8781442897289941483546) (lf 53332555767837) (lf 53332555767837)) (lf 114852565098911132447113276)) (node (node (lf 10182981059645553180690) (lf 8855392002071987912728) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023575) (lf 1112503468176310308) (lf 2023575) (lf 2023575)) (node (lf 7315693605) (lf 7674737337554715590692) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 121506840682637) (lf 9297969753449839362088) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 8117197971152999383048) (lf 4362592315) (lf 4362592315)) (lf 1135037413930598572) (lf 3211591)) (node (node (lf 8412490009117514285188) (lf 1144050656337707128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 8781343810401557757964) (lf 876623) (lf 876623)) (lf 2007251) (lf 1144000075715338268))) (node (node (node (lf 11208302727) (lf 15436677222) (lf 11208302727) (lf 11208302727)) (node (lf 1369155862660497448) (lf 1112492471449255948) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 139103053717661) (lf 8707854079378573721626) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 204823) (lf 9150341751067296202780) (lf 204823) (lf 204823)) (node (lf 16711622825) (lf 1153019922709741616) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846502) (lf 9445579739234849751088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227925)) (node (node (lf 1319071) (lf 7896161319033439420456) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 891800696276959240) (lf 17114325151) (lf 17114325151)) (lf 140203773485231) (lf 3162451)) (node (node (lf 8486285992611741450374) (lf 8855392024062220468288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184725470445649) (lf 6936768482219049484300) (lf 184725470445649) (lf 184725470445649)) (lf 8389566549) (lf 92369446043676))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564863656) (lf 936847139119169562) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139653010899102) (lf 1071953479075741744) (lf 139653010899102) (lf 139653010899102)) (lf 70927023841345)) (node (node (lf 10404368998033204142098) (lf 9298023790048298139676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026805) (lf 1153057306910392380) (lf 35738222026805) (lf 35738222026805)) (node (lf 1621361843396968488) (lf 7674737350748855124028) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326245)) (node (node (lf 1008911880453079196) (lf 9150620980841263448104) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 8117360100739585015816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856716849) (lf 3260781)) (node (node (lf 101716705222821) (lf 1117018065336205412) (lf 101716705222821) (lf 101716705222821)) (node (lf 134155184283858) (lf 8781541968785162420236) (lf 134155184283858) (lf 134155184283858)) (lf 2089207) (lf 102265856147496)))) (node (node (node (node (lf 548899) (lf 15436447846) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 9372081028500401651824) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696388745191374874) (lf 1153009475872882714) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114816699)) (node (node (lf 1204243) (lf 1116987275789402136) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 120958292852828) (lf 1564857) (lf 1564857)) (node (lf 15504023779) (lf 1071986464424575084) (lf 15504023779) (lf 15504023779)) (lf 141303419248833)) (node (node (lf 51131384569883) (lf 1035922483570327592) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 1153042462899437660) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104396091627) (lf 9445723866517553774662) (lf 139104396091627) (lf 139104396091627)) (lf 3359035)) (node (node (lf 125905692565667) (lf 1117009267364134996) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 8781641045777941495816) (lf 127008023060679) (lf 127008023060679)) (lf 132507057660081) (lf 3391869))) (node (node (node (lf 9463472261) (lf 125356808634426) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1062947927477813256) (lf 12819243183) (lf 12819243183)) (node (lf 12839366271999406669852) (lf 8117414153830718210074) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 2080579607) (lf 8855401009271242670104) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 1153019921904435236) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681061) (lf 9445624768634053771300) (lf 130307497681061) (lf 130307497681061)) (lf 3227913)) (node (node (lf 990879889489084556) (lf 8855274917277769089064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 720660611901636616) (lf 4228341791) (lf 4228341791)) (lf 69826438291503) (lf 3162443)) (node (node (lf 2751782947) (lf 8486340042399976734772) (lf 2751782947) (lf 2751782947)) (node (lf 1486246157188972610) (lf 891800696545394700) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2023635) (lf 98966247473176))) (node (node (node (lf 1630343) (lf 131955623329876) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 990890333708189708) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135028616763703452) (lf 846766900637040676) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358985967)) (node (node (lf 101715631349897) (lf 954857689472204828) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124059) (lf 936852081955274803) (lf 4094124059) (lf 4094124059)) (node (lf 7584145509) (lf 8781541988576371720240) (lf 7584145509) (lf 7584145509)) (lf 3162395)) (node (node (lf 1302679) (lf 8265105207707556298792) (lf 1302679) (lf 1302679)) (node (lf 70922862567473) (lf 1071944681372106760) (lf 70922862567473) (lf 70922862567473)) (lf 1144046262788374702) (lf 3195229)) (node (node (lf 2751782921) (lf 9298167925027583557696) (lf 2751782921) (lf 2751782921)) (node (lf 16107839688) (lf 8707655913298387664908) (lf 16107839688) (lf 16107839688)) (lf 16712114389) (lf 105563585773596))) (node (node (node (lf 1155085) (lf 138554572243056) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 1062947928685772826) (lf 1532083) (lf 1532083)) (node (lf 6510321745) (lf 990895282852692028) (lf 6510321745) (lf 6510321745)) (lf 70927023743041)) (node (node (lf 87421711769747) (lf 8855464061865049227292) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 1112510067527876678) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 9445624781828193304636) (lf 7449976939) (lf 7449976939)) (lf 3260715)) (node (node (lf 303139) (lf 9298275998224501112872) (lf 303139) (lf 303139)) (node (lf 9445602263833815416992) (lf 7305757404690416893960) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70926084186193) (lf 3211631)) (node (node (lf 6789194545579406164104) (lf 1135043458961997944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430036119) (lf 8781587004781436207116) (lf 14430036119) (lf 14430036119)) (lf 1056889) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 126455514972206) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 98417029218312) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832853147) (lf 8117306067439661121562) (lf 14832853147) (lf 14832853147)) (lf 68727732019293)) (node (node (lf 1812127763) (lf 8855301930079440338968) (lf 1812127763) (lf 1812127763)) (node (lf 1564851) (lf 135805659250798) (lf 1564851) (lf 1564851)) (node (lf 15504007331) (lf 8117360116132747804708) (lf 15504007331) (lf 15504007331)) (lf 9482770506746634698944)) (node (node (lf 51131384569869) (lf 1144008874627416104) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 1153052358504087662) (lf 139101174472877) (lf 139101174472877)) (node (lf 139104127639725) (lf 8781641085360360095824) (lf 139104127639725) (lf 139104127639725)) (lf 3277117)) (node (node (lf 125905692598437) (lf 1080989266438127716) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457260597382) (lf 720660612170072076) (lf 126457260597382) (lf 126457260597382)) (lf 1085498367919390896) (lf 3383707))) (node (node (node (lf 1155205) (lf 138550948364346) (lf 1155205) (lf 1155205)) (node (lf 1071961176731410598) (lf 806229005090111500) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709890978005) (lf 8117459189826991996954) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069)) (node (node (lf 10268893319) (lf 9372026936926361485336) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 936847140595564592) (lf 12953526453) (lf 12953526453)) (node (lf 15906676901) (lf 9445669804630327558180) (lf 15906676901) (lf 15906676901)) (lf 3178765)) (node (node (lf 990895282853224588) (lf 8412580081105698816040) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575599) (lf 7305604282303086018568) (lf 12953575599) (lf 12953575599)) (lf 132507192090855) (lf 3293515)) (node (node (lf 11745435815) (lf 9298239976024551850036) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 1071944681640542220) (lf 7449747535) (lf 7449747535)) (lf 2056371) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (node (lf 106114751766697) (lf 1071955127001006092) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101288607) (lf 1062939682751217700) (lf 15101288607) (lf 15101288607)) (lf 17249067199)) (node (node (lf 828750302635278472) (lf 6862999529118679597084) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 990895284127760444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584145449) (lf 8781587024572645507120) (lf 7584145449) (lf 7584145449)) (lf 3293467)) (node (node (lf 123705863954585) (lf 9150593959243499175976) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 7305649318299359805448) (lf 141300197744801) (lf 141300197744801)) (lf 7584211053) (lf 3342685)) (node (node (lf 3825541157) (lf 9298239982621621616704) (lf 3825541157) (lf 3825541157)) (node (lf 14698586323) (lf 7674692288364302270476) (lf 14698586323) (lf 14698586323)) (lf 16980549813) (lf 131951865233436))) (node (node (node (lf 147336437276676) (lf 139654889193596) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094074917) (lf 98417297850404) (lf 4094074917) (lf 4094074917)) (node (lf 15101305041) (lf 936857584882286662) (lf 15101305041) (lf 15101305041)) (lf 70926889590849)) (node (node (lf 120407194820755) (lf 9150666010240467468316) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311901) (lf 1112519963132674118) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726115) (lf 9445669817824467091516) (lf 15906726115) (lf 15906726115)) (lf 3457327)) (node (node (lf 15235080355) (lf 864790096044884020) (lf 15235080355) (lf 15235080355)) (node (lf 14295834757) (lf 8781496930589865377800) (lf 14295834757) (lf 14295834757)) (lf 8657969201) (lf 3342703)) (node (node (lf 828759099802173576) (lf 9150593984532266614870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167513) (lf 9445723834631716569100) (lf 5839167513) (lf 5839167513)) (lf 136905708437688) (lf 131952670539816))))) (node (node (node (node (node (lf 155653) (lf 12483657786) (lf 155653) (lf 155653)) (node (lf 163834346553390) (lf 9372081019704308629600) (lf 163834346553390) (lf 163834346553390)) (node (lf 6510256153) (lf 792721505682587674) (lf 6510256153) (lf 6510256153)) (lf 8523833403)) (node (node (lf 11544002701) (lf 7822176175558769311768) (lf 11544002701) (lf 11544002701)) (node (lf 846777897163571364) (lf 103364831404092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 17248821409) (lf 990906277968969808) (lf 17248821409) (lf 17248821409)) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 8412724190796216795166) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11658900736126696718364) (lf 1062963869255565392) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1941613) (lf 9445804925813288452156) (lf 1941613) (lf 1941613)) (lf 3326257)) (node (node (lf 10773348927599102173218) (lf 1080969475228827712) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125358554284164) (lf 8781541966586139164680) (lf 125358554284164) (lf 125358554284164)) (lf 132507192107217) (lf 3506547))) (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 846775145363636232) (lf 1433647) (lf 1433647)) (node (lf 16846119067) (lf 7674638252865355120666) (lf 16846119067) (lf 16846119067)) (lf 68726792364093)) (node (node (lf 5704687641) (lf 7896161310237346398232) (lf 5704687641) (lf 5704687641)) (node (lf 2023615) (lf 846775147242684452) (lf 2023615) (lf 2023615)) (node (lf 6778806309) (lf 8117414159328276348964) (lf 6778806309) (lf 6778806309)) (lf 3260675)) (node (node (lf 121506572230797) (lf 7084360464600666636328) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697964) (lf 6936606350433440595976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135039063399416036) (lf 8781713149551467921500) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522881)) (node (node (lf 125906229436549) (lf 1135033561478299750) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 7674539165976971395084) (lf 14027399305) (lf 14027399305)) (lf 2023669) (lf 12482797626))) (node (node (node (lf 4764803079) (lf 138551351017536) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446953) (lf 806241099718197260) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218709) (lf 8707800036183045177370) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 14429642887) (lf 8412471988117571960860) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 1112518862144634928) (lf 12953526425) (lf 12953526425)) (node (lf 131407143526599) (lf 8117414165925346115632) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 10805829787) (lf 1080973873006903336) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 738678308946083848) (lf 17114325179) (lf 17114325179)) (lf 140203907735727) (lf 3260753)) (node (node (lf 11745419399) (lf 8855473085556978401338) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 8117306059743079727116) (lf 184724396580942) (lf 184724396580942)) (lf 2007157) (lf 136349643374616))) (node (node (node (lf 1188972293469052932) (lf 126459138850916) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1080961229026328744) (lf 806241100657721370) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 17114554527) (lf 936845490254381104) (lf 17114554527) (lf 17114554527)) (lf 70927023841401)) (node (node (lf 50031738740763) (lf 7084387479601361141788) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 1071960077420576828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8121098281) (lf 8781713125362212110384) (lf 8121098281) (lf 8121098281)) (lf 3195173)) (node (node (lf 864779649745649816) (lf 9150611973642008690728) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728417) (lf 6936768480020026228744) (lf 141300197728417) (lf 141300197728417)) (lf 7584211025) (lf 3178861)) (node (node (lf 97318121824421) (lf 1117015866312949856) (lf 97318121824421) (lf 97318121824421)) (node (lf 761941) (lf 7674737324360576057356) (lf 761941) (lf 761941)) (lf 974951) (lf 136350046027806)))) (node (node (node (node (lf 286727) (lf 14362706006) (lf 286727) (lf 286727)) (node (lf 130304007577765) (lf 9150666050922397696102) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 990879889287249946) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 1425542) (lf 954857689203769368) (lf 1425542) (lf 1425542)) (node (lf 1098981675319574692) (lf 114361223086160) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 141302345375905) (lf 1062970469076795484) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751857)) (node (node (lf 6241361947) (lf 109962706878504) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665309) (lf 1153035865829670992) (lf 103916399665309) (lf 103916399665309)) (node (lf 1639378441399517284) (lf 9445669823322025230406) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031)) (node (node (lf 95119098552483) (lf 131954818515056) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 8781587002582412951560) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507191877809) (lf 3187075))) (node (node (node (lf 106501) (lf 116560715481146) (lf 106501) (lf 106501)) (node (lf 7449600047) (lf 936847137911209992) (lf 7449600047) (lf 7449600047)) (node (lf 68725987057693) (lf 9445525683944693301274) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 10182981059645553131524) (lf 9150539907251877609496) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 9076653869361316282518) (lf 990890335318802468) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7852564517) (lf 8117459195324550135844) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 121508719763613) (lf 7084387486198430908456) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 8707493781512778776584) (lf 4362592287) (lf 4362592287)) (lf 1135039063399366828) (lf 3227975)) (node (node (lf 8412526037914533249156) (lf 8486529190285791756334) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745539) (lf 738678309214519308) (lf 745539) (lf 745539)) (lf 2007219) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 16107765872) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667154990) (lf 891811141905858572) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1135030266232520916) (lf 9445723842328297963546) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2089087)) (node (node (lf 1677910025) (lf 810742501396086812) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 1153057306105086000) (lf 16711622809) (lf 16711622809)) (node (lf 1108012517094375590) (lf 7674737344151785357360) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277077)) (node (node (lf 12819112095) (lf 8265096200508301541416) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 936836692550746120) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 3227993)) (node (node (lf 1384489) (lf 8855401031261475225664) (lf 1384489) (lf 1384489)) (node (lf 132506252353737) (lf 7305703363693911605260) (lf 132506252353737) (lf 132506252353737)) (lf 8389566517) (lf 11544002588))) (node (node (node (lf 756688309476966532) (lf 131956831289446) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 434227) (lf 936833392875012122) (lf 434227) (lf 434227)) (node (lf 139653010866334) (lf 1153018272368558128) (lf 139653010866334) (lf 139653010866334)) (lf 70927023808625)) (node (node (lf 10404369013426501156891) (lf 1117002669220626460) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 936857586157355078) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621361844068073512) (lf 8117459208518689669180) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3162411)) (node (node (lf 1008911880453079192) (lf 9298194933431208296488) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 8707655911099364409352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8657969261) (lf 3309933)) (node (node (lf 97318121808009) (lf 1080990367828803686) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761367) (lf 9445624755439914237964) (lf 1761367) (lf 1761367)) (lf 2023655) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107536496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915460010125) (lf 806221308240166920) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810651) (lf 6493992588950267789338) (lf 1810651) (lf 1810651)) (lf 16846250171)) (node (node (lf 188435) (lf 7822203197156533583896) (lf 188435) (lf 188435)) (node (lf 1515687) (lf 129754385875052) (lf 1515687) (lf 1515687)) (node (lf 15772459235) (lf 1153051257717391468) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171700960)) (node (node (lf 4093878285) (lf 1080958479844114472) (lf 4093878285) (lf 4093878285)) (node (lf 106115557138589) (lf 1071986465699643500) (lf 106115557138589) (lf 106115557138589)) (node (lf 132507057873069) (lf 8781713137456840015942) (lf 132507057873069) (lf 132507057873069)) (lf 3522875)) (node (node (lf 125906229436579) (lf 1035951071141085280) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497927) (lf 9445723832432693313544) (lf 118210990497927) (lf 118210990497927)) (lf 141303419117745) (lf 3416479))) (node (node (node (lf 11074084997) (lf 126456320278586) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 1112518859460280328) (lf 16040468655) (lf 16040468655)) (node (lf 12839492374438441861148) (lf 8707709964190497603610) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 2080563219) (lf 9150548914451132366872) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 846775148047990832) (lf 4362543129) (lf 4362543129)) (node (lf 15369789605) (lf 8117504231320823922724) (lf 15369789605) (lf 15369789605)) (lf 3260681)) (node (node (lf 990895282853224602) (lf 9297996775047603634216) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341883) (lf 6051225685288554807304) (lf 8523341883) (lf 8523341883)) (lf 110621361578709332567834702) (lf 3195211)) (node (node (lf 3154452519) (lf 8855274923874838855732) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 936836692819181580) (lf 1925339) (lf 1925339)) (lf 2023603) (lf 102264782405656))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 1112510063635562508) (lf 132503030849709) (lf 132503030849709)) (node (lf 1135030266232471708) (lf 891802896910827556) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249067259)) (node (node (lf 87971199107208) (lf 963864888726962204) (lf 87971199107208) (lf 87971199107208)) (node (lf 8254890043) (lf 936852088599216188) (lf 8254890043) (lf 8254890043)) (node (lf 8121016421) (lf 9445624775231123537968) (lf 8121016421) (lf 8121016421)) (lf 3195163)) (node (node (lf 1564831) (lf 8486466136592473571368) (lf 1564831) (lf 1564831)) (node (lf 11806492703664705601592) (lf 1153009474664923144) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1144046262788341934) (lf 3244381)) (node (node (lf 26940786647049) (lf 9371954901322555981888) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107962577) (lf 8781442889593360089100) (lf 16107962577) (lf 16107962577)) (lf 16712114357) (lf 116558702215196))) (node (node (node (lf 147336437276676) (lf 139654083887216) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 1071955127940530202) (lf 1466531) (lf 1466531)) (node (lf 8657838173) (lf 1062952876890751036) (lf 8657838173) (lf 8657838173)) (lf 70927023611969)) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 1062958375723958342) (lf 68723570860061) (lf 68723570860061)) (node (lf 893035) (lf 8117504244514963456060) (lf 893035) (lf 893035)) (lf 3309867)) (node (node (lf 319523) (lf 9372062974519473537064) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7674692286165279014920) (lf 581699) (lf 581699)) (lf 70926084186161) (lf 3244399)) (node (node (lf 828759099802173604) (lf 8265105231896812109908) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1108003719927611542) (lf 9445669791436188024844) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956283577) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 135800424562696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794259) (lf 8707601877799440515098) (lf 1794259) (lf 1794259)) (lf 70926889492573)) (node (node (lf 10403111059) (lf 963880281621315608) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 140749502152832) (lf 1466535) (lf 1466535)) (node (lf 15772442787) (lf 8707655926492527198244) (lf 15772442787) (lf 15772442787)) (lf 9482761497348356702400)) (node (node (lf 88521223397517) (lf 8412499016312405999656) (lf 88521223397517) (lf 88521223397517)) (node (lf 103915996946589) (lf 5682227753418909384712) (lf 103915996946589) (lf 103915996946589)) (node (lf 139104396091621) (lf 9445723872015111913552) (lf 139104396091621) (lf 139104396091621)) (lf 3309885)) (node (node (lf 125906229469349) (lf 1117018063457157220) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121478) (lf 6051225687487578062860) (lf 126458200121478) (lf 126458200121478)) (lf 9445818464107209818288) (lf 3441023))) (node (node (node (lf 1351813) (lf 123158187999296) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 1112473779751305228) (lf 1450033) (lf 1450033)) (node (lf 123709890977949) (lf 8707755000186771390490) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527037)) (node (node (lf 14429659287) (lf 774706007795548188) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 1112503468981616688) (lf 12416622761) (lf 12416622761)) (node (lf 16443547813) (lf 8707854084876131860516) (lf 16443547813) (lf 16443547813)) (lf 3195149)) (node (node (lf 1302559) (lf 9150449844055423057960) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 7674539163777948139528) (lf 12953575583) (lf 12953575583)) (lf 140203907735787) (lf 3342667)) (node (node (lf 11342766215) (lf 9150449853951027707962) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 1153009474933358604) (lf 7449731143) (lf 7449731143)) (lf 1859795) (lf 123155503644696))) (node (node (node (lf 9740061028098481635332) (lf 131955757547606) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030833321) (lf 1153057303689166860) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101255839) (lf 1071946882005975076) (lf 15101255839) (lf 15101255839)) (lf 17114816751)) (node (node (lf 101165808427144) (lf 7084360458003596869660) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001394393243) (lf 990895280101228604) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121016361) (lf 9445669811227397324848) (lf 8121016361) (lf 8121016361)) (lf 3326235)) (node (node (lf 106113677893785) (lf 9298167911833444024360) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 7674584199774221926408) (lf 106115557171377) (lf 106115557171377)) (lf 70926084202605) (lf 3318163)) (node (node (lf 2751766537) (lf 9298276011418640646208) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 8117414146134136815628) (lf 14295916691) (lf 14295916691)) (lf 16443547861) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 774704908015468568) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 98418103156784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17248821469) (lf 990900780410830918) (lf 17248821469) (lf 17248821469)) (lf 70926889394241)) (node (node (lf 837756402579759250) (lf 7822176178857304195102) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810909) (lf 1153030368271532102) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846266603) (lf 8707854098070271393852) (lf 16846266603) (lf 16846266603)) (lf 3178801)) (node (node (lf 1017911383462019235) (lf 1135006073687605300) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15369576581) (lf 9445579717244617195528) (lf 15369576581) (lf 15369576581)) (lf 7583965233) (lf 3408241)) (node (node (lf 828759099802157192) (lf 9150621011627589025888) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8120967255) (lf 8781713105571002810380) (lf 8120967255) (lf 8120967255)) (lf 140754200477880) (lf 136350717116456))))) (node (node (node (node (node (lf 286725) (lf 12886310976) (lf 286725) (lf 286725)) (node (lf 163834346553378) (lf 8855473108646722584676) (lf 163834346553378) (lf 163834346553378)) (node (lf 8120868889) (lf 846764701211131930) (lf 8120868889) (lf 8120868889)) (lf 17114833147)) (node (node (lf 11745353863) (lf 7895963151853741735960) (lf 11745353863) (lf 11745353863)) (node (lf 9002857885867424759972) (lf 108863664947270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 141302345474257) (lf 1062963872007028816) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002353)) (node (node (lf 1286173) (lf 783720904437121064) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 1112518864292118608) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314408036) (lf 8117504250012521594950) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375413)) (node (node (lf 10773348921001831055364) (lf 1135012670757371968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15302557828) (lf 9445624753240890982408) (lf 15302557828) (lf 15302557828)) (lf 132507192107185) (lf 3539315))) (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 846751504722788360) (lf 3288719399) (lf 3288719399)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 10182836931263069306884) (lf 8265096191712208519192) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1368215) (lf 891811143516471332) (lf 1368215) (lf 1368215)) (node (lf 59930162520101) (lf 8707709969688055742500) (lf 59930162520101) (lf 59930162520101)) (lf 3293443)) (node (node (lf 121508719730843) (lf 900818892795314216) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 7305541231908302716936) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1080994218402152620) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1144040760733057126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362699792520) (lf 8117261023746805940236) (lf 114362699792520) (lf 114362699792520)) (lf 2056437) (lf 1080947480969371672))) (node (node (node (lf 1122439) (lf 139650862661696) (lf 1122439) (lf 1122439)) (node (lf 1369129474381430824) (lf 1112485874379390988) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123709890928797) (lf 8781587012478017601562) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 1253401) (lf 8486258964412544385052) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1071955129416925232) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 8707709976285125509168) (lf 131407143297191) (lf 131407143297191)) (lf 3178773)) (node (node (lf 10805829783) (lf 1117002670025932840) (lf 10805829783) (lf 10805829783)) (node (lf 12819226783) (lf 792721504474628104) (lf 12819226783) (lf 12819226783)) (lf 140203773485287) (lf 3293521)) (node (node (lf 15503581351) (lf 9150620990736868098106) (lf 15503581351) (lf 15503581351)) (node (lf 184725470322766) (lf 8781388846397831544844) (lf 184725470322766) (lf 184725470322766)) (lf 8389599349) (lf 138548666662936))) (node (node (node (lf 110511187370119) (lf 131956697071716) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080969475564880044) (lf 846775146571595802) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139653010899158) (lf 990888685782925360) (lf 139653010899158) (lf 139653010899158)) (lf 70927023841393)) (node (node (lf 50031738707987) (lf 900822190524940316) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 1112519962461585468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361844068073572) (lf 9445795912016963928112) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3227941)) (node (node (lf 1008894837821505688) (lf 9371972902526925963304) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 7305703361494888349704) (lf 141300197695649) (lf 141300197695649)) (lf 7584210993) (lf 3195245)) (node (node (lf 92919941079177) (lf 1035953272043389028) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804051) (lf 8117459182130410602508) (lf 14832804051) (lf 14832804051)) (lf 974935) (lf 11544100904)))) (node (node (node (node (lf 286739) (lf 15033794656) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 9298276037806919712880) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241869907) (lf 1062937483325308954) (lf 6241869907) (lf 6241869907)) (lf 17114816747)) (node (node (lf 1425566) (lf 1008900884732313624) (lf 1425566) (lf 1425566)) (node (lf 93696104730989123072213014) (lf 114359947681872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1153045214430625952) (lf 1071977668331552860) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224686305)) (node (node (lf 33537051025421) (lf 1008900885806055464) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 1071977669606621276) (lf 103916399599773) (lf 103916399599773)) (node (lf 1639378441600868452) (lf 8707854103567829532742) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408183)) (node (node (lf 125905424130211) (lf 136352865026168) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 9445669789237164769288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419347153) (lf 3219847))) (node (node (node (lf 2483134469) (lf 117660227125306) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567662002214) (lf 1112503466297262088) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 68725718556701) (lf 7305757414586021543962) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180221)) (node (node (lf 10182981059645553180676) (lf 9371900836136794882072) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4362543157) (lf 1062947929356861476) (lf 4362543157) (lf 4362543157)) (node (lf 64328745918501) (lf 8707755005684329529380) (lf 64328745918501) (lf 64328745918501)) (lf 3178761)) (node (node (lf 121508719730829) (lf 900822191330246696) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 8781280757807751200776) (lf 8523358271) (lf 8523358271)) (lf 1957999) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 9150611976940543574062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 792721504743063564) (lf 876611) (lf 876611)) (lf 2056439) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 16644636792) (lf 1237127) (lf 1237127)) (node (lf 1369155863667154984) (lf 936847138179645452) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1008927827197329564) (lf 8781713113267584204826) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 14093889002893577470014)) (node (node (lf 204809) (lf 837764099160358940) (lf 204809) (lf 204809)) (node (lf 9150449853405299277976) (lf 891816092325429308) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1108016365720617126) (lf 8117459201921619902512) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293461)) (node (node (lf 12819095707) (lf 8486457129393218813992) (lf 12819095707) (lf 12819095707)) (node (lf 35738356260913) (lf 990879888079290376) (lf 35738356260913) (lf 35738356260913)) (lf 1144046262788374758) (lf 3490139)) (node (node (lf 22542605918217) (lf 8855446067257749012544) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430984) (lf 7674638245168773726220) (lf 131956429430984) (lf 131956429430984)) (lf 16980582645) (lf 98966515908636))) (node (node (node (lf 900803497552822404) (lf 136354877866086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 483379) (lf 1112503467505221658) (lf 483379) (lf 483379)) (node (lf 139652608213150) (lf 891816091050360892) (lf 139652608213150) (lf 139652608213150)) (lf 70927023808609)) (node (node (lf 10404369013426366930962) (lf 1135017067730141212) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 1112503470458011718) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361844068057128) (lf 8707755018878469062716) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3195179)) (node (node (lf 1008911880453062808) (lf 9371981909726180720680) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 8781442887394336833544) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7584194641) (lf 3342701)) (node (node (lf 101716168319113) (lf 1117019164847833190) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839151175) (lf 8117504218126684389388) (lf 5839151175) (lf 5839151175)) (lf 2023639) (lf 13423149096)))) (node (node (node (node (lf 1106053) (lf 16644407416) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1112466082901360648) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832853203) (lf 6936714446720102334490) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 221203) (lf 8855247886883911794712) (lf 221203) (lf 221203)) (node (lf 1515671) (lf 135805525033068) (lf 1515671) (lf 1515671)) (node (lf 15369789603) (lf 7305703376888051138596) (lf 15369789603) (lf 15369789603)) (lf 9482770506747171700928)) (node (node (lf 6241361933) (lf 1116987276863143976) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472885) (lf 1112519965682810988) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104127639781) (lf 9445795924111591833670) (lf 139104127639781) (lf 139104127639781)) (lf 3178813)) (node (node (lf 99517413531813) (lf 1117015864433901664) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 8781713103371979554824) (lf 126458200129735) (lf 126458200129735)) (lf 1153054011731837136) (lf 3539325))) (node (node (node (lf 1122437) (lf 131953878499386) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 1071955126732570632) (lf 16040452263) (lf 16040452263)) (node (lf 12839492372788973043740) (lf 8781496940485470027802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653501)) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 891811144321777712) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 8707800041680603316260) (lf 16443613413) (lf 16443613413)) (lf 3293449)) (node (node (lf 8117414157133615939724) (lf 7822284270745919422504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 6493947543058389352456) (lf 8523341871) (lf 8523341871)) (lf 110620845065368920025317422) (lf 3244363)) (node (node (lf 2751782919) (lf 9297996781644673400884) (lf 2751782919) (lf 2751782919)) (node (lf 1917146) (lf 990879888347725836) (lf 1917146) (lf 1917146)) (lf 2056419) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849705) (lf 1062947927746248716) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101288663) (lf 936838893184614436) (lf 15101288663) (lf 15101288663)) (lf 17249067247)) (node (node (lf 101165808427158) (lf 1080958479038808092) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228341787) (lf 936852084572684348) (lf 4228341787) (lf 4228341787)) (node (lf 6913040425) (lf 8117504237917893689392) (lf 6913040425) (lf 6913040425)) (lf 3244315)) (node (node (lf 123705863954589) (lf 9150548923247225389096) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421857) (lf 6493992579054663139336) (lf 106115691421857) (lf 106115691421857)) (lf 1144045712696983726) (lf 3277149)) (node (node (lf 3288670245) (lf 9150620994035402981440) (lf 3288670245) (lf 3288670245)) (node (lf 102157552558725185994768402) (lf 9445525676248111906828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980549861) (lf 123155772080156))) (node (node (node (lf 17985282052) (lf 138555109113976) (lf 17985282052) (lf 17985282052)) (node (lf 1466515) (lf 1112519960179884058) (lf 1466515) (lf 1466515)) (node (lf 70925010313297) (lf 1071960076145508412) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590897)) (node (node (lf 120407194837147) (lf 8855473069064303984668) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 1112518863621029958) (lf 35738221977629) (lf 35738221977629)) (node (lf 909419) (lf 8707800054874742849596) (lf 909419) (lf 909419)) (lf 3326251)) (node (node (lf 11208532131) (lf 9372080988917983051816) (lf 11208532131) (lf 11208532131)) (node (lf 680003) (lf 8117414143935113560072) (lf 680003) (lf 680003)) (lf 62129722499121) (lf 3285391)) (node (node (lf 792726454291169416) (lf 9150548947436481200212) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510272597) (lf 8707854071681992327180) (lf 6510272597) (lf 6510272597)) (lf 140754200477940) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025444) (lf 806234502379896840) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 2056411) (lf 8781388854094412939290) (lf 2056411) (lf 2056411)) (lf 70926889492541)) (node (node (lf 14161240211) (lf 1008916277895102488) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 140754065555584) (lf 1466519) (lf 1466519)) (node (lf 1053968771944571042) (lf 9445525689442251440164) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3162371)) (node (node (lf 103914654638235) (lf 8486285992607378423848) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971885) (lf 720652915320127496) (lf 139100905971885) (lf 139100905971885)) (node (lf 132507057823917) (lf 8781713142954398154832) (lf 132507057823917) (lf 132507057823917)) (lf 3350935)) (node (node (lf 125905424130181) (lf 1144039661221429348) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027399367) (lf 6493947545257412608012) (lf 14027399367) (lf 14027399367)) (lf 1153054011731607728) (lf 3473791))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 98417029251084) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053766869) (lf 8781541976481743814682) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 10671546515) (lf 774711505353768988) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 990890336124108848) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260004) (lf 8781641061171104284708) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301)) (node (node (lf 157234323775510) (lf 9371810772940340330536) (lf 157234323775510) (lf 157234323775510)) (node (lf 17114341567) (lf 8117261021547782684680) (lf 17114341567) (lf 17114341567)) (lf 132507192090799) (lf 3178833)) (node (node (lf 15503532199) (lf 1135017069743407162) (lf 15503532199) (lf 15503532199)) (node (lf 1712209) (lf 6493992581253686394892) (lf 1712209) (lf 1712209)) (lf 1859763) (lf 125354526933016))) (node (node (node (lf 1188963496369373188) (lf 136353804124246) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132504104607917) (lf 98417029365786) (lf 132504104607917) (lf 132504104607917)) (node (lf 17114603679) (lf 1153011675298791460) (lf 17114603679) (lf 17114603679)) (lf 17114718399)) (node (node (lf 1269787) (lf 900818891990007836) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1112510066856788028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8121098341) (lf 8707854091473201627184) (lf 8121098341) (lf 8121098341)) (lf 3440927)) (node (node (lf 123705863938201) (lf 9371954888128416448552) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728441) (lf 8117306057544056471560) (lf 141300197728441) (lf 141300197728441)) (lf 62129856946257) (lf 3514795)) (node (node (lf 31339370061833) (lf 1008923977697722454) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430134419) (lf 8707709956493916209164) (lf 14430134419) (lf 14430134419)) (lf 16443547829) (lf 138548935098396))) (node (node (node (lf 94568470126724) (lf 8486204919017992585240) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916265447589) (lf 135801498501168) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101304993) (lf 1062958374448889926) (lf 15101304993) (lf 15101304993)) (lf 70926621089857)) (node (node (lf 981871590655615122) (lf 8264898036627138740254) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658630518499585720348) (lf 990906279244038224) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040943843) (lf 9445723861019995635772) (lf 16040943843) (lf 16040943843)) (lf 3211569)) (node (node (lf 1351717) (lf 864793394579767354) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 7674737322161552801800) (lf 15302557896) (lf 15302557896)) (lf 70926083956785) (lf 3482023)) (node (node (lf 7181131823) (lf 9150666047623862812768) (lf 7181131823) (lf 7181131823)) (node (lf 6510272537) (lf 9445795892225754628108) (lf 6510272537) (lf 6510272537)) (lf 8523849851) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 1638572) (lf 548869) (lf 548869)) (node (lf 103915728511141) (lf 9150621013826612281444) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120967193) (lf 891800697484918810) (lf 8120967193) (lf 8120967193)) (lf 16980599019)) (node (node (lf 11678236806) (lf 8264898033328603856920) (lf 11678236806) (lf 11678236806)) (node (lf 1098981675520925874) (lf 135802974896198) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890896033) (lf 1071971071261786192) (lf 123709890896033) (lf 123709890896033)) (lf 141304358969585)) (node (node (lf 1946378253) (lf 837764099965665320) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187757) (lf 1071971072536854608) (lf 106115557187757) (lf 106115557187757)) (node (lf 1639371844329750628) (lf 8707800060372300988486) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3424565)) (node (node (lf 10773348927598900822020) (lf 125357748748388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8117504215927661133832) (lf 1630279) (lf 1630279)) (lf 141303419363537) (lf 3252619))) (node (node (node (lf 73733) (lf 138550545711156) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 891811141637423112) (lf 4228259887) (lf 4228259887)) (node (lf 68725987057749) (lf 8707655920994969059354) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700)) (node (node (lf 10182981046451145162756) (lf 8486457120597125791768) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 2023591) (lf 936847139790258212) (lf 2023591) (lf 2023591)) (node (lf 7852630117) (lf 9445579732637779984420) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 103914654638221) (lf 8412526037910170271784) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 7674476113383164837896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1135039063399415980) (lf 3162439)) (node (node (lf 8412526040113757855906) (lf 1135039059036438640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 8707556834106585333772) (lf 745551) (lf 745551)) (lf 2007267) (lf 94568469520412))) (node (node (node (lf 10134560903) (lf 15302459492) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333678120) (lf 846775145632071692) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 139103322218653) (lf 9445669799132769419290) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 1677910025) (lf 8855193845887406506012) (lf 1677910025) (lf 1677910025)) (node (lf 12416524441) (lf 1112519961656279088) (lf 12416524441) (lf 12416524441)) (node (lf 1108016365720846534) (lf 8781496952580097933360) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195157)) (node (node (lf 12819112095) (lf 1135017068535447592) (lf 12819112095) (lf 12819112095)) (node (lf 17114325167) (lf 846764700003172360) (lf 17114325167) (lf 17114325167)) (lf 131407411994799) (lf 3342673)) (node (node (lf 15503515783) (lf 1135017070146060352) (lf 15503515783) (lf 15503515783)) (node (lf 1513271053890756686) (lf 9445471633052583362572) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566565) (lf 139648178307096))) (node (node (node (lf 110512261111943) (lf 136354743648356) (lf 110512261111943) (lf 110512261111943)) (node (lf 1080969475564880040) (lf 936833390257528858) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123159933796510) (lf 1062946279820984368) (lf 123159933796510) (lf 123159933796510)) (lf 70927023841377)) (node (node (lf 10404224882845128286226) (lf 9297996768450533867548) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 1153024870713393212) (lf 1548349) (lf 1548349)) (node (lf 1621357445350457384) (lf 9445804919216218685488) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3309861)) (node (node (lf 8265006124671624773784) (lf 8855473075661373751336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 7674638242969750470664) (lf 141300197630113) (lf 141300197630113)) (lf 70926084202545) (lf 3244397)) (node (node (lf 97318121824393) (lf 1080989268317175908) (lf 97318121824393) (lf 97318121824393)) (node (lf 16443482325) (lf 8707754992490189996044) (lf 16443482325) (lf 16443482325)) (lf 2040055) (lf 98967321215016)))) (node (node (node (node (lf 548883) (lf 15302230116) (lf 548883) (lf 548883)) (node (lf 130304812916909) (lf 9372063014101892137072) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241869851) (lf 1071944682580066330) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 11678236806) (lf 1080958478770372632) (lf 11678236806) (lf 11678236806)) (node (lf 1515699) (lf 135803645984848) (lf 1515699) (lf 1515699)) (node (lf 6913040483) (lf 1153042461624369244) (lf 6913040483) (lf 6913040483)) (lf 141303956250817)) (node (node (lf 51129237069837) (lf 1026915284315570216) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 1112519964609069148) (lf 139100906021021) (lf 139100906021021)) (node (lf 132507057873125) (lf 8781641079862801956934) (lf 132507057873125) (lf 132507057873125)) (lf 3424567)) (node (node (lf 99517413499043) (lf 1008922876307046484) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 8707854069482969071624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419347121) (lf 3375485))) (node (node (node (lf 303109) (lf 123157785346106) (lf 303109) (lf 303109)) (node (lf 11879702695) (lf 990890333439754248) (lf 11879702695) (lf 11879702695)) (node (lf 12839492374438441861204) (lf 7674692296060883664922) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719085)) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1071955128611618852) (lf 3825639449) (lf 3825639449)) (node (lf 15906676963) (lf 8781541981979301953572) (lf 15906676963) (lf 15906676963)) (lf 3211529)) (node (node (lf 846764701413228684) (lf 7822257249148155150376) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 9445363544462503018504) (lf 4228341807) (lf 4228341807)) (lf 62129856897071) (lf 3342663)) (node (node (lf 8412526040113757855876) (lf 900822192135553076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 846764700271607820) (lf 876635) (lf 876635)) (lf 2023651) (lf 11543969816))) (node (node (node (lf 1368199) (lf 123159530176596) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 1112503466565697548) (lf 97318524526761) (lf 97318524526761)) (node (lf 1135030266232520860) (lf 792723705108496420) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 14093889002893308969022)) (node (node (lf 88520954929289) (lf 864785696924631068) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 1112497972228702268) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 8707755012281399296048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326229)) (node (node (lf 1302683) (lf 9150539916047970631720) (lf 1302683) (lf 1302683)) (node (lf 35738222010417) (lf 1062937482117349384) (lf 35738222010417) (lf 35738222010417)) (lf 1080995317913796782) (lf 3178845)) (node (node (lf 26940786663433) (lf 9150593972437638709312) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034097864) (lf 8117360102938608271372) (lf 15034097864) (lf 15034097864)) (lf 16712114405) (lf 102265050841116))) (node (node (node (lf 900812293645844612) (lf 136355548954736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482931) (lf 990890334647713818) (lf 1482931) (lf 1482931)) (node (lf 1843297) (lf 936852087324147772) (lf 1843297) (lf 1843297)) (lf 70927023808577)) (node (node (lf 10404369013426501148690) (lf 8486529180390187106332) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504349) (lf 990900781685899334) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925227) (lf 8781541995173441486908) (lf 1925227) (lf 1925227)) (lf 3244331)) (node (node (lf 1335331) (lf 9150666016837537234984) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 9445525674049088651272) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7584194609) (lf 3162479)) (node (node (lf 101716705222793) (lf 1117024662405972080) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430134471) (lf 8707800028486463782924) (lf 14430134471) (lf 14430134471)) (lf 2039929) (lf 116559507521576)))) (node (node (node (node (lf 1204357) (lf 16912842876) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 806229004821676040) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846135515) (lf 7674584209669826576410) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 679955) (lf 8855274908481676066840) (lf 679955) (lf 679955)) (node (lf 2023609) (lf 130853897502830) (lf 2023609) (lf 2023609)) (node (lf 15772475619) (lf 7674638258362913259556) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171569856)) (node (node (lf 6241624093) (lf 1135001675372658728) (lf 6241624093) (lf 6241624093)) (node (lf 106115557073053) (lf 1153051258992459884) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307900350637) (lf 8707854109065387671632) (lf 130307900350637) (lf 130307900350637)) (lf 3195197)) (node (node (lf 95119098552453) (lf 1035953270164340836) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661167575174) (lf 9445804897225986129928) (lf 117661167575174) (lf 117661167575174)) (lf 1153054011731837104) (lf 3359103))) (node (node (node (lf 11074117765) (lf 136351925076026) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1153019920025387016) (lf 16040583343) (lf 16040583343)) (node (lf 12839492374438441811996) (lf 7674737332057157451802) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224522429)) (node (node (lf 10671562903) (lf 9298239960631389061144) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 1112497971423395888) (lf 3825541145) (lf 3825541145)) (node (lf 134706081079461) (lf 8781587017975575740452) (lf 134706081079461) (lf 134706081079461)) (lf 3326217)) (node (node (lf 990895282651873420) (lf 8265006128515753967656) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 6936669400828223897608) (lf 12953575611) (lf 12953575611)) (lf 110621361578709332567638062) (lf 3260747)) (node (node (lf 6912548903) (lf 1135017069340753972) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 1062937482385784844) (lf 5436465223) (lf 5436465223)) (lf 2056403) (lf 13423018008))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 1112518859728715788) (lf 132504104607919) (lf 132504104607919)) (node (lf 17114603739) (lf 990882088713158692) (lf 17114603739) (lf 17114603739)) (lf 141304358887615)) (node (node (lf 101165338640520) (lf 1116987276057837596) (lf 101165338640520) (lf 101165338640520)) (node (lf 8254873627) (lf 1112503469786923068) (lf 8254873627) (lf 8254873627)) (node (lf 8121098343) (lf 8707800048277673082928) (lf 8121098343) (lf 8121098343)) (lf 3277083)) (node (node (lf 106113677910169) (lf 8486511172588747358248) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 6936714436824497684488) (lf 106115691323553) (lf 106115691323553)) (lf 1974385) (lf 3293533)) (node (node (lf 31338833158153) (lf 9150666030031676768320) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 7305757406889440149516) (lf 14430150867) (lf 14430150867)) (lf 16980549845) (lf 125354795368476))) (node (node (node (lf 17985404941) (lf 139654620758136) (lf 17985404941) (lf 17985404941)) (node (lf 1482805) (lf 1153019921233346586) (lf 1482805) (lf 1482805)) (node (lf 8657838161) (lf 1153024869438324796) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311925) (lf 1071965574978715718) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040960235) (lf 8781587031169715273788) (lf 16040960235) (lf 16040960235)) (lf 3440943)) (node (node (lf 15235063971) (lf 837768498280611892) (lf 15235063971) (lf 15235063971)) (node (lf 15369674953) (lf 8707709954294892953608) (lf 15369674953) (lf 15369674953)) (lf 8657969233) (lf 3309935)) (node (node (lf 828755251310133384) (lf 9150593983432754987092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120885333) (lf 8781641047976964751372) (lf 8120885333) (lf 8120885333)) (lf 1153058410315284664) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 806241099449761800) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794203) (lf 6936768489915630878746) (lf 1794203) (lf 1794203)) (lf 70926889361469)) (node (node (lf 945853788618670227) (lf 1035937875659374616) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564839) (lf 806241101328810020) (lf 1564839) (lf 1564839)) (node (lf 1876069) (lf 7305757420083579682852) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 121506840682651) (lf 9150368779262130241576) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905906333) (lf 6051162634893771505672) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091565) (lf 9445795929609149972560) (lf 139104396091565) (lf 139104396091565)) (lf 3375425)) (node (node (lf 99517413499013) (lf 1080990365949755494) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 6936669403027247153164) (lf 13490512009) (lf 13490512009)) (lf 1153054011597390000) (lf 3539327))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688745) (lf 135800424595468) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733455517) (lf 9445624763136495632410) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 7084306414808068325404) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 990888683031461936) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 7305757426680649449520) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 88521357615255) (lf 1026930677478359080) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (lf 140203907735783) (lf 3211601)) (node (node (lf 11745419427) (lf 8412670162993851039802) (lf 11745419427) (lf 11745419427)) (node (lf 62128917192783) (lf 7305649320498383061004) (lf 62128917192783) (lf 62128917192783)) (lf 1728691) (lf 126454038577176))) (node (node (node (lf 1188972292462395396) (lf 136354475212896) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607913) (lf 135800424710170) (lf 132504104607913) (lf 132504104607913)) (node (lf 17114554583) (lf 846773497706807344) (lf 17114554583) (lf 17114554583)) (lf 9445881521099734106302)) (node (node (lf 32437673631771) (lf 8855247889082935050268) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 1062952878165819452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7584129065) (lf 8781641067768174051376) (lf 7584129065) (lf 7584129065)) (lf 3522847)) (node (node (lf 123708011454621) (lf 8486529186987256873000) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 8707601867903835865096) (lf 106115557105825) (lf 106115557105825)) (lf 62129856946225) (lf 3211625)) (node (node (lf 3288670217) (lf 1035945575461994582) (lf 3288670217) (lf 3288670217)) (node (lf 981902380739747986) (lf 8781496932788888633356) (lf 981902380739747986) (lf 981902380739747986)) (lf 16443416757) (lf 116558836432926))) (node (node (node (lf 10470137988) (lf 8855148807692109463576) (lf 10470137988) (lf 10470137988)) (node (lf 134702859493557) (lf 103364830920755) (lf 134702859493557) (lf 134702859493557)) (node (lf 17248821457) (lf 1071965573703647302) (lf 17248821457) (lf 17248821457)) (lf 70926620958785)) (node (node (lf 981886983952629915) (lf 8855193846986918133790) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11658900736126696767516) (lf 1062963868517138483) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16846282987) (lf 8781713131959281877052) (lf 16846282987) (lf 16846282987)) (lf 3244337)) (node (node (lf 55528894308389) (lf 1080966176693944378) (lf 55528894308389) (lf 55528894308389)) (node (lf 14228717700) (lf 8117459179931387346952) (lf 14228717700) (lf 14228717700)) (lf 111225898279995991998988336) (lf 3391859)) (node (node (lf 163831125229602) (lf 9298276029010826690656) (lf 163831125229602) (lf 163831125229602)) (node (lf 8120885273) (lf 9445804899425009385484) (lf 8120885273) (lf 8120885273)) (lf 8389615707) (lf 11678351406))))))
set_option maxRecDepth 524288 in
private def p28771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c0448af9809a0fca438ce2d15f221c26c8c7650f1a1bf404682231ac521c61dc8e1d1c8a0ef411d86450b3e21c257cc3b91c3a38b472284831b220224046804f009a088c57c865508d2393e2358e4d8836392e2f683f29c870b4441c4af987520e9c57c8d1315ee0d64284816b02d21d8c3b28767018a041408d878b0f1a1e1c61e86d10dfa1b2404a8027014a092c17480ec9b230ee47088e430f1a1954357846908d60ecc20f85ed1b222f9c61d802500ea1b043ad86f31c9338e4047803d1c8f077c02f4d9187520e9c2848e270ec61da45f28ba10f161dd408886eb0eaa3642722ce411c8638ac68a8e2717d5390e6898e2717d1390670a8015011138fe3b48d5f086538f60ef824c9c5b0ee470e8c811c2631fc32a87630eca1da43c5878d0eea1bac39f87551c5a11a471dc46f079138b61dc8c7f0caa38b463d8a87074e0ecc20f8c070222364621a83e11c72023c2aa8015009e36441c24e398752088c71bc2d1040538d620984689c671e3437e824b1c63088c0464e2f97062e14715c4130caa38aa6fbc3b90752320463f8df70caa31ec716c4131c5711ec2344e299c422d2270ec3a91c3a14243b2878d0e7e388a713c0251c0d387667683511c4e31f404480151c2a343423a8e1c9c4f33b411d8be71c221e3437e824b049a088c0e5808f0036005400e8045170200940e98075195a1b043ad871b1c4a041408c810d1a1a192461d4e25860609dc11081a49c4711dc1e44e119c22388602280889c3b33b408b8e1c9c3f107c07e4e1d874e10cc70dc7550eea1d0c1e44e198d861c743a383c89c2f33c432a8cee9c2b04a403f4e138752142463e4e118d761d941d4850917022f9c707c02500e938361e48e0b849a38266ec87449c0f0ea46f44e058bda17a42364e038bda17a42324e0185a231d26ffc29b0b7a13226fec0730d721aec3c5878d0da21abc074800900bd37ee119808a9bf3009402f4df798fa379c5d84df58292053c60346d78eea1b5a6f9c149029e302a45ac5890aa102ce07580ed016622d409e4df18f161b446f7c2d101d537b632a84689bd707546b64de99bbe01d26f3c623023237962848de39a5a01da1acc35906ca0aaa6f0c27504e600826efcd2d0a1137760ef87ec9ad700940ef8d6a9bb7072c126469b8d36150c34b4dd98eb61c026ebc14908cd37563a3875907860e9c21842c780de01b416380d49ba705140a382aa9ba300d41c04dcf805601e469685069b9b1d6c3b54dcb8766119a29dc53b07690b2616481f89b9309bc15e82869b8f14740d0821c85bb09c416e4dc58b0e0f4a6e1c1711a9537063c586ac9b7f11f42274dbd80ea1aec3c686af00b91cee39d83b09b7701d46dcc3c306831b0c38e874685bb0d0416e4db78f0e1ac26bcc5e71af117ee2f385fa9b6b1e343b24db3816e035216cc26d01be0b623ccc26d05b11e5e3cc87969b6302540744daf81d236b669786b89b5703046d4c3d707e5369e01580728e471c8c39287948e0f1e2438347118f321c426d2c10f166117de2f385f68acf15f42b985671a39368e2ea851b0c7d36661a3854e974b17546cc48b5851a22d436e4709822e2e92355c6ab0e1136861378315057217641434d9f8bd63642145c26f0515367630286409b3714740d54d998a3619026cbc10b173136562ec86429b27179c2e982bf0bed364624884ca9b1f07142a084cc9b1b1774144428584de0a12144c26f0511362e27985089b13181432f488b912210044454d878176035a0e4c17503911b2e3ba86ca8c93106407e428384de0a0a322c6490b4a19126c2c2710c160b8a459c5e70b9e22ca49dc27105b924d62f38d848e3f24ec49a8401126d1c2e146870b0e3d35d62f38d7486e317ac0e084990991036e2d285b707d1034e06d829501a50db61b8829106d924f649e89370cda24ea6c2c2c90ba217e2507c9d7141a19a45074d838252360601c807e9aff0b1c0fc476189ce1a9e35387609afb085c01b80809af70b040fc829f06d535e616285fa8def00e41c0422d845a0a3437b88b58f121c3a3bec5e70ef91e7601c80808efb0b242fd46f985820b1c0b5464f8a76117c1da42098412020219ac5e1066a193c116879d0efa1be20fdc1bd099907d60fa829303f522ce16485f8914b229445588b307ea22d26bbc2cb0bf535d616585f892ab22bc4aa895907ea253a457c8af12a20fdc4a548af87f610044a448a5914622bc1fb88a491470fec20088a29ae712042354d71838a12442644d6f8b9e17d26b6c02d1ad701d41248d698d761e3437e4d678112022c037806d01820d14163819c9acb1e2c3754d6383be09226b0c6bf1abf1dd43aa4d5d87b217026adc5d50b81356601481db00bd355e35386f29aab13dc1da4d538b220f4a373c75b0dcd354620d85c09a9f160c27b85248ddb1e343764d4d883e0ed26a5c02d1a5601d26a4c1d31a8f010c02f4d4589ea08a41004d43858e07ca3bfc7930efd1c9e3c587269a831b8c69fc78d0d5d34f62af85069a7713cc2834d39851a1c14385c7990e1534de0f5806e9a6b1bac3c586b89a67160c1e84d3189822622067c0cf055534be3c586d09a5b1dac3ad86c09a57061435e86e58f0e1b92694c4a90a0d06762f581bd055506360c6819d0041349e6928a0b09be25a2692c4d109aa25ba0cbc1bd0991062e0c581970041) (ReplayFast.packedGroup 6 0x112a75ec24718d93a2e23782c787c610c205bc0b7058d385e1238ced10e23a2c675861b19e2385c2418c6c9d7710c4722c7510e7d385e1238ce9077233b44388e8b19d6186c70b8cf119de2b3c63681491c8a3a3275cc49f07c20e1275bc7650f1a1cfa75ac6990d260b141b48153046e11a41d985509d6705247108b71004a01d435d878d0d5e077c6b5805f1d63088c01e808e9d17091c11d8e8b1cca31b2745c24719d22f5c1dc8cef10e2185c7368cf118da05247108b71004a01d4361871d0e8e388a736ce2b02a239b26fac47f1b89344612586fd0f1a1aec577c11300ed091e4388df51d162bbc1238d1108fe3452688caef10e237d41238e8b0c4611fc6884e8786d20a8406b424790e237d45778e87079e091c6868039074601fc5c0810503be31f40a4811b011230ec01e83e3004e0334757c0951d5b0184755c0a71d531abc358c78d0d8d091e3118039074601fc5bf810503be31ec0a4811b0112023461c803d0446009c066809500c21abc358878d0f0e1b1c37f80a505ee091a752c7870d623202743c8711bea2bbc7528e87079e0e8c5c0802500ea077c6b586bb04461e3404586af1d4f00f402f4ea590e237d43118e8718f60524710808d16fe3a8e1118d6a9d430e8c6e84e9f87ce0f94724406380f2033435e8db700c53a7601d83849d3704ec0464e9988960f9c74bc3e51cf936ae32a84650bda36aa74ac4650bda3a4e06083f29d231e1c3644e8f812a03b26facaef08f2104c438861708960f3c57c844f020a37d2744c1b9047137d609d8c3f1bea3974368878b0d5a0e8c5a481df1d030334640c02700c530fe209847902922be6702846701120f5c57c4af184e20b7a577c8710c2e30fc5778d071d121874685847b0826113c0948c7895df21c41dc8c811d023a2c30b8149011a0224027804d15de188c57a8af31a263a3c68a4aef82922bbc5788d0f1a223a3e1ac82370906195434b816b05960aaa740c871190231f43118c7a990330fc11d8c811ccb04a47328e149b7f104c6df4df7808a00c40374c81877221c430b8df702a2320430e8c7c990331fc7368c809cfb39241da4e6d882611ec32a844b1cb311946d4c5ed1b51392627f84fd0b8137de2098c3f1bee048c07e801700fd37de4388df70c3a0d447248c3a9bef37dc7158c809c9339640464df7877231fa61fc871075230fc7438e89077237dc7368e8b1d0205247468e21083e39f401280750d821aec3ad878d0de61abc7478de71c9230ea747ce4918713a360a48dec9d17187430f8d0c9d13341c3118d049d0f2f9c3118be4987f21c461f8df69c5f384416886f10dae03aa61fc617074e104c23e844f0896041408f83e1187e2f8c7178c36987f0ee41d38c3f0c3a2f9c61d8e2f80ee00ac04a86b90d7a1e2c3c386d10d923a2261fc1491c42104c1d38e871c5e01dc01286b90d7a1e2c3c386d10d923a347158e8b187d3a361d38c3d1d170254744c0ed05e202aa728c015003a3942743cbeb1bda2fa2728c221035137de63c8c7d10e218746fb8bb11bea394c72886b89d0b0414085807f185a005c0a18e1e9b3b104c7158d9d08d134fe02f8d3f0ec937b62418dec9d0719742344e8187522fac68a8de71a2139fe29e83b49cfb0ea45928b811bce2dfa73dc6550aa139e62c38e778442235273ac4410769182e30582de9ce700c403f4e69823601fa499ce111b22142238bc78d0e2d24a649982e9125138e601380609c6f01846e0cdc10dd538a61d387630ed61e2c3ad86d10d8203a400180789c230ea471b4d919aca1d8a438c23b1c2239a44388d911c2233b41d48e29027605046168e5d0db6142438e876c9c530ea41d38e4119d614243b487750eaa39c2438ce11047639a46c8814910e1384e24583d290e321c47088d9107520e9c7108e410112023400a803d0446384c03f811b1c52142461d80951c721bcc168875b0db203b2714c3a70eca1da43c687750dfa1d5412583511c5211bc24584331a2138a63b2878d0dfa092c1a5816b018a0e9c3b287690f1a1dd435787551c522dfc738c3e3086938a6013805c9c27390471083a9074e341c7148b7d1a0a14241a587630ece1da43c587870eea1b443648755086611bc0b4816b0236031461b8095004e03b417480a49c2336444388e13020a05247088e210f1a1bf47388481011a05a4111834b049539c66838be31c4e2df2737c221102539b61d48d1317d2379c6874e139b2221c470983a9029212047088089011a38843c6803d04461abc37e824b04920d2c0b580c51cda14243b5875b0d8201dc0ef8b249cdb2f9c5c0802500b939ae30882de9cd30414733c07f1ccb020c01b821c9c530ea47148d069cab11bc1e94e138752341c6f28be29b2331b47098d91021237d2719c089002a01fa709cc6d1b2204ec1d38e131caa37d2714c5091c661d926c8ce131b2238a26b1c6fd1ac5398e23f83d29cc30b4417f4e5f8e3a1b0a729c10d00ed21c643881491ca503be1d380ee9ca7394c6364e5d874e36c272dc045011539661118e390496395e375878b0df539566f887628ea31e343a84e5390e2384c3b18e518f161b4409d83a71bea03be168809501dd38b600a801d1c49387624f838490e30ee470e887119e22b3c70b8c6d09063942438c3b91c3a38b47108871170628a45c284830caa39462348e4588d6)) (q (ReplayFast.packedGroup 6 0x4d473c836d0c8a37c4474850906a230447148bba9c5b08ec7108e2d1cc311fc7304e2d875238b45a68de71639398632a858708d2107c09a8e769c5b08ec1b686451be2389c5dd83511c0308844c24df18c3a188c64741cf95fe02cc0e7813b08f2104c1d4814f1be2380428483d31c5a391e0228e7f011538b658e8e291661380623c84131c0137c61d483a71c5a142471387631be22e62716c4130c2e18747368a9d1c59073e23c84131c5611a470283a91c42391c58e81cf16a5391e11d836d1c5a389c5dd898386a2088429d89829c5b185c30e8a9b1d31380630b8dc695ff091c1dd8aff1c5a32441dd8e00938f27641e589c69c8300141004e0182760ea41d38c8d029e188c60785090ec61e2c3688e0101d538b60598479048e2bfc1e7814f027638b271cc0d5052608e2716c3bb181e3974368878b0d5a0e8c5a88e25819a010c0ef8e389b8f04bc2274aff848e2bfc1dd8e21011200546488dc716a20ea428487690eea1d543b2878d0ebe0e9c64681df086610d41f08385093e10042764dc78c46323257fc0b310e3104c702847908d20f4c0468af9068e112c1a6c6851b1102ce12383b710e202cc67a814915fe04141a68e3317b10d361db81491c422dcc7138617069a04546794aff848e0edc0598871077633dc67a823b07520e9c57f8bd91cca33cc6b18cf90c3614243b487750eaa11cc2194d63829220ca57fc3b7029238847658b7292671aec3c686af1c8d0d361db83bb19ee2b5c569847d02cf104c74c40b390e2052443880b3048e0eec1db83a91c823884044808d002a088c73481670e060d345c4893316750d3612383b710e202cc1dd8167069a358a381caff1a2e187c3814d63848e0edc059887101120054734808d044639041d4824b0dfa1e343b28d6315fe14226b1cec116070b446214aff8c3a188c4198d1a869b02cc4388089002a39a40468237048e0edc1a8834d0e0520ce044804d0bdf120c32a8e4f1d190d3649d822304760ea41a685ef0a111c0e044804d160a347c24186551d1a11ac20d83f28bdf1d943c68d62869b0bb417b8803106a207410e8541032a371c41987e909aa20c20b3c089002a39a404682231c820ea468e8d19188a188c49940b390e20524123887102ce0edc71080b3069e0d340898b26869f044c08b8bec869b0d3438184131c5617bc1a7470382262fba2f7c3a90c3a1424713876d0bde1c74381470182d20594161836a8bdf04141258223011e006c07e810917450d3e0898bf2869b38841a8834d164e2e3408c8e2b170d0d3617c8351069a0d3c71381191a2d0d3e5f68bf302223a3420f8ba2869b38ac5f98e271a3d02ce4388e21048e0edc0b383a901662c9c5c4834d1bce2e1a1a6ce21075238ac5c681cf8c3a3792059c24710e202cc0e783b704760d345f780770d821d6c380871b0496093411181cb03a6023c65a8015003a3b34712434d848e21c405981cf076e059c11d83a9069a0edc1d483a70c3a188c5f68d1b00ee3a3436086b9083e1d6c3c58c411d7a1bcc3688eb2839f0edc0b3823b08fa104c7158e05039e2c045f780770d821d6c380871b0496093411181cb03a6023c65a8015003a394471241cf876e08ec1d481cf069b389c28487650ed21e343ba86fd0e32092c12682230396074c0478e2d1781073e1db86170c3a3982059c8711c42091c1db816707523b240598b27170e379c5c440b3848e21c40b383b71c423b241a6834f06a20d2c1d38ecd0bde2bfc5818bef1a3e00947468077083e1ae435d8c430f161e3416886d10d5e02cc0e78d468bdf21c412383b707520e9c28487650ed21e343ba86af0ebe1d547138bed086a0f845f984830caa3a3420e85ef0c8e17540ef8d4700460e122f7c6970bde077c6a384ed00463872766c3b71d9a188c7658bee9d9b0edc5f68ecb804a01dc35d878d0d5e3b12764c351076e3b247158b8c9d930d441db847d082638ac7028d1f17e62c2c7138e518c2e3a620b3c3bb076e2fc408983a9076e0eec68e8bf1029238845c5802500ea1b043ad876b0a0e127c35e87870d921ae43c586d10e02389c6f38d190476059c125824d0446072c0e9808f1ca232da0b3c3bb076e11f41d3834b05da0bdc7478c45023e19240b38091018a0292438c247076e21c46374ec7826601fa71fce3f0a113b160ef8d4690e3091c43883b719093b0e30f88429d673acc0764ec18752088c12586fd0dda080a75fc2d1188d3af61688c409ce300740d4487190e2091c1db83a91906188c28487690eea1d5412383b710e2320c08b8247076e21c464183a71ce13ad604e809b07e53ace00682049d37104c16782d11812053c7594e3d84463a6a438c24710e238f2759c12301fd38f61db8e3d19093ab60468e858a920ed2730cb0b1d3138f61db83a9191218741a885090eca1da43c687750dfa1c6471e814f181204247304e3d9c4238f45a54871848e0edc4388c849c2f185c61fce5d0da21e2c38a8e6090e3091c43883a90a121d8c3c586d101df0eec1db8c871c5604ec0a780ef181130b624f850690e3091c30b83bb076e39b4643448b8caa3ad2123c871048e33b45678acd1c2e3af461f8ceb0c3633c42458eb317ae0f8c0a48e851c4202245b88015007a013c026802703be39a41ac8c2d02d602540628eac987f3af470b88710c2e121e2438413187e) (ReplayFast.packedGroup 6 0x11ec1df8c3f0caa122c232863101de1a241da47759766043460440ef877e30fc715813b0476073c2ab847b0916185c0a7877502a634543aa83a904823a6c0778d87840635ce6ab86d89a2b24ec11d822110060b446044c3f8eea0eec1df8c868eeb31e41dfc47b039e0edc2ba83bf048e38ac0a9814f127630ec168882e8eab30fc60446f38de60edc3aa46d38f1a1b4a3aac3a7151e320c21987570eb61c6c17f82cf05a2302420f81031d6a11b2379c3b707520e9c121824119062d2c21980430eae1d543ad87750de61acc720805e989b32143118c8295cb320c0888c0895bb072c12245678ace3482438cc850ae63222344c5ed020a11341eb8a8b1c910d361a68d070afa34521a6c5730aea342a123c2471a0e0ee468942478abe15d468441cf869a04140e780b3048e0eec11d86891cce04144c18c7510e22b624c1c41f029e3132438c41308f211346fa844f07a6175c4c1864102a221c256ccbaf0ebf31c40878c048da3077c64046c78d5e16b63c686ba869b073c05982470da20d34170c48102920f4c046808905c2150c02686c6869b02cc12381cf069a16b4639846f0da237d43af476b95b22b7415546eb833207d22d6c0b3048e073c2d6834d0da208ec73386eb0ecb053c099475f87520e9c6d546d1877608ec3688d73029238840468089009e01342cb848115ca2b8c11d875e8da30f4c2408c74869b02cc2d681cf048e08ec2098479069a0f4c3b58e671306048c09d81510a7611946d4844b0c2e391c63983a90a121d8c3b2878b0f1a1b443578e251cba2cda54ec0271a8d1dae059834d039e35cc12345ad839e02cc123823b0ed60524710808d044616b41dd8bdf1ad62de23b5c1cf175e073c63982470166073c6c38d731bea371c54e83cb0ed536ae6388dab1c7d1dae1d480770d821aec3ad878d0ed61abc283849f0952376c6e8838100762d5a6e3c3cf075201dc36086bb0eb61e343b586af0a12376c1d18dc69bdf00ec1c04ddb804a3b126e3cb7b0c362dd26d5cc770c3631c26c3c1cf01660d346d58d8718e536ae059834d039e2eba6c3c413016611e412381cf069a35cc1e982e1029e0ea46e386171bc935ce1dd8c74890f104c22641cf839e02cc11d8487020a1a22626c0fd161f006c044468989020524710808d02ca05a419c82c30e020f4c3448d871ae52bfe3118508953b08ec73749c7804a077c4bac0751ad209324b8c0251bf9121e05981cf090205240468089009a0f4c24382e10a861b1e20d8e4b1ae5196e4b8895b0cda25d2243c0b3039e12042438149011200541e98e69069a0134027803d011a388411d85970166073c24082470776196c6918b13172a2c546268359012a009c0ef816b018a0184357878d0d8e24ce1f180a68cb702cc0e784810446091c1dd83a91266188c28487650f1a1bf412580b3039e120411d834b0cb524ce11d8b0d161e1d7e1ac865b82d6035c1488238890f02cc0e7823b090e16b611088130902052404682371bea1c041a682e1083e04da243c1cf029202341118e21048e0eec2438bfb1ad62e52243c0b3039e0d340a48089002a02341118e21048e0eec1d483a7090e188c41d85090ed21dd43aa85ad0869195e24f81aa8b5b0f841d486230a121d943c6875f070a127c2d68b2d0802077c27645ad8752379a243cbf71ad62e421a6c149011a1204209848707a611a470282e1068e0d321f9c657046e1542181c04305bf00944998074839f02cc12383bb0476073c082830308f216b473381050e32107c0a78e0501fa03fc00d8275013a026c04783f3046e11b432d82de860708ec18185ad020a271c7338718938f107c0a780fd01fe11a474182751cd51c6638c811902222e6238ccbb5021a302a2d6c1050b5a1c640a78e328e3332340888c0e8b5b323408c8bb886070414209844f089a175c38c8d9d1b5619042d685b70cb60c0a438c65b1cb11c66438814f0212303a181ce9308c9073e0e780b315fe1c64181483b87520e9c3118e3e8e3337d4322823b06da1c646498c8b06a2187c4e3471988de0ea41d38df10a121da43ba87550866323c1a889c68dd71bac1e9430381662bfc0e78df50c8a08ec1b6830306a21c64645861f08e6274238cc351047637d41b68df110851bae04682e10112150c20d804d1c9611aa181c3d31bea0ea41d38c8f1926188c28487630f161b4437583030276053c6f78c10860702341708223083e384460841cf81662bfc0e783028c57211441d866d10810c0e209847907a60b840a8814f0276161c6498c0d06a23974368878b0a761c542328da905a2112c30b82fe839f2bfc0e78413016611e41e982e102a2053c09d823b0b0e0ea431583510c3a14243b287690f1a1dd437e8719060609dc73f808b002a007404083b50a76087427f84651b52112c5d28ddb035518ae1d48a9b153a304472e86d10f161d8c728850885c302342a18468839f0b840e78aff0c5602ca4c1ce7f011918ae11d8c8b0c56053c09a8e7906da191464983510c3e23a2315cc8b047639841b6864519260d4430f8e0085c3260c09d80b308f2073c57f823b02a6053c60682e119260d4470b8dc685c330345498e6d0b0e18ac170822105a225fa4c1c0b308f2104c0e78aff1c5611a411d836d1306324a6e3c4131b8d38a623c8dc4839f2bfc059823b0752073c716813b029e))) (q (q (ReplayFast.packedGroup 6 0x38845b9840d09e61424351861b1bda33e2206c3730f0633a20eec6c11b9a168466084f10a12141c30d86190c4238845b986b90d821ddc6ec8ad115aa0234044822300a214dc29a8249049633a424781dd065a0dcc1a986a30e42103438e45a18ede33dc71284f115a22b543608e5f1b9a1ddc6ab85090a0e1864310808d044614dc29a848f0402080c00883330e7610342d0840f0e261e621b3c1750041099e1b3858904cd38fe25984bb0b811c2e38583529c67173c24884bc9c5f195434c4ded881637b2716c7770a69385e697840f1c2e03a2712c11500ed1e6e146879a9c2f003c3514e11881e3a3a700c4c1071937fe1c68daf8a6a1ddc3964dab806607ac0354d67804a01ca692c3eb08d5038e0a480e28f2701446fd40e38f2633d407188bb8ade3302071c75d01c51e4e0a480e30eba38846608b7301661e0e0288ea3011d1a2630b8dbe83df1e4c67a40e38292038c67a8689091207ba344c0e319ea15bc344476f84660232344ccf50ede038c660816906ce07ba071c14908fa1844344876f19ea1b0435c8e5f1aae22ec67b80e30c92106407f801b059e023c11184f30405038e393823b19ea30bc3c18223046e24ec07184f30406080407080110e751e0e047803d00a233a4209878291771b046e6842509e2142428385c704521ddc6ec824b049214dc19682b10cd217f41a987230c4d228e028808e8f4f16b4308c02b00e90d0e308834315e1038e67a8071044213cc3d388cd1176038c351478588fa38d23b7ccf5023e30bc3b78785074e228c2b9855f19f236bc67b813b1c55228e66081490eb907be2b58cf883cf079c0f782aa8f27156467b479180a202223b7c11f185e00ac08280790d7234bc3c28e5d0276388467a8105005601e436087850752373c35c8d2f023e30bc72e813b0ede33040598d571bb201c45b98051011e088c12481cb03a632843c6c49f044208040b7878b807606a23c2c7850f1305247104787801608023c2ccf51be22dcc0158043020a01e435c83730e4e397c279873b0816052423e878388ce1e061f5838a8edf08ec344475d811a0224119805119ee0eec674475b808a359a3a6c02b1b551c0e1db87028e6b0edc1e2464d880e228a2f0c5e10c990e261b98388871f0dcc1c7438d86e60e32392c4d31a4909ee135827a87170dcc1c5460b84e2182a389c7250e251b7e39286de8e3b1e2439a428d8f120a32354c71d0d511bd638e86f48dd31c7437446db8e3a1b6a367c71d0d9d1cc63c687308d3f1e3434f46e38f1a1b8a208c75d08211d2e3c987908e371d6c38d46a18f0e1a823a4c7870e951cae3c3872a87ab1e2c1ea46a38f161a8a34ec78b0d391ce63c5876e8b431e142d047378f06168239ac7810b4110463a6841087ab1d241ea43b18e6e0ec2399c73507611cc639983b08e1f1ce41d846a38e620ec2146c70f0519004e35180128d3f1a7c00946a98d52004a352c6a500251a8635080128d3b1a74009468f8d1e35e26c4c5e91b11363e2f58d8e9aef179c6bb4d6f8bce35ba6b8c5eb1ae107ee2f581fa85cb09c417242e384e20b8a32fc5e90cbd17e62f385f88beb179c2fa409f84ea027a143c26f050d132e2f584ca899f17ac26744c78bd6131a0cbc5eb032d13262f584c8899b17ac266417b84e605ea2d9c5b31bfd37f66c18bd88d131a246f8cce91baf01446e3c149011136ae0838daa9b5f04140158dab812a36bc03c4d638be213b2364c03b07ce12ec1c24247882e091a344ccc115ae2b4c6c18bd90d1201143648105020e30bc0a08649010e005c04d8231045e0aac06881ef00d51b263648c4d82823882364ccf51b062f643648ca1095230fa364c035185e0254015804503d630fc035849f00f203141c286bd07c21e1c36480a691d708bc0e44871845e0aaa3bbc75b0eed1a2667a8d8317b21a241b3848911d604140b4814110e123ae6c18bd9070e23ac6268d15874a0e02626c49f187f13cc6e746899b062f64344810510e2050458786489607104c23e8dd68de708cc2a7468999f233d46c18bd9070e2b5c56988eb074a0dfc1c086890de523ae00a803b194212a46e784f11bf633da35dc78d0d7521c60838c2e8d771aec03a4047808e012415548338d7201e23bfc4f10a6d1d5626084e4877f009c1df4703804a1c0a386c0cd0e8e017435bc71d0d6d1c0e03986c38d861c743a383c48de72b5c6b785f111d611144f14689882611bc6b785f113de23ac2ca856788923a62245c0730d761e3435783bf819a01720e7c48507a5069e0218df881df03bc0d381cf0ade33d20d7c28d0b421dfc38641a7839e0edc2ba8cec803306bc00c81a6869b013c11a808a848f10542e04241801a03b2077c1cf01de0524120834d076e0eec2b382470c8a1c0c04682370112005411d8817044239a449d88391d7e15cc5814247839e03bc0a48241069a0edc04683bb0ace104c23e8e8508d109060778149048220cc0e78247077615bc68e424181de073c1db8d63048d03be0e780ef069a0edc43840ef81de122c120810513062b92120c1cf091603bc1df813b029e31341d387551812090471743bf877e073c3448655091603bc61f846f1c4231e462686f2987f022400a865508d2107c76343bf81de08ec1df46898916073c12383bb190d122e2bd81ce877f088409c87ca81df073c2ab823b0826) (ReplayFast.packedGroup 6 0x13c43994f8d8e7a0f027c5c0291dba1cd43a3c6b70e8d3dae2798f6a9f0319542354f6b8ada010c1db87350e7e1cf43a08db50e4e36dc2838f6b07191c0e1db8f810e053e26319844a9e0312e47804f878d5e1ab43718727030a13441c64f858d821ae43738727071a136426881849eff05c40c246bb876e00947bb86bb1efd3e0e39587409a4b13dc2c28233069a34942924f7f80861abc3948f7e9f03010c03986b90d7a1c9c6db8f7f871a13640d34f7d89e63dee2838eb70e693de60128d2d8a0e34b403a4f77804a3dd639a8f73868201d27b8c40f0e613dbe1db83b918da33bc7458cbe9edb0f143d3c7a70e7d3dae26a8d469ed312441cc4f678dda35127b2c2bd01a93d8e27b85509ec337046404f5b83b63d6a716ce2d0e1d3d7e1d286f69ebb08a47a14f5b805212a476e8d4103093d0e279873b0db61bd47a14f59865e08b27abc23701193bae1dd8eea9eab21c47a9c15101113d4624885c09e9f1b4c3768f439e8603a27a6c41d08363cc2385c4f30e16141a399c72b0e653d2e27987309e93054c7104f4789e608027a2c0311e713d0e00682009e830a9411c4f3d9e7a029a79fc44f089a175c30385c09e7b002402e4f3b8c263c7a79cc12300fd3cde10880809e6b0f5c1f44f3381b61402210c42308423cc2786c14f083e022404683b5003608c478681029e6312bc25a85c09e5f0254499475b80961d6a05bc0b700d93cb61fa838a9e570e941bf4f2982463602793c6d7002531be01c82088eb70e7c1cb875b0731038e0718c6e9e4b127c6a54d3d89e234f2791c5d5097921c6044887101153c8636787589e3f0cfc5784dab808a36aa78ec15102a60aaa438c34510e13c6e01980451a6d3c661ee8e4a9e2f04ec0444f15808a3c4e0a780889e23088c0454da78b5a369a787c13b0f213c363098af09e17104c2254f098d5e16b46b343df87de0f7a783c5590a0d3c1627a82009e07013402782aa9c030eec7004f018416006277fcca107693bf61a181029df700740d54ef99c92353277bc46d08ce3bd632a848c9de701541554ef181a61eda777c4f71a993bb625c8e609dbb076c6a34c2f857a0362071cc2f1b02038a16bcd570d490b5616a82d7035d33de2e9828693bf13044ef40e38f12038a679c34d1ba63882674c4bf09cd33061dd84c10711328627d84f90b812f662ee828a96e710641da48c1822a399a310c2470b8213ec1da40e39dba2dcc5ec8ca119e618840718b731982077c77081f5185e045446046219bae33cc67480430c423a2c67b462186e630bc31083bb09820e343948eeb89ea1cc2650cbd91dba375c6504d259b3e153a650cce916e6038c7708ca103b6349467b8ee989ee3b9e20983b49dcb07d43f64ee3803e06a2770c4b91bdd3b7e15f82869bf3074c363ce0f0d8e37e276ecdd707493b5e0ef85651dad3b6e0a0808e9db314541da4ed7819a320435a8dd91dab08a41244ed388421702768c6c700e93b3e2918ecd8c72091c1da460b867e182a692c043077613046924db1820e36c2245c043004a04542454e6189ee082c7304d1580763452617c789185d3b2e11483bb09ea15942608ec98a6a1dc43b986ed0e563514760c00b07193afe0f3806a9d7b18cc2914eb5873e12e46e84e67805a05c403c8d351a8937c634e8832985f37c473380e31afa32840b88b73004e046c617809506e6010c34e86ad01c635f465080271d363304758c1d3019a0182751c5df050d3a6e108879c9d2700ec25c83849d1705243b7427784ee02aa741c6830c8539fe11182489cf307d43f24e679cce2f6273bc089009a0aaa733cdd71ccd39be35e8e6d9b6e3a02735c6170869399e5b98025020a33a4021848a9ccb13dc730c5850a49396601880809ca3177c6e44d1589723452723c40f01d9033e06880ce9c2f397c0394dfd896a14a42eb83849bdb175c3214d259bf20e3467ac7270d59038e0a480e28ebb0f6c04f40e381c61d743c880ef19812b5e6ab820095ab19542324ad39b9a1a92568c095021603a2071c14901c5168630d85730a19123e0b8820081c733d424785a101c62f645698ad700721dbc1a6879101123884660807f19d201345b9810502360dcc0138c2f09e6103c04a873b0d461b3c3b1874f0d523a2c67c835902d6031449940a18142060245dc69d0d5a017a3c6c5db09791e0e02580208e43027c010471d893e155c28346a98c3615cc284448f891e33ca30cc4f302e21aa439d45a181c62f646c08cf719ea18642af8cc101c62f642478cf309e2046c617840f012a168230cc0e317b210340718bd90c323602385c6a30ec518862078983185d18660718bd90f2233a41b98cf5091e33cc67b84f1023630bc20780950d461d3c74584f10f2233a41b9873b0dea1cc43b887290b4233041148d450a6e002c3258d250715168601c879119d20dcc1048ca1005e05c439d86f50d523ac4100448f81c637f20f7c1ef040110360828d8083df1bd439d40e38292038c67a81ef0ede22ea159c5b71c9507be0f780e38292038a0eec2b30e15038e67a80e30eba33047108b730166014404782231c1e1b046ec824903a632840e583a91b9a141c6ab80710f19038e0718cf303ba04ec0a08c2f021e103435c8076881b038c679810f19ea13cc70b41dd81c633cc7128cf501c633cc2d08cc10d821ae46e681dd19ee)) (q (ReplayFast.packedGroup 6 0x65e2dd83e5082a3a4c65381db205a33e41ce9015203600541cc8d55076a065c28b890aa05b0f9420a8d55076a340c1dc856320f21454228844b205a31da83cd0071eda2f8283bc035073e0dfa818cd41030105661f08fec80db0114710803507460f3c0ac806c9f7b0e747008cf09e0f13c47834ad982e23ef21b3c56d0e69015602a83668e47180431343538e322b6215ac2b50b8a0bb430083530e461892569c4f302e22b4c2834f95825641da3cbc1eb03511c162e685f48bfb0cfc17245e1805e3e52196c5fd065a1c143cb85e084833594697820303fe0ebc1204dad881e40c46d68076a0ef18dc22746038c0617824bbc58512ed0a2615d85dd03360a2215fc5d3057d41d62bd83c4a0e7025405542bf857e17e2838c02d1b750f1e31e8526872711bc1e340c381860e4c6d44e878586056c743506f90be0ff43e1506d8ba235d20a5c659029611a2076c40f05a203b46b98fc8a0d70c5c1b65069820a0b1a833c03304fa07b40d2506588de11a2831c4f50a690ac612482b1049541860969054a0bf11c41e3505b82e23512074c41320b5026604c80b101d141760288020a0b711e42345055806e415282cce491dcd415e01b8213010138f620782d101da003471e5055842601f2829c2c106dd4146027823885ff0d4417f4fc989ea3f22827c03d1e21351e0218d46a09b12041e74d479a8e1cd2141c2bd0505412e0b882490dfa3764376874504020ea41e2477989ea05c429a8779040141261198e5aa08f103c07650459c8a10ca821c5d31b9139c600a8e70a08300741b88398a07f00a476e4daf877640624fdc3bb1b5e40624eac9d50ce627ea3bcc6f50ef140f61d0804b073140ee1e5885e89231244263503980c23aa40524cf599ea01827b9cf730789351e3a3805e875b010c6a38cf51c010bfe30f82fe87570eac00783ad01da0b4436c90379aae081281ac127041a01f2076c2d1022203b209fc09b027e03f2819c12700f940c608780e8a05f10cc6b08076896f12dc25885c09fb73f6c712502d82aa1e42815c62309e2377a814c2bd01ad409e1dc855d078d40962bd83c8a0470ee41e25021835200640bb82810b810ec627982d107621c3c36b8d5701da00347ec501f8432020a05bc045016e388271ecd2f1aca03ac71e81fea03b143c28b8912a0370e741be501980860e3280bc479079d05ae044816b009a013c1ac5015873a0dfa70bc4331c2e1d62809c1f5121540462eb83e8a01f18d4295500d86b607a41344f89882611ec7c44f599eb20812779c57b1ad5014e0298ef2a01700ac03983410e6940168028c7285a7053c08141af85a606ba804c5770791401e01c8384931f2654202898e8e871d0c1e1500586a2319a6dccdb900e5400e0288396a00333d46404fff8fb61f5c27087c89f533ea402e4efb802a3bea7fec3b90ad20f126dec0251b793fee3ed84010fa93a9600f81aa93d300d41c249859d4a1af24bcc4430bae18fa465c12d00f90bd62ba857119910bbe71f8e9c85d70bd417588cb05d2233a175c2f505d60bbc4bc497d93d2251426b894092ef082c7e248a1812a00ac45080ec85eb23344bb82f512f9260613c8a9e92f73fec4c2897b05d226027fdcffb12fa0bc44bc4ffb85da0bdc4bb40b983be076c55040b5817202d401049e38fea138c43249e183aa09e40c449dd8b023f12450c6d70d7e01e244ec5df0511202e406880b07f6205244dc89b13ba22741fd88a093bb0ffc1fe89e29137277444d840713c126f614785f885f70bec17789bc9ff3077c0ea8b5e93f30ecc4fbc5810a4527d626d88f493e71c443c749e989c613644f649e7876622962f585e90a991936452864d13ce0ff41fc89f693cf27d420189f88c9b101432683ff13e524fe49f89e913ce13844f749e989be138c4f4493f9286251426e893e9fef15ec39a4ff58b0e0f327f9c3e31fd93fc627883b90d453fbe2ba83c6916b195445a4fed822a38946b084309fd71cfc1e24fe9868a08e27f3c4710785350e036806f0372350a7f2c0311e6d3f8e096820d01053f8672f87789bbf377c03c4fdf86be0992324c11f0c911d6e01a875a95a3103c5684fdd828202227edc341078d3f6627982049faf16b47124fd580860e2a7e9c5411fa307142644fcf883e03fa304c0211bc206fc15546078c0e18241da4fcd802a00740d64fcb846e051c0464fc98452080a459c12908990e0e4598935070534b601684a91a593626028808a8d0b1a141a385431b1127964f289451282134c49f49e59f92138426d89e49f9327b426a89e89f8f15d439a4fc589ee149a7e1c02d00e93f062c2854e9f7f0ee42b183c49f7b12a46a54f8f86e63e3a7ddc4c11f693ee632a85529f6f010c7d9ce010ac63eca7dac4e70d4e1cb27d9cf830e693ec66e584650692197a7d7c4f70a453eb6209846695ab11ec56a4fab9cbe37527d4c74707853e9e6db83be9f4b010c1df40e18dda16b4279873100ee01d40708005040937c60b88df09f4700ac083809500e61ae435e87271d220e2c79683fd014d3e860a481689f3f16ec2804f978b5a3e5c39f83c29f3b13ec27c83e707ca17027cbc0430d721af43938db71f2d3e6e0b8869e8e1b009c3864f99819a029a7cbc05d07fa0e2a7cac095081e18627c9c56d1f2313cc25485071efe1ba6374876c9f1715b47c54f8f9c02) (ReplayFast.packedGroup 6 0x114a769c03301a23b4a871c40f076143861a88c88a1bf13c41dd86a28d231a441b64737881e3d2a208c4110e6d38f60888e3ca1bb0ed486dc61305c5436613c8180a1af072c0d550d588e20f22869cd57091d43462788508a19f11ec22550c78a960e6a1c9c39308c938e68638e3900d53fc62078ff09e830a847a04d879b0e039a71cce5b1ea63d2471c50cd84de09cc0d550cb825a0872864c3c51c13382412450c79e923d4c0f650c5854a0a4c06a50c3898242a20f6c1ed03ca0aaa860c223217942fe24f8d3aa17b13cc24750bb8e7e36d469d50b9881e04441d850b7867e08e2854c4f52151007e00f81a4a16b054c11b88a2a1670d1c19c8696961f053c5878102847f355c3738f7f047e123a858c4f31efe42be374850a84ef09dc0d65065846e054c047502784fa069229bc4f10e7e1dc481390650a6d026e04d8102a0cb192c83250ad82420872855cd91091d3cfe79f83b49fd31e447f48d88a15308a429a50a78276228a852c04500663782132c231011a0cec1324ee3820e04546054865802e3b8a3afc26f04e606b238cc0710e321d7a431c86310ca428e26b8866a14304646414f53809a3d4a219c40f021e10ca84fc04f10e14276118808ca13717ac2f68051073542660a080fe828f04540898c70810f08c40a38086a12f0ee41db8b82a12b0ee41db8c7ea12717ac1cd43c7841e0f1a782c1711e0942461dc85630781423e00c8fcd04aa022a846c0431c0141fe0f4907ea1170ee41db8d0e9eab01147aa410184ea09c40804ed383da01aa211c4231da542262ec8286a10f05240465085898227ea83fc27d003139de83f839a9ba7374c73b507f8bda03041554f5b864603cc1934df184c6099416081f69b7f18f40958dbe9b5b0d6c134432d8cce0cb24f0c02f13c12be60168df091431e4457c4703821e36b215ac6790569180e08388a087ab0094381414b8906052a1d5c0110755073e2c981ce86eb0dd41ea449b89363d6a199c3330c0541be2e885f89c23042c708506982a60d1c047489d80720dfa43cc2bd113902ee05d8da890ef13d4102484590ee211433c887896f7012c1d08b7aa0030e841e84fbd8832047c2274f5b8c26140276ec7291c0136666cc854c8f2f00cc3cb4dd5882611f42264dd18ada0f12009c6cb002534de1cf8dd09a07105c7984d018ade141a67ec143083e047407e4cf184320202664c3a3006a02da63bc47907a52dee0198d36832f065c5bd878918ed329e09d8e2095cf103c8348d80909304cc6c0438f843a1e7217ac6e50ddd082610b8528837b375435b86cf1e79065e104838f01c6065c68082f5037a167c4254209909200e41c780e3032e082468041bd90920e3c0718039032e34040de82098412329c42bc0291db906f61c780e3032e340442b856d10921e7402b8cc90b3e077c3fc81f503321df4432886f09a621ac1c881bd10b635fc1ff87c090af0e3c3dec05707490e3e424838f19921e743de8cf120f2094c6c447bd90920e3c66480390412329c0b881971eb634021c7c84900ae08ec83f81df1a060d3457386f7200e0e746788ae919fa07e46bf82951b520e3c437885d079641ba1c7c38f10ae0f2c3e083ff10b50e3e1c784070f79215e3dd83ff10ad33f63fc87f50ff60f2c1c787f295d317442fa438f8086134c1fd840720020e3a573c8490f3a077c83f823b0072015c573837f1ade1bac3fc87ef0ff60f2c20087f295cf127c424803900fe041468181df20fe065c6808ae915ce0f841bb85db079e11bc73e8cfd1daa1bf41248223011a055463b4ed58ea236d421883af0a0d340e0ef907f1a063ef437d8ed49f7b08ec0cb85971a061c9c1e8839d1f7a010c678507f832e15bc6804e7d87ca10e473e4be1877215741e2484997c22124071907f0d7633c283fc0e3032e3404012856d20fe33243c98d0321070ee47b9507f8ada404e6b58fd384463622424c84917c133a600a808a909341fc0129013194e37bc24f884907a242042ab8cc903be01d418186c119e21a9c6748398909341fc8098ca71bde12cc4248fd3073301441cc4fd387a23f4c6c448499a0633c426384c1109142062c583d0a0ff00941ce8cf100860c0c66480750d721c9c7008d030b160f4c2408c76a02b3b446ed5013832e340456cc1db15b13bfe22e85529dbb076c7c94197a026065c6788edd01c60edc35687271faa0fac63b8eff160633f277fc19719e23b7407183b71b6e1d047f34edd9dfe2f846be8ca700523a6c01c8cc903be40540cb8cf11dba0eb43578d030dc6160c27b8f7f076a127c20e83851bda148a80aceff17c2360c63b5013832e3e946784effa02633f4012819719e2104c77f8ca703b60eb46aa8d029dff104c5748ae709721b2474e83e51dfd404e0cb848b19e11d0e7d386bc881b357c3a14197a02a2f840cb8cfd2026038c238840d1d26329c0ed8e9b1992409483ec7471d0110360cb8cfd2026038c23883e1081a375435b86cf20f7009c0668f3c881b40542068be0a02b065c67e901301c63eae2388e25022a0f8c7d55013873a0f4480a859119920e747708ca703a6015c8095015873a3b84816901520f30e741e8502d8b220f4280ac51d0dee086a0cbd015032e2ba457383e719423b9a80ace93194e00a40ed9015200e2f8480dced11d0140560cb8ae915ce12d467cc4af0c41)))) (q (q (q (ReplayFast.packedGroup 6 0xeb232bc4c10ab2076c25484ad9f6a36ba252c20d0242020a115c04303b606be67a8e00812f09e40b8802f0d9a1b143738d570d3a061c0c090bd10ee025c04984a5095a07340eb822b035d176608b8623086d0b2e2ec828a810f1e2432b8087008a306c3c48725059636ac0f590491eaa0af47808c908e4b0b2c824808718de2ee4043804518361c9416590491e263d5472d8223181e15b40158107106630fc8938c748e4b0b2c82480d1190d0b2e3c482cb0caf0a5c154808701aa36aa24dc4f1077614d43b887730dda1cac7608f4685971e2404381eb1b5601141658c1b18de126c6648bb689370b2c0438c6f093601142b18f1b073e2ec42608c1b03d600cc6d58f551cb60af411190ef0cae1dc224dc2cb010e03446378bb28597021c0f58dab1e36011424d839f18360b2c6648c7c8597021c78d839f093621c4022856318360ee40f58dab00563c4c7aa8e5b0112301c8a582bd0596088c09d8fe1187e1c9424f8253211d195e6da86ed221a195c7a3449b90e20ee40438dab018a07ac0228c1b093613042b18f131eaa396c15e82231e02303427a85350ee21dcc3bb86b10e561d146609091012a041c1fa802b014d126e438855d008a306c1dc8f55008a396c11180871b560af41618f1309e2140c1b99049005613048af8e2d00f2102c082914f076a081c833849b0641332610584b900320af47aa4871810e011460d80d109ea3c4c7aa8e5b1812088c083802b00f220cc36080e31aae081c88390668e431a9c2754087806a011404385b10b5e0a9c1548f1302f61c820f3c7632219021e0228c1b010e03460368cc8810f1e2404381e72092316c068904910e23f943ce820d192205c401784f318ea12a42b68279030e1ba42834871a0922ee2068d049190d021e6d98045006a02240228087028a3afc06888709b67079c8248c5b03ce00b402290491e26396c0448c0f044604ec08380790e9a1b041d790d2994b127c7bf41e7808a079c60dc0351bc1270e0868811805a01e20f3c7891992079c40880311fca01148249163196a158c3ce875b041a32b465284c11e263d247108e5b183624ec6d9825305a2270a8b1c1e70eb6314c2ac90ab89e20eec2608e5b0446458a0f3ccc91022079c0188fe5008a42ac3ce875b041a341c676856304f23d4c7898f491cb645ac61d49b384f20b444d949b18ec6141a0f3c81100623f940229049070e0eec3ce820d098245bc7a98f131e92388472d81e7127636cc111806b05061de42b180e3188609e416889b0a2df13043ce820d1b020e1c0188fe5008a41242ac84a91e26388472d81331b66094c20983b5140a45b624985010b4a12f28b5c1e71276094c168806b050626ca408ccc9102127f62f889fc86830d047df47bf87fe1efa8b2c5630116130411184f522c7458c29a4811a2d64594022808b0eb6412411784cd1762158c408516ba2ca0ee47b6c5631ed93f863a68107075e3f828b4c289064d45965d9916518a9459e111807922bf13d436086b91aae1c9c8af5165a2ca396a6d9c1fb099a01ac1498db2a2cb0114111802d09ea123c6ab86c100f2041c7898c089023130443582531021458e3b887730dda1cac8afd15f040145860159108a2bf002c70050ab808a022c11184a90ab213c485585069fc301e47f0853491e312a44cb48df91e2231c0bf88dea2bb16dc320515b82e221da8acc279030d36b61078dac9ae735cc0734a3b947628e415551578be215845054997932e243c26d899aa2ab041c6185137822a44da58acb13162a0aaa32bc16f0cad454e5498a950555454627d865e84d3083c134514f820e044c602514d820603f408e8af084d3163c134444f8c6e113a8a5c107180d45262d385008a2b1454225514788fe354a4bec97d13de27ac26d8942a28b044c0838b36a287039c075800d22830ebc102513f812233f289ec1e903c60aaa89dc40f0869070e30481c3055501660c0800900b2029289cc113168d44de0898cfaa26b0e9c1d48eb2a26711e46a94f97876e3e5a898c20f201d121e23c8486a25f18f42944da59b4a2d32208cb5d021e2cca1f6c3ed08210d8616580d4867b0cf42a8426986c209a2896c26f04e60692895c1db1efd43e613790f8a25301440f184c511d5449e24f907ea24b0b447ec800d01cd18ae325862b0cde19cc42f42f585ea3dfa891c501076944862ac9084a1a31874868507f840e41fa88fc74517c129d65398a75055509861038260a23b357c21a405380a60fc41cd450589e21564282511b8226038a88cc5e90aa516561e58594a22f09bc1388320a22b0ebc21751138c3a37a2868c55b21a144466e68d8aa21f36d4887480185ee2002887c4f10aba1422886c4f10aba141a815c119205520ce168810d048220ca885c29301ad113e20c8125089d3c2e23c8f0aa213157484147818e4e1e04581498583a626147e14cf3808a3b4c679510782de080284cc11f08324262882c1152207186c6ef510183be0eb287fc177004143f627088f0a1f7071426650ef877243ba87cc2b9055543de01b90329fbb3f7473450f5819a042c05350f385a23f22878c149011d43be27885349fbb00547ee50ed9c9611b27c6cff10aba0ee47c64eb79d6e0f02819c213206543ae2f685e908d543a6311850c9c570524715464982821922873c5dd050d439672882870bb2) (ReplayFast.packedGroup 6 0x3f74678832d22fa074c7cb87e704f22b327cbc3731f2d0cb6559832d14c53e5e014826f0fce017c357827914ca3c0604a8f9a9d830ac41398275004200f460d802305360a3c1378a3115823b0455681f10052074c02f86af0b5a3f0c52a8d810fce049c13c8ade9d832b04158827304ea00840288af3183628c4011829b051e09c435d8a551fba40cc5388adf05a207e40ef87e89caf0fa48034a93856209cc13a8087004201445498a3115e6395c5568c6f0d76295272bc2b104e609d4010805115262bcc0438a31004600a47808a55206a3f7456f832d14e12a4e5498e9b04e609d401080511cae292c0438a130b7a0a6c26583ad1f82296272bca93005a01d435e8db704e609d40108051007a021c72b83bf144d395e01680750d721c9c3608d57010e0edc1c68f75097e3f047cb8ec114692a4e74d827304ea008402880871526082c5208a1d0d762a92549c02304e609d40108051010e46247458a1d154a3edc557498586be0c82439c20f1fbd20b60a1810280b3002c02c482384462a423d3c27104ea050408e80fa8b8f3514114857d9cae0922196c27104de45ea158c0151b8e008a11fc0cd1309008e2be8a93183645dc3d3882d047e45dc2ba8ffd07921cd41e28a85075201446c487911bc2088c01180751c0e1b046e68dd90a0e0ac412582490b8e4304196839b104614f423083b490471354435432d84e209bc2a0854b106a208c43982e90659430601d918a847f430411f882d0476306c6c4828f02fa0a6c0f891771f8616b439f85750afa1cd47bd9183843e1f92860d1771f861b046ab90c0a2ef08fc51e432d865a09ea853d0a70e9945ce1148b0c9cf7160473d4a918af637aa540c44101ea04d22bec82d047e28f42be8a8100ea16b439f8ffd152e13dc2bd823f147a01d42d6873f079211c47738a909503008c0168a79042a46224f0c0a3190115f6540882d0afa0d4454d823f147a460c03b85ad0e7e3ff454b858109ee1b043738fab152218cc291849f0972278453c457d847e28f45409183105a08ec14c828f06d220a440291770a3e20fc2be91731535467610b8e58a32f35f46788aa2a32b074c3f24843804e15ec0ef8d46905309c4137881f903e20a41788842a31728d40e98aae9ef7289c0e98aa4847f464c11f8f7b14f2462c8cb9193007a20b40e980291a83017c6a08f7e9ef7466c2798a92847f20b48c9823f14f2466c54990a5232a15d401c823b05360a3c139826f1ef6127c0fc81aaa33700e410b9188847f464c11f9197808a286211fd18b232600f441681d30052017c8cb823f0d69462e8c9882d23162864014857b232d462e24f86f7232620b42de85ab05360a3c8c58067099617e40ea91998ff6134c3fb5197905a074c6a3919580a22a1216bc2d71fb1464e01c8de0a32300942b68f72a31f0f8424f9006a2b305c40179158a31b0834099518b80621e0a8c4c27304de12e40d65187895246162b68506905b20b453d5183820a04540838a91020229728c0c1db1d0120b6043828f053a03642df8271230200e4637879d161e3cdc6f08a79041a2974549805102e22a045428e4b05a20edc3d9882d1fb20ff46ab8745078546060438a19147a00948c080511e022a128c0c08714320a3c14e80d904e609d4010803b14f2033401d829b051e07dc0ed87aca2ff12f41c247b7874a1eda8bec27104de285c50e8a2322f709e4168881ca2f334bc5684fc1846613dc7e04db9805636e23c1c27304ea1e0a587c41f161d306e0228c1a91d323a417888e2a2ef09c413787cf0f9a0ba43e85175843201f2080c419020145ce3198138a2e334bc823516b83b632020f4c0512136078c0f4916aa2df12cc280516b9e3a02228b1c03b1e55452e1cd8371092e00848a5809ea2bf16dc7cf514f82621eaa264c4970991452e2db8500a27317742e051278c1a197a867c73f1ba124ce00689329b5f37343a2905e9ac3358421b4cf5804a44220fdc1fb09220dc40d44187810e36bc0c38cf520cf3a6c5a74cf59b5e419c0c390cf0f3a00a40218373042208346398cf5181a083478650cf9d3631620c3d067219e36bc0439127168605c48728b43005e2d1c13c84a9030d449e6d790cf070e021c84687291b6a4434883c49f1ebd061e88686e9030d43be8868dcd0e8a3efa872c20d0f39434e6c0879d041a3c3409950cfa0ce36bc1b980871696315402180270f3a08340718cf51e1a302267ac17119e9419e6378dae9e370af48724daf9e36021c6d78b4aa093053c0474daf9e3636bc0438387211a1ca46da8d15190a13c42ac8c2d1fcb0e946f74fe180863ed60668dbc9f1f107c0a784669e373c6c0438fb716393d561c38d149e3736bc1c380871f6e34548b08b4e9b5f36bc62a80871f6e2d0a681c4151a053c067cb80749d8314bc7824daf875a36ba75fc107012a2be2716c413219d36be6d78e2d010e2c747d58b4c9c5b38b40438b1c9c5b36bc71683870a5a021c75f820f074a130420983b509f2131c4c44ebf810e00b41dd9139168e01e436086b90b5a355c393873f22b63c141688b31078a14bc1c6803d1e2538b60438b1d010e2d3c01683bb0aba3dca6d9c2cf020536be0438b4a9b570b3c8ad4cf5812a0b4435086ef22b5332620f814f01f90eb601483ac90ef164c1e9487185a2456a3b9c0430e4b0eec7c743ad83b6)) (q (ReplayFast.packedGroup 6 0xb142fc4ef1805244aa775c5931cc533ee88e876899cf04fc1688c0c99c313644b14a0599c228144b084d312cd281627084db1409338627184d709ba257a66dc6f50ed9334e3748d3a98d73d3428b83b4985714441da4bd5890205247a9808d07a6119c67d8e4a96df15442a681c509952b261d18d32825304a43c48c6a82532dbc5648bd51fc2334c6158ce1025231ac1cc805108fa104c0a4846920d20ed42a2912698572dbc6358ce719b63eac5ea80391fba01fc615810519c9339e094904d18d52b265648b6e835f06bc37b4ce5812a103c01391c69593009c63580391b0636047348ce1024e30ac1f18197012a43d4455d1710d8904a65b7802718d622ac5ea80390252336c1ce8e6919a6360c615804319c202541df83e30d5e1ac487a412996de22ac5ea8d8118d6041409481bd19c122ae4558cdb1f5633840138ac919ca3ba46738c9d87722b2e2b18f7295933eac67084131fc2334c1da8c6b08fa2b245658f97193a1b247da803d160605241f7846920b21834834865e9157009c1ce8cd300863b441df48a99152220c27188aa9d5f0f648914d71808635c26a4c6bd19ff36dc7488c3299f716dc20d867108d1119e233846b083a19c24f9c9f30f310aee13782bb055522ee1b9804311751c86390872c99db00a46a449d183be07545ab48eb8cde27423d3c03b0f4d078e0f188ea8653081c80642b586520ad2459c3731dd512c623e88b282ef12c40bb4985824e2612196c03b06591d6e60d875a998b163c89840bf817e3c62545c02315152c0602f8b0085ab09b416a4c73804e40e2619c0271e792f7686690208e6713d4399908c96ef18341da4ae18d4e1ad20d7cd89073205a41e8413fa39a04fc0d791cf1de104fe0d7813f209a038a0d7d1cf17ba00e48e68b772392331409f80e3073a33b402181df035e33ec639807f020a046c619802707c63aba56fcdf5032d06be09f80e317ba06bc1f390070baa3c2a0d7d1cd16ee04fc071839d19da104c1da91cf239233140ef804315c22b7c8e583e51c92009c0d78cfea39704fc071847917ba22cc6394bdda39233148e68b7717ba009463980750d7a36dc6ed91caa3a3074c6e151cfa39a03345bb51cd827e0344071422b805208aa8e4cc732392472e6eb8ceca39304fc07191c916ee12048438e8b07a6088c67f855709ea42128e4c13f00da038a8e3c3e3058e3c8487a42c788e20b1a09fc13f18e537de0cc8df6a38b3604573c10503790f562d6873f204904fe6eb813f17ba00e41ea8cfb1c2a31ca1eacced076e11c41e1873f0ea204fc5ee8c731fba2b9c619413f98e604fc676878907aa2dda89bc34308d504fe0828c73238a44dc20c813f0c923c6458151c5820e30ca459c4131165470e24083d2a3830d347e58dd2a37f0dcc86f51bd8ad2420a8ddc17103aa171a73fce7f1cb53ac60148eb082ef05dc261849ca05f00947b94d259bf601446924fa981a63d9e06687ae9ae30edc7d441bd804e11c406681bc942316ec25e45c78aca171a507d101211a00147b38728858716ec2d383e882d315046b8416582ca0b0c0b449db822a40ba4ecc119102114d62ac84c109e20eec29a46718a860d1c32f466ba03e08e2332c8450cca283c50889d88ccb19ac338866513b5284633e866f14212766335866313b1284633c8a1093a3198c33689d0a373151c0e284c8a36f041c6dc51b5a2e21d3a8d9d0070106148422842678466099a8d8c4930979153e2aa854f0caa167a8d7c2cf1f9146b610c88ca837b0f8c0de51ab9f3a0ed28d4c1211305469e37a873aa34b3c4c0a78b0f009e42dc04651a389e2157c57f51a1863e19128cfc14f08d13d4611182409c5f120c71749dd883610741d986550b022774292854d0c5e3d428cdc89d232f3a7c7734ff588fe3fd28c5cc2d200d46261ce8791079e116c80142c38586035a863c45f218d45f62c183d2a2f7043c6b3517787723f9a885c2190f394376171861521b943060909054a0bb01140474499838212642654f358ba23cd25edc4b91d412e7e5ed810b173d127627c849ca0670a94885475d817a03c43ae501f81160d140444fdf88ae0ed27d3c63313b93ace087807287bb0f7405f809e8deb1b6c37a8eb281c316b403a800701c13e5e2b6802d1a5a0ea47b94f2782e20b44017809507563c9c7084f859ffa15a439f8f730dda00146a2482d883e09c413a882c9ef700f411190f09c8f076c7234f01824e407a760c1d31ad93afe139827520b9040608f8100930b09c4137820d13092a4e03a8f851ee926064c08ab2948f075412447a785360a3c8c4832d041607e23d0c4d709c61fda061c1d50fd9017e54982b11d8209cc13a80211836008c2d5829b051e16fc02f80c303e1017e523805f04e609d4010803d1836008c137832d0f421f9c3638a1d04f2288c3d38ebf142d291e02f827304ea00840288c1b03960cb452386bb143a391e0ea8a1e948f3dec55a432d84e609bc25c81aa80bf09cc13a8021007a306c011805f065a360c7ee919b232e36045558a61143a041416880951c8e3e9c36a432d80be09cc13a8021004616ac2df8a4101873a4c77080c316060fa202fc28f18360a6c0be81f104e609d40108051007a008c137832d1426292c521802903a60dcc02f87e70d5e09e452387a71e0228e2196c28f053605f40f8802304de) (ReplayFast.packedGroup 6 0x28aa2e4c28f053608ec0fc85c90e2300ec86645c9851e0a6c11d81f90b9119de3fd87f709a61fd22e1c28f04760a6c60d81f90b8600ec2e445c39836114c33b84f30b8519de147829b047607e4139826f0356172614491828b870a6c147823b183607e42d585870bee3afc60d849f0aae170c50985c58a0e1db472f86108b8716fc14e81df0ff61fb41e583771c9622ba229c23b0aae0a6c1478a551602161c58b8c1b03f228c40ef845300763afc8668af3093e376c35a86a71ac5114e11d8aad043e4652213c5ab0b7e395a1aac05f1456160c5184315895229e4189c1271b010a260ef81d51439068e28e879c833b00dc86641939456162c50f416180563dd20adcab51eee287a072c82705d220e2067c3511051019634f80e51fb101265b481151641011e814879702c2056c1898315057a3d940ab83551b1a0a240d18049019e019402340cf88a6068c144837700dd01260b082bd1eca36340d182890bba056c1378193019e0ddc024806e8327056c0b084270f2e3d941b182bd1b1a064c0d1828906aa055c1898305062a067402385c30fa5011e137806f21d6011a2e1c0650b861f7c42985c51055170e2e1885f105e1f842e2c0df1f9e278a2e1c3f5080221740108fcf07b916c628791b0885b00ec1bf42d99dc6365c5da41e58ae615c466a4161a052056c188816110f2177c16c82bd04de079406a80cf86aa033c214c5b107d1079601981e4884f174c0ad82bd084d05860ad82bd02c2174c213c4290bed05860ad83111eca0584213442b8cee199c4d4442986c60352213c80d102a100440443598832105404f42d98f2e40a40ad8313062a114c43c831100660b640f2c1e503510b660ad826f1eca055c1aa90eb019d0a1e153909e85072c840ed8bbc833b10a4213415b857a0d640ad828303ca035a0adcda1057a33dc0ad828716c620dc15e819d06b20a7c1b4816116c61004417428782b60af40ce8359053e0da40b087d506d619840ab842b085a172417986010e461e3c38882870bba0b642e1840111fa138448145c3833a0af41ac829f06d2055c3f142d986620b62215c2bd033a0d6414f836902c2218447b815b9ca2215415e819d06b20a7c1b4815b02c23944229884f0faa0af40ce8359053e0dac330836902ae2d8c728842b0b8a24044e0833101be0bcc30087990e261e5414385c30e4517163ea842b057a06741ac829f06d619841b4815702c20a9c5b18e5104de171446284e111de0bcc27281d503be328c5ba804700661e82477ce51057a439c4df472385e61c8a462c8fb125e0cc406f82f30c0227cc39147d5a08606741ac82bd053e0da40ad81611ca21f4e3e987d490c7218c50488f290c7218c46184d31189218e26d84e111dd1f4e43187d28e132464270899c86b31c240ce8e5106b20db40b0815b0fa6364c7fd486388021f6a1acc2bd04de218c151835901a92e7e26589e48d2305843484709857a1c245cf47a1820a3c6c1418fcf0f42136403e818f00412e7e082886306762d8c7e781051e360a0c56984d8885304145e4842893eb045c07149e38be2312a47bc40110e9218e15e8cc321f11e8615e8c5e8f2f0af4384c16101a906a60ba81a889b31c2426c811522a913663848b9e89af061c5a443578bce17a4349419d857e06720f5c1eb06ae231426b88c686af138c4fa41eb919223e426c88f6833b0af487382bd01ae0af414385a3033a0974141879702ea43e41ab80d4833b1e84141819d04c6307c0d089e303d51e860f5819d04ae218c3d084e309b621aa3d0c7a10ff1218e19c85eb038a43e20f5cc1f1b921774433419d850607ac61782830336097c60f82bd04de0d5c0ce88629987168c1434709822604243844cbf8cc6257262fc2870b52027a60fc49f0506394474e4995921a13844ca4a0991ee13544644a05940a349c5048ce1140d2f26216842b109d2de6027808896c70af419b82870b4a2bc2213c4290faa109c3e944298fba2154214886095bf009c1f190f495a700dc03f44e595be038c62f8dd71b8e32fc7b7801b007a317c5698cc31b0619245e484e5183d2b4e5698b6318be3eac5e48d811fba04146728c1e95bf2b4c5b18c5f09020f4c1e78557073a32fc8438bd5044637d42c68cc7027e13c48424ad38f12317a0f3cff103cd28961eb839694430ecc2368dcb0a920d1c23f865e89ff13fc1da48a1961e3cec0464685874e3fca28ac0430e1914167ce8515200d13967d191b6879b1b24320432f88f2104c0a48c77210e03a445086851e1508b627b8233011a11742a842058bea35bc2e6852283b3160c1e641b38ab2141433184e48127024c74d813e8127024c279850301c63ed40d98b7106e64084205803918de0e941c0837f0bb607648068223210e061c5bc83b509fa12f20eccd650ec640e20d9c0e300a237ec5bc855d1b12088c2798c6f201a2d5c6b287631a51024e0498b71035f0e740d7409395be0dcc6378b57005e05c4279823b1442289425485070ec61d9c6b287270dca40341028f7f04460cbc0d981d9011600f47008ad3012608b256fc5590ad62b7c5bc50218d461d8c81090399d3604fc07183a50dee127c8c250218e1e355c6c48223201b31bc2478b569f6b0ee41db8b790f262dc2206c471081a10da0c4c659068a11a20c1c189000a060a79ec4a918a1125624a817a9e33))) (q (q (ReplayFast.packedGroup 6 0x33c2c98b1905320a7414d828f0b222c542ab827304de068c0ed8aaf18de2964012803b034a081c57184f32225068e01b80cf0b262c6414785ab0bee0a642dc865f0b22068c12e890d123219b448a41a396320a642dc865f053a0a6c1478b150b5624f426986170c8218fc7f18a59004a068c1038aaf095242c20d1c90d0cfe2452067c03705320a6c1968289006e068c06784ad0b1a2c6414785ab0bee0a642dc865f0b660c5414d8a3503f2077c1aa83cb0be224544b989590a3e199c32d43558f2e2792144c7131b11068e14c803705360d5414c803705360cb414780cf095a16342d585f7006e16cc18a829b03f2068c144851b085619da28dc315019e12b4147829b03f2068c144858d0b5617dc28d87978a3a242a28dc5bd05362e7a215c28f0536033c25681f9079616ac2c685f7053216e401b865f062a147428d890d122e10ac3cb41a3834643323cbcafb141e28da389c29b053200dc11c44d3927a196c33486790cf62802256c4ad09a6295401b8b13062a155c3898af30e4628c472d8223214a37ac5564723804a4402389c4ad09a6295418a80cf006e155c2d9903d202628c2269c299006e0a6c11c8e5b095a0c542ab8fe90116023400a813b0e261e5c3d084d3145e45cc70786c11b9a376469d849f0e45134e207810f053200dc14d82391cb60c543e984d314691f4e18a80371c1e1b043818d57001a35141818af68f430a6401b829b0472396c5098a59149629443ccc3bb06e6103c3994797806e0c542568299053608e472d8fe9011600542de84cf0aae1e5c52c8a4b0452130440c479784e21e5c5878a168f2f0a6c14c8239051e0a741388e0f0d8237346ec8d3b093e1c8c1148b0f14e91c8e139826f0ffe092486b821e8e2700dc2dc85bd0a023b9a256c0370b7a16e428083b5095a0a6401b829b04720234045801500fe03d4082840b02763fa418a81490e25134e2698a268e272a5c5428a5d09a70dcc1dd8f5c895b0a6401b829b0472022c00a807f011a16e42de8501076a03d4082840b02763fa418a84ad14622c4c5388af3045213d47a78729211912b614d829906590c5601b831509ea2b1218ac03705360a6418a832d8472396a18aca1f062a00dc067855705360a3c2d981f9065a2a7c7238453158a2ad40ce84ac88a70e741cc432d958a0cb456085070ec600ec3938ebf211a2ad218ac0cf006e16ac14d8299051e127c18a8ac10b1a16cc09485f7183607e42298a9f06aa4332229c49f13ca391c1ce819d0be225a218ac315019d0d5600a823901150c5624f829b051e12a454f8ea103f21c420d1c51d2259067656284c11569033e01b819d019e072c2ab829b051e07e455c8b07008a08a412486fd0b5a184452680311bc1067601b819c819f00dc0ce81a3019e0c540ef8a2a862b00dc06781a308a616620d1c0370345033e01b80cf0347067455c40cf806e033c0cec05f0a061662067c037019e16620c9c27104de248c178892a819f00dc0678b0682b709c4137892904e209bc17682f71241033e01b85b30b560a6c14c828f045208e4482891d0a3a246c26985f9123d00de2de85ab05360a3c0ad8c1b006e140c2c285830b02017c1aa8d7d03f22ae42fb8289154e033c2658aeb207e1abc37191991de1033e01b815b034600dc2c1850300be056c60d85851afa2ae41448581051e16ac2fb829b03f2014404585410ced00de60d85ab05360a3c01b8b0106aa162c2c381f90bee2c5c56081df0be21fea01bcc1b02b600dc2c580cf004628ac6379193007a2a9c01481db09523502067c28f0b5600dc2c485f71836056c2de85b905362614637864103ee12f40c984a9019e2ac4551861d0ff9064e138826f104220c4407886910ce097417887231079033e138826f09c212a441b882510ea0bc45514037819e0a3c14d8c1b03f2056c2de85ab0e2606745158193004600dc14484bd0fe900de2dc85ab04e609c41378037034a084c70a8a231b0228bc323811b0c46390c50b419d8aae056c60d80cf0e260a3c14d81f903be1f940ef85bd0b56067425e87f5062a08720cec037033a378424f803d1a76009c69f47138b7216ac1388ab9004636046c1812702362af43238ab314c6188c72140cf9836056c2c3828f053607e42de85ab019e1c4c82b84bd153e391c25487f48e2704a42dc85ab05320a3c138826f06d61904559861d01ca20a2067c28f0b5617dc14d81f90b720a64137871320ae0dac32080cf03be1fec3f387eb0ffa0bdc391c679032d1c4e2de85ab05360a2425e867709960e743f640cf946e033c5114427897a109a2e4c0e1219d0b7e3608dcd1a75064e24f84a90e2228720adc55705360a3c139826f05be056c1de858b0b062b0452184f31a5a2a7c60d819303f2009403a86c10076373461681aa82b7306c16f85c91602155c3898723143e290c0ad88570f1f3afc01d8a9e8e473a2c011471385be172458085570326293455c802509e6162403a8d2d1bd22c2c3608aa70c3a373401d80e30a0e081c24f875e8b93140c2c2805f15710b7e2ab82df0a06160c02f8a4d18360d5401285c900a2405457545c98a06017c5268f111ad5170e788824888a7140c02f827304de072c0ea8aa70066366c0d242df8aae114c2e18c1b0b7a16ac2e4849f097a00ec75f8de1007a0b7c5268f7d14950b7e16f8a271efa) (ReplayFast.packedGroup 6 0x9c41378aab0ed626cc53741ad80be008c2ae8571035a07c45888267161907c60d2819c835b29cc1338a76834b0edc1b985e100bd06761db837300be2a8c8718a6081af378401e802318de017c06b815b80be140c01185bd0b72102c745912281af1c947458a58819f033c54f80d71572008c02f815b156a0dcc1db803b033a290c7ee8e1514c62af487b840f02160ec4559419d81ae2ae460d8a1f02b61aec55a415b819e1e3a06bc0cf153e00ec147829b02b607e48668a1f006e16ac14e83d106ee17e406b80cd11520f8c63b8abc82b7033c8528a9e819f306c14d817d051e07c406780370b7a16ac2df829d1c8e056c25e85210a06145c02f8ab9034a0e746cf83770bf2392c4aa847f025217c44b4819d1fbe15320d2c5ab0b7a12f4281805f05360a3c0f8803704e209bc0d2897d0b6614b4492892d1286251c4a285cb0c020bc433a857f0c4a1d2c3bd41a58b5626f20adc29b02fa0a3c0f880370b56056c254805f157206942fc893e834b00dc2de85ab05360a3c1ce85f9099628120adc15b1582391c01b829b02fa0a3c0f88961143e033c77886e11aca069410d81ad0a4613bc27b84c9091e2b14297895e835b00dc4b085ab051e18d418c85f7025224e433e8962834b09bc49380cf02fa08644c0415b9c8e00dc14d817d051e07c44b0856d0ad62ae40948e1314f5033e0be85bd0b560a6c14781f3019e2b0425e84a902b6391c487415b819e2b04254817d0b5616f425e829b034a056c26583a1130d06960678ac1095205f42d585bd097a00dc55c856d1331056e2d5828f02fa0a6c0f985bd019e12f401b85f91409033e147817d053607cc281805f1572033c0ad80370b560a3c1d181a38bf225f20adc50300be2ae401b85bd0536400426540cf82fa1e745218171051e0a6c0f98e471e4a00dc489829b0a4a243c27b84c909a2244201bc0cf010e069412d8b010f4e096c0d2805f019e2c042c78b0b051e16ac2fb82990b7200dc32f85b302b6038c1078087035a068c14d81f7154e076c4888919122a14c4337890504ae242212dc0370b66096c229825e84b7033c14785ab0b2617dc14c85b9006e197c0ad81a50b2204fc58b85b300be021c0d681a30b7a1304139825d04b6081c25e8aad13ca076c1e5893d12da19bc4b44273931226944d083cb0cda264a0adc0cf034a017c04381ad0346155c14d8299051e0a74175825f02b61644260915309ea27ec0c9c223210d056e0ad80cf034a021c3d38b0082b70b9c06781a500be021c0d681a3006e16f414d828f05d6133c12f83150b2209cc0fb8aad03b613040ad891112d609740c94315819e069402f8087035a068c14d828f154e061c0fb81db09822444129908685d70b9c0d280cf0b7216ac138826f1b12095c129897b05d609cc580858f0a2239d432142738b7216ac2c885930c81097e0d2805f019e2bac2c88af284ab11f40a48e34834b140c0d280cf006e16f42dc85ab0b7e31bc6c084bd0a02401c1da843f07d1069614c85b9006e033c12f85930cbe09541298d8904b616cc0d184f1010e155c0d28a4b144e2bec0128273040e444c56642738a0616f42d584bd154a12a40ed827312be14c44b241a5819e0954129825f011600f414785ab0b2617dc12d825d006e16cc0d184f10a06021c2ab85bd077613040d284bd13ca0f2c700872d0eee14cc26083150952195c50385f1146d0c5655885f113a906960d184c10776033c12a825304be164c6c484f10a06021c01b85570b7a16e40d28501093e0ed4205832d08564234394872d1b6a1ddc353850d0a66198c3aa425f819e09541298d8904be0c54575425f819e095412990870045095612a80231bae033c3ce80870346097c5098a4b211a195c3948a411b6a069424f910c84bf00dc2d980cf010e068c12f8d3119ea289a12fc25f019e021c1d24255819e097c01b85b30b560a3c18a8aeb1d7e36241cc803b04aa0dec55385f911e10c5606780871456068c2788557211a195c3948aa71b6a30b40d2425f8f3a00dc2d981a30a06033c04385570b7a16e42d58315093e12f401d8453225a072c12f8501076a102c1aa842b89e2289c1b990df13610d561aa8a4b1f7642321aac4f104e209bc01285070ee61db472f8079020a0bac88b8acc865b28dc57d837307761cca18ac28f0b56033c2c985f7006e16cc043829b04de423c0fb832d062a23c4558432d9336245426a89a0862b033c043829b051e09bc84781f7053216e401b85930cbe1c24067808705360a3c137908f03ee16ac2c985f7006e16cc336831513ca0f2c4ca4315851e16ac2fb899684e70a3c2d585f7123626b426d89aa835b28ac2c88a30834b00ec388825b0ebd068e01b81a3183628d20d1c03703462c1c02f8557034a296470786c10b5a355c39f873515ee3afc6c4803b044642f455741a5806e068c583805f019e31bc42b8aae8347033c0438037019e164c58c828f0b5617dc14c85b9053a0a6c2c88b150b66155c2de827304de28d40d18595035a279425e8c6f007629640d2837f004a081c571850109e618741da8ddf0872046458641ad806e033c2c88593034616542dc829b051e09c4137825f04b607dc2168979064625ec57141a3806e28d4067828f05320a7414d8591162a155c139826f0346096c0fb8c6f09e6296401d81ad0513127c7bc41a3806e)) (q (ReplayFast.packedGroup 6 0xe4040807f06f630342c184f719e2301473181671806304483582050af217c41a889d686f70354604803900fe020405b81671806297c52e85030ade0dec803827b1816109c6fa83cb18222ba42f8861b08e646844ff442781aa30240b38c030ade140c1e98e6318222ba42f8861b141a181c4bc437b81aa302401c808102ce300c05b83a31662077c375837b1cc630446b785f112dd0dee0b380d5181200e404080b707461bac1bb807f18062cc40ef83cb0b0e30448358d6f0be21c7c4aa89590c9e19cc4b940b7835e301c01c80d518121bdc44e849f07c20dec2ab80b71662010c03f83cf0102041423784450a3a302c6068ed50e5238046078587084d02de01c80b686f700e40b38c0306f6077c05b8b3086f700e405b86f701aa30240b38c0306f615bc2b28c0d1a66303a0d7c0d5035e3022213cb3102ce300c0ef8c1115d217c44a286eb13190dee4c586eb128503560b38c030af60dec60081d501aa40943a28dd90492088c3a08db71cb63a0459840d581aa0dec21384531662059c6018c0103aa05c442b85c7181a3ba4607445388de059c52f8a5d1ce639640968413076a141410e442d9d760f02215c4c104521de2213cb9902ce300c2bd837b18023f0c2d6873f0e6a301c2138a5f14ba3e5c7df8c0d181e34dc1e3cf4d1aa90dee0b38c030af60dec5cc83c702c2301a1e3c16718060dec1e38c0d0af6109c215837b0c222e62215c6c10b5a373439f83c5075230b469b43c786f60f1c6038eb5084f2e640b38c0316620f367e98ef2878f059c601837b17320e862bd816086f70dec598919d07410ec6260822909350e86606837b1662059c601857b14be29743ad8e7320ae301c60283670e7e1d142798db50eee141c175849f1816401c13d8c0f045214d21bdc16718060e841dc83b7181e301c1d88c0b08e20dec81243b180a2059c60181df0af6297c52e86c920b20fbc1f28e810736401c35a84bf093e1d821d0c1671806077c2bd907d07890dee0b38c0303be41f2196c5d7062b0f641f441b38afa416a06ac471181502d605a80d482cf0cb40b38b9918de06ca175c4f315fd06ce0d98c091802059c5cc80391e6e215c606427b888a10fc2b34167836630240128a5f14ba01d42d6873f1f7e303c13d8c0d0ada3dcc1e48e2708de185c7d58167181509ee1758c070366302401280750b5a1cfc7df8c0f0d7a36dc36086e700e2297c52e84f70b0a1bcc2618eed180235640ed800b030a127c767827a85d706cc35d8c0885a713dc2c283c6836706cc60082eb180e0c541698b9907462cc40168ed1207d0b4e1758c0707420b4c394837a85a706cc60082d3181a12a418a86e307463bc459843a180860cb21bdc2eb180e3804607858b07a611e41aac79d231a360218ac315065b021c598432b87ce39f218ac2eb180e06cc60082d3181a195c8408c0e85d70bac5cc839d079e22743ce8d81041a111409942eb85a6303483c858b181e13c40d98c010aae34b216ec5591a5906ce0d98c0f0b160b7483c8c0685bb06cc607858b070e0f4c119834d011a0a2622c8eff076a07ee24b84ca83670b4c60684f118de2e642ac81b3180e2dec598839d051237ba0d9c2d3181a1564278852d14be29741c383bb09820b740438b31211a27ec394872d044600ec6da87770d4e022c046826303f614cc027859305d6304460281b3093e41fc78e42eb85a63034173899f0b26304430e89a30c8a181c1e642dd98de2e641038c0505a630342ac808716620094846902b0e52302c6da81cf21a23042169c2d3180208b460782dd1662164483c83ad180d0b761d1902c85a70b4c5ed8b3085a731bc5cc820b1aa611bc1168c0f0b2241e425c8e93180e14ac1f0908d0c2e110c3948c0b0ea23b8c21b422d8b2208b46a9427b84f62e62158c475201109ee7d58c0a84eb155c1e4427383b63162132d0ff0b81098e045804d04c6099489e426b84d60cac69c825e84cf0b142fb425f8b960bdc13d425b8ba63b7a079c0f305b906ee0dd818a84af1e748658d8083ef13d41dd873a81b3033c04380d883e7103c7f941f184e209d420f82d2835b00940d2ceb303471af408dce910203025456f40d9819e040474580d90466362454240d9846600dc2de829b070e132c14e828f01b216fc72585ab0bf2023408d83d3074a226a08dc0371dfd040601b8101151641e41e9811b1509067643687bf10b1046e2d5828f0bf216cc01b8a97098211fc8ab8a9a820304046eb803723860e92080cdd70b6600dc1e8811b0f4e2c040808aeb160e13042ac89ea820300dc080411b8b6600dc2d5829b051e07dc0d141018ada212a06bc0d70202293401b83d3090228f2080c5ab0b7e00e40808e9b18de01fc08d815b088a0fa20adc03707a5046e2de85ab22fd040601c85b90b5609c41378a8b1d3626146c18c6f00fe2c040718afd0c8e2a9c08d862304f229a416889b481af16f42d5802300be140c06b8d8318de109a06bc0d70046375c52540d7856209c406b8de1007a0674520810114a206945878a388203035c0ce8a411bc200f4011829b05320a3c14e8101147602540438a1300520edc1b9805f02b618620cecde1007a008c3ce8fdd1c2a261403f8105033a06b41279086833b16e42d5805f0a06191c01b826f03e606740f88a6504f2188c4dc41f3806e0a6c14c828f053a) (ReplayFast.packedGroup 6 0x33c482b8121169e2d0c05b84f302e21784207803d1e2207ba17fc0a505fe2c3c0a7819f1eae2bc217fc7b7168e2d345a483b706e602945a28d81020a02dc16885f721721c545a787f705fe13dc5a18b530b020fcc49d81f50af607544984183895207540c1470b9b5e0baa378c5751e963faa36bc0951b0d0bf67108d5501ea39ca0f3c61505c502966c081050072029484a82fd008a079c6308c7f0e1631ec79c812d016e31b404a90f305a21bc436b8f1701cd1c2e3ce8875048231b41098c5320b61bc46af872484830eac85c41e78072140c01181e704ae15b48558045153238e20f3c3730f3a09046348c6510ea42e40f384e5042612a46274241848215d41b9879d191a21d485c840f18ea1c2c10984a918b50bf605287b7168a2d445a482418aea0ec2052d0950072360408287351e7204b405b80a518c231fc63e8c6d045215a46be82d10482314c37d8a46814b360408282fd18d22154272802f04f20254168915b0ac61bbc6ab8e910e561d140528cc107fa0f2217ec81b0ad20bf409f877121e50bf66be82fd0ee31bb43b890c290373604082885918ea00bc13c823d20e91cd639a8c6118fe31f46be91bb18a51cd644d9095077a1cd445482290ad2222c6be85990982206c87d886a91533604082803918ce319467884e510ba21d2445c5690856222c62b473598d221642bd81d50e6a1d146ec8e7e913742543db8b4516a22d245a785691afa10ac5a147178dc6436217ed05b21e6314211ec2d102e21cfc39e86e30e2e09040c0823d05f9222e7fe873f1166103c43acf15016d21b66ab911e90d31d147fe44cf8d920e041bf84b3099d219e857915890c33a44054485d89ea103c16886f503ed216662d8d7d192121566338d7d189d214e2f59118909f08344654841874a466a41ecef508d920e61d2889c906f009c7b548318caa1bca417cf1d0c4920ae2098ad490530d4412648279f563192412c17109e63d6485e48218dce436240cc3c71cc91426311850910763ada40ac13b029e2b4405b41838a1a060c17b824c901f15ec15883511c1520362b481b2901344f481347ffa09e1b1a3fbc3bd1a291ede02b84d7877a034c06687b6838f021c26b8b50836708a40e981b2815b3f6c1d38fec815302b400180a8838307040e380208feb00ac03680788fd707545b047e3895243ba22ac7e30ab213c46968c9708aa44223f1cc9b19ae00b42b18f748fc3017c55347df95ca038a302c12122e9173630285cd1d050da614b82a306d11f5682b81328fa70a5415281f88183392c06084688f7f0ecc7d84053853a014a218c47b086107de1b981f68127021c04947a1821633923cbc4a51e19078e02781e28a6f157429b4059800201622fbcd2f1c790cf6015910480a70a540294305805a442215cc33705720c141b5433986720cf212fc2ad04bd16ae14785ab0bed1e3e16891428f0715d4323477b881e46fa3bcc5df05151dce00681808ed705c40e988ba89ff100c2028958833f107427f418f831e067c01047619746042c5f6475f91d20ba417b88e68e970f6c1f4473b88323552399c5a922b91c96207810b058d1c8e08e81431f9d1c7e2c68e628e2716347094711972237ec5b447098aee04a2379c1c51b3e153225bc41d096d1a261e383808cff36d43a884750c3644543544675877637fa0a3c1470cea045c5da467d9116100c20389908cf331942388c628ceb051c5d74673883e467a337ce4100e919b61cf84ca8ccf0cec19c808c82ff0ab40bf825e8cc70c340794259858209641b4464f85720c441b446478d8601da321c10b19991896781808e8c3311cc64441c58a9a07142a845bd897214922d9c4990041136e01a837e84d3091c6aa4107842a14aa036c4db020e01b42d9914504d202dc01581051b7e2cec59f856d0b7a3dca2e9c5f1108a21d43348840872b41dc1f283e71a6e012c1cf8035082e0e543c18f690b8116fe23b90248b7b1a2470345b99ade2ba41c245b3820e1e2405b459586c638ba197c1d51efd09a60828107022a02dc03884d909b62cf40368c41005609a4197457f893e370a197c0750b5a1cfc39a875b187109a62bd856d0aee30946248c4b06be3314107863522d209a2036c115065e041c05b84db00da2cf22bec4cd1b1e071c0454571848e3cfa1cac5ed0bd60e52197c107065e02da2b3c63d0c6e165a297d18917a9146e5008a030cf2274a26dc0cd1b7a00f40838dc7016d133e1238e96895b00ac8de449b864625ec272448185720b040d5445580023eca229c29f052207e2218c4131f290b760438b5705ba038c22991c519450b7662882dd010e2d5a16ec45319460f8c01c8d811cd2041460a840f02023a443a9843108e60b72229cd8318a10dee00a825301150b76775819683b313c416e416787de0e6a06ac41b076902de06a8c0901a20354604837b073a02dc5cc81d9181a059c6018b3108a637bc60084a923a1114e05b8b9903b230340b38c031c1e1b046e684278ade42fa1bdc0d5181202dc5cc81671806301c18180d11661076605b8b9901aa30240b38c0301a22cc40ec8303180d076606a8c0906f635541ce900308aa07621bdc0d5181203440b38c03016e2e645988c0f0e46301c1ce8ee103ea37720d7c3e519f102de0b38c0301aa302405b83a3166206bc603837b141e303a1bdc0d51812))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4241688f51210d060e0c183130509060e1898b690aea060a17fc5151f8d049e01c81fd06e6049c81a8f3718de04fc6248b8f1976010c013823d812a0b440b8867f0d4a0ebc81b4127807207f411e8c2518922cf40938c3105fe35f460c42ff804e05c4342423d83fa08f45c7884319b908f601c81fd076e0dcc093823d050a0bfc6be8c9885ff00e409382851afa328c08482d11f4a1abc36986ed1d1e43cc2058d5519790a160138043012a0dcc0b8876b05fd08f65b48b75021235f45ae802f04f208f444d82850789226e0178d55081619fc206c03d1b8d0bfe35284e51aae0b448a0867e83fb07f41aa81fd010e07f401c903518de226c6c08105081a0bfc0de8b32881b06f459b42ff807222bc44d88b31b0204141db862305fe127c1c283e1081922ce6c08105037a2cfa457ce9b03fb0e1c0fe88b3115e226c61381c7076e43dc17e84e4916707f4457889b108622cc46587d51ce5232e7fb873f1b6a15ec1de8387167e23168838d3a916743dc421857b076e1e2459b870b167d22be0fe83bd070e085c7708e590749106608b81bc83fb07f444d8c130832309c2dfc56d0b7d10660fe889b0072304c4578b350832304c4578789166922be0b8802f076e010c0ed903f1f0e351a454c56d0ac6338a0fec1fd070e0e3c0e341fd83fa1e2401841fd90863fdc39f86e3077a0e1c0fe8b33005e07548838f7e83fb00e44218ff70e7e1b4c1c3809503fa071c093904716ad07f67fb873f0da638441b983b71ee21d146ec857b03aa07f41244127824e45d2342c1d30d0a33b22eec5dd200d226e1db81ef83de3f9a445c02f1f351b560f783c488331064739438f86260e3a018c03119e23b1a33fc109012a05c416886a10daa3a3a0c1c3671f161cfc3a28b751b6a1b8c6ec81828b4336d42d08eb90cfd21d6311911515fd21ae20e83b490bb044442e48698b123ee2433c087172121667398f150fa921567748b2a909313dc75e4827806202d67a480451cb608e47448293037e02d4035406582e213cc37680650e61206e16e84e4900b021c73990ad1cb1200e06d82c32245200611988528fef279c70147b784523d1a3b8c18717291cd60c38d2284230844692472b896a0c5238bc27901511b5e01880451a86396a342c7170d5d17164528d51076910666788132850b2e442b48b68838f071c3db8b49010e00440e38bb118c21edc5a48a87004615ec20c8c7d050a31ec7cb8c530d921a1436b83a920b20f944f4849f0b891b5e2bd81c70f6e2d243428011176200d454380231ba23dcc39f80070dad0a160e382850833071c630841918f63ba4342c011038e2ec484a8f8518fd106600881c71f562ec2142cc6118fa00445d884710d0a071c2ba80111fb62ec20e3c285010e1edc0088b1d050a071c3958b431f2e2d3c77484188e573bb45a781618ada058238ac02d076e05c454941c78f6e0a141de81c688330edc5a1872b16990a1639a8a7d0f6e2d1438a828500461dc43fb8c4f0d922004633856d06ce1cfc6da880313d20f94724900b076a106403648038d9229f424f84b3048e0ed4277850690031c5477487708fef3e5c7748c668ee31cd441382848e6b0e84142472b88e241c238ac2850f6e1c5402283b7074245946344715876e2d147c28b508b8713cc85e8d91230d0a1638a87b700222c745d682850aea00d451f83b706e6008c1b3873f0b861b5e6da8f4b1a76362c205849f0c2e0e141958e988b8700445da80110f6e2c745d682850e2a0d9c39f86ed1b6a011401a83b706e613cc7a586a90816103c5dd80b70caa053c046846d044602fc36b82008b7f12a47be428580222edc38a80110f6e2c7414284b91d2613dc01a8d5507b216fc10a8dfd225e0fa22dfce931aaa0f6425c84f70b7e16044fc8ebd0c5e0fa22dfcbaf175a28fc01183bd17760db4574835108ee17c439589ce850b1c540088bad17560a140ea80110f6e2c7451f80231aaa16fc5dd86350e6916fe022857b0b7e1d146ec85c28e6b0f1c4fc472b86561232142c0110e2a2ebc10d8eef05091c560088bb909822eb42bd83b721521ddc43446d782de00821c9c22909ea3b22171c21b0a490a1605b82d110060b8c6c2893b066e169440b8291100a0a1440042ff89e6219a17ec56d0e1507be39f87510e4900463db83bd0022021c0e38b491bf60dcc00a803d1e6e2d3c0f78b4d1fc63ce46378b47016e2d0c168809502e200bc16b41ef8f6e004404383bd038e37ec00a8f37169e1dbc5a481ef21ca2d1a0f7c3b706e642e40a780b6814b041403f40118046029401c879d1b0204140f78e211cb6011409d822305fa3d14774812d016e095c17f84f30022139416886d6802302dc111813b020a0ef407783930e563d0c6368011001e0b446b98fd88727008c2058e8507260e1413d84451c050e4e2ba849f032234ec0108dcd07ba1d141c942ff8d9202dc0968105152a339c13d8095200e039c25986d9048e355c1da84ef04050bf60f78e210276360401c82fd19e2415c09080b70e2a0bfc632472b86e60edc7a1471595a234bc3a7872485ff315c645802f03aa3e4a17ec0a503de011472d8e210f3a360401c884905fa03d4078821d076a00840c591b90a7a0644035838520da28120f7cd81014a1edc01183bd143607bc13d883883df1edc5a483b706e6360401c8b4d05fe) (ReplayFast.packedGroup 6 0x2fcc2f8878917da2fcc239848d10bd0c560008bc1179a075473c84f7076a2fb401a8dfd02e2131c18a8384898f00bc27b83b5149a293c24f81850dc234bc2108ba3194e2b42253c4f7076a102c0008bed179a12e474983e106ce08540718117094e2c9c01381df1d8a1abc35a87511bb239ac27b852313f2155c4148bf2894f1e245d944a18caa11fc234440d83be076c64b428383be0a0a06bc0d70f3a021c11983ed17de162c1a68df087db3f042f5881884c70004776879d04662fbc52a8a570b16098a1c9c2c3200d0a7e14f8d9f1b310d9e0b0879d17dd058601d8e9309ee37f41c9411f9fbe1bca000c3ed0001019627b82150b7900060b08367119600041de838700ca345408f860d0ee1047e1de8d15146608ec06c838c80cb232c1db80650e7e0f0c08f8471171d01964658065023e3f5c5c74367881a16b439f8367081a16b439f88cb023e3fdc5b544558972041a206c61100c9047e465811e87db1aec032416182c201921d0c66b01150e4e1f483d91aa9041e31e8106871b00ec32e4383882620ac23d86370bda3a62061c2151165019603280c3070e051674581c681c316044244065828a0e0c1c383bd01c2000402b803b0186019428a8fc7019e291432e4383800201941c190a514250e0e06180e1070e071c0008065077a1e2401d8a150cb905160708001070e071c1de814500ae34541c9414580be03840618387038e00040328ee9074103860708001070e0ef402b83a51dc2010c0a2870d06cd0516032884317a1038603280c3070e071c00080e1071a05140678382871b030c1c381c70002019402f838d070729146798b20828b15d40328001070e071c06180e1076e0dcc1e2873f070601147108c4d069a3f2c76981450e6e28ea1c1c575078a0e0c39f438d80ca00041c381c70186017c1d08ff71c8a0e321d0cb2b14ae33ca1c6c3bd09ee3b8425c8e93074a0f841c686170a4614a42c082150742187c5248cf28743296c679438d88e210bc2058d5481c3294c52880e0870736d427986f10d52102c7468b2e81c333cc59440c3818601941c68bfb06ce0e0c03287411b6e3e94070438380ca0e345e983bd018616645fd83670e8236dc39e87270ada0e1c0e3878900ca000401d83b7077a0e1c59683a503be3f544a18c8107060ffc4f7439380ca0edc5958043077e1e04356438d870e071c2068fb287170f947494389882646aa1bec0171d490d5e27d886a8187030c02b811f80020ef47aa40c3870e071c3c48065076e2cb426085631f7e3ecc3a2803d0eee43c411190628003019400080c3070e047c1ab81c71d16210c5de4357870e000403280c311762c7a08fc0c3000201941db8bc50982158c7db8fbf163e1d143bb808721522ef2061c0c3076e40fc35687271faa0fac80c84bf1b6e1d047c5800100ca047c7f381ef06ae3f045fa882b17f90d5e0618057070e0ef41d281db1dc907be2bb8e22823f030c81f83b70d5a1c9c7ea83eb1b6e1d041d6800100ca0e1c7f386a517ed030e1c381c70f120d5c1db811f00020194061837d165a3bbc0f78b1a86fb0ef47d9803d0ca1030e0328001070e0ef41d28b2103ea030a1abc8cb0002019408f8b290a0621544658387077a0e940008065023e2ca450a850300be2cb4260856308260ed427c8f9d098e0df428789ea823f000403285bf11962caa070c0871659000635d8fab000100166df811f072500061d083570ed6104c00087150712355422a4001876e0dcc2b6836709e61cfc39e8f730e6236d437680e10e4e00140008d8b0a0e3f641c6838b0bfe129c250826d0bc60fb238ac08716bd0e261db838709823efc39e872707120fac352cb03038d11560438b6087430d5c1c383a111762d521abc6bb1f560d5c22a8715005a0edc56588668ca3371c0c3445586ae0edc44d88cb16d10d5e22a838706ae071c7458387038e1a942bb8563070e021c5cb8f5306cb2c0c6d48f8886af11541c388e7038e3e5c02f83b711361a942ab8577025218cc4248489096a12bc1ab824708960f9479886510d261a641b285f891cf0edc44d86a50ac62db4465c38711771e240e3445588aa1a9438a85631f2e021c5ca4455876e226c7cb8cdd0d4a15dc0948387038e3e5c1db889b08aa38ac6714455876e226c1de84549167160480747159bf600f438a48af881e1d3244dc02d0af63dca41bc095021202aa412c4131d16421c12a83b504624542306c4131d163d4c58182550c1a0ed23f5c48302d51836725860d1f3d1dae0438b5c8e2311dc5cb46a5805a3dd2171c4f705c51a162ef83e88cff13dc73d465d874a133a258c1df0fd50e4e324847d02863f3c05f913685ff19742a8406580ca0e1c142cfdd038d07060e0866c83fb13cc8c341d79b06071a0e6c4131c06465a0c1d197096101961c38065038d049e260839280cb360c1c38065038d031e281823b071d01963c4803903fa049c0c1823b206a31bc032883716b901966c0810503fa0edc0178285008601946188279077e033435786ad1ae21ac43938f2d01510196021802f076e0dcc04a817100ca0b5c45d86a50d5e1cfc13682d103ae07346ab805d17c22b6c0638824850b00bc1b98b3d16ea02540b882d11fb20b5c436803d0e21060e09381fd0306309417f8b3c8307049c0fe83b7030620dc5b48b5d0aea43dc1e28b750e7a)) (q (ReplayFast.packedGroup 6 0x281207acd550012038c08c80f484eb155c6f540f58f2203d43e441ff85a2086c49d8906807f13dc01f41ef8446429a020ce810e8e07ba01fc5230c7a0b8a004cee9072a0284004803f16ba2d6458f879316aa13dc6a68b3308e2043c8128da70e7d00fe004803f178602846558041079a3262020c03f001202843c98caa807f00247d584f71a9a1e845cd4009872a09d41ea85e30012150c2878b68801309d43c981db07aa178c016827509ee36241118a91157e383c36381710b9a1b0435c86bd001200fc0208d4b0dce355c6db84ab09460ed40c081ff22d6353420582af184a100c1fe837505a9178e7d583d48b9b00b403a86c11aae123c1d48dba8b8b043c2078970881b00b40b88e0f1b76103436043d587aa0e54594827503b6150c5e78d890af6088c825454389ee161411988a31ec6118c1da43d588e209d41ea81db0f26362411185430af6382481245439dde1e845ce440d87522b5a1eac275072a1e4c6c48b21044607542bd817104921bf46ec86ed0e8a08041d4905e85631d046db918084eb171413a80a1072a2dfc2ca823f199909d62e28395028a0ac4281805f0142076c13a8475038e0f545488f7b0d8d0f5627b8ab702520ed4206821b13b909d601683d50a06017c05084f7156e0ed41e38eef08163084321917b1c2e16b430b873f04ea148a158c0a116ca3f0c2d6873f0a860ac45c245c5872a02845928be509ee35342dfc7a11741165627b8585046615441da857788c602322a1c8230cfd0e563ad80a1072a1e2463c4395872a22ea287cfd315210e561ca850e8a2b1d6c45d4395872a3552287c4f720ee34dc39583b487ab0f547e144fb8af61c2226ec46107350dbe13c811306dd09c627b88a5076a0f1c1384421812a1082263c5f11375129e2db809e84e3106c1388384884346d4392440d8b0218d42ca43ed8c0e36521b7c773015508f6017823c8633086c7d340a19dd202820acc19f0b89035e04a80cd15be3aa464040a18002035c0508cd51d16320a06bc1590b0a140c06b80010632038c08c80a101b213dc6aa840b00ee1afc6af836f0a46185c21a83e1070a00546fd436f8b0a13dc45283c68633028406c8159041e0fb20acc0a10002140c06b8e250d7a36dc0ac8fa516cd056605080010f12318a050c0a10a06035c000836f0632000428180d701420dbc038823b09ee05642928523043618d43c48c83091a0814644857908e627f21b7c4f7098e355218cc31906062e1a18ccd55081613dc000823b06062d6c7e186c10dce2d6c016832503ea01c47bf849f0a4a148c10d8617063e0c6431a811513b6231c45f86811719056627b8d55183622947a640a182b2140c06b800101420dbc3c48c8286df16042ab836f008a32e41c3cf111bd50dbe27b83b5081611cc7f941598a06035c2c084f700020e1c77083b5074a102c3c48c830c32056474940a180023554205823b064a16042ab837306de1474050800106062e345ad802d1f8637ac08a89750d7e088c6af840d07c23fb433d8434881b33a41c2436f847600041928e78814332cc5c3802d207e05c402186af0d3e16b437180a11acd0cb62a1846320b90c8604f8608853f0194141cded1d2509c6808852284df1bcc291415588420ed206bc0d704de08cc138858b0116023400a8283010201fc1e9820d02aa1d92141ce8b176d09c6043800117de2e24013879d18de083465a813f04f2076c81f8171206109be06b826f04e20a0c14f831320ae07d45a782e11ff2076c64d42e181a603343d6429f8f3a36041c382e1053d0c562bc8828853f322c6fa906b0c8a324c09f90051d850a0e72c83a31d4237dc36b427184de0e1c5e88bf501a22cac0138ec50d5e1ac41388bd5176d09c6080865508fe19cc5d3426f80022fbc68b8cd704de2e240138ec50d5a09c409f8c851fba17dc621427180022e2466b80271d8a1abc358838704e232d43718b89220e3bc2138d0c10202310a137c00116022c1472c826f043a33cc42c426f86263212131c9d109c908b607190e118c5047e0d584991409035e08f8263042208b40438001164e009c5e0903f03b605c435786e3030209e406b820f01c5098e1058262823f13dc1c3826f1aaa09c42c1832d22fa13dc2c1811e84e30004141829f0642355413881f5000213dc1928315065b0cb48034367918e230c26e88c8862b0e1c3ce84f70002038c25a85210de60a2c1a183150ff90c962068b6703aa2d6a190cd5504e20e1c3ce851d1ebd0c563f382f10fd10a7e10b83668507086472c83871a2a07d41898001050610341d2890a850700045a542719c4239cc07a8789026509be27b83150b063554263826f1a9e086c2c191c30b0613dc0688d55098e09bc291863b0c6a353c18e831f04e23bbc16c427183ea09c414188c3118e13742fa88c884e32c8458f84a7165d09be27b8583114a03446aa84c703ea0e1c379829f238609bc09c814704363f1446a88bd0b9a138c46b426f8b060e1c27b86f30c1e3bbc1728583070e13dc37982710a4204c432a83c704de0a3c1b7832484e33f1431a83c71dde09bc138828f02620dbc19044c789723a4c196c32d0a45129e2bc88de862b00042538bc1062a2c9c81f86af008600041b9888b012a3bbc5d14315862a00045e68bc103aa086c27b83b517da05c426389e907b20fa431d85d113f2) (ReplayFast.packedGroup 6 0x55429482150f120db20b1c585041614aa07ec01109ee03f42c0865504dd03f600484f701f2055410480fd008a1e247749065091a058c3be8eef0a52067c6aa82e5042a0654196813506a60b2a0b1c00902aa3a4c57480f9002213dc29482151dde3a4c01982091dd20ed420d815702c61a1477d41638b66136409b886282af1a141be40fd89ee03f20a3c1c718f103fe0a490ec81fb055429140fb908e1fb426f884a81f300441d282fa80c7038c5eb84e51de62dc2008c0091d6a004201fc051007d0046004815501f2085c0088e6101c213dc39d850301f60a3c14d803700be29342d581f90a4601b46aa844100c503ee004801121361b24004801102ee09a207cc009002213dc84d81770a4a14a401b8ecc808f263c44640118012004410a817709ee05542928529006e18ec31680d52136170200fc41b096d00460048d7d001212e40084017802e007a01fc089203e0842008c31900120c540088607050500661a780e28023058c008831500321df46bd80090a0600fc2e98343008e136415a403f832e00fc07c87d10fba065417b87cc808f011c7e740f9832e00fc3e54047801213dc2948d7b032a355407280f908c6065c0dd82c90ba50066008831500120d9c07f80fd1aee00640a38e8702ae1a4438082a1066e011c0b6837d01f5051e0b180fd062a140c77784d91aee0ad40f38d5481fb058c0a3800900220c5415c80fd1af205b207ec41f01f90ae60048011062a0d9c07f833b06d60b140a1816d89b23ffa0a3c14702c73bbc09b41478012004418a836701fe05b40b184591aa903fe1b6814702721f443e487d701fe00643ee82f70f9a096c17140198a3e0fb400c40ff89ca077c5a340fd81fa03fc15c837c86cf375c0a3813906cd0c6675a8008862b002475a83150b020c621b3c7d90fae137c3e4431589ee27da165c31505950c6630384f7076a00240bb88a5053e18bc3d38d5d1d250bee770800885e70f7401042f185e20bec4d782f3136d0bc647688e505e2237218ac75f11b2238417688da85c713843ed42b58f9e1f6c3ee82b50fa10b5632d8cbf12b10b4e1f7841b073614fc23642cb81c6065c23b82ca84eb039413a42cb8a3623ac4ff8669139d0abe2f6909284eb08140cb4211806e36241a685411ced0816315884483ff0f5c1cd40e5903e039417682f7103907be1a483450aa1055625c800880c70d9c03184e321f9018e47c84df11e500fe089811717f10046776800983de004407180a1007e32a41ca8b7d03b600246aa821103ea3bbc0318c36807f3ba40f7803e80c7079c0aa403f9dde00fc0288009232600441ca832503ea375c10281330fbe08b41b688be80233ba40f780a10022018c655839500122d6464f8211192a07d40ef857b101e07fc65842718c2a2bc2102c0090b0200e413841ff8b021fe20f7d10b00110046004910b002103d683e83c8802300246aa8eef03ce02840318211072a00445b88b3905a207bc5b2401183fe00246aa8eef03ce02840318211072a07d407a801103a6421c6e387e9044600f413a82450dfe36dc75841ff801200e4281805f00c60e540508acf074a1a220f7c1f503aa1fa20aac2d10fd103d661082d103ea076c3f44073859624da031c395007e00246aa8eef00a207d484d850300be13dc01c8dd7216a0f1c20d900704e20fa406985810bbe17441b682cd00c60e6c029845f07ba070c2aa4063a16a426c2628541105d00fe74d8009801203d45e080730e7601b4039806300120e540f780a101ea32a41928bc116b6325c39d8c17004a140c3f080791ad200fa031c009072a07bc05080f5195201cc1928bc116b600940314073872a07bc00480a101ea32a464b8bc116b601cc2ab901280e7002407a8bc1072a2d6c0f78cb3014232a40fa832500e6140c3f08205182e3c3c2e24073801203d45e08cb301c604640f7800901ea2f041ca8b5b004a325c03986c11bb2038c1928315197216040fa8aa90a061f8427b83f3043614940aa81ff182d07be00480f501421e4c6544181859e1c8a07ac009014203d4157800901ea0e540f780a117c6332c6aa80a116fa00a403a86bd0d7e357c6db86c10dce076c0b88dc30302127c4f081150816028427b8fed086a185c29189f90aae342c33d89c683df00241ca80a101ea2f8c0f782af9dd234120f7c58501422df40ed84f703de038c107857f0a4907be050817116fa076c014811900f2208436040f59dd203d201fcd55082a105c205909b05a63cc401f855703de0922031c3950f260024071873b0632018c03680790d821af46ec8db7062a3a045c6406396ce308c086806281eb35540288d890f2203d42a084dc81eb0e543c981f500120c9407a82af179a1e4409d8eef17462fb459384f70ff215e45f986350a46127c77891790dc10b2e4ad866912b90abe10d87e484eb0ba417687e705961ff207ac3950f2607d40048325055e2e1c07a8b3b021e09d45b3805105aa155c7e98dea85ab00b403c86c10dce0b545c68579070d09d600480e3005a0e5459d810f00f21b046ec8b6709ee0c545c6858107e607fa07ac39500121e4c19281f5055e2d9c5158d89044609d41ca800901ea2e1a13ac27504090abe1ca879300120c94157400b80163ac216ac4f70c6a329429142af805a406a102c4f7213605546aa85230c7618d421182050986))) (q (q (ReplayFast.packedGroup 6 0x1f63a1807c821314a41578ca080fb01b46b34049812a042413c8c72800f001c03e804903a20ef40048b6b0ada11c40dd83df1669074603e800700922c841de8009072e2daa024c00700fa01245b681bb166a158c23883de83773f745a24049800e01f4212847116422db41dc80491b7103fe67e80fe82f736a4177407d800e01f40bd8001050a1e84610417b80023eac5e5407d800e06ec1de80091bae07cc03e8c670ada0ec41e440af807201fc1a6905702f6008404f875d051d01f66eb80cd05ba06ec0cf803903e60ef4004909b084a0364451841909ca319c2b683c90e8236dc03e8c810426072c057841b07de3a1423640af9c7e2f7203ec8a3046a0144069819f007207d40bd802100fa0e6c2a385410a9635341da846b0bfa106c246809f0cc202bc4588897111222e443f85e504da0cc419981e103a21e6a03ec8a3046a42d484d83f107de0f74155841f1df20484742827f00fa3f3c3398307091a17cc166417b82f612541c941bb877a375c1f681f303ba22a42cc80d3037603341dc87a507821cf46338ff1016d077616e80391bae0fb40f981bb019a0774573917483bb0ee401c909b084a03642728133022e01f463583c3200e1cfc3a083e103b90b766eb83ed084a04c416c82c781a60e1a0f9c425077a19e20ddc7a11851043e2298e8881271994094400785ba07cc0038001038e1e7410680931fba108459c400780020514592909717060ca459c81c701b206ec5c08471021e103c7c6800700f21afc6af82c683770eac087840f145213d420a81bb1d26155c2c783e1170a11d42164415821e2d6401680790d82355c0c9848e87572dc4087840f07550ca619481c707e704744c143cd902234d41e64329964a2dc408c8b83068201da16dc001170507ce16e805103e61e7401c8c6f1d3637ec106807f01260414238879706522e541dc82da83e71e4c16e83ed1bae1e4409d81f3165a22bc5a041f387e611c40f943f387722c6c2b186d483e707cc05b43ed829e1e421d5c4f505a20eac8d343df9c361c921eac2eb16550ede39280b685b704fc59f82db16bd0bf600d839a85bb0b7417e437d8c260df216ec2dd0f2245dc1d8c73f0da605521c3c0cd0f55062e578861303150b760e383b105ba0e1a1d8c3870aba13c41d881c707aa0f7c2ae83b9076d0f561c381c70aba13c41ea83df8086421c11184c10ce90f560e383b107a90b761898c6f0aba0ee4843822307be1c2c16e43df9e0a36442ae84f1077a441c28343d58292022400d8cfd0b7d0e1e1c383b907be1e7410683d5038d0f7e1d88be7038e0ec48bb87411b6e0ef41d28ee1177e076c01481491d4e022207fc1490112006c7a9841f161e45341a185b701fd0f566378e9b1fba32b409f82db18750f3627a8e31091d0ede3858bd6870f11c41c343b18682389217ec2fd07620edc7d583bf977231bc42b8c5a876f3eac5dc8e9b19210ec63c981c705fb3a2c7d583b11bae0bf41898c6f1fba360408287a1183a30d48438279044642f41f180cd10c21bba17ecbe9076e371c00d83bf05fa2f7a1dfccfd077d0ec66eb83b0877f1e845d443b19f5600045f48e9b1a250ca63118328875f0dcc11e43978ada02b21cac24119dd0b6e20784f510e2355c1d5870e813b3efc3a3916a802f387c7e7809d002e219416d9138870f42347c19090865315b4194437d8c2a0ed2018cf1500610dd63bd86b885bf000416f8cce80cf088c25f806685eb0754254802f05ea123a1b3c75d004100ce01981ed00d50d4e729810d05a21b0435c87831aae34bc89a434f85da3f2219dc0210b7605ea19cc59f00121672196c1d51f210ca6284883b075e41141e04319822a186c712833d0d7e0ebc88e43158aea02b61f1847101590bce1cb904105e50bfe04a91b508690bee17c824a85ef025407642f18f82216c1ff83f910de24d4428404b873e41dc69b804b096a28941f442e380022f2a163c115058d0b7e7cb8c948597000468642c58b4610a215cc73f1b6a231215ad0e9231e21d2156c1df1cde359a14fc787077d0a6e6c482230413077c104429784f232ca147d007050f16a450842838982259a113c2df00e908962228d8083bb1ac46db8c328197089c11280cb03b909c67a0862484df034c135c0cd0f8109a6055825b9e4210d212cc21f1025084615f8935035508261248e6d0dfd079e657827919dd071625a85228383043403c86c11aae43ca0ddc873046208bc1948dd2832b13ec0ca40478cfa011a0cac5610af233620c5c271076905de5748e9282db08dc17f4163806a07020b0c565218505560a4881480230a6c008411f88360f7a07ec3b90a6d03ee2af83b081f30ab413540e18aca10aa061c3b30a09019e004854e80c713cc3374011854a0a1a004c00900c6030c2c0801101f213dc31786331d263b842de80670e96062a008c0fb0012030c2c081550022018c31a863301c23a4c7708033140a047c1619089052619b207dc1550022018c06186350b02002427b868301c200cc2a6849904b606aa070c011018616040aa83a501f5030e0318009033e3ba414f851f02c1028614b82a703f1018e0088009014213dc07e816d0b0219fc32a833904461bcc0e2854d041203844fc80c302c614ac24c84cb0b6a2bc474682590c9e06ac09c8033074a0bc4031416d81fa002427b80f912ee) (ReplayFast.packedGroup 6 0x20340de8117020a45d464f41e1877a01ec68a83bd00120014000807b03c2343c5f483bd0012000465784711bf210347bd81c683c3001403d80f3800215a425681b3177d02b68dc83b480f701ec0918dd7169d01ee056805f077a0024002823b213636043ce8c6b00f6401a05ec1710b8d02b6002805f024602f459584ad172a15ec07980ad027e2e3a079c0050246017c05e8b2b0a1e2d7a05ec05101e60ef4004803b1d2612e4002823b017a362408782c31fa20e6c1f7815700aa3fa2079c1e1077a00240798d89044607f41f68005049e2c7c0ea90c8849f191c7b9802d0821089e8a2864683fb03cc00283b9165a2d842588d6c83e7431c74241e38476087c0ef81f51225077616c914e83a308ec10f81df1cf1028e3d687ef01461f9a07ac00503be15ec23880f482cf41f47fe4123800a3624111857b041103ce2bd800480f7014484d807b1b121e447f4901f1ea61d74149860881870d5c0a791a9161e3c7c046400783523c72002c00501e6001c5b480c31b062d12061c0f3000a2c840038b69077a03640008b65018600245b5856d09e634b409f8b54818703cc0028b6d07723db4590400581e60ef406c80050072030c0b3812300022adc32e83bd03a1048e01c8e15077a0024633812320c2139436480392136014470a83bd00120364773819f20b20fbc06680d3073620ac29c81290ada190430e88b6824700e470a83bd0012319c1de80090072426c70a80d908263b9c8cb84fd200e3c8c74c845108f6034c066812d02520ce42b688b70c3a1392061c00501e6059c0618d7d11520ef42cc80391c2a09ba061c0391c2a071c0ee8039213638541de80d908263b9c63391ad01863e74272827f019a034c23d91b30b3a13ec1b6812321b6093a0eec039077a140c454859903ea385406680d31112076c627416781e6001c0008ccd1bae3192002c0f303c600140ee86c902ce0ef400480d900022f2c55b8ccf1fca15b42598247044e46420eec0f303c600140b383bd00120b7c171816781b204fc1de8009043e104c6c48e8504aa3ea209fc6c9013b426c0288ee71b1241642a38166800b03cc002809d077a00045e58cd119ea3454667409d81e6078c002809d027d02f684d80510d9200ec749838b1f3a18841da90ff06b20a5415080bd04e104fe84d80510d9203642098d89076a46e41cd83ef19422f4467188a9004a420a04ec1e3082636241da822309de027401281f2813b01440f1800501e6362420983b523720e6c1f581dd17a500160f180f3027e02740008bcb19a2333c0008c95038e36fc27280050376308204ec13f01b2078464d80cd013a338a09fc00103fa04fc5e541fd882636241da91b903ea140c1de85991152087c8b68913133e13544cc41e3800e03cc5e78001199a078c1de800919ba00946c4822309e607ce03a86c10d7a355c6db829e83c703cc0038cdf077207cc5e741d18012095a0c9c17120623a0209fccd1060a3252095c12b1ba903ce0798007027e07f40c981d100020ef47af849f001200e44278b71170231bc0f18b5883a30ef47af8c6f1d3645b4773419381e604fc0e88001077a00241288b250ada00ac7cb8b5903263f920e8c13f038e03cc09f82db000e03cc09f828f03fa00041de8b25170234545ac827b03a22dc2147c1fd0a06183213dc1bb02262ce40a083cc84a300045c041fd80022dfa0ddc1bb138504fe3c9813f01e609b463781fc849f225444c82e9112d07f66c18b5116861f8c83341e383fa1ba48ac413f8f26036400380f3027e07846eb8b4f1bae078c8b08b5083c7375c58e414583b22d0a09fcdd7169903ce0038145049e09441de8009007209ec165884f027e00047948c3b1bf61dbc637803d1b0203cc65681e3047909ee1478c6f077a3d7c00480d91b0220e413d85af0f190a3e637800110ae32aa128c793049f0514003824f077a09440eb8e9b0f3a083409f8c6f1a1a32ec1b980430e6a3f7411e8c4884a309446c184d684ff0a2c1f385dc84a31e741068c6f000232ac3cb80011a1e33ac61c886d10e1093e0a287911b1201c43ce8c6f1d36360410682510cc6094c127826d1b06034c13f80cd04e61eb213fc3bf0aba408c8778835107e1cfc79e82ed221d09b63cb82359bae0d52113c02500ea389c2d686170e7e38ec74c4193893e089a0a2c1930f2605120f1c2d10f450746095835f08fa3e820ddcd3510e1064e00381bb032607440e38f5306ca20920e8c1c70c1a064e8458193000207cc6874193877a2f945fb819303a234545e141d1875a2f920c9d08d0e5a1ddc1de818717ea064c29a41bb800e03640dd81d103c507ce2b1902e83c7078c0f080251bae327464841e39bae2edc0f0c413076a426c7ce84f90826426c0288d890f2246e41cd83ef08b6188431c844a83a306ec06c81d10a06014420983b503e600ec3c88151029e0bcc8a5814f0d9200ec2098dd7213601441f7845b07220f740f081e321fe0ddc78e857120fe04ba0f9cdd719ea3e5c62d41d19bae0efc0e8803b08260ed4281805103e60e6c1b891b90992125c01088a3054a14040a784a683e707441f581dc83c30bbc303844a83bb2f8439f87411b6a36dc3a480cd1d023c1c24f84e11d3a0f8420441d19bae0efc6eb8be105622eaa0ddcdd703a206ec64641d19bae2ed20ddc3411c1d047e1f782fd023d)) (q (ReplayFast.packedGroup 6 0xbf60008d0685f3000468f42f380023212177c00119ad0bb60008cd885c7000466a42df80022aea16ec00117d90b6e0008d1685a7000457e42cb8002346a15cc00117150ad60008d188563000469042af8002318a14fc00119110a3e0008c82850b0004621427f8002311213dc001182d09c60008a6884df0004620426b8002311a134c001167509660008c3684a30004611424f80023422126c00116f908fe0008be2844f000468241fd8002332a0f9c00115d9079e0008d0a83c300045c341d780022e320e3c0011695064e0008b66830b000464b4183800232e20bdc00116b5059e0008c54827f0004659412380022f0207ec001196d03d60008aa6819700045e640c78002293a059c5931c2502762f881db0952018457084ec80930334024407ba16e040a031c02b1065017e1f185d8808309e4207809504d100fe0578132800314540004023829e20f47c7400587c60c62000c04100be00142ba8503077a000403d80f50046289c51480b301fa2dfc8cb812b1691008e0118063018e01ea011c06300f6008c01f8071000a08ec02f85750a06362404e8ee70d9214f412c406381ea0ea403d8005007e010402f857500c611bc0c2819f00a2426c0a48d8903e619cc234841b024628bc59e84771a5a0d4c5c98b5d16ea0d8c065412388e2018a065c2ef2022032a031c005007e017c6c48223204a1cfc2d686ed00c503f6002803f062a017a07ac00500be15d43618611007d031e0a484130f0a3a146c4407b80f6001401f8071008208ec02f8503018e0ee484b817b0e22362423882231722095420984310cb2194c1da822104723a2428081fd037e124c3c540c780f6001401f800100be01042ba8123018e11c423b8b7f170a2c0c21880bf0c92089a063c0c7007e048c02f81491b12088c07a861100da16b420f80fc824700040208b49007e0fb403680f5800a1e0c02f40c780f611bc01f804100be05ec38884711722052471a8431068642642e48b4080f700fc308800500be15d470c406788d211ac20d80c6807f00fc0208001164a289c514806700f62dfc0c181c680f711c407a80010082017c00285750a060ef45b880b300f503d6000804106262d22033c0410002019c0eb8b7e80cf0004020909700be071c1898fdd16e2090459c403f8082017c0338a131b12088c07a85c3163e04fc0338041000a3624111805f01ea170c58f803b09e615d42818b2908e2409439f87451b6a1bb46ec8d3b1b160f5435482010492092c24f861716462cbc0b781cb069619540d582bf04fa00fc34a40f58082019c0918b2c80cf426c028805f000a15d4281919302ce019c8cb9007093e03d423790bb204903d684d80512326465c80384131d3211342ea812d0325019e0b380511b8e010402f80050aea0614812873f0e8a1d446da8dd90d4e019c5a68b43056a2d1c86083b680cf017c002857504760ef425481d501ea139c12484ef00cd061602084711699059e0288dc702cd05ee0208b5082cf01045a88123800a017c7fe87450eee1cfc6da83b90aea34ec11490a909aa432207ad18700bd031e20e817a808300140ef80410ffe3bca020c0050246077c0638001038e03d45f280411d022fac6db87411f7e38ac5f440cba13601446c481491c5e19542418e8d0d360b4c235841d1e6a0bba063c00500be15d41de85030196059c06390f701660ae41e240c7800a031c02f4167838e032e00281df20fa059c84d80512326032c0c2805f20c200143648503204a11bc0c9c41320b23a641f7882b0e6506160658d83000a061406981df000a08ec0fa805f0a0608740c941858196360c028919301a6001411d81f503be059c02f8575077a033444483830671032e6eb805f000a06140ef8575019631c474082090d5e1ad46db82231b6a1b4c6ec87411146362c12683c502760be472e8df28197061402f80050072077c2ba847121aa383439f87450e821d446da85a11bb236dc15a8249190229fc54180ca830b061486080b720aa041400281df00be15d42798e81019a025435781bd1b6a0f848c541bd804e3aac640418580be03d442b8c5682cf0ef40b381850002360c0a3418580be00142ba81850772077c11490c8830b059c002800100be15d428183bd1a1e071c7ee8313187a02cc1ca416782ce360c06983bd00be140c002823b0b3215d41354167800a375c07a818502ce32320c2c1df0009002e00581848327033444040f381b63abc1f440bd9d463bea03dc05f000a15d47f7873f0ea236d415a405f80f6017c1288001017a35f407940bd80be01ec5ac800500f6017c0ea83bd001202f45c140f3877a002402f807b1706425c0028f851649017e02f819300f6075a02fc1bd01e60014000807b17ce064c57a805f077a12b41c68d12837b03cc002800100f62f9c11f8cac8327000403d80f31a1a06f400087a1032506f6000807b01e62f9c7d58d0c83270a1461d40f3800a000403d83bd001206f407981e1007235f48d68caf004e079c0e9819283c303cc0de800500f608ec1de85691ebe35f40ef81f5203a3b9a079c3bd00120014000807b01e62fa42bd8d15195e3b048278df881e7001403d83bd1a2a03ca0dec00100f60ef400481bd1a1e07841de8009038e0004189841919dd06f60de8d7d03c106f60f0807b000a15a400081bd036632aa0dec0390002) (ReplayFast.packedGroup 6 0x93406488a3027a088c36e824904961c1c0bf4017804a005c1f18115092e01e435e8cfd1d2202441f84017802e383c1f181150d7a3a4408083f1227e09fa00bc0171c4a1b043918d57235d005e0078e0f0d7a3a443608d5707c6045400c400f804a0692001c0010006003c780878906a63a4c16180db1dc2032c063801702820e9401d8e930972085402888a3021e3f440ff8bdc802f077c1dc400f9e02032c3c48353070e048c0e980cd1ec2416a001c78900060ae406683e3022a352471240038002000c10a800f019e121416f80cd07c6045474982c3029200a4128811d002e33f40e58091037900a606e8496801f085425c8e9300760f8408a802b09ea08a471286c10d7a355c7488201001a05bc13b40038002000c0c28485035a094471286c10e46355c6d5400380021e2400188c102f5000e70786c10d7a355c748905b1f9206041ff40018f12000c000800f056a0b8c0f08dd7141e089a00cc3f1001a1eda007c0e30032003c176838707263f7413f8dd701de0902007c0e300321e2401480cb090a0bbc7ee80cd07c6009c27882511bae103c0fe83bb001d00a607180290c46468c3b48d5f00920d4c7ee83e3022e0c02024c0e323461d9c74887631aca03b2014c3831fba0bdc142401981c61e2408c802905720e4c3118e0f00761af435f8e911abe0f8c2458101081210d4127827f0122102c0a480191b1100a607181190052121417783e315de188c35e86bf092a3a446af846f0202102421a814904a202442058efd0ce500a607181190f1200a4183804189e2188c2af8de48053383c36086bd1b9a3a448d1803b07c6122c080840905fa0a1404881491b12107c00cc05500f500060718789000200a400c82b901fa0e1c1c980271fba188c08b804104fd00a61c782dc8033038c00c80cb030a12141778fdd0052045c311804104a100663c4838f01c60e0c0918353234603341f187671d220ef2000c0e30f1201c40158019000201240a180fc800300ac17181e1027e000403c81d3019a1b0435e86e71b6e3a4402c805a809301c400c802b01c61e2403c86c11b9a01248d1814303090126015807102860c12001c049000635f4065878906a63b5c1c340039afa1e2400181e10032046a001c0e30f12046400182b90237383c35e8db71d223a4c1f0907a8007038c08c87890236064c1f1802b00f21b0435e8dd91aae3a440a484b91d2608a40018fc91a8a09a4167800d083e02ac08182e915ba055a08dce9307c2009408c80cd1a9201e2076c3e31a8a00342044003845203b400188328093038c3c4804905720bb415a80fd02360e1c7ee827f034f025445581008237074c4ec86c10d7a1b9c74883e306dd012607181a70376375c071878902360b7417181e1044e3f740e98043009209ba08dcdd701c61e2408d835303263f7417b82688237038c01484ab1fba046c12c8251008603340e98e3720b512ae065823f03a603341f18a9d1d520ef208dc87102361bba0ddc13f024606147ee82f704f5002e0e980291b6e1b9400541a781c61e2425581bb095a0b8c0f0822703a6416c6e081a6895b27643608d5720b6121424581fc89571e2409f818502f6046401280770d821af46ab8e911a8a033449941bb80e2038c0dd82e30032399a0ddc05109ea276436081bb1aae416c247825104463b6a253cae91ade401a251c3131e4e038a12dc40f07c6096c08040d783be035a24ccc6f05c501061f18040880f1fcc3fd840107f6101c3f787f101761eb20d2c1a50509125e0d68250892b04541f18d611c490ee61a182dd076e0ee218cc3e3063112163c4819288ef44443ab447589e637a2238ce9f16e5117e81d89f0889f31941818c7a87730f8c1dc44318b0e2eea217c30318f90ee606683b8885b03345a9442b8c362eea18cc56b063110a629d841908ca1ccc1eb8f0a826b0f6409a442388b20ed21ecc3d509ee0f7c18f8522838b0f6480881c507d103ce16180f2884315bc104441988f2104c74a80e8882f12a4778409d8ad6027220ac3c9141910468b69006881b0b0c799428b97b20a2c2ef90068813045c1f840a9a346188c67d4097812e02a21ffc10104f503fe1f680fe87e3009c7cc410d821a1e3a0b0c3bb02c10fbe564800880cb0f540324011852600421efcd4f00110f768be800887ab160c00442758d2e09d21b7c02b06dd0f3601d84ce82af0f6c0ab43c98c0e18fa1e2cae91ade3a721e0c3e308e6186c1e0400f8c46045c21a874f0ea61a8c748800f014d0f0e26087208783103c0808f21085d0efe26089df13da0ffc44f4301a27609a20a1c3e3022a038c1df82790d821af438d8e91077a20dc05580cd04d20244183841f0c46050c6d98300877f006440843bd80321c5c07143b9812a06f2093c3bb024d014e02982aa852f1214227409d80520272070c3bb01c10896112889c8003000414b401980020062192c001064908b6000822c876f00043b043b1800227d21d6c00122350eae00090a0875300043ba439b800229aa1cbc00114cd0e560008a2a8727000468e4391800228b21c6c00114d9038e00080e2870f00045f8438380022fba1b8c00115d50d960008c8686c70004583435f80022a221acc00115190d4e0008b26869700045d9434380022e8a1a0c00117e50ca60008b08862b0004547430780022e22182c0011969)))) (q (q (q (ReplayFast.packedGroup 6 0x98c0fa866100fe030c297836d018e032663b8132818f198425383570f3a144c28f851d076a1bdc1e584d30ce215da062c347011903061579101028d01ce16a826700e502d62528354815707141da409b87aa3eba04bc4c110f9024627982031e8e0b3c0b7809b03da06aa03dc5db035d01ae84d81f280d3107c0a7812111420ed2033c4f305d6103c66d403f9aae359436086fb05f601e2019c789008a00d4033803f006639cc803879d1c42415c0c8802101e204ca019c0351c3a019c3c4828f0066155c01f8e9300ce1e240488f1505b230fc1a540338eb601ec01a80ab006620c41c2403380f600fc26d875b00ce00d41d984fd070a00cc3c4804500d601a48628f1309960302048c78905e501ae3c4806b012202fc77b80230276025a035c045006a063403540339ea600fc03d8035070a12ec02290651836179c6ba803281571e2403384db091a1d6c03d803f1ea6306c02290650fee07b405583c5016a030482485490ce5030609882d903d502d627e83b30a8a058c05f8464815700d460d803f00f60e1425d84b302b1025e1a58703016d01ee033800080df011404383451d1201ba01fc03506fe38840a7808700ce1e247a98e210002002401f821f073e00d4022834d00f6017c09888d311a20fe41fb887b06c2235a01fc0451ce6201401f407b817e0cec7254067806a27a4043804500ce01ec33083390b72018c04480870f1219841b6822d13ae272404b84011399025e04387890cc20db422e84130cca181c2ea8ed90c8101ee033878900f6025c71040a992f60da43104097806a41dc4f48087029e104c23d8f89076a112c22684930c6212f404b80bf025e20ac4134097808a00840c88e59025d01ee7108087025200d483b81e70b720ce43c48067045a0db403d82f90ade27244eb83f70802272c22d89cc80f7002474982b101c2060a033c0670f120a7c31b8e2c80cf021c33080630be2019a031c1950012018a033c0350cc216e40438661067221ba031c5790ad60bba02fc06d069501760a3816701c20d9202dc02f002f15bc196400d80020784004830707c6003402d8193002e075c30d84730ae600241838d81020a11dc21b405b9d16434a00bc655001a00241c883951ea6005c3c881c70906019c1c740178292071a006c1e106a6005c00681d6802f002418c8306801b0d4c01581e1022a0f8c004830707220e5471286c10d721af46ab8d2f1d22005c1118f47001a029c0e38155018a1faa00bc08d210e053c00b4059869a08cc434879303f622d202ac0090001005e09882d9002d012e1da87bf00621192020c5b7083a00c40608464806310745bb40198b76140406a4003963a42345d84001800208ec0438003056a078400c8031044e0dcc0c380431fba1264137813f047a0c4c071403180321e5c11a8019856a006411381870062089c04381e1030e0b74012806d22ce421a00ccdd7051d000e00080030f2e0004001826d1d36021c00c831318de038c1d880410c46012c134827f072e0e6c12c827b019a0f8c1b9804304f2025a025c40f07c60bfa020c307050a0bf418280430945000e00080030032014478980030696021c0e381ad016d00661b28187028d000e001801907e6021c8438dd7044601041c3835306861e6411f4041822a010418382b904d20934015837500f1010608a80408093068c03c404187c60094020828500f21b0435e8d571d223d1c00683f0800700c400c808700920e1c1a9834302021b1439380028093021c6eb8dc7007a012415c8269049a13d4207837307761cc476e40499b8e00f400e8015210e08c40a48b791ea6375c08a8087009209fc127809506e60e9457c8ee101f90126107823b01b20334020838d04b2374c115880904f5010608086cb0d7e1fd200cc0190063421c6e38231003603fa00cc0e3010e04dc00c8353034e0d0a00cc087210e05247a9822302ca00642378483004a20cc135861f092900660318268800742346eb823e800300041478001055e000400180350169000e00180d300320d9417981c70abe010402480b7218200c2024c00300320d9417981c701a6010401c855f081e040436686c51b9a355c69791bf02aa34ec6a2905b028e228c24f816f02ce0144087802104262192020c1c7019a0d2c08a87af00521eaa018c1b302cd000e00182ae80530c34587813080070064001834b043200e472c8605038e035c05b40039c4a1b0435c87771a5e0554014804b000500a60e38fe10f22051a00cc2af0032038c1b282f30052157c3b1876907c6045c69787270e72357c054805f074e103c23780b702aa19cc78a8f8f0c96071c1f5877f0446228c7ea814680330abc00c834b06ca00c476b81c68033038c1d58019055e038c1b2804105e500a61b291a305e5006615780e30756006403b86c10eee000a00cc0e3075601c409c804b002f0b1c0e3400386ca05840a3400180021e240f082e31dae0ad2000c0010006005c00c804900520c4c06540498f120c4c1a9402986260e1c06680270052012411f80430e460b3c02e8dc11f9101262af829a805303341a181010d961acc368401986260e0a00bc00300021e2400b830703260ae471286c11aae052400c8269235e1c8a00cce250d7a3a4435c8d2f0d82376427881150abe373c0158ddf07c6103c04a860315a246fc05380ab0662) (ReplayFast.packedGroup 6 0x32e24181491f5a003443b8000801f120c0a4846b0cb200348289086801b1e240a48dc7002a014402681171e5636a408c80cb001a03f402e87891b8e00540288e8b071e045c79582c523820b0c0268da9210e052400786f908ce372c0ac85db0bbe3bea065c00d022e01746e3805101d1003e0068d8102ba057c6e3805d00a21e2400a8e8b071e045c79580fd058a02048e084a7074a0e040d081990599003607e8dc700a2006c7458789023a14bc006800f1f9603fa007c00901d6003c17780cb063204a2007c00f01e20d0c1e0834081e303bc012810f01e103ae07582dc823b371c0268051029217ba08dc2c1057625ea087c573021d04662418f80822f37d4297410f89e6440a07ecb0308fa3ba42098dc7009a01440a48e4b1b5216a40958d9d0895003e007838281eb25ec19180e281e30b2c1a081ad04d503be03683b681d73f8411340e986e20dcc580882d04e203646c1831305a6038c1d880ef21c5039e01b8539023e3922070c3370612062a06fc0570859037627982f4816b3f8c05a40d783ae1e2414f403187662884018846c8193175450640c78056070203dcc2b089501de1f383e500f61884070849c80cf0a9402683a0805b054c84e401f838e007c5a8802d163a01dc5a68c771dce286c50c80671f3a14447854067838e007c5a8802d163a01dc5a69017073a11e40208b4908263d4c5a7801901f6392c5a281cf009500b66c0810501aa02dc00f8b51005a04ec0338b4705a2025407386d91aae3f244388b4518de2d0a033c01f16a2415c0968b43169a2b4420786d90db6355c0fb80d71e0900b60e380d5016e007c5a8808d01121e445bc8015007a2d240408373077600b411c834701d22d34033905704322d0c2f08b4e80cf007c5a8885d168d00b6129820d0191007e01680d5003d019620f814f0941007e58e801f169e019c5a2802d038e286c50c856f018e11c478584870c2e041403240c780ce2d1400f8b4f0ade2d3400f8b4f005a071c20f814f022a019430d84a116a5019e016805b846601660a7808c805b071c02d8b450b1631dc02c8b43018e2c74016801f169e019c5a984f3169a369430d80ea818f016400f80c704ae031c02c8b43003e00bc05b809502e22d3c7f18dfb0f262d1c01e8b4905a20dcc16b40c780b60d545a2405b803e2d3c02c805b1685019e6fa81c680b302dc00f8b4f018e2d1c86e80dd163a044c06f8b5300ce15bc02c8b4480cf071c2c38b4705a2007c5a7806712fe2d340e7822081bf18742b5806481bb071c01d8b4705a2007c5a78c6f15a62d14082856f00ce2d347148b5306da16e41a884c6818f02dc82b8b1d01ba037c6d28b4d081e007c5a781c720ae2c7401580c700f2186c35c8b531a5e161c6d8813b1fea03c423f865508d20e742d383b316dd03c65a6801f169e071c0768b5308fe19543498f190d3103b6330861b0ad617c42fa841481bf071c06e8a191e1611e40e640dda0ae2c7406e80df0c6e2d4c30b801f169e13cc03680eb8ad6377a06fd05700562c7206ecb4d0c2e02dc6d2802b018f007c5a784f3038e377c03c85570d7e357c72a843280cb378c6c5401f87aa13dc6aa801f02763bbc06380dd00ca2d1a06ecd7d163a02dc20582d1022603ac697874f1d2612e41f085230c2e10f421a8b4c818f017477784f707aa007c0f780c70c0e0b942ca8b43016e355458e80dd168e086c168811315022332063ceef09ee0f54063852281bb3bbc05b86170c7a2d346d288110d7e0f746af846f0865007e777801e818f16545a28d55143628645a18171018e340c5a640c79686075424f842500ba2c746d2802d1a56204200fc3d5038e398c063835709ee0f540b682e51dce02dc2ca8b451aaa286c50c8b5301ba085c10a801f163a04d45a3836d0e320b441a888e281bb03745a18595168a0f540fa81d50af223fc49882d101be2d1c1ec88c681bb286c50c83c6818f16545a28d5507aa286c50c83df13ba007c5a981f5168607542bc891280ef071c03b8b45231215940938b4880ef071c03b8115084a01c48a38b53038e00442c8852d20f22d2426685610be2130447a8a0b0efa17ec6d6813880ef2d3c03b80c716a5031632f81530189035e7e98b4880ef071c23f807710ee2d1203bc115038e01dc36086b91b9a1ddc69e849f01ae2d241ce8def0289035e2af81c708fe13c41dd91bf081e02dc339864b098214ca063c55b09e20cf2061c2d100cd02a600e848106d607e473883111df501a602b80d280bb01a4004800101ae017401b8d83062a0e2202ec069001200046c080a9042e035c21f8d831d362a2c055800900ba0aba054c0690012000406180d707ce0f946c084491b063a6c03782e70a56149c25784b917b2436c06380a881af01a400480010072401c019837f095e12d41d2909b1d7e091c1da85170f3902ae84d91aa80d300e403f806901ba401c3ce803900fe01bc17380ab0a2616341da843f0a5e04ca055c03900fe1e7406e9007015635f403782e7051643741e9844501ad02ae28c851f089202aa070c01d02f20e8206ecd7d00de0b9c145879d0a2e0ed428e83d3007201fc21d852101aa437406bc13302be039206ac03900d201fa037c03919e201ba063c0d906c646ec07a406f81c601bc063871f032d01be01c8e211cb60fbc1d1806e818f038c6be80391d36)) (q (ReplayFast.packedGroup 6 0x2dc035802500ea1b0435c8dcd1aae34bc783810d093e038c103907f000d014e0078011007a021c00f807d028e104c1da8019016e01ac11d80d9004a088c118822f2372043c029883308ea038c30b820706b609f407a408586b641fc38e826080fb00f4043801f003201f2041c03d010e2b6400f4011802246240164011802200b600682f28023021c00882330b16023463b808480230034008802c809711e4209804a805b021c00f8c91211a31f2008c0110032021c00f823b0e5a1a9c06c8c9118fa2a547a9802d05563bac2668c93098215842f8875509d6127c139907f078a24ec67389c4807b00f4041805d001f003c0404083810602440068bb6812300f4899804881070034041803d18ee00f404184790b26405c2c585030165020e04180490079020e01e809118de0294041858b0b26140c00c823b0f3a083412e881b21ba04cc05780e50ef23c2a057c6070882190408e83b4814b31bc11d80a5016a206a052c5031b020b9c1e98019015e04ca048c03d0a0602441e990d3014a005403f80af887611141da8c6f01d21042052c087003e022c11180ff217902462ab80870242007a01ec0eb01be03e4048800d21a6059c00c80b705e600f47f180e3015e0d943708d6510e100f67f180e305e6155c00c80870b121dbc6fd87930276005401e80a501ee1874883850d0ec634bc6b291248187044406140f9801a31bc1a540df81d6024400680de81c3188c27982d10dea1db43ac850b231e10d2057c0af02cd037e06f80f901c2038a07ccc6f01be0bcc0b384f30032021c00f817101f209fc0c382591b12088c10080ff8dde1b9420b40f982e20b447ec86ef0dca02ba07bc1e703060ebc13540df81be08ec06c87930032021c420835481d7003402e834a81c33f8c00040df80d6061c400832881b701ac0c38328815f021c20b801e801f46240074097897207d2049c09315a5020e03f837b0105024e00680d50fa902060688012804705cc07c4013801a008c024801f010a1e44046822301120054040807f0266415c10c8105007a02dc01380950126322c63e8c5902020dcc0b88012812700340498c5718a6103c08086cf04b607dc30d8c5b1bea3172049c095004e05c485e86ef1d221a84080837318f5021600f80cd009236040a9800d01a6007c0248f53004604cc173905700de0d548c4879d063e0c6c18b808507a607d40499007050e392c32684a70b9e38cc3308df50d0e17e41498239012e02bc0ef8887017f0fd444240af803e0f8c66f8cdd199a195c64c4097915a220c453889303be06dc298833481270f4c7a98da90126118c29d880281270b1401b846508360fa42e882cd0d2e3c741a68596810b008c006813300921e7418b831f23120d54173806f20ae034c7a9847f08ba11641da8093058610341a684cb015e1e3404286f70796154a049c79d113a401c1e586eb094e024c3e087b504861eb2032c10f06450126006809700ca0334024409781a2034a032c00d0046077202cc1df175900c601180310093034400f4031819a003402b80d300e204c4771803100920ab46324049801a00448c48c7b01fe323426680968063003477180b7004a0122011c01b0032469200dc3ed00b208dc0118f15003e019420f814f001a0ed4742853d006202fc6648103003603840c5830d01a63d4c72585a90bea199406f87ae80b73d4c725402381d6016c78a800d083e008c0a780db011e228c02683a51b52227206dc2231e2a007c7778019001a0bcc21082ae80b7016c048c00d0695016e006841f00463bbc00c814f1c0a07c40468223046e016c7a98b0f0f22260c72583a50b6e201c1868af080b700d401983d705e60a3c15784f30ade34b46f3816701c6036c1f48e3f0502389469a809080370c3c305401981d6006402d80008033053c04682331e26013400a841f1c0a006c0f8802d0386035466481050206014401e8087003e00341da837d1dd6062c510865f061e0c241858e4b1b52034c2d480191d260e142fa85b1059a19940e580df01ee0094784806081ef2fac5e3822b17fd03ae587898301ee3324092814f083e03ac08141278b6e006203ec04300f9048e63b84790826371421441218952334c20b411fa03e1824045411d8b4a452208cc0d308f23c2c08bc31f008d03a61e991890476036400882331bf6214c046801501d1043e1be82e481ff00442c58233011a0a241e9400f839e31dc23c858b001d03f63038d5a81e33bbc8d240eb8316053419f808c81d33bfc1958d9f0709007e006801e8197076c0ef8c4e817702c409e40b3873a003e209804b0082006472584190542197a006c00d001e14ba006cdd7001a00040598b03001e00347a982b3018902ce00682550001003e00780d904760a64075400f89060524006800f000238d43298413016643ac6eb8f5302d6392c05d85bb1f12448a059c00d001e05242418fad0001003e0a484831bae3d4c843800f03120d1c727400f890605248758b7902d6421c006800f019608e2007cdc7002a3d4c3898dd7001e02ec72582870709003e00780e91bae3d4c726814b016603ae843814916f2003411c40e9801e03a40a4848321d600ec0758e350d92194c6eb83d7017e36a414e804d04c903ae006800081d30524241800d00763a4c00084131c6a0e141da865322dd003e065800f1b8d) (ReplayFast.packedGroup 6 0x2ee41ea80dd176d013600383d1006e0f3c068801f001600741bf85db00a60144027804d1b3e36a402c80a1012e07d40cc8d7f0592019c3ce8bb1176e01cc1e68061176901ce1df8bb880c3001c5d68a0f102e2ee430d843080b30f3c1e8805300a200740278d9f00c20dfc2ed84b900ce0164112809280b3034400f800b00b101861bf83cf003a176c1e885b1076a10e40404053803a0dfc2ed83cf07a2022402985b10845014e1e8837f00a6007404581690112176c1e780d1003e002c25c806100ce016651f805880cf1a3422183c880c31e746c0819106cd016600e84b9073200dc068801f00162ec40248bb7128e25042608bb9079a161c2158bb480a7001c044901f003a176c01b80d1003e002c050807d03ea06640cd87d303f20634259879d05820f6c3ae85c101fa0c9c1be811b175d002e006918900a6007424f80590972383c181800b0d79016602c842f00a5002e0058c5280b3014c70786c11b9a109c00e4053801a001c029806100b2319a030c00700a601842c38129000e17c400e85871ade462402b819f00ce01dc227847300e501de00e83cf06ee35bc28191890246104c08c844c80e7001c2278da30c36117a033c3cb10990186003850300c2014c8c4801d1bea31dc6b78129089e17c4076861b01910186003805300b2319c2b58df5025101660038a7d019e0f1c00e4053800e009402b801d093e0034634918900ce31842608043211a1cb439786a70d6e014c274806109ce10142ab855907a2319c1bb80971299014e003908d0e5236d424f801909723c1c6334049800e0162018c3f912a10076003801d00a637bc1e580312312019c01d8e9d00e63a84502807d1afe281474e8049033a0bc426890a280e70afc49a809080cf43ec266804f01150196003805d071d007600380311d42007c1e7839d003a179c050806500ce01cc0038ab7158e2a8432b8ac280cf001c03283cf1d420074050803107a60e742be8557003e027c55b8ac70172019a032c0071d42007405085e90bce0a9c15183d3006200ec03b86610b2e0e8404380a900c901de00383cf1d42007405085e7055217b401883d3073a15f400f807702522adc563858d09822b0c27891210446022c77d9029033901de00383cf1d42007405085e700620f4c1ce857d003e077c33b40678bda01fc260895707f6254a00ec00700620f4c00e8ea1079e0e742c6808500ee027c0338177007615f400f81df0cee114c03e8083057602a47e6851f042a062c13a409f800e16342be801f03ea077c33b82bf15d235dc0514077800e00c41e7839d07a600742c68085025201dc02940858082031203bc007003a0f3c01883d3073a15f401b8e9d00ee16340bb803b1d4202140488157010e063c28f804f040a199c0544087800e021a042c00700620f4c00e80670b1a05dc01d8ea108a601f404182bb01523f34032c51f0409014e750806500a501fe1e1908c80cb007c006801880a7001c75081f5003e003417040499ea636a2010c021110d011e20183fd1291008605f8882803b001c1e78ea1003a00c41e985970042005401c8379203e02241d0821f2066011c347868b00920afc03240498316014a010c0070062019c1e78ea1003a0f4c2cb839d070a36a4010821d0f3a0124148818b1016014e003821d003e0afc347868b03a2126a024d06f10150086003803100ce0f3c1ce83851b520074024808901160e840df8293004241bc3ae807f00a501260038031003a0f4c2cb8ea1003e013c042829106ba08e40468049013e087c03288791ecd027e0038257010101967ad8064810b001c03383d30b2e00dc83782ab0092199c0524049800e159c2eb80f2803b001c01883d30b2e00dc01d8e9d010a0074033804920de024404f811f009e39c41558311063a029685986970692023204fc15707b60a5c04f4091800e06ac77d817507410126003829304fa3bec1d0401d800e021474e803b079e00c41e9839d0afa00dc00e8067009201fc1108087835239c41d04049809202f480f4067800e019a024c2ab009e2de40e4875d0c11007600380851d3a00ec01883cf073a3a8400f8295052636a41d0801d1df6084415e8048810b001c74e83cf073a3a843e989351b5201f46bf8ea1003e012606680488107001c03e8031074101f602781b9011501ce0ef840680d7001c10280730cce414a029c21f101501263e187bb07f61ee2018c031007b11e40404031801a3a84018900701a6012400d800d090e3c2c09786370e0a045a018c08102b6073200cc0070195003e10f8007801e001c899800f006200f2007c087003e0334003859500020064071820f010e003406980db047603641c48f89001e007c0b3829f03b617c4440877d11210066043800d01a6001c2ca80db000208ec06c83891dce104c01e80710032007c17383a9025e1144066851910f5004680183991b121e4423080ac801f001c2ca8001047603640438d151d260e2c25c86c904160144055843d0211001e006823b001e036401e8011010e007c012801900fa01ac05b814700a2001c11990b5011e04ec0a8808302ce44a40f482ab09e601d436086b91b9a355c697810d010a038a003c00f000e059c1b2803d03b20042003c011001e0d94000807d028e156402988a3027601f40078147047603640f48011007a021c00f803b0032))) (q (q (ReplayFast.packedGroup 5 0x26001800d0026002c173806f069600ac22a800902cd004e00581070026059a004c00906ca007411484f5091e1bbc372849f065d004e004836523760072005cc77001a038c02e8009003a004c005834b06ca00ac77385650a2e269c1148d11007e0d3a009c00b0136000c00e805d01c600341a58365018e010c05b400b8c66002c00680188017004c02e863301c61c14005801d06a201042f889d68027004c1e9400b8016035a009c4470c66003423c8ee7003200ec02e851900ae0eb4467400b8682044c02740078006001c0328167005e014400b801c800f000c00580011b060c5401c80511dce457c0098045000e407c0458f391ea60a4c19040138002360c00e83650452157c029400b80a2000c006801b016e004c147810b00160162009c00d15160c5401c801d0d92465c773919b20b20e14019801f0ade01a4066804900250146001802c802716a43de837700a2223c009888880b3415c07140138332004a02bc00d00060d2a009c0570025007e1cf801e806b00d400f4045808a007a013c057004d00a6014813880a7082400e4051a136039a019c03322c5013e156801c809b012474040418cc20102024c1df003900f622b845d1d590076001800d0039009e013800300f21af46db8cff19020f84749803c800f001c1d04047800e0302021c00701e101060038062807b001c192403b800e08b201bc00703c900c600383388043001c2cd401d800e0aba00cc00706d9005600382208027001c0fa400b881e0382001c00d01a2007c005801d093e00541ce803d07a6155c00c80491762004c5dc8fbb0005004e009801d007a0f4c01b80d1003e002c00c8a3f002a0e740208e3f083612e45db80490976161c03b853b078a2eec1e48bb508e601aa00cc007003a03443ce86eb0026415c6c0803d07a600dc2ab84b9096612ec00a8377073a007c02080d5016e008420d81270a76161c09183c5174a41ac1028c930032323a010c00700b6170401081df14f9006606181968027001c00a801d06ee034400f801903ea0e7401d805d050e016c0108479002500864aa85cf1aea00840238031129500ee00380d103ea007c00c801d002a0ddc1ce800b17562ec401d8043079616341ea8bbb1ade2ee42f8894f09fe08aa021c0070076034400f8015073a002c5d88bad03ea006400e804309222ee42b28282808728f451f83c68077001c00a80d1003e002c5d68bab03ea00645db856f03c6034400f800b073a2ec432b8bb9008600741bb83cb0b0e2eec6b785f1013a13fc4a74015800e034400f800b003a0f440268015007200ec0458bab175a01240fa822302d20e645d889410982) (ReplayFast.packedGroup 4 0x1e7c0da81b106661a7400086550f51001e0068006801f004470740078012000c1478013000e0d2c71286b91a5e055435f8d5f0d7a3a443608d57005604541798359002a006c04680b704460f8c20780950e9a42f47a3843520e6029c05880228017003c1a540058006002402a8009000a0b6c01b800b0cc200c44094005805a00742b98007001a00141a5401580120002005c00f0cc2005c00580410029005e004800b130603ba00ac0310fb1002e007800a8027002402a400f80ba001a005c009001a00a2004c003001a002c03480cd0f5e002c009800d019a0024034801d084a005c007817d002a0b9c18f8317061a0c6c3e287b50f661ec42e5860104be1aac3ca86270c5219842b986690cf61f043e387bb007a0082007c009001d005e006800b0026033403487ab1306017a009c009000d004635e8db70099002e0068009000e000c1a5802b00ea1b046e6800900060bcc2798007069600ac01a83151516007400b8d0102ce127c3648381070a007c1f2814701f641641b240098006002c00483d500ba015c01280110aae0d940238fd300a50046005805d00ae002400180310c6612247de80cd00da009a005c00d0016007c008400b808a0024005800907aa00741b28ecb028d002e2c6800907aa0224025800908b6104c02d83d700f5)) (q (ReplayFast.packedGroup 2 0x24006828f022a00ac03c86bd1d22001c00280011e5e02da000c0090001001e004800d00e2000409840058012003400280b70003006c0004005800e0014004800d001e01141478115005601e435c8d2f02aa1b046ec801d011e088c12282b706b20d7c06b8095081e180c6d88099066202ec36e86df051a) (ReplayFast.packedGroup 0 0x60004006800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28771 : (runProg 6 (evenMask 217) (s28771,get4 s28771 0) p28771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h36 h38 h44 h52 h71 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5851,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2235 44),(R Z7293 u16 16),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4937 u22 22),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1351,(R Z6306 u16 16),Z1351,Z1351⟩,⟨(R u111 Z2470 111),(R Z7460 u16 16),(R u111 Z2470 111),(R u111 Z2470 111)⟩,Z3284⟩,⟨⟨(R Z669 u69 69),Z5282,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1525 u22 22),Z6618,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2748 u85 85),Z7731,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3550⟩,⟨⟨(R Z904 u22 22),(R Z5452 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6853,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2887,Z3837⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4832 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1145 u85 85),Z5985,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2320 101),Z7334,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3175⟩,⟨⟨(R u10 Z465 10),(R Z5018 u36 36),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1388 91),Z6356,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 Z2542 52),Z7514,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3321⟩,⟨⟨Z705,Z5340,Z705,Z705⟩,⟨Z1547,Z6719,Z1547,Z1547⟩,⟨Z2797,Z7817,Z2797,Z2797⟩,Z3616⟩,⟨⟨Z927,(R Z5500 u22 22),Z927,Z927⟩,⟨Z1851,Z6923,Z1851,Z1851⟩,(R u57 Z2929 57),(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4856 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1210,Z6046,Z1210,Z1210⟩,⟨Z2365,Z7371,Z2365,Z2365⟩,Z3206⟩,⟨⟨(R u91 Z557 91),(R Z5078 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z6482,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2600 52),Z7635,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3378⟩,⟨⟨(R u71 Z752 71),(R Z5377 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1591 91),Z6777,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2839,Z3691⟩,⟨⟨(R u91 Z977 91),Z5677,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6951,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2945 121),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4887 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1249,Z6238,Z1249,Z1249⟩,⟨(R u111 Z2421 111),(R Z7425 u16 16),(R u111 Z2421 111),(R u111 Z2421 111)⟩,Z3264⟩,⟨⟨Z628,Z5125,Z628,Z628⟩,⟨Z1496,Z6524,Z1496,Z1496⟩,⟨(R u52 Z2662 52),Z7677,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3488⟩,⟨⟨Z822,Z5404,Z822,Z822⟩,⟨Z1647,Z6804,Z1647,Z1647⟩,(R u52 Z2864 52),Z3799⟩,⟨⟨(R u52 Z1009 52),(R Z5765 u36 36),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2117,Z6991,Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,Z5857,Z1133,Z1133⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7299 u16 16),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4948,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1357 u74 74),(R Z6317 u16 16),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2477,(R Z7467 u16 16),Z2477,Z2477⟩,Z3299⟩,⟨⟨(R u10 Z677 10),(R Z5316 u22 22),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1529,Z6624,Z1529,Z1529⟩,⟨(R (R Z2777 u22 22) u38 38),Z7774,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3570⟩,⟨⟨(R Z909 u22 22),(R (R Z5468 u22 22) u36 36),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1786 u36 36),Z6860,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2894,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4838 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1152 21),Z5996,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2342,Z7341,Z2342,Z2342⟩,Z3183⟩,⟨⟨(R u10 Z482 10),Z5025,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1392 91),Z6372,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u52 Z2554 52),Z7531,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3327⟩,⟨⟨Z712,Z5350,Z712,Z712⟩,⟨(R u27 Z1554 27),Z6725,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2804 u102 102),Z3644⟩,⟨⟨Z932,(R Z5507 u22 22),Z932,Z932⟩,⟨(R u37 Z1880 37),Z6930,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2933 121),Z4187⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6060,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2374,Z7385,Z2374,Z2374⟩,Z3210⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5085,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1429 91),Z6490,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2642 u116 116),Z7642,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3415⟩,⟨⟨(R u111 (R u71 Z759 71) 111),Z5382,(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨(R u91 Z1598 91),(R Z6784 u16 16),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2847,Z3697⟩,⟨⟨Z985,Z5721,Z985,Z985⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6971,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z2952 57),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4892 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1253 u72 72),Z6262,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u111 (R Z2432 u103 103) 111),(R Z7432 u16 16),(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,Z3268⟩,⟨⟨(R Z640 u5 5),Z5146,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1501,Z6532,Z1501,Z1501⟩,⟨(R u52 (R Z2671 u36 36) 52),Z7697,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3496⟩,⟨⟨(R Z827 u72 72),Z5409,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1653,Z6823,Z1653,Z1653⟩,Z2869,Z3814⟩,⟨⟨Z1026,(R Z5776 u36 36),Z1026,Z1026⟩,⟨(R (R Z2166 u74 74) u108 108),Z7007,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1137,Z5871,Z1137,Z1137⟩,⟨(R Z2299 u47 47),(R Z7306 u16 16),(R Z2299 u47 47),(R Z2299 u47 47)⟩,(R u121 Z3144 121)⟩,⟨⟨Z406,(R Z4963 u22 22),Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z6326 u16 16),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2516 121),(R Z7486 u16 16),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3310⟩,⟨⟨Z681,(R Z5322 u22 22),Z681,Z681⟩,⟨Z1537,Z6670,Z1537,Z1537⟩,⟨Z2781,Z7786,Z2781,Z2781⟩,Z3589⟩,⟨⟨Z916,(R Z5478 u22 22),Z916,Z916⟩,⟨Z1799,Z6872,Z1799,Z1799⟩,Z2901,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4843 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1182 71),Z6018,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2351 u38 38),Z7347,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨(R u27 Z518 27),Z5032,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z6398,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2574,Z7538,Z2574,Z2574⟩,Z3353⟩,⟨⟨(R Z719 u74 74),Z5359,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1565 27),(R Z6764 u16 16),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2824,Z3661⟩,⟨⟨(R u27 Z938 27),Z5593,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6937 u16 16),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2937 121),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4872 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1229,Z6078,Z1229,Z1229⟩,⟨(R Z2380 u102 102),(R Z7400 u16 16),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3239⟩,⟨⟨Z608,(R Z5093 u22 22),Z608,Z608⟩,⟨(R u21 Z1455 21),Z6501,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2648 52),Z7658,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3441⟩,⟨⟨(R u111 (R u71 Z768 71) 111),Z5390,(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1621,(R Z6791 u16 16),Z1621,Z1621⟩,(R Z2856 u103 103),Z3743⟩,⟨⟨(R u52 Z999 52),Z5736,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6979,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2975 121),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4899 u8 8) u72 72),Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6282,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2446 44),(R Z7438 u16 16),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3273⟩,⟨⟨Z645,Z5179,Z645,Z645⟩,⟨Z1507,Z6580,Z1507,Z1507⟩,⟨(R u37 Z2703 37),Z7704,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3522⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5415,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1658,Z6830,Z1658,Z1658⟩,Z2873,Z3820⟩,⟨⟨Z1036,(R Z5786 u36 36),Z1036,Z1036⟩,⟨(R u111 Z2214 111),Z7014,(R u111 Z2214 111),(R u111 Z2214 111)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4791 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4821 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R Z5970 u16 16),Z1141,Z1141⟩,⟨(R u101 Z2311 101),Z7314,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3166⟩,⟨⟨(R u1 Z417 1),Z5008,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1383 91),(R Z6344 u16 16),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2529 121),Z7506,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3314⟩,⟨⟨Z691,(R Z5326 u22 22),Z691,Z691⟩,⟨Z1541,Z6710,Z1541,Z1541⟩,⟨Z2788,Z7806,Z2788,Z2788⟩,Z3602⟩,⟨⟨Z922,(R Z5495 u22 22),Z922,Z922⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6917 u16 16),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2908 u116 116),Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4847 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1196 u85 85),Z6038,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2356,Z7364,Z2356,Z2356⟩,Z3201⟩,⟨⟨(R u91 Z546 91),Z5053,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),Z6462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z2586 98),Z7545,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3372⟩,⟨⟨(R Z723 u74 74),Z5367,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1584 91),Z6770,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2833,Z3668⟩,⟨⟨(R u91 Z967 91),Z5648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),(R Z6944 u16 16),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2941 121),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z4878 u8 8) u72 72),Z149,Z149⟩,⟨Z1238,Z6094,Z1238,Z1238⟩,⟨(R u111 Z2412 111),(R Z7408 u16 16),(R u111 Z2412 111),(R u111 Z2412 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R Z616 u108 108),Z5115,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1470,Z6510,Z1470,Z1470⟩,⟨(R u52 Z2654 52),Z7665,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3447⟩,⟨⟨Z810,Z5400,Z810,Z810⟩,⟨Z1642,Z6797,Z1642,Z1642⟩,(R u52 Z2860 52),Z3749⟩,⟨⟨(R u52 Z1004 52),Z5748,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u121 Z2096 121),Z6984,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4903 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u10 Z1324 10),(R Z6294 u16 16),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u111 Z2463 111),(R Z7453 u16 16),(R u111 Z2463 111),(R u111 Z2463 111)⟩,Z3277⟩,⟨⟨Z657,Z5187,Z657,Z657⟩,⟨Z1516,Z6596,Z1516,Z1516⟩,⟨(R u101 Z2732 101),Z7711,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3540⟩,⟨⟨(R u65 Z872 65),(R Z5432 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u98 Z1753 98),Z6837,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u52 Z2877 52),Z3825⟩,⟨⟨(R Z1040 u116 116),Z5820,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u44 Z2227 44),Z7026,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4795 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5852,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2236 44),(R Z7295 u16 16),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4943,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1354 u74 74),(R Z6307 u16 16),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u111 Z2471 111),(R Z7462 u16 16),(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3291⟩,⟨⟨(R Z670 u69 69),Z5292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1526 u22 22),Z6619,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2753,Z7732,Z2753,Z2753⟩,Z3551⟩,⟨⟨(R Z905 u22 22),(R Z5460 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6854,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2888,Z3840⟩⟩,⟨⟨⟨Z35,(R (R Z4834 u8 8) u72 72),Z35,Z35⟩,⟨Z1148,Z5986,Z1148,Z1148⟩,⟨(R u101 Z2322 101),Z7335,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩,⟨⟨(R u10 Z475 10),Z5021,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1389 91),Z6358,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2545 52),Z7516,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3323⟩,⟨⟨Z706,Z5341,Z706,Z706⟩,⟨Z1548,Z6720,Z1548,Z1548⟩,⟨(R Z2800 u102 102),Z7840,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3619⟩,⟨⟨Z929,(R Z5501 u22 22),Z929,Z929⟩,⟨(R u98 Z1857 98),Z6924,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2930 121),(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4857 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1219,Z6054,Z1219,Z1219⟩,⟨Z2367,Z7374,Z2367,Z2367⟩,Z3207⟩,⟨⟨(R u91 Z558 91),Z5082,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z6484,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2632,Z7637,Z2632,Z2632⟩,Z3380⟩,⟨⟨(R u111 Z754 111),(R Z5378 u36 36),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1592 91),(R Z6779 u16 16),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2841,Z3692⟩,⟨⟨(R u91 Z979 91),Z5698,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6953,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2946,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4889 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1250 u72 72),Z6246,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 Z2424 111),(R Z7426 u16 16),(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3265⟩,⟨⟨Z634,Z5127,Z634,Z634⟩,⟨(R Z1498 u85 85),Z6526,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2665 52),Z7685,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3489⟩,⟨⟨(R Z824 u72 72),Z5405,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1648,Z6818,Z1648,Z1648⟩,(R u52 Z2865 52),Z3810⟩,⟨⟨Z1016,(R Z5771 u36 36),Z1016,Z1016⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7001,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,Z5863,Z1134,Z1134⟩,⟨Z2276,(R Z7301 u16 16),Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R Z4957 u22 22),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1358 u74 74),(R Z6318 u16 16),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2481,(R Z7476 u16 16),Z2481,Z2481⟩,Z3301⟩,⟨⟨(R u10 Z678 10),(R (R Z5317 u22 22) u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1532,Z6626,Z1532,Z1532⟩,⟨(R (R Z2778 u22 22) u38 38),Z7775,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3572⟩,⟨⟨Z910,(R (R Z5469 u22 22) u36 36),Z910,Z910⟩,⟨(R Z1787 u36 36),Z6861,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2895,Z3866⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4840 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1163 21),Z5998,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2345,Z7342,Z2345,Z2345⟩,Z3187⟩,⟨⟨(R u10 Z484 10),Z5026,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1393 91),Z6378,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2556 52),Z7533,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3339⟩,⟨⟨Z713,Z5352,Z713,Z713⟩,⟨(R u27 Z1559 27),Z6728,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2805 u102 102),Z3645⟩,⟨⟨Z933,Z5572,Z933,Z933⟩,⟨(R u37 Z1882 37),(R Z6932 u16 16),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2934 121),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6066,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2376 u102 102),Z7387,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3211⟩,⟨⟨(R u44 Z574 44),(R Z5089 u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1430 91),Z6492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2644 u116 116),Z7652,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3417⟩,⟨⟨(R u111 Z760 111),Z5383,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1606,(R Z6785 u16 16),Z1606,Z1606⟩,Z2850,Z3727⟩,⟨⟨Z989,Z5728,Z989,Z989⟩,⟨Z2054,Z6973,Z2054,Z2054⟩,(R u57 Z2953 57),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4894 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6263,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R Z2433 u103 103) 111),(R Z7433 u16 16),(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,Z3269⟩,⟨⟨(R Z642 u5 5),(R Z5154 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,Z6570,Z1503,Z1503⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7699,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3517⟩,⟨⟨(R Z828 u72 72),Z5410,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,Z6826,Z1654,Z1654⟩,(R u52 Z2870 52),Z3816⟩,⟨⟨Z1027,(R Z5779 u36 36),Z1027,Z1027⟩,⟨Z2170,Z7008,Z2170,Z2170⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1138,Z5954,Z1138,Z1138⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7308,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4970,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1380 91),(R Z6338 u16 16),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2519 121),(R Z7487 u16 16),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3311⟩,⟨⟨(R u10 Z688 10),(R Z5323 u22 22),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1538,Z6702,Z1538,Z1538⟩,⟨Z2783,Z7794,Z2783,Z2783⟩,Z3596⟩,⟨⟨Z918,(R Z5489 u22 22),Z918,Z918⟩,⟨Z1800,Z6873,Z1800,Z1800⟩,Z2905,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4844 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1184 71),Z6020,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2353 u38 38),Z7350,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3198⟩,⟨⟨(R u27 Z524 27),Z5033,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1400 27),Z6450,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u98 Z2577 98),Z7540,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3355⟩,⟨⟨(R Z720 u74 74),Z5361,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1566 27),Z6765,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2827,Z3663⟩,⟨⟨(R u27 Z941 27),Z5594,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z6938 u16 16),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2938 121),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4873 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,Z6080,Z1231,Z1231⟩,⟨(R Z2381 u102 102),(R Z7402 u16 16),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u111 Z3240 111)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5094 u22 22),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u21 Z1456 21),Z6502,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u52 Z2649 52),Z7659,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3443⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z5392,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨(R Z1629 u16 16),(R Z6792 u16 16),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2857 u103 103),Z3745⟩,⟨⟨Z1001,Z5737,Z1001,Z1001⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6980,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2976 121),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4900 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6286,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2447 44),(R Z7441 u16 16),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3274⟩,⟨⟨Z647,Z5180,Z647,Z647⟩,⟨Z1510,Z6590,Z1510,Z1510⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7706,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3524⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5416,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6831,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2874,Z3821⟩,⟨⟨(R Z1037 u116 116),Z5789,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2220 u108 108),Z7015,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3091,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4822 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u85 85),(R Z5972 u16 16),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7317,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3172⟩,⟨⟨(R u65 Z443 65),(R Z5013 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R Z6346 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2532 121),Z7509,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3316⟩,⟨⟨Z699,Z5334,Z699,Z699⟩,⟨Z1543,Z6715,Z1543,Z1543⟩,⟨Z2790,Z7807,Z2790,Z2790⟩,Z3603⟩,⟨⟨Z924,(R Z5496 u22 22),Z924,Z924⟩,⟨(R (R Z1817 u97 97) u103 103),Z6918,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2909,Z3883⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4852 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1201,Z6040,Z1201,Z1201⟩,⟨Z2359,Z7367,Z2359,Z2359⟩,Z3202⟩,⟨⟨(R u91 Z548 91),(R Z5058 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z6464,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u98 Z2587 98),Z7554,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3373⟩,⟨⟨Z724,Z5370,Z724,Z724⟩,⟨(R u91 Z1585 91),Z6771,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2834,Z3670⟩,⟨⟨(R u91 Z970 91),Z5660,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),(R Z6945 u16 16),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2942 121),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4879 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1240,Z6100,Z1240,Z1240⟩,⟨(R u111 Z2415 111),(R Z7409 u16 16),(R u111 Z2415 111),(R u111 Z2415 111)⟩,(R u111 Z3251 111)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5116,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1483,Z6511,Z1483,Z1483⟩,⟨(R u52 Z2656 52),Z7666,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3449⟩,⟨⟨Z815,Z5401,Z815,Z815⟩,⟨Z1643,Z6798,Z1643,Z1643⟩,Z2861,Z3756⟩,⟨⟨(R u52 Z1005 52),Z5750,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2100 121),Z6986,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z4906 u22 22),Z290,Z290⟩,⟨Z1329,(R Z6302 u16 16),Z1329,Z1329⟩,⟨(R u111 Z2464 111),(R Z7455 u16 16),(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3280⟩,⟨⟨(R Z665 u69 69),Z5199,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1519,Z6598,Z1519,Z1519⟩,⟨(R u101 Z2734 101),Z7720,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩,⟨⟨(R Z878 u85 85),(R Z5441 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1754 98),Z6838,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u52 Z2878 52),Z3827⟩,⟨⟨(R Z1041 u116 116),Z5844,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u44 Z2229 44),Z7034,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4796 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5853,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2239 44),(R Z7296 u16 16),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z343 71),Z4944,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1355,(R Z6314 u16 16),Z1355,Z1355⟩,⟨Z2475,(R Z7465 u16 16),Z2475,Z2475⟩,Z3292⟩,⟨⟨Z671,(R Z5313 u22 22),Z671,Z671⟩,⟨Z1527,Z6620,Z1527,Z1527⟩,⟨(R Z2774 u38 38),Z7770,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3563⟩,⟨⟨(R Z906 u22 22),(R Z5462 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6855,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2889,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4835 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1149 21),Z5987,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3180⟩,⟨⟨(R u10 Z480 10),Z5022,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1390 91),Z6366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2548,Z7519,Z2548,Z2548⟩,Z3325⟩,⟨⟨Z707,(R Z5342 u36 36),Z707,Z707⟩,⟨Z1549,Z6722,Z1549,Z1549⟩,(R Z2802 u102 102),Z3620⟩,⟨⟨Z930,(R Z5502 u22 22),Z930,Z930⟩,⟨(R (R Z1869 u108 108) u116 116),Z6926,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2931 121),Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4858 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6056,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2368,Z7375,Z2368,Z2368⟩,Z3208⟩,⟨⟨Z565,Z5083,Z565,Z565⟩,⟨(R u91 Z1427 91),Z6486,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2639,Z7640,Z2639,Z2639⟩,Z3412⟩,⟨⟨(R u71 Z755 71),(R Z5379 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1596 91),(R Z6781 u16 16),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2843,Z3694⟩,⟨⟨(R u91 Z980 91),Z5699,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6957,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2947 57),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4890 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1251 u72 72),Z6250,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u111 (R Z2429 u103 103) 111),(R Z7428 u16 16),(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,Z3266⟩,⟨⟨Z637,(R Z5128 u36 36),Z637,Z637⟩,⟨(R Z1499 u85 85),Z6528,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7686,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3491⟩,⟨⟨(R Z825 u72 72),Z5407,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,Z6820,Z1651,Z1651⟩,(R u52 Z2866 52),Z3811⟩,⟨⟨Z1018,(R Z5774 u36 36),Z1018,Z1018⟩,⟨(R u98 Z2148 98),Z7003,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3015 27) 57),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,Z5869,Z1135,Z1135⟩,⟨(R u37 Z2281 37),(R Z7304 u16 16),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R Z4959 u22 22),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1377 27),(R Z6319 u16 16),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2487 u108 108),(R Z7477 u16 16),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3304⟩,⟨⟨Z679,(R Z5320 u22 22),Z679,Z679⟩,⟨Z1534,Z6666,Z1534,Z1534⟩,⟨(R (R Z2779 u22 22) u38 38),Z7784,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3574⟩,⟨⟨Z913,(R (R Z5470 u22 22) u36 36),Z913,Z913⟩,⟨(R Z1788 u36 36),Z6862,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2899,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4841 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u7 7),Z6000,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2348,Z7344,Z2348,Z2348⟩,Z3193⟩,⟨⟨(R u10 Z485 10),Z5028,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1395 27),Z6390,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2559,Z7536,Z2559,Z2559⟩,Z3351⟩,⟨⟨Z717,(R Z5353 u36 36),Z717,Z717⟩,⟨(R u27 Z1560 27),Z6729,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2806,Z3649⟩,⟨⟨Z934,Z5574,Z934,Z934⟩,⟨(R u37 Z1883 37),(R Z6934 u16 16),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2935 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6070,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2377 u102 102),Z7395,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3234 u47 47)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5090 u22 22),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1446,Z6498,Z1446,Z1446⟩,⟨(R Z2645 u116 116),Z7654,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3418⟩,⟨⟨(R u71 Z764 71),Z5385,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1608,(R Z6787 u16 16),Z1608,Z1608⟩,(R Z2853 u103 103),Z3739⟩,⟨⟨Z992,Z5734,Z992,Z992⟩,⟨(R (R Z2058 u102 102) u103 103),Z6974,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2973 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4895 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6264,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R Z2434 u103 103) 111),(R Z7435 u16 16),(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,Z3270⟩,⟨⟨(R Z643 u5 5),(R Z5155 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z6572,Z1504,Z1504⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7702,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3519⟩,⟨⟨(R Z829 u72 72),Z5411,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1656,Z6827,Z1656,Z1656⟩,(R u52 Z2871 52),Z3817⟩,⟨⟨Z1029,(R Z5780 u36 36),Z1029,Z1029⟩,⟨(R u44 Z2172 44),Z7010,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3041 91) 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5956,Z1139,Z1139⟩,⟨(R u101 Z2307 101),Z7309,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4987,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1381 91),(R Z6340 u16 16),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2523 121),Z7503,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3312⟩,⟨⟨(R u10 Z689 10),(R Z5324 u22 22),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1539,Z6704,Z1539,Z1539⟩,⟨Z2784,Z7795,Z2784,Z2784⟩,Z3598⟩,⟨⟨Z920,(R Z5491 u22 22),Z920,Z920⟩,⟨(R (R Z1812 u97 97) u103 103),Z6881,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2906 u116 116),Z3879⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4845 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z1193 71),Z6022,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2354 u38 38),Z7351,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3199⟩,⟨⟨(R u91 Z541 91),Z5039,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),Z6458,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2584 98),Z7543,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3357⟩,⟨⟨Z721,Z5364,Z721,Z721⟩,⟨(R u27 Z1571 27),Z6767,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2829,Z3665⟩,⟨⟨(R u27 Z944 27),Z5596,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6940 u16 16),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2939 121),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4874 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1234,Z6090,Z1234,Z1234⟩,⟨(R u111 Z2409 111),(R Z7403 u16 16),(R u111 Z2409 111),(R u111 Z2409 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5098 u22 22),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u21 Z1461 21),Z6503,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u52 Z2651 52),Z7661,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3445⟩,⟨⟨Z807,Z5394,Z807,Z807⟩,⟨Z1635,Z6794,Z1635,Z1635⟩,(R Z2858 u103 103),Z3746⟩,⟨⟨(R u52 Z1002 52),Z5744,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2086,Z6981,Z2086,Z2086⟩,(R u121 Z2977 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4901 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6288,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2449,(R Z7442 u16 16),Z2449,Z2449⟩,Z3275⟩,⟨⟨Z648,Z5183,Z648,Z648⟩,⟨Z1512,Z6592,Z1512,Z1512⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7709,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3525⟩,⟨⟨(R u65 Z859 65),Z5417,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6833,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2875,Z3823⟩,⟨⟨(R Z1038 u116 116),Z5793,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u44 Z2224 44),Z7024,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4826 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u85 85),Z5974,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7318,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3173⟩,⟨⟨(R u65 Z450 65),(R Z5014 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z6348 u16 16),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2537 u97 97),Z7511,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3317⟩,⟨⟨Z700,Z5335,Z700,Z700⟩,⟨Z1544,(R Z6716 u16 16),Z1544,Z1544⟩,⟨Z2792,Z7815,Z2792,Z2792⟩,Z3613⟩,⟨⟨Z925,(R Z5498 u22 22),Z925,Z925⟩,⟨(R u98 Z1845 98),Z6920,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2910 u116 116),Z3884⟩⟩,⟨⟨⟨Z88,(R (R Z4853 u8 8) u72 72),Z88,Z88⟩,⟨Z1206,(R Z6042 u16 16),Z1206,Z1206⟩,⟨Z2361,Z7368,Z2361,Z2361⟩,Z3204⟩,⟨⟨(R u91 Z550 91),(R Z5073 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z6470,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2589 u116 116),Z7555,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3375⟩,⟨⟨(R (R (R Z749 u7 7) u16 16) u47 47),Z5372,(R (R (R Z749 u7 7) u16 16) u47 47),(R (R (R Z749 u7 7) u16 16) u47 47)⟩,⟨(R u91 Z1586 91),Z6773,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2836,Z3689⟩,⟨⟨(R u91 Z971 91),(R Z5670 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2011,Z6947,Z2011,Z2011⟩,(R u121 Z2943 121),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4880 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1242,(R Z6234 u16 16),Z1242,Z1242⟩,⟨(R u111 Z2418 111),(R Z7410 u16 16),(R u111 Z2418 111),(R u111 Z2418 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z618,(R Z5117 u36 36),Z618,Z618⟩,⟨(R Z1494 u85 85),Z6512,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2658 52),Z7675,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3463⟩,⟨⟨Z816,Z5402,Z816,Z816⟩,⟨Z1645,Z6800,Z1645,Z1645⟩,Z2862,Z3763⟩,⟨⟨Z1006,(R Z5761 u36 36),Z1006,Z1006⟩,⟨(R u121 Z2106 121),Z6989,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4916,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1344,(R Z6304 u16 16),Z1344,Z1344⟩,⟨(R u111 Z2465 111),(R Z7458 u16 16),(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3282⟩,⟨⟨(R Z666 u69 69),Z5201,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1521 u22 22),Z6606,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2738 101),Z7722,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3546⟩,⟨⟨Z883,(R Z5443 u22 22),Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6848,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2879,Z3830⟩,⟨⟨(R u21 Z1057 21),Z5847,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2230 44),Z7035,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3106 57),(R (R Z4797 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1132,Z5854,Z1132,Z1132⟩,⟨(R u44 Z2242 44),(R Z7298 u16 16),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4945,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1356 u74 74),(R Z6316 u16 16),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2476,(R Z7466 u16 16),Z2476,Z2476⟩,Z3295⟩,⟨⟨(R u10 Z676 10),(R Z5315 u22 22),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1528,Z6622,Z1528,Z1528⟩,⟨(R (R Z2776 u22 22) u38 38),Z7773,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3566⟩,⟨⟨(R Z908 u22 22),(R (R Z5467 u22 22) u36 36),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,Z2893,Z3854⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4836 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1150 21),Z5994,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2341,Z7340,Z2341,Z2341⟩,Z3181⟩,⟨⟨(R u10 Z481 10),Z5024,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1391 91),Z6370,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u52 Z2552 52),Z7521,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3326⟩,⟨⟨Z711,Z5346,Z711,Z711⟩,⟨Z1552,Z6723,Z1552,Z1552⟩,(R Z2803 u102 102),Z3642⟩,⟨⟨Z931,(R Z5504 u22 22),Z931,Z931⟩,⟨(R u37 Z1879 37),Z6929,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121),(R Z4131 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1223 u22 22),Z6058,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2371,Z7376,Z2371,Z2371⟩,Z3209⟩,⟨⟨(R u10 Z567 10),Z5084,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1428 91),Z6488,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2641 u116 116),Z7641,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3413⟩,⟨⟨(R u71 Z758 71),(R Z5380 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1597 91),(R Z6782 u16 16),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2845,Z3696⟩,⟨⟨(R u91 Z982 91),(R Z5715 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6958,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2951 57),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4891 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1252 u72 72),Z6261,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u111 (R Z2430 u103 103) 111),(R Z7431 u16 16),(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,Z3267⟩,⟨⟨(R Z639 u5 5),Z5136,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1500,Z6530,Z1500,Z1500⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7687,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3495⟩,⟨⟨Z826,Z5408,Z826,Z826⟩,⟨Z1652,Z6821,Z1652,Z1652⟩,Z2868,Z3813⟩,⟨⟨Z1021,(R Z5775 u36 36),Z1021,Z1021⟩,⟨(R u98 Z2160 98),Z7006,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1136,Z5870,Z1136,Z1136⟩,⟨(R u37 Z2285 37),(R Z7305 u16 16),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z4962 u22 22),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1378 91),(R Z6320 u16 16),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2490 57),(R Z7478 u16 16),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3308⟩,⟨⟨Z680,(R Z5321 u22 22),Z680,Z680⟩,⟨Z1536,Z6668,Z1536,Z1536⟩,⟨Z2780,Z7785,Z2780,Z2780⟩,Z3575⟩,⟨⟨Z914,(R Z5474 u22 22),Z914,Z914⟩,⟨(R Z1789 u36 36),Z6871,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2900,Z3873⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4842 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u71 Z1180 71),Z6006,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2350 u38 38),Z7345,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3195⟩,⟨⟨Z512,Z5029,Z512,Z512⟩,⟨(R u27 Z1397 27),Z6394,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u98 Z2573 98),Z7537,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3352⟩,⟨⟨(R Z718 u74 74),Z5354,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1564 27),Z6730,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2813,Z3651⟩,⟨⟨Z935,(R Z5588 u36 36),Z935,Z935⟩,⟨(R u37 Z1885 37),(R Z6935 u16 16),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2936 121),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4869 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1228,Z6072,Z1228,Z1228⟩,⟨(R Z2379 u102 102),(R Z7399 u16 16),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3236 u47 47)⟩,⟨⟨Z596,(R Z5091 u22 22),Z596,Z596⟩,⟨Z1447,Z6500,Z1447,Z1447⟩,⟨Z2646,Z7657,Z2646,Z2646⟩,Z3420⟩,⟨⟨(R u111 (R u71 Z765 71) 111),Z5387,(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨Z1617,(R Z6790 u16 16),Z1617,Z1617⟩,(R Z2855 u103 103),Z3742⟩,⟨⟨Z995,Z5735,Z995,Z995⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6976,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2974 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4898 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6270,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2435,(R Z7436 u16 16),Z2435,Z2435⟩,Z3271⟩,⟨⟨(R Z644 u5 5),Z5178,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1506,Z6578,Z1506,Z1506⟩,⟨Z2700,Z7703,Z2700,Z2700⟩,Z3521⟩,⟨⟨Z830,Z5412,Z830,Z830⟩,⟨Z1657,Z6828,Z1657,Z1657⟩,(R u52 Z2872 52),Z3818⟩,⟨⟨Z1032,(R Z5783 u36 36),Z1032,Z1032⟩,⟨(R u111 Z2207 111),Z7013,(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z3052,(R (R Z4790 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z5966,Z1140,Z1140⟩,⟨(R u101 Z2310 101),Z7312,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4998,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1382 91),(R Z6342 u16 16),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2525 121),Z7504,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3313⟩,⟨⟨(R u10 Z690 10),(R Z5325 u22 22),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1540,Z6706,Z1540,Z1540⟩,⟨Z2786,Z7805,Z2786,Z2786⟩,Z3599⟩,⟨⟨Z921,(R Z5494 u22 22),Z921,Z921⟩,⟨(R (R Z1813 u97 97) u103 103),Z6883,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2907 u116 116),Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4846 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1194 71),Z6026,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2355 u38 38),Z7362,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3200⟩,⟨⟨(R u91 Z544 91),Z5052,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z6460,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2585,Z7544,Z2585,Z2585⟩,Z3359⟩,⟨⟨(R Z722 u74 74),Z5366,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1580 91),Z6768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2830,Z3666⟩,⟨⟨(R u27 Z945 27),(R Z5615 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),(R Z6943 u16 16),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2940 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4876 u8 8) u72 72),Z141,Z141⟩,⟨Z1236,Z6092,Z1236,Z1236⟩,⟨(R u111 Z2411 111),(R Z7405 u16 16),(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3246⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5099 u22 22),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u21 Z1467 21),Z6504,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u52 Z2652 52),Z7664,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3446⟩,⟨⟨Z809,Z5398,Z809,Z809⟩,⟨Z1640,Z6795,Z1640,Z1640⟩,Z2859,Z3747⟩,⟨⟨Z1003,Z5747,Z1003,Z1003⟩,⟨(R u121 Z2093 121),Z6983,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4902 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1307,Z6290,Z1307,Z1307⟩,⟨(R u44 Z2452 44),(R Z7443 u16 16),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3276⟩,⟨⟨Z650,Z5184,Z650,Z650⟩,⟨Z1513,Z6594,Z1513,Z1513⟩,⟨(R u101 Z2729 101),Z7710,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3539⟩,⟨⟨(R u65 Z866 65),(R Z5431 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1752 98),Z6836,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u52 Z2876 52),Z3824⟩,⟨⟨(R Z1039 u116 116),Z5799,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2226 44),Z7025,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3100 u116 116),(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u85 85),Z5982,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7332,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3174⟩,⟨⟨(R Z455 u74 74),(R Z5016 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1387 91),Z6354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2541,Z7513,Z2541,Z2541⟩,Z3319⟩,⟨⟨Z701,Z5337,Z701,Z701⟩,⟨Z1546,Z6717,Z1546,Z1546⟩,⟨Z2794,Z7816,Z2794,Z2794⟩,Z3614⟩,⟨⟨Z926,(R Z5499 u22 22),Z926,Z926⟩,⟨(R u98 Z1848 98),Z6921,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2911 u116 116),Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4855 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1208,(R Z6044 u16 16),Z1208,Z1208⟩,⟨Z2362,Z7369,Z2362,Z2362⟩,Z3205⟩,⟨⟨(R u91 Z554 91),Z5077,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z6471,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2594,Z7634,Z2594,Z2594⟩,Z3376⟩,⟨⟨Z751,(R Z5376 u36 36),Z751,Z751⟩,⟨(R u91 Z1590 91),Z6776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2837,Z3690⟩,⟨⟨(R u91 Z973 91),Z5674,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2019,Z6950,Z2019,Z2019⟩,(R u121 Z2944 121),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4886 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1245,(R Z6236 u16 16),Z1245,Z1245⟩,⟨(R u111 Z2420 111),(R Z7423 u16 16),(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3259⟩,⟨⟨Z621,Z5123,Z621,Z621⟩,⟨(R Z1495 u85 85),Z6522,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2660 52),Z7676,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3467⟩,⟨⟨Z819,Z5403,Z819,Z819⟩,⟨Z1646,Z6803,Z1646,Z1646⟩,Z2863,Z3794⟩,⟨⟨(R u52 Z1008 52),(R Z5763 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z2112 u97 97),Z6990,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2982 121),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4933,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1346,(R Z6305 u16 16),Z1346,Z1346⟩,⟨(R u111 Z2469 111),(R Z7459 u16 16),(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3283⟩,⟨⟨(R Z668 u69 69),Z5204,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1524 u22 22),Z6617,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2740 101),Z7730,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3547⟩,⟨⟨Z898,(R Z5450 u22 22),Z898,Z898⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6850,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2883,Z3835⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5850,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u44 Z2233 44),Z7036,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3111 57),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28771 ok28771)
