import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490923020316) (lf 8560289163674697580624) (lf 57349)) (node (lf 163831125229602) (lf 9150548914451132366872) (lf 163831125229602) (lf 163831125229602)) (node (lf 122609976631447) (lf 7822284280641524072506) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 8707754990291166740488) (lf 7852433461) (lf 7852433461))) (node (node (lf 13490135177) (lf 116561320181844) (lf 13490135177) (lf 13490135177)) (node (lf 2023615) (lf 1144024266984898588) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 8265105231896812109908) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139544861982818492) (lf 8781587004781436207116) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 120409073885339) (lf 1116999922857476160) (lf 120409073885339) (lf 120409073885339)) (node (lf 139101174472877) (lf 8412499016312405999656) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407277777123) (lf 806234502782550030) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195179) (lf 108861986488346) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 1144050654123114616) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 125357748748388) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 1044949474772582480) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309929) (lf 8707800036183045177370) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 385039) (lf 6641584557038233780252) (lf 385039) (lf 385039)) (node (lf 8120967193) (lf 1117024661466447930) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 8781289767206029213708) (lf 2040055) (lf 2040055))) (node (node (lf 1215997190170861574) (lf 109962840858670) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953526453) (lf 1080990364875931676) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 1080990369707769956) (lf 794719) (lf 794719)) (node (lf 8523620417) (lf 127552879132686) (lf 8523620417) (lf 8523620417))) (node (node (lf 10478164998020038606860) (lf 139651399639166) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228341791) (lf 1026930677478359080) (lf 4228341791) (lf 4228341791)) (node (lf 1621353597059760168) (lf 12013830180) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359031) (lf 120958896275516) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 9150287705672744402968) (lf 125906229436579) (lf 125906229436579)) (node (lf 128657491771530) (lf 1135043457082949752) (lf 128657491771530) (lf 128657491771530)) (node (lf 132507192090855) (lf 78074452492296) (lf 132507192090855) (lf 132507192090855)) (node (lf 3539315) (lf 8560226089090658467876) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630814725) (lf 1134993976845107230) (lf 4630814725) (lf 4630814725)) (node (lf 20401618990) (lf 7895990175650529263644) (lf 20401618990) (lf 20401618990)) (node (lf 51133398294557) (lf 9150593972437638709312) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523833403) (lf 8191048000041778364428) (lf 8523833403) (lf 8523833403))) (node (node (lf 14161207443) (lf 1144021519413788718) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 8412526032412612132894) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 806234502379896840) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 846754799835119630) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 131955758227542) (lf 10671579287) (lf 10671579287)) (node (lf 4362592317) (lf 9298185926231953539112) (lf 4362592317) (lf 4362592317)) (node (lf 136904835899561) (lf 16577839214) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 130855172161606) (lf 3293509) (lf 3293509))) (node (node (lf 2751782947) (lf 9150341748868272947224) (lf 2751782947) (lf 2751782947)) (node (lf 184724396580942) (lf 1117002670428586030) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367919587536) (lf 114358336749576) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 878288798956634136) (lf 999907975236206660) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 13355786375) (lf 1035935127954047016) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 9297996768450533867548) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218653) (lf 131956429357152) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389501021) (lf 936825693676273676) (lf 8389501021) (lf 8389501021))) (node (node (lf 1253401) (lf 131954483085370) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 8486511167091189219358) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425509) (lf 76970377764876) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490073) (lf 8707754993589701623822) (lf 3490073) (lf 3490073))) (node (node (lf 12953313433) (lf 1117018065000661092) (lf 12953313433) (lf 12953313433)) (node (lf 1459221259480481796) (lf 1135006073687605300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 135802974158916) (lf 16040960235) (lf 16040960235)) (node (lf 3277149) (lf 738675005847797786) (lf 3277149) (lf 3277149))) (node (node (lf 57727112224777) (lf 8264979098121896673304) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 7822257255745224917044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419)) (node (lf 131954482806808) (lf 1062977062656868420) (lf 131954482806808) (lf 131954482806808))))) (node (node (node (node (lf 286727) (lf 954870333855924252) (lf 8560289170271767347292) (lf 286727)) (node (lf 103915460010125) (lf 1080987066072563736) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108003719927611542) (lf 1008916280176803898) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 8560280116893024223240) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171595) (lf 126456924831846) (lf 1171595) (lf 1171595)) (node (lf 9076653869361316282518) (lf 8486466129995403804700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 9298167936022699835476) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204578824415) (lf 8781641047976964751372) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6862900449933387776138) (lf 1144021520621748288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 8486313014205142695976) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526567) (lf 78073312083982) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178801) (lf 103365099356196) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 5829873772398985314328) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325832) (lf 139651399909502) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135039063399416036) (lf 1071978769118249054) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260781) (lf 7305757420083579682852) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1335435) (lf 1144021518205829148) (lf 1335435) (lf 1335435)) (node (lf 7449468943) (lf 8486258964412544385052) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 1035937878343729216) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 9395798028) (lf 2039929) (lf 2039929))) (node (node (lf 11745353871) (lf 1008901983371526190) (lf 11745353871) (lf 11745353871)) (node (lf 12953526441) (lf 1135039057962696732) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 1117024664419237990) (lf 6510321745) (lf 6510321745)) (node (lf 8120967233) (lf 693632412504244238) (lf 8120967233) (lf 8120967233))) (node (node (lf 14832345243) (lf 1008922877850550356) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 1135017068535447592) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 16577511494) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506487) (lf 13288128580) (lf 3506487) (lf 3506487))) (node (node (lf 125906229469349) (lf 6641539518842936737816) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 7822257252446690033710) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 7305550239107557474312) (lf 140203907735727) (lf 140203907735727)) (node (lf 3219847) (lf 8781641061171104284708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 90169349832837) (lf 107213927809064) (lf 90169349832837) (lf 90169349832837)) (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 1117024661869101120) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 7305649320498383061004) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080579607) (lf 954870335466537012) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 7822257243650597011486) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 59930430971941) (lf 1112497968739041288) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 8781496933888400261134) (lf 3244301) (lf 3244301))) (node (node (lf 10671546511) (lf 1026943873429831776) (lf 10671546511) (lf 10671546511)) (node (lf 12953575613) (lf 837765199745728558) (lf 12953575613) (lf 12953575613)) (node (lf 136904835670185) (lf 98417297096740) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 129756331606096) (lf 3293511) (lf 3293511))) (node (node (lf 11745435815) (lf 6862972505321892069400) (lf 11745435815) (lf 11745435815)) (node (lf 16174948553) (lf 8486511175887282241582) (lf 16174948553) (lf 16174948553)) (node (lf 1007733) (lf 129751499767816) (lf 1007733) (lf 1007733)) (node (lf 783709907374686232) (lf 990906273405468740) (lf 783709907374686232) (lf 783709907374686232)))) (node (node (node (lf 13355901063) (lf 1135014319756378152) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319140) (lf 7896071240443822080028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135030266232520860) (lf 1035953272043389028) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852565098911132447113276) (lf 1062926485121695756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893321) (lf 1144021520219095098) (lf 10268893321) (lf 10268893321)) (node (lf 11658900736126696767516) (lf 9150611968144450551838) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 134705812644005) (lf 1112497969007476748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 8560226076996030562318) (lf 3490077) (lf 3490077))) (node (node (lf 15101075615) (lf 1117019164512288870) (lf 15101075615) (lf 15101075615)) (node (lf 12027736546106338197510) (lf 131953878990906) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846282987) (lf 127555362160708) (lf 16846282987) (lf 16846282987)) (node (lf 3277151) (lf 846761396904886298) (lf 3277151) (lf 3277151))) (node (node (lf 128104447402149) (lf 9297996766251510611992) (lf 128104447402149) (lf 128104447402149)) (node (lf 7852433477) (lf 7822284277342989189172) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 8560136001704948105224) (lf 1859763) (lf 1859763)) (node (lf 1144021517937393688) (lf 8560226107782356140102) (lf 1144021517937393688) (lf 1144021517937393688))))) (node (node (node (node (lf 548899) (lf 1008913529384468508) (lf 548899) (lf 548899)) (node (lf 103365704188044) (lf 9150611964845915668504) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120885333) (lf 1144024268998164538) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 6051171644292049518604) (lf 16443547861) (lf 16443547861))) (node (node (lf 17985282052) (lf 138551552737404) (lf 17985282052) (lf 17985282052)) (node (lf 3825639449) (lf 1080987066340999196) (lf 3825639449) (lf 3825639449)) (node (lf 1008928926708973726) (lf 1080990369439334496) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1148555360443678910) (lf 84671925010446) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8043618172539877081226) (lf 125357748936804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401697948) (lf 8486340035802906968104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076843046387410583718) (lf 1112503466699915278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 120957285662756) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 6641530511643681980440) (lf 55528894308389) (lf 55528894308389)) (node (lf 876623) (lf 1117015864433901664) (lf 876623) (lf 876623)) (node (lf 1135039063399366828) (lf 1112519965682810988) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3211631) (lf 999889283538518052) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597603) (lf 878307491057238046) (lf 1597603) (lf 1597603)) (node (lf 130854635823270) (lf 810742501396086812) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853147) (lf 1144024269400817728) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 122055186694156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171593) (lf 131953073414190) (lf 1171593) (lf 1171593)) (node (lf 16711622825) (lf 6862945487022662680606) (lf 16711622825) (lf 16711622825)) (node (lf 15101321425) (lf 1144052859924365436) (lf 15101321425) (lf 15101321425)) (node (lf 3227907) (lf 8781343811501069385742) (lf 3227907) (lf 3227907))) (node (node (lf 14832345229) (lf 131955624009812) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 9150539916047970631720) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 16577593424) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 15570108484) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565637) (lf 8486213926217247342616) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1080966176827719726) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374702) (lf 8559928836122088685576) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3539325) (lf 1044938474622844988) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617319431) (lf 878307491728326696) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 8264952078723155656732) (lf 1466531) (lf 1466531)) (node (lf 123709890978005) (lf 9372081002112122585152) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8707601870102859120652) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 9150422816960100646942) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162274341) (lf 1112516660436992008) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 999877188910612494) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1117015862219309152) (lf 14966841503) (lf 14966841503)) (node (lf 565315) (lf 131953073684526) (lf 565315) (lf 565315)) (node (lf 9150666052578913616040) (lf 936847139790258212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342667) (lf 129757136912476) (lf 3342667) (lf 3342667))) (node (node (lf 15503581351) (lf 7896017195049270280216) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 9371954891426951331886) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7674539163777948139528) (lf 2023669) (lf 2023669)) (node (lf 878307490654584856) (lf 1071971067906097220) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 1188963496369373188) (lf 107214464712756) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515687) (lf 9298023790048298139676) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 131956832010342) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 8191246158425383026700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 864785697729937448) (lf 103916399665325) (lf 103916399665325)) (node (lf 1062977070778040484) (lf 1112503466565697548) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195173) (lf 8560280120191559106574) (lf 3195173) (lf 3195173))) (node (node (lf 1581213) (lf 136355549110392) (lf 1581213) (lf 1581213)) (node (lf 127007083520135) (lf 1035933478955040832) (lf 127007083520135) (lf 127007083520135)) (node (lf 200118431989860) (lf 936857586157355078) (lf 200118431989860) (lf 200118431989860)) (node (lf 3391845) (lf 936833390257668122) (lf 3391845) (lf 3391845))) (node (node (lf 128104447385737) (lf 1008916277895102488) (lf 128104447385737) (lf 128104447385737)) (node (lf 16376307922) (lf 1135017069340753972) (lf 16376307922) (lf 16376307922)) (node (lf 8389599349) (lf 999873890375729160) (lf 8389599349) (lf 8389599349)) (node (lf 107213927710748) (lf 8560280150977884684358) (lf 107213927710748) (lf 107213927710748))))) (node (node (node (node (lf 1204357) (lf 1035935127148740636) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 9298275989428408090648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885273) (lf 1080987068354265146) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 8117206980551277395980) (lf 991351) (lf 991351))) (node (node (lf 11610988677) (lf 837765197531136046) (lf 11610988677) (lf 11610988677)) (node (lf 8120705081) (lf 8486529180390187106332) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 1144046261780856928) (lf 1843297) (lf 1843297)) (node (lf 8523849825) (lf 108861181181966) (lf 8523849825) (lf 8523849825))) (node (node (lf 51131384569883) (lf 136352864755832) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1080969474959999016) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 1062947927880466446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 130852890460196) (lf 3424565) (lf 3424565))) (node (node (lf 99517145063587) (lf 8264843990133075312664) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925315) (lf 1117018063457157220) (lf 1925315) (lf 1925315)) (node (lf 13503584176538450182190) (lf 7305541231908302716936) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3482023) (lf 8191246171619522560036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 1008913529518686238) (lf 2483101701) (lf 2483101701)) (node (lf 4362461225) (lf 954857689472204828) (lf 4362461225) (lf 4362461225)) (node (lf 14698569883) (lf 9298122889031309770816) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 6051225687487578062860) (lf 2056315) (lf 2056315))) (node (node (lf 1712269) (lf 1116999921649516590) (lf 1712269) (lf 1712269)) (node (lf 4094124059) (lf 8264925058224903012382) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 806222407751811080) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7674584203072756809742) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803301) (lf 15570722920) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 120959567364166) (lf 3178821) (lf 3178821))) (node (node (lf 8412490009117514285188) (lf 6862945483724127797272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 184724396580942) (lf 9150449847353957941294) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107217) (lf 90169080578056) (lf 132507192107217) (lf 132507192107217)) (node (lf 3342721) (lf 8781541995173441486908) (lf 3342721) (lf 3342721)))) (node (node (node (lf 4764852231) (lf 963877533915988008) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950966136882) (lf 7084387479601361141788) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733455517) (lf 1144030867007455316) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8117414146134136815628) (lf 2072701) (lf 2072701))) (node (node (lf 10671546503) (lf 878307492936286266) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 8265096195010743402526) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598382910851810972958756) (lf 12013633548) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293455) (lf 7674737325460087685134) (lf 3293455) (lf 3293455))) (node (node (lf 1302685) (lf 1144037459983581280) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 837768498280611892) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 1071955128611618852) (lf 7449960547) (lf 7449960547)) (node (lf 3293521) (lf 130856782774366) (lf 3293521) (lf 3293521))) (node (node (lf 2751782921) (lf 9297969744653746339864) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 1117024660661141550) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 738665110243147784) (lf 2007219) (lf 2007219)) (node (lf 1008889888743620632) (lf 1071977664975962180) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 11342520455) (lf 107215270019136) (lf 11342520455) (lf 11342520455)) (node (lf 1466535) (lf 1026930676673052700) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 138554572865660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1139548161054703836) (lf 8117504218126684389388) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138605) (lf 6641611585233067819048) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 1062947927746248716) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 8781650056275731136526) (lf 3375401) (lf 3375401))) (node (node (lf 1843353) (lf 139654083993726) (lf 1843353) (lf 1843353)) (node (lf 1035937878814244998) (lf 1144019870012129344) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057873069) (lf 1044943977214443590) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408231) (lf 1071941381092048922) (lf 3408231) (lf 3408231))) (node (node (lf 1044928033423917192) (lf 8265096191712208519192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376054855) (lf 9150620987438333214772) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 7674737322161552801800) (lf 8389566549) (lf 8389566549)) (node (lf 878300893853155356) (lf 8191345275000580702288) (lf 878300893853155356) (lf 878300893853155356)))))) (node (node (node (node (node (lf 286725) (lf 109961632899100) (lf 8781650092559614853200) (lf 286725)) (node (lf 163834346455074) (lf 9298122867041077215256) (lf 163834346455074) (lf 163834346455074)) (node (lf 122609976533143) (lf 7896071256936496496698) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 8117504215927661133832) (lf 16980582645) (lf 16980582645))) (node (node (lf 13490266249) (lf 123156846174304) (lf 13490266249) (lf 13490266249)) (node (lf 1368215) (lf 1080980469271134236) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 8191345237617185357836) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 1135012668542779456) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472861) (lf 8486285992607378423848) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777095) (lf 846775145766289422) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244331) (lf 114359544709146) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 1144050657881211000) (lf 303139) (lf 303139)) (node (lf 127557309112518) (lf 126457260376166) (lf 127557309112518) (lf 127557309112518)) (node (lf 132507057823917) (lf 1062963873282097232) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178861) (lf 8191345245313766752282) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1335431) (lf 1134992877333479452) (lf 1335431) (lf 1335431)) (node (lf 909359) (lf 900812294920142876) (lf 909359) (lf 909359)) (node (lf 1794139) (lf 1135039059975962682) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 84671790792716) (lf 2089207) (lf 2089207))) (node (node (lf 1216014782356905990) (lf 109964250431534) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416622761) (lf 9150620974244193681436) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 9150621013826612281444) (lf 6510338129) (lf 6510338129)) (node (lf 8389599329) (lf 129751902421006) (lf 8389599329) (lf 8389599329))) (node (node (lf 1279072875734867980) (lf 139651400097918) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8523341883) (lf 1035937876733116456) (lf 8523341883) (lf 8523341883)) (node (lf 1621361843598311464) (lf 1466436) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3408183) (lf 122058407919676) (lf 3408183) (lf 3408183))) (node (node (lf 99517413531813) (lf 9297861658262689251352) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 1144050656337707128) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 6051171642093026263048) (lf 140203907735787) (lf 140203907735787)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 1135014319085289502) (lf 9463472261) (lf 9463472261)) (node (lf 20401618984) (lf 8264925057125391384604) (lf 20401618984) (lf 20401618984)) (node (lf 68725987057749) (lf 9298167925027583557696) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 8559982881516640485388) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 878304193998700596) (lf 14161240211) (lf 14161240211)) (node (lf 138001528627387) (lf 9150395795362336374814) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520133) (lf 846775145363636232) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326217) (lf 7305757407988951777294) (lf 3326217) (lf 3326217))) (node (node (lf 10671579279) (lf 1117010368419266646) (lf 10671579279) (lf 10671579279)) (node (lf 532543) (lf 1080990365681238056) (lf 532543) (lf 532543)) (node (lf 136905372803273) (lf 846761400327438362) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 120960238452816) (lf 3342661) (lf 3342661))) (node (node (lf 3154452519) (lf 954857689203769368) (lf 3154452519) (lf 3154452519)) (node (lf 22549364817) (lf 1144024268192858158) (lf 22549364817) (lf 22549364817)) (node (lf 132507124990160) (lf 120955406614536) (lf 132507124990160) (lf 132507124990160)) (node (lf 878294296514854936) (lf 1044943972181000260) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 10134610055) (lf 131954482937896) (lf 10134610055) (lf 10134610055)) (node (lf 846777897163571364) (lf 9371783744745506291740) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103053717661) (lf 1117015866312949856) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389500989) (lf 990868890010025996) (lf 8389500989) (lf 8389500989))) (node (node (lf 1677910025) (lf 1116994971498381370) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311925) (lf 9150593953745941037086) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 98415686483980) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162395) (lf 8781541969884674048014) (lf 3162395) (lf 3162395))) (node (node (lf 15100797081) (lf 1135032463510175844) (lf 15100797081) (lf 15100797081)) (node (lf 11953940565910645915652) (lf 864793394579767354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 114361222430788) (lf 15906726115) (lf 15906726115)) (node (lf 3293533) (lf 7305649328194964455450) (lf 3293533) (lf 3293533))) (node (node (lf 7046766601) (lf 8412553050711841521688) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 8264979113515059462196) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 846751501300236296) (lf 2056403) (lf 2056403)) (node (lf 1116999920173121560) (lf 1071984262045827140) (lf 1116999920173121560) (lf 1116999920173121560))))) (node (node (node (node (lf 548871) (lf 963856091493089308) (lf 8781650099156684619868) (lf 548871)) (node (lf 130304812884133) (lf 9150593950447406153752) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553853078) (lf 131954818629690) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8560289124092278980616) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 16107536523) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1080981568782778396) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 1117024663211278420) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824383) (lf 8560289126291302236172) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8043492070650799079562) (lf 116561655914580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905906333) (lf 9150395800859894513704) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 891811142040076302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 11006410788) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 6198808653873847435288) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747592) (lf 1008922876307046484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080994218402152620) (lf 1062977067421630568) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3309933) (lf 891802890871013412) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597579) (lf 878294296917508126) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 1080956280014962716) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 131954818678848) (lf 14967087323) (lf 14967087323)) (node (lf 991337) (lf 108861046964236) (lf 991337) (lf 991337))) (node (node (lf 783713206178758790) (lf 1008913530592428078) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 794705) (lf 9298276032309361573990) (lf 794705) (lf 794705)) (node (lf 1729451534465302592) (lf 7305604285601620901902) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 121506572230797) (lf 1026937276360065108) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 1144024267790204968) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 13959299123) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522871) (lf 13959299140) (lf 3522871) (lf 3522871))) (node (node (lf 125905424130181) (lf 6862900447727854010392) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 8264979110216524578862) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 7674485120582419595272) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375485) (lf 8781650068370359042084) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 878297596123529256) (lf 1105927) (lf 1105927)) (node (lf 417811) (lf 7084360458003596869660) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 1135039060378615872) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 7674584201973245181964) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1008913530995081268) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 8264979101420431556638) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 57731139018789) (lf 936847137911209992) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 891790796243107854) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1035951072684589152) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 109962841129006) (lf 12953559225) (lf 12953559225)) (node (lf 9150666052579048063144) (lf 135800692441124) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 130855843250256) (lf 3342663) (lf 3342663))) (node (node (lf 15503532199) (lf 9297942723055982067736) (lf 15503532199) (lf 15503532199)) (node (lf 16175079633) (lf 1080987067548958766) (lf 16175079633) (lf 16175079633)) (node (lf 958563) (lf 130851011411976) (lf 958563) (lf 958563)) (node (lf 810731505138958360) (lf 999913472794427460) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 13356032135) (lf 1144021519011135528) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123072213014) (lf 8265006121918684200988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 131956697792612) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180253) (lf 1071933684510654476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416393353) (lf 109964048818240) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187765) (lf 9150620975343705309214) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 936825693676134412) (lf 134706081079461) (lf 134706081079461)) (node (lf 3359007) (lf 8707800029585975410702) (lf 3359007) (lf 3359007))) (node (node (lf 1286297) (lf 1135033559263707238) (lf 1286297) (lf 1286297)) (node (lf 12027736550504384708614) (lf 1135009372222488634) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764565946594) (lf 135805256138820) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3318163) (lf 8117414153830718210074) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402121) (lf 1080969473886257176) (lf 128104447402121) (lf 128104447402121)) (node (lf 134155184283858) (lf 7896071253637961613364) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 8781496930589865377800) (lf 1728691) (lf 1728691)) (node (lf 711654512359882780) (lf 8707800060372300988486) (lf 711654512359882780) (lf 711654512359882780))))) (node (node (node (node (lf 9518817198302440767492) (lf 1026927927893983260) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129754989961380) (lf 9298185917435860516888) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839167513) (lf 8486457139288823463994) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 639588117464072204) (lf 16443547829) (lf 16443547829))) (node (node (lf 17985404941) (lf 139651064365182) (lf 17985404941) (lf 17985404941)) (node (lf 8120639541) (lf 9150593952646429409308) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621479582) (lf 9150621011627589025888) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1148555360443547838) (lf 90169483231246) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1286173) (lf 126457260564582) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 9150422822457658785832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 990890333842407438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 122056797306916) (lf 3326257) (lf 3326257))) (node (node (lf 10773132748219717271556) (lf 7084252369413516525592) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 876635) (lf 1135030262943416416) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 5239505895649074839560) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 1062939679261229092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 109964250300446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853629116558) (lf 837764099160358940) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967070931) (lf 8265096213702441074752) (lf 14967070931) (lf 14967070931)) (node (lf 136905708437688) (lf 127552744914956) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1712271) (lf 131953072824366) (lf 1712271) (lf 1712271)) (node (lf 16711622809) (lf 8264898036627138740254) (lf 16711622809) (lf 16711622809)) (node (lf 15101305041) (lf 630578718045208584) (lf 15101305041) (lf 15101305041)) (node (lf 3252619) (lf 6936714440123032567822) (lf 3252619) (lf 3252619))) (node (node (lf 14832607389) (lf 1117009268907638868) (lf 14832607389) (lf 14832607389)) (node (lf 12819325087) (lf 8265105207707556298792) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915977) (lf 14765416540) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178813) (lf 15838576708) (lf 3178813) (lf 3178813))) (node (node (lf 125906229436549) (lf 9150296712871999160344) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989263) (lf 9150422825756193669166) (lf 6375989263) (lf 6375989263)) (node (lf 1144046262788341934) (lf 8707502788712033533960) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3383707) (lf 1071960072789721148) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 109964250382376) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 8486313007608072929308) (lf 1466515) (lf 1466515)) (node (lf 139103322218715) (lf 1008922878186094676) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 8781388846397831544844) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 9150449838557864919070) (lf 1548349) (lf 1548349)) (node (lf 64328208785445) (lf 1062947927477813256) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211535) (lf 1044913185855406094) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 1117015865977405536) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 1116988376643207214) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 936838890433151012) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 130856648556636) (lf 3178833) (lf 3178833))) (node (node (lf 15503515783) (lf 8412526029114077249560) (lf 15503515783) (lf 15503515783)) (node (lf 102157552558725185994768402) (lf 8486529190285791756334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 8559982879317617229832) (lf 2056437) (lf 2056437)) (node (lf 109964250251288) (lf 999920069864292420) (lf 109964250251288) (lf 109964250251288)))) (node (node (node (lf 1188972292462395396) (lf 102266125246522) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515671) (lf 9371810766343270563868) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 1117019164847833190) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 8560181039900245147660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50031738724379) (lf 1008911878976176192) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021045) (lf 109962706878504) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099005867797004452) (lf 999897532962947084) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227941) (lf 8707854072781503954958) (lf 3227941) (lf 3227941))) (node (node (lf 1843357) (lf 136355549569144) (lf 1843357) (lf 1843357)) (node (lf 127008023044231) (lf 131954281644096) (lf 127008023044231) (lf 127008023044231)) (node (lf 200119438647402) (lf 1112503470458011718) (lf 200119438647402) (lf 200119438647402)) (node (lf 3457381) (lf 990876586591420442) (lf 3457381) (lf 3457381))) (node (node (lf 128105521160329) (lf 1117002668952191000) (lf 128105521160329) (lf 128105521160329)) (node (lf 134155184283858) (lf 1144024268595511348) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 1044909887320522760) (lf 8121131093) (lf 8121131093)) (node (lf 783712106397941788) (lf 8707854103567829532742) (lf 783712106397941788) (lf 783712106397941788))))) (node (node (node (node (lf 1335429) (lf 131951865454620) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 9298167921729048674362) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 8190993956846249820172) (lf 1040503) (lf 1040503))) (node (node (lf 11611119757) (lf 878304193596047406) (lf 11611119757) (lf 11611119757)) (node (lf 3825541145) (lf 1080989265364287516) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 9298276029010826690656) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523849793) (lf 114358739402766) (lf 8523849793) (lf 8523849793))) (node (node (lf 51131384569869) (lf 136352865214584) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592303) (lf 954873083440300072) (lf 4362592303) (lf 4362592303)) (node (lf 57731273498665) (lf 1071955127135223822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473717) (lf 12617023548) (lf 3473717) (lf 3473717))) (node (node (lf 125905424130211) (lf 8412417942723020161048) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 136355549380728) (lf 1925339) (lf 1925339)) (node (lf 13503516619794991923246) (lf 7674476113383164837896) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359091) (lf 8781541981979301953572) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 131954482855966) (lf 4630585349) (lf 4630585349)) (node (lf 167130062766120) (lf 131952939335708) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846119067) (lf 8412724209487914467392) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 693631312992616460) (lf 8523849851) (lf 8523849851))) (node (node (lf 1712265) (lf 1135002772938129454) (lf 1712265) (lf 1712265)) (node (lf 4228341787) (lf 6862999530218191224862) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 9127223304) (lf 15504007331) (lf 15504007331)) (node (lf 3383707) (lf 8117306060842591354894) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 1008923977362178134) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388489) (lf 15570231400) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 122059079008326) (lf 3195205) (lf 3195205))) (node (node (lf 8412526037914533249156) (lf 900812294651707416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580942) (lf 1008916279371497518) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192074449) (lf 103363220307976) (lf 132507192074449) (lf 132507192074449)) (node (lf 702645114081869848) (lf 8560280145480326545468) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 9597689991) (lf 1008898684836642856) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741530148) (lf 900822190524940316) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103053766813) (lf 1008923977697722454) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615725) (lf 8560136003903971360780) (lf 8389615725) (lf 8389615725))) (node (node (lf 14429708439) (lf 109964250529850) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504349) (lf 8265105202209998159902) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678058756990325784612) (lf 16577036300) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326223) (lf 8117459183229922230286) (lf 3326223) (lf 3326223))) (node (node (lf 12953313437) (lf 1144037463741677664) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 864790096044884020) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 135802303053884) (lf 8255299691) (lf 8255299691)) (node (lf 3342673) (lf 129757942218856) (lf 3342673) (lf 3342673))) (node (node (lf 3825541157) (lf 7084387477402337886232) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 1135039059170656302) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 7305649318299359805448) (lf 2056439) (lf 2056439)) (node (lf 1008913529116033048) (lf 1044957166320730180) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 13490004103) (lf 13423181963) (lf 13490004103) (lf 13490004103)) (node (lf 1466519) (lf 131954818383900) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 139654084493438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1139548161054703804) (lf 8191291194421656813580) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10404369013426501148690) (lf 131954281373760) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557138589) (lf 6862972514117985091624) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029942616135) (lf 1071955127001006092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457321) (lf 8707908115977032499214) (lf 3457321) (lf 3457321))) (node (node (lf 15101075609) (lf 139654084452478) (lf 15101075609) (lf 15101075609)) (node (lf 1035945575395639430) (lf 116561655726164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639781) (lf 1062958375723958342) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424615) (lf 7674737332057157451802) (lf 3424615) (lf 3424615))) (node (node (lf 1044936279962468488) (lf 9150539907251877609496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 52232641470535) (lf 1117024661063794740) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8117459179931387346952) (lf 8389566517) (lf 8389566517)) (node (lf 837755301926486044) (lf 8560280156475442823248) (lf 837755301926486044) (lf 837755301926486044)))))) (node (node (node (node (node (lf 548869) (lf 109964250284060) (lf 8707908152260916215888) (lf 548869)) (node (lf 163834346553390) (lf 8412724187497681911832) (lf 163834346553390) (lf 163834346553390)) (node (lf 1108007568553951430) (lf 8265006138411358617658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 8191291192222633558024) (lf 16712114405) (lf 16712114405))) (node (node (lf 7379454317793297612932) (lf 123158389948512) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2023591) (lf 9150539909450900865052) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 1080987070099095636) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523735135) (lf 8560280119092047478796) (lf 8523735135) (lf 8523735135))) (node (node (lf 120409073901723) (lf 1135014321366990912) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996946589) (lf 9150368779262130241576) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777063) (lf 78069889392654) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309867) (lf 120956614574106) (lf 3309867) (lf 3309867))) (node (node (lf 319523) (lf 1144052853146370172) (lf 319523) (lf 319523)) (node (lf 114362699792520) (lf 16107765932) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104396091565) (lf 1071971068510322768) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195245) (lf 8560280126788628873242) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 7449468943) (lf 8264898035527627112476) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 9298276008120105762874) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 90169349013516) (lf 2023655) (lf 2023655))) (node (node (lf 1216014783430647814) (lf 954858787842981934) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416622745) (lf 9298194926834138529820) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 1117024664285020260) (lf 6510321745) (lf 6510321745)) (node (lf 8389599297) (lf 130851414065166) (lf 8389599297) (lf 8389599297))) (node (node (lf 10537361549) (lf 963886881576763476) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 131954818482216) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404901) (lf 2023492) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 127555966140476) (lf 3424567) (lf 3424567))) (node (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 6376005711) (lf 1144052855360962684) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 6936615357632695353352) (lf 140203907735783) (lf 140203907735783)) (node (lf 3449251) (lf 8781587017975575740452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1144021518340046878) (lf 11074084997) (lf 11074084997)) (node (lf 434227) (lf 1080959578549895196) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 9371954901322555981888) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 6936714439023520940044) (lf 17114833147) (lf 17114833147))) (node (node (lf 945853788618670227) (lf 878307492533633076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001394393243) (lf 9297969747952281223198) (lf 138001394393243) (lf 138001394393243)) (node (lf 55531981545509) (lf 98415418048520) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178765) (lf 8117414147233648443406) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1135024766928781398) (lf 12819095707) (lf 12819095707)) (node (lf 532541) (lf 9150620980841263448104) (lf 532541) (lf 532541)) (node (lf 136905372803241) (lf 936847139119169562) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 122059750096976) (lf 3162439) (lf 3162439))) (node (node (lf 6912548903) (lf 1008900884732313624) (lf 6912548903) (lf 6912548903)) (node (lf 132506252353737) (lf 8265096203806836424750) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124957392) (lf 122054918258696) (lf 132507124957392) (lf 132507124957392)) (node (lf 94568201674776) (lf 1062958370958917700) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 11208351879) (lf 1116985075893731368) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 900825489059872796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520916) (lf 1135030264822464608) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389369917) (lf 999876089398984716) (lf 8389369917) (lf 8389369917))) (node (node (lf 3825410057) (lf 1116999922454822970) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311901) (lf 9298167906335885885470) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081112293) (lf 135799081828364) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195163) (lf 8117504219226196017166) (lf 3195163) (lf 3195163))) (node (node (lf 1581215) (lf 1144039662764933220) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 109963646435386) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 135803645329476) (lf 16846266603) (lf 16846266603)) (node (lf 3342685) (lf 7674584209669826576410) (lf 3342685) (lf 3342685))) (node (node (lf 89464347826474012186542088) (lf 8486340027006813945880) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5704933445) (lf 1080966177230372916) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 7305757404690416893960) (lf 2056371) (lf 2056371)) (node (lf 1134990678310223896) (lf 8117504250012521594950) (lf 1134990678310223896) (lf 1134990678310223896))))) (node (node (node (node (lf 286739) (lf 963877533110681628) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 9298167903037351002136) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 1117002671233892410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 8781650052977196253192) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 16107724972) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 8412724189696705167388) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 9298276022413756923988) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 8781650055176219508748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618172539944263818) (lf 117661167542358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084401006900703232156) (lf 900822191330246696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394310) (lf 1112497969141694478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 108862657576996) (lf 3244337) (lf 3244337))) (node (node (lf 1017911383462019235) (lf 774704908015468568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127557309112456) (lf 1117009267364134996) (lf 127557309112456) (lf 127557309112456)) (node (lf 1135039063399415980) (lf 1071984266676387944) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342701) (lf 936838887815807012) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335443) (lf 783713205909569566) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 9150341751067296202780) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 1117002671636545600) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 114358605185036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171597) (lf 1026927929101942830) (lf 1171597) (lf 1171597)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 1135043461646352504) (lf 123710025212113) (lf 123710025212113)) (node (lf 1729451534465105984) (lf 7674539167076483022862) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 121508719730843) (lf 1035944475614822484) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 7896161319033439420456) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803303) (lf 13960110160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 14764703812) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 8412553062806469427246) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374758) (lf 8117206978352254140424) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3416479) (lf 891816085010546748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 878300894658461736) (lf 1006706695) (lf 1006706695)) (node (lf 1482931) (lf 900818891990007836) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 1144046259633373248) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 8117306059743079727116) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080563219) (lf 131954483036212) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029082) (lf 8412553054010376405022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328745918533) (lf 990890333439754248) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 936826793187901454) (lf 3293453) (lf 3293453))) (node (node (lf 12819095695) (lf 131956428857440) (lf 12819095695) (lf 12819095695)) (node (lf 106115624304824) (lf 1008901985586118702) (lf 106115624304824) (lf 106115624304824)) (node (lf 8855486620552901755048) (lf 1112497970618089508) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162443) (lf 122060555403356) (lf 3162443) (lf 3162443))) (node (node (lf 15503515811) (lf 6862999526919656341528) (lf 15503515811) (lf 15503515811)) (node (lf 131956429430984) (lf 9150593962542034059310) (lf 131956429430984) (lf 131956429430984)) (node (lf 1007715) (lf 6051225685288554807304) (lf 1007715) (lf 1007715)) (node (lf 837753102903230488) (lf 1044949469739221060) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 7305658333200028598407) (lf 95669055479854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515699) (lf 1080969474154692636) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 1117018065336205412) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180221) (lf 7674737324360576057356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101165338640520) (lf 109964250579008) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557187757) (lf 9298194927933650157598) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611234) (lf 936847138179645452) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3440927) (lf 8781587005880947834894) (lf 3440927) (lf 3440927))) (node (node (lf 12953297049) (lf 1135033563021803622) (lf 12953297049) (lf 12953297049)) (node (lf 127008023060679) (lf 109964049088576) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 130853897093188) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8560136011600552755226) (lf 3514795) (lf 3514795))) (node (node (lf 101716168319113) (lf 9298023787849274884120) (lf 101716168319113) (lf 101716168319113)) (node (lf 14765695186) (lf 8265006135112823734324) (lf 14765695186) (lf 14765695186)) (node (lf 9224480056518695862450) (lf 891787497708224520) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 878288799225069596) (lf 8781587036667273412678) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 1106053) (lf 1035913685531148316) (lf 1106053) (lf 1106053)) (node (lf 129753983254668) (lf 9150620972045170425880) (lf 129753983254668) (lf 129753983254668)) (node (lf 8120967255) (lf 8412724206189379584058) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 7305550241306580729868) (lf 16443416757) (lf 16443416757))) (node (node (lf 147336437276676) (lf 810743599766863918) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362543145) (lf 9298167905236374257692) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621446814) (lf 1117024664016584800) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1148553160883421374) (lf 103363622961166) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 33537051025421) (lf 16107765899) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 900825489865179176) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 999897533097164814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 127554355527716) (lf 3375413) (lf 3375413))) (node (node (lf 10773348921001831055364) (lf 900805697581842456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1486246157188972610) (lf 1144037462198173792) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826438291503) (lf 76974940848136) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309935) (lf 1071946878650187812) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 954870333990141982) (lf 1089541) (lf 1089541)) (node (lf 130854635823246) (lf 864785696924631068) (lf 130854635823246) (lf 130854635823246)) (node (lf 16846151899) (lf 1080980471687053376) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 129751768203276) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1155209) (lf 131954482987054) (lf 1155209) (lf 1155209)) (node (lf 9150449853405299277976) (lf 9150341752166807830558) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709958095056) (lf 806221308240166920) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 738668408778031118) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730829) (lf 1135023663659057236) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915945) (lf 14764925020) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 15972810820) (lf 3350935) (lf 3350935))) (node (node (lf 6641602578041397330052) (lf 9297870665461944008728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731087) (lf 900825490267832366) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 8781289765007005958152) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3277185) (lf 8117459208518689669180) (lf 3277185) (lf 3277185)))) (node (node (node (lf 1543626759) (lf 954855489308098600) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 131955624050772) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 846753700323491852) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 131954818400286) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678076773038304280644) (lf 1071955126732570632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 1062927584633323534) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592719) (lf 1135030260728823904) (lf 122608365592719) (lf 122608365592719)) (node (lf 680003) (lf 1135002775152721966) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1112503468176310308) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 127558247841886) (lf 3211601) (lf 3211601))) (node (node (lf 8486285992611741450374) (lf 8486313005409049673752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 9150620984139798331438) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8707556831907562078216) (lf 2007267) (lf 2007267)) (node (lf 954870333587488792) (lf 1044956066809086020) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 1188972293469052934) (lf 107214867365946) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2023609) (lf 954873082634993692) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 1144040762612105318) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 8707754992490189996044) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404368998033204142098) (lf 1008913531800387648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021037) (lf 1026915284315570216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820260004) (lf 1112511163147206668) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309861) (lf 8781641049076476379150) (lf 3309861) (lf 3309861))) (node (node (lf 15101075613) (lf 138554572365948) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575462789314) (lf 1116998272247857216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 200119438647396) (lf 1112510067527876678) (lf 200119438647396) (lf 200119438647396)) (node (lf 3539301) (lf 999883785980379162) (lf 3539301) (lf 3539301))) (node (node (lf 828755251310133384) (lf 1144024266716463128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16376365269) (lf 1080987067951611956) (lf 16376365269) (lf 16376365269)) (node (lf 8121131061) (lf 1062924286098440200) (lf 8121131061) (lf 8121131061)) (node (lf 878297595318222876) (lf 8560289158177139441734) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1597573) (lf 131954482839580) (lf 1597573) (lf 1597573)) (node (lf 385063) (lf 8264852999531353325596) (lf 385063) (lf 385063)) (node (lf 6510256153) (lf 9150611983537613340730) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 8559928838321111941132) (lf 974951) (lf 974951))) (node (node (lf 774704907278172292) (lf 864786795295408174) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639529) (lf 9150611967044938924060) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 9372063005305799114848) (lf 6510338141) (lf 6510338141)) (node (lf 8523817057) (lf 120955809267726) (lf 8523817057) (lf 8523817057))) (node (node (lf 1279055281468424204) (lf 138551888011388) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 963880282695057448) (lf 4362592287) (lf 4362592287)) (node (lf 66527500754985) (lf 12013748250) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506485) (lf 108864268189756) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499043) (lf 8486204919017992585240) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 138554572636284) (lf 1794187) (lf 1794187)) (node (lf 13503584176538449985582) (lf 8117197971152999383048) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391859) (lf 8117504231320823922724) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 1116979578335592478) (lf 2483134469) (lf 2483134469)) (node (lf 167130062766120) (lf 1116987276057837596) (lf 167130062766120) (lf 167130062766120)) (node (lf 9224371956933029675162) (lf 8486511185782886891584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 7305604284502109274124) (lf 8389615675) (lf 8389615675))) (node (node (lf 114358739894408) (lf 1135014320159031342) (lf 114358739894408) (lf 114358739894408)) (node (lf 8254873627) (lf 7896017198347805163550) (lf 8254873627) (lf 8254873627)) (node (lf 15772442787) (lf 12013600776) (lf 15772442787) (lf 15772442787)) (node (lf 3178761) (lf 8191093037137563779086) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399830) (lf 1035945575126450262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751483038) (lf 9371954888128416448552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132506789388457) (lf 16577790056) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 127556637229126) (lf 3227973) (lf 3227973))) (node (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 22549241934) (lf 1026930677881012270) (lf 22549241934) (lf 22549241934)) (node (lf 132507057856721) (lf 9127362568) (lf 132507057856721) (lf 132507057856721)) (node (lf 878287699444989976) (lf 936857579513495620) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 8264979100320919928860) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218709) (lf 1117010368754810966) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566573) (lf 8781496932788888633356) (lf 8389566573) (lf 8389566573))) (node (node (lf 14429642887) (lf 1008908580441292858) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 9298122870339612098590) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304034852) (lf 806229005090111500) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375385) (lf 8191246159524894654478) (lf 3375385) (lf 3375385))) (node (node (lf 15100797085) (lf 1035953271707844708) (lf 15100797085) (lf 15100797085)) (node (lf 1459221260487139394) (lf 109963243782196) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 909419) (lf 1071960077420576828) (lf 909419) (lf 909419)) (node (lf 3162451) (lf 130857453863016) (lf 3162451) (lf 3162451))) (node (node (lf 2751766537) (lf 900822190256504856) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 1144046258425413678) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 8117306057544056471560) (lf 2023635) (lf 2023635)) (node (lf 1035935126880305176) (lf 1062971565098647620) (lf 1035935126880305176) (lf 1035935126880305176)))) (node (node (node (lf 13490004101) (lf 13423370412) (lf 13490004101) (lf 13490004101)) (node (lf 1564839) (lf 1117002669220626460) (lf 1564839) (lf 1564839)) (node (lf 123710025195735) (lf 1144050658216755320) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054572732) (lf 8560226075896518934540) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 102815008792731) (lf 131954483134528) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 7084333443002902364200) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118798886) (lf 9529876494) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522857) (lf 103364428267546) (lf 3522857) (lf 3522857))) (node (node (lf 1843393) (lf 1135043454868357240) (lf 1843393) (lf 1843393)) (node (lf 128107132035271) (lf 117661167353942) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900350637) (lf 990906279244038224) (lf 130307900350637) (lf 130307900350637)) (node (lf 3457383) (lf 8560181047596826542106) (lf 3457383) (lf 3457383))) (node (node (lf 1044936279962452104) (lf 9298113859841822457880) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 47834326425623) (lf 1135039059573309492) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 8191246156226359771144) (lf 7852564565) (lf 7852564565)) (node (lf 878304192388087836) (lf 8707854109065387671632) (lf 878304192388087836) (lf 878304192388087836)))))) (node (node (node (node (node (lf 155655) (lf 954848892238331932) (lf 8781713142954398154832) (lf 155655)) (node (lf 163834346553378) (lf 8486511163792654336024) (lf 163834346553378) (lf 163834346553378)) (node (lf 1108007568553951382) (lf 1080969476167958586) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 8191345235418162102280) (lf 16712114389) (lf 16712114389))) (node (node (lf 1155211) (lf 125357413204068) (lf 1155211) (lf 1155211)) (node (lf 2023575) (lf 8412679153700431380508) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 9150593983432754987092) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523735103) (lf 8707854071681992327180) (lf 8523735103) (lf 8523735103))) (node (node (lf 120409073868947) (lf 1144019867797536832) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100905971885) (lf 9371729708147047514152) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 98415820701710) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326251) (lf 127553684439066) (lf 3326251) (lf 3326251))) (node (node (lf 811043) (lf 1144052856904466556) (lf 811043) (lf 811043)) (node (lf 1044949476249747592) (lf 136352865026168) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 1071977669606621276) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244397) (lf 846766894463025188) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1204363) (lf 1144000076588236828) (lf 1204363) (lf 1204363)) (node (lf 3154436111) (lf 8412471988117571960860) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 1026930679088971840) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 103363488743436) (lf 2023639) (lf 2023639))) (node (node (lf 1216014783430770703) (lf 963865987097739310) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622837) (lf 1117024659453181980) (lf 16711622837) (lf 16711622837)) (node (lf 794717) (lf 9298276031209849946212) (lf 794717) (lf 794717)) (node (lf 8389402689) (lf 6051225688587089690638) (lf 8389402689) (lf 8389402689))) (node (node (lf 12684861595) (lf 1008922874092453972) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 1117002670025932840) (lf 8523341855) (lf 8523341855)) (node (lf 136904835916005) (lf 13289021510) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 129754989428796) (lf 3473719) (lf 3473719))) (node (node (lf 125905692598437) (lf 6420178589958019465240) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747535) (lf 8486313017503677579310) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 639585918440816648) (lf 132507192058031) (lf 132507192058031)) (node (lf 3187075) (lf 8191345250811324891172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 94569275416616) (lf 11074117765) (lf 11074117765)) (node (lf 483379) (lf 9150368772665060474908) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 1080989267780206656) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 738667309266403340) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 109964250480692) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 900822190659158046) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930430971973) (lf 135798813392904) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195149) (lf 8560136005003482988558) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1144031966183538774) (lf 14966579355) (lf 14966579355)) (node (lf 532537) (lf 1117024660258488360) (lf 532537) (lf 532537)) (node (lf 132506789159081) (lf 1112492473059868708) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227975) (lf 127557308317776) (lf 3227975) (lf 3227975))) (node (node (lf 6912598055) (lf 1116987275789402136) (lf 6912598055) (lf 6912598055)) (node (lf 15101206729) (lf 1080980470479093806) (lf 15101206729) (lf 15101206729)) (node (lf 132506990739664) (lf 127552476479496) (lf 132506990739664) (lf 132506990739664)) (node (lf 107213927677976) (lf 1071965570347876420) (lf 107213927677976) (lf 107213927677976)))) (node (node (node (lf 13355835527) (lf 1116999921246863400) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675520925874) (lf 7822284264148849655836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1008927827197329564) (lf 1144037464077221984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68726792364093) (lf 1044912086343778316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1261038683667218440) (lf 1135014320964337722) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570810909) (lf 9371954882630858309662) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132901) (lf 891811141905858572) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375389) (lf 8191291195521168441358) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 131956831969382) (lf 1843359) (lf 1843359)) (node (lf 12027664488512300269574) (lf 1008908582655885370) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943843) (lf 122057803939908) (lf 16040943843) (lf 16040943843)) (node (lf 3162463) (lf 8707601877799440515098) (lf 3162463) (lf 3162463))) (node (node (lf 92919941079177) (lf 9150422813661565763608) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241820741) (lf 9150422829054728552500) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 8117414143935113560072) (lf 1859795) (lf 1859795)) (node (lf 1135014318682636312) (lf 8191291226307494019142) (lf 1135014318682636312) (lf 1135014318682636312))))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 8486529178191163850776) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272597) (lf 1135017069743407162) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 78074720927756) (lf 16980549813) (lf 16980549813))) (node (node (lf 147336437276676) (lf 136352529481848) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825639465) (lf 8486511165991677591580) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479638) (lf 9150593984532266614870) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1148555360443678942) (lf 8707908114877520871436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8043618171440365453450) (lf 123158725681248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697964) (lf 8264979106917989695528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394278) (lf 936847138313863182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 114360215797796) (lf 3260721) (lf 3260721))) (node (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 131956429127776) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 1071986465699643500) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162479) (lf 990882084149559332) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 878297595452440606) (lf 1597587) (lf 1597587)) (node (lf 104465350049934) (lf 9297915703657241051164) (lf 104465350049934) (lf 104465350049934)) (node (lf 16846135515) (lf 1135017070146060352) (lf 16846135515) (lf 16846135515)) (node (lf 136905708437736) (lf 120955675049996) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14026924173) (lf 1035935128356700206) (lf 14026924173) (lf 14026924173)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 1144050660901109880) (lf 15101321437) (lf 15101321437)) (node (lf 1729450434685042752) (lf 8707556835206096961550) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 12684861581) (lf 131955623551060) (lf 12684861581) (lf 12684861581)) (node (lf 17114341567) (lf 8265096200508301541416) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404873) (lf 13959618640) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 14898937924) (lf 3440955) (lf 3440955))) (node (node (lf 125906229502117) (lf 8412426949922274918424) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302181903) (lf 8486340039101441851438) (lf 5302181903) (lf 5302181903)) (node (lf 1080995317913796782) (lf 8190993954647226564616) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3473789) (lf 990895278289092668) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1543577607) (lf 878304193193394216) (lf 1543577607) (lf 1543577607)) (node (lf 1532083) (lf 7896017197248293535772) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 9298276011418640646208) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 8191093036038052151308) (lf 17114816731) (lf 17114816731))) (node (node (lf 5838725143) (lf 1116991672963498036) (lf 5838725143) (lf 5838725143)) (node (lf 1126003273486450842) (lf 8486340030305348829214) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328745918501) (lf 1044933528968298504) (lf 64328745918501) (lf 64328745918501)) (node (lf 3326221) (lf 990869989521653774) (lf 3326221) (lf 3326221))) (node (node (lf 14966579343) (lf 131956429316192) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 1035923583350390830) (lf 1597507) (lf 1597507)) (node (lf 9150634525732254580904) (lf 936838887815667748) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195211) (lf 127558113624156) (lf 3195211) (lf 3195211))) (node (node (lf 11745419399) (lf 7084360455804573614104) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 878304192119652376) (lf 1062963868517138500) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 1122313) (lf 107214062059566) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 9150449837458353291292) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1144039663100477540) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 8117459182130410602508) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 9298275992726942973982) (lf 139101174472891) (lf 139101174472891)) (node (lf 9003074085041039229092) (lf 936825696293617676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490079) (lf 8191345238716696985614) (lf 3490079) (lf 3490079))) (node (node (lf 15100780697) (lf 1144040762276560998) (lf 15100780697) (lf 15100780697)) (node (lf 118210990497927) (lf 1008911881190768704) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478821) (lf 135805658841156) (lf 68726792478821) (lf 68726792478821)) (node (lf 3375461) (lf 891797393312874522) (lf 3375461) (lf 3375461))) (node (node (lf 128105521160357) (lf 963880281621315608) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184283858) (lf 1080969475765305396) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 990866690986770440) (lf 2007157) (lf 2007157)) (node (lf 878294296783290396) (lf 8191345269503022563398) (lf 878294296783290396) (lf 878294296783290396))))) (node (node (node (node (lf 1138821) (lf 1035913683047833628) (lf 1138821) (lf 1138821)) (node (lf 129754989961356) (lf 9298194924635115274264) (lf 129754989961356) (lf 129754989961356)) (node (lf 6510272537) (lf 8486511182484352008250) (lf 6510272537) (lf 6510272537)) (node (lf 9298276040562678857908) (lf 7674485122781442850828) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537246853) (lf 878300895061114926) (lf 10537246853) (lf 10537246853)) (node (lf 4362543129) (lf 9371954881531346681884) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 1135039062526099552) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 8523849849) (lf 9530015758) (lf 8523849849) (lf 8523849849))) (node (node (lf 51129237069837) (lf 16107765955) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 8265006128515753967656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908841) (lf 1044933529370951694) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 129753378816036) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552483) (lf 7895909108658213191704) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794243) (lf 1035953270164340836) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 630578719186059272) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342703) (lf 7674737337554715590692) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 1008893187278503966) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 109962706780188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 9298113881832055013440) (lf 14967070875) (lf 14967070875)) (node (lf 136905708339384) (lf 130851279847436) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14026907785) (lf 1116988374428614702) (lf 14026907785) (lf 14026907785)) (node (lf 1531963) (lf 7895990176750040891422) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 630578722608611336) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 7305649321597894688782) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873420) (lf 1135023667417153620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 8486511172588747358248) (lf 12819226783) (lf 12819226783)) (node (lf 128108608430249) (lf 14899634270) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 1080969475362652206) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 84671522357256) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309953) (lf 8560181066288524214332) (lf 3309953) (lf 3309953)))) (node (node (node (lf 2617368583) (lf 954870334661230632) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 1117009269243183188) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 7305757406889440149516) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642899) (lf 864793392365174842) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1144024267119116318) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280612) (lf 806222408020246540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 1071934784022282254) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 1144009974407479342) (lf 1630403) (lf 1630403)) (node (lf 893035) (lf 1062947929356861476) (lf 893035) (lf 893035)) (node (lf 3244369) (lf 129757271130206) (lf 3244369) (lf 3244369))) (node (node (lf 1384489) (lf 9150395792063801491480) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 9298194936729743179822) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 6936714436824497684488) (lf 2007251) (lf 2007251)) (node (lf 963877532842246168) (lf 1062970465587003460) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 1188972293469052932) (lf 105564660129856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564851) (lf 1008916278163537948) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 136355549610104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 8781541968785162420236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404369013426501156891) (lf 1026927930309902400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021021) (lf 131952939434024) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008067021611172) (lf 1044933529236733964) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326245) (lf 8560289127390813863950) (lf 3326245) (lf 3326245))) (node (node (lf 1581209) (lf 138554572824700) (lf 1581209) (lf 1581209)) (node (lf 963880284776317062) (lf 1135012670757371968) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091627) (lf 1112511167039520838) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359079) (lf 1044919782925172762) (lf 3359079) (lf 3359079))) (node (node (lf 1044936279962468516) (lf 7896161310237346398232) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761367) (lf 9298167918430513791028) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1071931485487398920) (lf 8389566565) (lf 8389566565)) (node (lf 810733704162213916) (lf 8781650087062056714310) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1138823) (lf 1138823)) (node (lf 516143) (lf 9150296715071022415900) (lf 516143) (lf 516143)) (node (lf 8120868889) (lf 9150620990736868098106) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 8707502790911056789516) (lf 974935) (lf 974935))) (node (node (lf 1171471) (lf 878307492130979886) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 9298185919634883772444) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 9372081019704308629600) (lf 6510338129) (lf 6510338129)) (node (lf 8523817025) (lf 122055320911886) (lf 8523817025) (lf 8523817025))) (node (node (lf 1279072875734867994) (lf 138551888470140) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4228341807) (lf 1008916278968844328) (lf 4228341807) (lf 4228341807)) (node (lf 66527500738601) (lf 10335739930) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 114361826410556) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565667) (lf 1080949682676662296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 139654084264062) (lf 1925259) (lf 1925259)) (node (lf 13503584176538181550126) (lf 8707493781512778776584) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473779) (lf 8191291207615796346916) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630618117) (lf 1116999920575774750) (lf 4630618117) (lf 4630618117)) (node (lf 20401471528) (lf 1135001674567352348) (lf 20401471528) (lf 20401471528)) (node (lf 1810525) (lf 1080987068756918336) (lf 1810525) (lf 1810525)) (node (lf 8523833435) (lf 7674539165976971395084) (lf 8523833435) (lf 8523833435))) (node (node (lf 10403111059) (lf 1144009972192886830) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 8264952079822667284510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 16577003528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211529) (lf 8781388847497343172622) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777367054) (lf 131955757768790) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 1080989266169593896) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 15839158380) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 129755660517446) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113757855876) (lf 8486258962213521129496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 184724396580942) (lf 1035937877135769646) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990184) (lf 108860778528776) (lf 132507124990184) (lf 132507124990184)) (node (lf 711652313336627224) (lf 990900775847247940) (lf 711652313336627224) (lf 711652313336627224)))) (node (node (node (lf 11208302727) (lf 1026927928699289640) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 9150422815860589019164) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890928797) (lf 1144031966519083094) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566557) (lf 891789696731480076) (lf 8389566557) (lf 8389566557))) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 806234502648332300) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408153) (lf 8560181040999756775438) (lf 3408153) (lf 3408153))) (node (node (lf 1302681) (lf 131956697751652) (lf 1302681) (lf 1302681)) (node (lf 1459212463387459588) (lf 1008905284121002036) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1007723) (lf 108863664209988) (lf 1007723) (lf 1007723)) (node (lf 3195229) (lf 130857722298476) (lf 3195229) (lf 3195229))) (node (node (lf 7046766629) (lf 7896044216647034552344) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 900822192135553076) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603)) (node (lf 131951597019160) (lf 1071978764487606340) (lf 131951597019160) (lf 131951597019160)))) (node (node (node (lf 11342651529) (lf 116559776407636) (lf 11342651529) (lf 11342651529)) (node (lf 1564823) (lf 1135017067730141212) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 1144052857240010876) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548160517701820) (lf 8707800028486463782924) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 120407060603027) (lf 1116998270033264704) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557073053) (lf 8264925063722461151272) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214755541699262988326) (lf 12013649934) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162411) (lf 10335322138) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880251736216) (lf 1135043458626453624) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 114912455614601) (lf 123158725492832) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 999913478498795600) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539303) (lf 8117504225823265783834) (lf 3539303) (lf 3539303))) (node (node (lf 7181131823) (lf 8265105198911463276568) (lf 7181131823) (lf 7181131823)) (node (lf 122609976631495) (lf 9298276004821570879540) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8560181037701221892104) (lf 7852564533) (lf 7852564533)) (node (lf 864776899690758172) (lf 8781641085360360095824) (lf 864776899690758172) (lf 864776899690758172)))))))
set_option maxRecDepth 524288 in
private def p31800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453e15c8204a29b10ac249514b89520f0a8a4c4af026210ac249846708d21a248a3c60d0cf545161c88f3f228715cc3c287a922831d5489e513f806e44c289ec4ab078544ee36787350eb60f0a700c6c70f0a0e442b98e011cea44e601b8090a26f0f0c89ac24322671c443ac513187224492897c6270c46125a896c6270c46123a837c2790bd2143a290c52106c118b631685ec81ef00dc03940cd81ee03e4066906f027d44ae11785b4a253077c8335127831e0852892d1210121448e1298251006544868118572a23f1dac3c58572a23b00dc0f190648e231dac388511b829e12427fcc4a10956129c7fc5119a03e0de288bc149029a0a2288ac1c52021444e3b5878aa1470e6c24850978b460e82844c0d7080d26163118335212d1a4e311869293030bd4325867a920f093415282668593093c1644903930226144818697120d261634f86a5130925d64ba89708da31b443d386bc91ff23fc851908912a144462578468a21f024436387a90d7e01c23a8c7510729443639d8754a21700fc884c09107761cb636787350eb50b2619982c88c67188431946e78e5a1ecc373811e8ff70ae408a87fa9403188450046c18f461b02864d0c9103d18de31082ad0a8618da883c6210c6d441611781d10b59440e36991018f521e1281cc621207120f615990388f7f1efc210883c904f203c34c8826a1ff151431a42bf848e03c415f50fd848e0afa87dc1bb042923fe85188fe8c6b188431a40f5885204ec07a473b8f521cea87cc78706c143ce1a8803f21e6023a500c549140143de1ea8408a1eb0d4404890f386be43c636787350e8543be3a387a30da943b63b387a70ea51c663d28718a1d71ecc39650e9839208bc13781f6a1cf0cdc11750e5822e3bfa871c53121c3072c28846df8dbe096286fc32b21b1437626f85eca12318841589090a1b7188484850bb848e0c840788619053e032485d50d9839208ba86bc6210562180c2a28630a1ab178c33e50d3867216ba868c94d12e21aa447d50a58c164292854c0872151433e15489fb865e0d32479c8f313f525e64a6869d12f142ee09e906f84d641bc37648f391e642ea792c11b1e49432640786a310451c7e19a90c88d731ae438f4259848a0962866c6230c8a1a3a865c24d05fa0a84307826692eb25d435288fa8df71e6437d50c98116431e127865105a143160438217010e00a400b8583218706ec10850c18b0a19fa85fc445217b03c478250bb920e1aa44ac50b3811242ca85cc60b0cf923ce34e869f11e542de29d90b58792171a859c5a9046542c6045909d849e4272857c6450cf542b61088587037542ae12682a104cd42a62c28216a14f160c0dd50a58b0219ea851d0a312aa1a9447950a38d461aa44814efd9dfa045c79050a18c1e19f284fc6450cf9427619482c88efb1e643be509b8c42181484c82710c611e6e3108609054e18c235dc6bb0f36173a36fc7170dbd426625c85108e2f1eb438b50978ca21a4a84ad03104b51c8635d872104d51dde3d98776a1273c442548f0e8a2707442d38512a123180c318508f8bca0a22846c61304d11b8606f82888d6f1adc370501d849e4072845c24f0c4619442f64265849a0992134c24d04d126064be89810d3623fa80ec65120394226353897ca10f085417c81ba938f155c2b942358c8a1a42119c23304fa08d24e1c9c70836270a0eac18903a942161ea83f0a10710c40854681828a0504087824f0596176c1444263849a098a33fc6810ba619fa840c24f0c960b3a83fc62701a60f5420348658c42181431a485b849e0b2242ac85b10ca106c42a4b338c422cca83ec625039a12ec28744f78ba6178c1f744f189e2175427b507b87ce3a7283ccc49195a1a6c65747818c2213b2157c2af03f514863a085210d6b1ad43c05077a0b641743c3c7870e7b1e8c39e5075855207ec839c27d069941c61568636a0df1e94392437986ae0de2505c62114030ac431b49fb9302254435088fe87eb189c2d183a107b6121c327840704fe1a4a1f6c3ed0bae0fd20fec25301aa407a0fcc1f904e207f231ac2b10c6927e64fc89fb1402103c5054b35856618da599c2b30c692cb65968b351672103c5984b2d965a2ccc2088b2e965b105420d8b2c93f327dc4ff841113f127de20a841b13ed41b62588494a0d71814317506981b6123419d84070bc61a4a833c03d20cb0244831c23f20c31b1c3d4870aa0bf1e9c37f505d86a2131c01d83608d67024436486b30e7a0d8282dc4c70ae11b2e36590598f261d8282bc35109a201041b047058d6a1c1282ac0310052414e2b083a0a0a31d0437ac76b0de9413e21985eca09b16e4825c5610b151c063d48700a0930164823c225014941160529025a04a1c02821c43707414106020903f83ba40f60298072a07715741118202a073180c31950378082077c2658194a06b1eb43ce47458f4e1d12819c5570ae140c613587150f661c82817c6ff0f4e1b12816c059014940ae19d8645204140a605283910405409e3d386d081d303a414446e38f4e1b8a812c7a90da5408e3c5876b0d991bce3d186f2a043188c2428692a03f18940e58288a03b0cd4168501b833606ac01950198c4616ac80bc1d10a2932a6654851b168d405604d8218a027034c2035011896e13f2807c39f073240360cb81a50065275e146829713ad) (ReplayFast.packedGroup 6 0x1b1404a436b88260daa8ebc1590155437627290dca3ab12e4287472989ae1dcc39451d3844240b23bec77d0e49474610d823ea34b0ed48d251cf8ac216dc2c551cd83c601cc8c0835ea397185448340e981d603a28e4c40301bd471e8aa8094a38b132c1b051c38c1a19f28e0c009014146fe32a82cc81b3035406c8032a37b409c05151bb8846119c1f1835ea373051408782cb0e6e178c2e983f108d546de30883f2a36b060c10151b38a060dd28d8c061006546be3308572a35b08848d686d3014946b6380855704420e540088202a3571af43a28366a35308848228f82a34f080c3838750a34b013482344e1831613828d1c7710ef146861148202a33f0f9c1af519d831200ca8cdc6e3084e03e40078726a33313ec1b45197806e02528c4c03f06bd45e61fc87a8a2c7140c2d7515f809a028a270c4e10a0212fa88ac04d0149438e03380aaa023024400080a49f07155c110820493ef194419a82ca8f6f089481640f5827603d400380a28f6b1554112859c8f6712bc8a647ad8a060de23d4c05906cd1e9e02686c5204e02923d2c0a50012080a340c08b0d0114861a885208f47176c8c447a187460ef23cfc35122f11e7630e91148f3318541f84793884227da3c7c61d202113fe30e84fe89fb187427e435f86a20d7a1b1c35106c50d761a8835c86c30d441b0436b86a60daa1b4c35306d11db628c8c7684af091412b425b848a096a1b3c35306cd1cde127915e8e6b3e0c1d191628dfb1cdc37e47238f4a1c8a383c7350e0d1bde39a86f68db71cd436d43958f520e52378c7a90de11ba63b686e88ee71e643b947718f5a1e723b5c7ad0ee11bae3d986ea8ecf1dac3db475d8f261ed2009c7a300251d1e3d1874687a71e9c1e947278f4e1c9a3a7c7a70f1d1d363d387668b9f1e842e747298f3e173a1e9c75d07a50e563a783948e4f1d341ca426b8e5209aa392c72704d51c8e392826a8d631c8c13540138d62004a816c3af205920f6310883ca1c31894870509b8c4a438a844c3dd211108d631182348a27189428950998a4e426a841c625213141c60459082a0d3188c8344b358c422cd2835c62120d541be3109070821b022c086410981160422087c08b021d0446045811086f70d5c1bd437586ae0dd2055c08901551a3e311868e93af0a644eb42d1849e0b42167c24f059d1a4631186908217022c08543e186b20f8204ec087013918c631086308c5f188431746958c461a52062c2530189099e12682668a23189428850178c4a405a28ac6250a291436312850c8a1f1894287437786ae0dda25fc35b097d0636128818ca027189c80944058c4e1012206c6270819101e31384068817189c20545df8bbe41ba432c54110c946561f184668ed31e4c3b451818e761afa8a2c42f22891e563b58794a2ff1a142ce511b885612bc88d405f80ba017c14451698aaa16728b2c42b095e12423c3c7870ae145862098070811f00fc04746c38e6a1b0a047c08f0d9f1b3c39a875b077940d602980f6837f09ac2e790350e4506de0f78288803706fc00d81b6a28b10b42f646b3807e1aca7c1d16507560eb480141f383e60a22395c26b0e6e1caa372c7a90dc936a602281f1037d1e166d483af0f0a465474a4ef38d7e1b1e3d486c69c33069c0fc4dad86b20e825cec03723011e2e3308fae8f0b36a41d783ab232a3a7c8bf80b91b520ebc1d691950f163a948bf839101763e0c33f8ef30cc615cc3c287a90e162e742dd8345048636b408d8d9303c638726d6ce19227e36b2779ce1f02363bca7c1c113096210ac7c1911108ce052c30691689df723d4484869d12011d863b087930e7d1e2e8bf80b90f1536ce21584668f1736a41d783ad22fe465475280bb0f16387c6d9834523223bec2dd914502ca05645365145a28a3e0c33f8ef30cca2aa28a2c17122c11e2e6d49195075e1e2a7c1c4b108564514888478b9c1e0e4404986cd0ed61e2c33185729c833e0c74181191c813e0e08a811b1f054656059917ea327193c34946678cce15ca8c8c03703c602448308242a31f41841204b9d842e2e72166c24f06660b328b4c67b0d1245a28c6c23910dd462e0319151092946262f085690a2216d28c2c24f059945fe6d4917f1b520ebc1d18e9b015a46123bdc7a50ef546166d483a3016246146e051879c5a046c7a151859e92198c89f8e2c8e271cd4389518387aa17b28c0c1e3207945fe1d18f1e8f3b1e742e7517d804606e28bdc02303691bbe3b686ee94d31064534514588ce18348a25179807e131c3595177804a0e828bac75f0ea936a66d48f1ca2e71e143d48754a2e300fc03bd13b012101d603b800100e945be0258072a1e70f9c87950f9a0b6131c87c516d8b760f328b5c1c904610b2e12782caa22310ac8885167a2ce0e828b4c48f21ef189c87b51678ad2159c2f64da99b52198c79f5165a2c63fb41d88fe6a2c70e9c1d28ff6a2c3085c5b94da99b523c728a2c42b215e124a6d4d145017236a28a2d1451e6d380601783a0881309cc13a84089bf31a342494da9a28a37e479b80bb1c021ea43858345048208847708e15227e36a28afc64b059545761ad85eca2b71274227515985520d328a7c391229d455e82f87829bf302b48a280b101663fac736913f1bf1455639a86cea2a70ea474c46ff8dfe1e9c384475f8f521d7a8a8c6270811)) (q (ReplayFast.packedGroup 6 0xecc7ac842b0176372c05c8e37006e0134259839106be03dc1f181e308ce11947ae81130cb24a9c8908f5ea6a707740395349a68a3d2c05d93491b9546560899194a6a30d7c3b0844aa69f139c2c8534b9ea64d2c71b8f35269b0f9c87a51c7889e1d968e38764a6974d1405c8f4aa6934d147a580b9227238da9a3c4b107994d169a28e37075202b47525345a686372c1d480b11d494d0e01b9341812245063639140a46301a4918529382564a4a1e0c4ab0781315e3158c56a67f10ac247533d80a21c8299dcb91083e2e2a99cc09b042d299e533841f14dd4cde1ab83a0a66b12dc0df533380ce0dda998c0d322a14cbe0dd82129c033804087532d802a48e2887c04d006e443a995c02d03754ca62a381f8a64f0ebc3d45325844a08fa991c3a90775457e09d915ea64311743068678a63f121419d8694a63b04d404e531b880e1e4a5accb59263628c416a8a34a6372d6416b82db16b546f602691bd00e52b1e09d82b9158d2d665198b5905c22d8a98cd31916ee2d8416a8b6aa6334c645b182dd16b54c6616c82e316b14c5e01d8070a62b00fc048531387520292988cd01009a3302987d2ad19714c3601d80391a914ace68c8d0f19724acc683530b8ea60ef207ac6e3204e0ecc07a5309898e0d82983c1df03ba371a982c4df228948a601f9228a6070164956530181ae00ca97fc50706f5316e31286230b6927ce02680a093df27bc62d89f1082a27ca62dc419082e318a4f7cc5b13de108462e4c0f85ce0b6c60752fd893e4bee1d283c0a5f30ea41de52f7a21a0ef297aca5114ba4bce16e8a949543147455050f5807e43d2978c39b25df189431185aca5db00e493fc04d00e547360348378991f00ec8e64c83872e0e7413d806d22453206388927e95ab131c2648d4893f3302c53d80f115a91e4e4fc87931902105c2098c869903320c20e8c8e8f27107c3c9841919014bae2949082a5d3017c04252e7964a31ac28f8c76a5cb15541d3872688f704e41fb847aa5c704e424852e18eaa0ef296fc427089d4b761b685b4a5b71b24363873d0eaa0d7c1dd83e3093211b28e0c22104821c2c3848701204e470492b5121a2420252838c12920e111361af8761089946e68dc810aa5b3155c10352d780a60d9a96ac4a507ce0eec969d10d06bd4b4601f8094a59f071428d81e4a59b06d40dc85390f354b2e34a868f04de174c31952c98b4e074428752c7886e0432323c6470c920e82962c5190f1d4b0e00a802303794b061118204a57f0e0403087aca57b04c4233527d807a132493e46b386a21aca95dc6450cf1190632090fca57317e414b82e304b14ade19c85a9046931ce2e985d70902101c13f869298db169434a4c69a12e1a422e8c5d10bba0fc2593c60f120d2c8e6348b27164614645904c6998da147c28e8c6898db31cc28d8c6ca56b1bac36e52b3a0ba41dc39e92b187224abe3ab83bca55b0ea41de928b01494aae2b0858ca553191434952a78b7a0f328adc42522b54a9621583a0a54700f404852a1872215c294fc3a707794a7625483b8a537428c247833b0d214a660c281c704051bee37d871aa52f0e6c2c5529582524a4e2188466a37b46f435e5291a0b2112a947c6210a95483e2c8858b0c8e483a946d0cb00354a2e36d875aa5131c9c3a946f78dee1e32943c75307714a16361875aa07b40f41b452838e6e0442940c183032949fe3ac83bca4fb15c48118090a4f700dc93cc7a124ef1cb40485275884e0e5281ec51b207949ce11f80a724e3409c384526f8442409c82f904724db002492b516786ae459a87cc35121f149ae0108084a33f00ec8cf5269875e46a2933c5610b6149961b087410e861bd4361819524c7002403952618c964612910c041244141468288194a4bf1b0c039525d80b20ebc051525b8aae0e5292cc225014d495e2ab8202a457043c915810aa08f0ed4823525588d2119c30686470bd9494e32883350d21411682291a087df0f541f75251a20207ca927c40f06cd493626881f2a497036c20541f38aaa15c20f5c1eb03e549262ab905aa48f0ec43935245845608b4144524387ba45428d5c3ab07f246aa920c42b08c948fe1ff83e0a47b0684019523b8e2a095a031c06300cb01941445199875a466291cc023037548de2d885250b6948d681280a6a4670d5c829523180d60a22917c08b0ac216dc821835b23d548b62b090438116410a915c3330e6d48a690a8094a44f08840c19028a44b0aec15e81be8a9b140c2a65223841a011c04e5221a06e1bd43a091c4a43f1b44039521d8c1247f2909d2132059486e1d9813b014d486601f84cb242f024490ad0f106c1484e36986c7012148462b2920f8ac617b2906c1b5037213ac133520b86d2086c27c85aea4130fe41b351a18aba060c8d052078aba44e48aa8750a40b45142f685650741480e04491f58b6e158427391f4a40315848ffc5b722c547861d991e0a3fb0a9c31951fb805a06e28f2c1dd206b479481a51f9854e099a8fbc36921de40b28fac4e123d53bce89c8ef301ed47ce0a180aaa3e315ec1d051ef887217b28f6c7790ed6135a8f5c5891b5b19c433591451b5a17b28f4c3310e6d2e768f28b9ca3cf41048f2cef32271478e3639138a3c304ec05151dfa04e474a3d2c6cd0d8a1c1481387a4a3bb40bc81d51dba3a61b4c3638092a3b3) (ReplayFast.packedGroup 6 0x1e1e02084d10f0d516612682510375515e02092d4a8ab0ef4a29d133047d514612682510bb217a427681baa21b44349dd421f83da079c144421d843a087c358544f9c62508c71151998e8a4662a26c55723694ac682b804109a21cf49588786a87b1574a1e544b805a06d20aac155289308b48715447a22640caa1fc2230b39455e2ab9156a5cb4b943a941b783d206da8abd157287d075628281d4a2af455c8da5445a2021c2aa21c12b288310c4086543f89a215c2a1ec2230b3550ee0228214a8731d3c3c1405b8112016c0229122a47b06cc91e51fb803247eaa1bc24d04a206f2a1ac39b0b1950ce312862700ce0deaa18c14302193d7e2c88f5f0b1d43c604a90f106bd34ce1f38d329bfb0e8c1d28dfca85f00fc93bd277077950b60c19050a85718941bd54298b120e6c2325427875a4b5aa12c3a5284710a4393542180a64662a0fc253049e043a124c3a71eb9004e00980b31a5600fc04886c70eaa09241c883bca83b18441f851ef887647baa0dc35f283344341e1502f874a4b52124c247049200fc81754178736163a817d02f01211d6e30782668e0f1c1c3ad5415871a0de2a09c01d006206d2a08c25d0035503e2e985e109e550361bd8388a817189c06d8288a51f189494754098cee04cc888517f876245fa67ec03f27ee1e82009c01319f9501e1b09405a21a4bea828c04120a1466e08c919aa79743349e550118752404291ac229246949a602c9268a8070e9c94e5367884e4d9a49ac11312694eae83593aaa2f30ebc8bc4c8384f2320a9ddc0412389472603491c887a70d541e9536585264eea9acc04526c94d5628d93548c8317d49ac4323864619023cec51b0f391e1e3c38360a803055419c80aaa7ff0bec9ce53b985fa4ee29fec0d321ed13862b384e0a113189c84453fba7ee0ef29fac55d27e94fe62189336a05f40bc10353f7a21a0d829fac2470492081a9f9c431025211a29f8c32b046d32ee2eb8632825b19dc0964013802632ec05d91951a554fbe01f9388a32b00fc125d27725f1004e1a8803f0496092402680130e0646529f6c42508ed434e86985aca7d710ac2578466a5a30ea496a5195848e09241108200a31346248ca92d0a62f014c98b53e987460da2096c431025a11aa9f3c127058205140845271828e10dc093810aa09301641d7927120914f9627381b8a7c70acc31953e18422473a9efc3a925394f763a990270eaa1c04110926da4da4d8a1b3d16106cd114e22983a0a4bf0e848aec35922b941760f1925f20b94f6e106858ea7b300140058072a7af181c31753d58b5e16cc19d8569204148260299208a7a7014c3628745241146fe0f0803926d1041608291bea0a341441b053d183ba013401c93cfa44e01ca9e6c1dd26d1489e35e90270d7e1c049135029844240a292fd25f0e85491e2129246a3d30bd48f4519d86ae01ac8ce5209875648229e5c695130a0cbc18953c98bfe0962882c39f0112441411953c784423a729e2d0eb0e294f0e06486df8dbe039a9e0c1710629449e8938256a77f17ec12c53bd8a8a282a9ddc5f504ad4ee615082658c1e09929dbc2ad20714ed6301862e8e331c6412c53b386721a529d8c33105a14ebe19885b0a75b13dc99053ab8052005c9d4d21d141606ea9d3c13b105903e682f86e3040a08041c9800d01f148d61da923523414dbe1da936ea74b12bc0bf497992f225c29d1c61521091fce44e81710fe51eb61be87ac8e47015402b8722a7430a9c3048264a4170ebc905539f8d2616b29cec615215524d649a89550892249a9cdc39d0966119a9ccc6770b1924d69cc8445088e24d29ccc8070886208a9cbc35706b24cc21b7c0dd06de43da4fdc2ad13f549c68779198814f029c9388240a72b1d543d05393a26609029c8c23f052a09029c7c13526ed4e36095809ca717060c81d40f7875201340f180f6a71302443638755253d19d633a85eca70710ac9c1538783ba090a99ec04f26794e160338032a70712b4249537da34a08949be530ba6c6409c985515f8766457a9c0c22126ff4d8c9bed271047d4dde0239376a6f7088411f5379873216d29bbc20901390ba61a282e8a58315749605375a50a0f0a9afc55d0306166c3cb82028b2f019c3ac935f0f2a0e4c2cb536fa6de02928cdc2b90aba466a8bad175089d4dce00c809ca6e31a84616517d802a45f29b7c6d90f2a16723cbc7070f2d4db61bf936b80c20de29b4c3a9009a0ef4942807281ef0ef494280f685d3199417453678572046407c4141817e050408542638546098a9b2c1e7031206d2365c44f0d96024a9b1c22101494d8627584e30bd94d7e3ac87530f2a1d3423c847502720fdc055837b043613e42cf535d82ce02aa97dc49b25f54d6e1d383a51fbd4d66149825aa6af091c190872aa6ab07149a5c4b709fd4d26180867ea07b00ec3aa87530eae1cec3a286c1207a0d82700c17324450b16045843b058a3802051c3af0145156e2aa855b0e514d162b092a523260e82984d2f726114b8e273820d239d482e02c90270e8a482c05251738aae0efc8b985708f5300ec1af40a38e8a409c02c87a901460fdc9714f5f873615dc235436980a60da27aecf5f268a3d2c05980bb01724d247528dcb1c6e1b2402683af0d823d0407b837d03c63d727afcf3526964d147a593490d921cf436080b31d4a))) (q (q (ReplayFast.packedGroup 6 0x541690786710b21540e2729204a047408c0f955018676438aa62c03727114666a62905b000246643c1530589ca4c128e5c2a523955246a489208a9ff000c92b54fd822a00f404a54918e8e5242a7dc8710322221aa7cc3e71c5d2e661d383a51d192e5e5cb8af50a3a2e62a7bc269061936466c78d91051143562eb90d49dfb3bf408a811b1e0953d6088810b024e0b2aa79c33305a119d624184068cdf19bc33a54f194d62a5434d8a96a11f176c84754ef98ee31c428e8b24a9db0f9c7a85189a5a612b436287392311527e00d91fb293d53ae1f38f4e9ebf0d841af84c107c63d7aa74c0c3021d539e1f38f42a9cb0b8c52652d3895a4b4a8adc6030cf9381e25484a31c0d1a06340810a8ecb00fc08d87650cca456a686cd0b1a1a17b2a71c58929c30e6c23554df874e3be2931c03f24c545862ae9160a9bb107c51e4db3895a36caa6dc433092d53661c08376a83350641b054d78cee163aa6ac4010921534e33b8f5ea9a3487431986050375533e19785b0a2c300fc8b054cd849a09440da54cb818617b2a64d0390c66181c23554c786fa0f327bfc11b022a3dfaa62c55521f1530e21e83a0a983196415e46438c861e543ac929e8773128c1dc54bf8a0646cc8e685ad21a6101c2f18692a97b19842b754bb8f3606eaa5cc613120d33466688ccf051152de918840306f552ce25984689e4b3c947a752e5a5ca4a7aa4fc2f3021d5206126824f061915361be854ca5af0f9c79c52d38856028a936d21d0375498e04883a900b21b1488590f50e8a493a90bc4c1242d49061b68792a3b30e442b951a38e8a45e28b0c3b504521e963d28090a1e347bc088478581221b343628705204e49b2371c63f234518b696983bc8b9f1b543a3917881f30ae408a80f923b10d9e363873b23110d0613880ec857b00fc232846907c6044c878418780a60d9a0aad4331ae90336256924080e352cc7a480b1296601c4a4f8dc080e352cc05880cd02aa00fc0c3834100ce52048448dc1227243d435986cd0d920fa41f383e50986444c38286c11a5634bc7a194931e0618b410d855724ae08140048185057a0aec03885cf01ca038c395462d87c6475c9ae846d071f19644e343419b8244e43628f370e8a48247a24187829e52cc05880cd02aa00fc048879f0d921cf46e092631e8e34b469884af2946446c1fb818721c608ac3164187807e0244364873d24c61b143a290f507c63cdc96b8785226219642ad40cd82aa1acc0aa80b12966131c2668f4b06a203346e0913921ea458436686c507ca0d943ca87051e8a34ac69783b1030d03362aa803f013e11bc0a7916121c6086c04890f50d9a1b141f183e71b82444c38887950dc634ac6978f430ae608fc9c88241095e10ac32c81d9092611b42ad8683022604a478f859d1e060b641a0838f0199458601f809121ea1b143648dc11e6e1d14360942700a645827d0cfa1257e3e5aa5ac2b901f152ce0aa9341807e4d02a58c3a5295f127c885505b8aaa416aa56c12928810bbe19482ef0e6d52ae0948431286152a6180817ea93702448119248a5830d6c0c5803283d735446aa81ea9537147c54d52998c1613d2321c3a72935061e2ae903b287a4b0494c8727030e13fc32191a2a94f0e8ca17455b826611b22acc5590ab552960f18f5a82ab02b40aa54a3895e10ac6fc462d8a061384257842b08060ffc24986890b5217b4274862c82ab055471654a185724b02a4fd0571e1d52760a780aaa93715542cd4155815a05529f6c3f702724fb2a4ac75325f551968a88496a51310a42ae928925f9513e31386230929469e111855d0306469aa16c4cb2859112e1ca879082ab525401d815528fa38ba0aac44b074e38dc0aa873d0eae44f20aad49508960e941d383a3289e019c01d836109820552a27c06f1cee527ca4d444b8896525401d92d51c5d112e71a94950896513c1de875522021d64388879528ca38daa27c3bd289e51e4a4f544f88de0ef43a9806f06a2525c71594812112524c2ab944ea92f51e41de444b9c6a52541de87550eb21e54388910128f2527ca4e844b292e053c257842b21c6124c10d868322d238da225ce711cee053c257842b0aaa112c055549f80ce38aaa4ed495077a51e401d87550e760d84260806f29360556718806f290250cc0a784af085605541ff840321c6124c11586890b5216ac1bc838d293a08542558b8ea93b138466c862d851206dc316854aa9370e14738814f095e10ac05584930b5212ac63054998ee6135aa4bd4651d1952560588d94a927050c83854918eae4bf28e5d1cb04ce183c236548f839207da67ac32b069933ce67a8cf3222d52361958230a9171c643975489a0761bfca345263a33e3d0a82bc03b20ae13440ee874320a21b0c9315487865e1a52a42c3f725ad520e32982cea9030ddc1bd8503071951fe285837aa8fb0f9c252941aa8f71e84a3cc7550e761ea43ab86c10ea61d141d192d708264c5aa3bc73b233d51d601d83a325a951ce9318192a8e3062c25f444b8896124aa37c7410e0a46d2a36c50306f515be2aa857288971a0c10d859c86bb0d742b7844aa8d71a2432b546984460902a33c02d037947b625b91ed09f951962aa82230ae6090434d859c8ee31dc43bc879ca8c71a0c2da5461860a06eaa2fc40b0f2551763c1800320be495aa2dc0bf0065) (ReplayFast.packedGroup 6 0x3f5a287d19d0a1d2a865538aa114551db63b68c70994b3bf471181191c5d29f6511851f14f9298e13385d70189297e551851b1459297652e8a5f0d3a298a59fcb3f19523292ad0c449088e24a2acfc329059556761b69150ab3715fc33f55998ad20e82acbc03d2211565602092d0ab27169c871518988564622ac8d0d32551485601d9215227147de02c83af23ed563e317906b0c061622ac6c3a927ba0efa5dacbb517772eec3508bc2ab17068c132558988ba0fb2925d24b211210141ed8110ab0f0b6c9e455858c9a1a3aac1c5b90799414e0449052a8e70ab4a64470d80721c2c38686f10d8251caab1d5812ac63772ac0c1df03ba3822abfc4d109923f52abecf8705723d82a61cbf705aa310a241c483249532862f385e108792d0e1568630897b174c2f084f4831b00c40c685e70bc212f4a614b3f99422cfc28c8b429943147c28e8ca0aaf7064478a525f84fa09bc0fa51bd827646f282ec03b20b91bde94086f7206515de33585770ce2497aabcc14b02a2087aabbc5b10b5a074428855758daa1d1c904557381da05faab8c0a30736482aab7c60d210955b611680aa96c30f641eb810e96b72d845bb82e716b52d8617282e116c109961518264a59314b4964556b849a0a8c1445537817a41e625983cc996354dc83c8cb1189955a60989222aacf019ca4e503f807240faab2c1dd2ac7078c78a55378d0654daa9ac69f2a6915362dd854c83ab07a40ea53f981164fe23dac3b50f695576257955caaab138caaa551f815e01c2a51c2ad2a3d4f3e30093cea4870544a5140d781ae490a6c1c07b1b0548961239224a23348c488c45978762165a92ac39b24a9558632683a0aabf27dc24a555d88564af2238c4711e4547de2d885ad043613e48fb555b8d8e1d548a555598002000c814510da21a0ef2aabc041099650629a9c03926a5540e26f95028ec30d843b0844eaaab062c28384bea5db077497652ad844a4ab2aa9c03724ed5546106858aaa9f434c117554d8a0648ccaa5c5ad21a6464aa3bd1a528ee1b4aaa4c37d22d949661da9258aa8f0ea4984800125595516137822eaa87179c0624b7d96f62e1c2088b7caa8340b48779326aa7f1a0c23a553d89f615541d6859aa8c351840dc553b8b5254e619c8690a1cb439479647879ea615543c38f10a9f353e47145537a0f254dc658c69f196154de34b8c4a99631a9465855358d2e1a74621553384f617ac2035531855233d2a97c5c70b5d1e161108784aa5b01c405e552b886e022c99b5529841e4c72a93d027208d54963888240a0e3051c83844bb839a12ec28843ef8c0e0fbaa91c259023e1ba438e551f8a7218c2a3dc2ad0c0a18caa16c2570df607929e7c29104b54e26296862f220e1754138850ea70b14e483547718c3a12dc3b844bf8ac612fa1a0c283068140f602983a3207a0ef29a2d04725160f0a91cc0452472021296dc47f07414a261ee80d7018949e630386329a670ca432b4d2783ba349a04bc27904da34cc04b84e703f54836097922280f701ec6915177811245dc0555163a53e1d5493b87011a7f000c81d409784a209341069223012e06f2693c04d279d2e6633b855a80f701ec69f8b9904f209b428b81fb1a4e34cc96d80ad22c647fe0ef942ca2c733046808d3783c64da2699c251049a011c10681b49a4f336465e8d2701ee483467f90e3029e52c469b4d278436447465e4cdd8416547a5cccd3300f62e6465e947b1a4d2e665cc80ad197a33749858d1a99bb4a7c3a99027234a33fa5cccb9919ba33ec65a8cd719e74a7c94591a499bb4b6c9c4824b1a352e6696d827904ee019c11890e3293a2e6404886c70eaa0ef494f83a51b112e660a1835104f209b467d8b9919e64a2466e4d3380f634fc699927922c633642b0827904ee02b411791ff2616345a8b1c56104f209dc136827b19a232d42db9163015a08ba96dc03b197949e6693807b28f632f2699d20d007e0244364873d197a1ea41258d330b6e34e2699c56104f209dc6998d17045e458a699cd3901120d5c2b082770a0616b49a28d32a4c7077483348a5811209441298357270901ee03d8035016233fc1d4927711494886094941e914b02d466c48a18ac24a9203dc07b016233fa03dc09f1a7e02d413c827700f608bc452919519be060c450922119ed228611092630702228452c48a5875202d4128824d041606f42608cd9007e4fea03dcd3f016a01ec4529262a41b00fc93c8d26914b09e404f8277045e0ea405a822114b2176413682510bd60934450808307e248340dd88a50982161c69992db19b1498e9318d2680f709e404f8277045e02d4108822110de21b403d5263a4c63362985c04d07524c2aa90c03d0495547e127824d0cee04cc18a551d87225152a8dc6ff047d54663d08d0aa0231d543a986c7204e4042a8bd2ad0002092aa89c2232a255456105830ea5b700fc914809102264b6aa89c2211a35544602693629b53082c2738da8a49f493c1dd407b80f62d2aa87c22122ad4c3e110930eaa1b0ea49ee87a0a89b4094a26550b99aa07746ac530384424c0a8d8c2e305b22f92021c08700862966128825306ae46c203eca7105ba296203dc07b00fa448aa84c20f0139507e218941eaa0f093c12695072a12306c16a8bf6aa13093c12682d905c62f8aa83c24f049a2fb460282dd1885)) (q (ReplayFast.packedGroup 6 0x2946c8813907220ecc8d78bbf9b124e0c6c34bbd914a02bc65c8bbd067e544c05c824119ae478c3854bbd815e229413b85e50d2209e411b9513176b0f2c5da48bf81762292298c0af20be363c8b08f3284a32294057853104da09e445f81fb26da075c13b82370bb22f3431a8c5104a2544c5a5cbbf16962f042c18519177931461e488a4979b02bc45281d7117e09b413c81fb0a624db41288bcd19ee333c82d91990f1a342c3899324979b09e413b826d04f636446b684c70d6602dc67d42519b1a345c1288d78917f02bc0eb88a50bca176413c827704da09ec29e85450b7a1a4467e81f1117e364466a8bcd069a19ec6ae83450cc60f2c6289535189d2f365e68d0319f52f360238209286d22fe05788a50a6214f42a285470b7a33f412688bf06f24b0c02581f104ee179434881d704da2d4c65c83cb1a4e0d345e64d278412335c681d51320c644e25e6cd190bca176433d8d03068a198ca838c510d3a313a5a9c225076a4dfa45fc1d7114a16f4057854519fa07c466783cb0aaa09e413b823704f601b42f286912a26075c11f870b220215cc5a981a516ae22fc460912296af1a5c34c8bcc96a72d4c34b8b5699fb09e413680bb03e933de68382511abd333e68c82511af514c629885de9643161434b890495fb01349bf4af5808a51623b5c4b70ef21dac26d4ad5868a0902452cd2d015e01ec2b685c28dff1bfc11e425180b20ebc112937e815f57648168cf719fa09e41368ad51b06359c6c581fb214e078c6bd82511aae360c05780391a4e3462128c27904ee09b4128824d008e06d44528209045e3464110834d1e4e0d1457e4ad5a05a33dc67e827904da07ec9508ad5199e36040568d17009a0ea457a8d1527012bd668984c12066440c9b14ad5a54240b467e8cf704da09e40fd8ad5008e514256ac26d04f207ec68a85d90bd213bc5908087070e2b541ab8af50132448c452804b256653fc9878ccaa9ff4c3482e93691ac52c8656a8b20a54302e467b50a784f20d9413685d90c6207ec2f482790a2217641e484ed164540b605a8cf7a05a33fc67e902d19ee4a84aac82212bc63604aee8d7100b20ebc8e9937f0da6429c36387011b0653fc04855dd99fa40b467b92a12ab2578c13c8277045e5772af1c22100f60ea42ab8785000600041019025262557766c08221049e44a46a8804514b2022c43688991a8a0ae478f820b1b06417c2638d62aab333b466b93dd00f54a8667b902d254233b465a930b19ad4a8667b902d19fa4a8403d8d671b02574488e52a199ee40b467e92a11b02574488e8ccaa54333f481692a1199e345c01b92f8a54333f481692a11972578482f52a1a27200dc07b86cd24ee577c88992a099ef02ec2dc902d19fa33dc67c8d8b1ace576c68c4cf7abba33dc65a8cb920bf40cc3c1878d204e417c8aa9445aab2024267bccf72bc6335a67bd44519ee578e89c94470d9951160f182212066511411f55ddabbe5774af0c27904ee09b413d8cd1098e3312aefcd17098e341aaeecd39098e338caedc221223940b681695d98b72575e2b695d580f634b2ae9c70b2a331c048da50a78ada01ec128824d03ae077c6a88045214e06d2816ccfd0166171a6b3c07b199616e46694d15aaca09e413b826d04f633440ef8cc09a27011ca2c4cfd8b6e16ec67e902d1b0654640568d151ace4f7495885e50bb234042ab95d30952344c098938f0cf644426b3c5b70b7633f48169519015a341c2db85bb27ba360a68acd671a2a128caea4d159a2a4f761d493dd077957562ab95d3a5620f0c3aa9101235e15cc331958d1a02344c9c78d02a1db0e9425183bf21da11da6b3cd071ace128cac65533aa660deaa8cc5bb1a5940b681680bca5f30ea43c2502d80e2331467193431ac51cb6396913899fb16dc2dd8d8325f202d4058804503e2516426092bf205a57441108d0b19ae33f4683502da05a33b46b88d0f1ac600fc1d78784a05b40b46738d0b1abe155c01f83a90f4940b61d1902d294e0ef49ee8cd6a05b341c816910320654be605a92bf0b6e16ecae995d501623484363875525f25462aeacd8319ce337caea944d19ad57560388ce2a89b0884a2691d29a434a8c69055d39b0635446b1807122ae57461108d0eab9b123419d80db0d26178c2064c8d864a03243904c87ab9a32342248c86ab9f121c8c955cd992e1a5c64c55cb86b211a41f94aa995222aa455355c98cae4572ae3c32f0d255716327904eab7f0114adf40a78442029a646cc9b088a3232386c70d0485570e1ce839700655706218842d018956fe0f395a2ab7b18ac78355bb807e51f2adcc39f0b1d56de1cc858eab6b505c24955b38446419a15fc321057d56c6404881108362082ad7c803100a00ca52fd5af14be2a72ad7d5af144e146451455af8a3a147c54c55ad89ce152aad5c29d03860792556c6a30d322ab253ec5170a222c8a53cca7d14f131ae5498a8d0a3e28923b6c76d18d556a61ce84669c8339047914a639e46128c78f42a5854a298aad3d5a7103d2abe34e8aae952f2a4c54a8697152d51fe035947e95531a8c55455a7900e106c407477b8ef613f2405c807103e104440555a59c86396c08c8e84ab4706240dc4efd872e119a652cefd194a389a7c2c11502363e12654cf771f6204547334c7189ce15423c5cc710f163c9a638c6650cc6) (ReplayFast.packedGroup 6 0x1aac07884471b1126f62ba8a25137a2bfc503c1c72175275616d82dd145e429451345758d46090c38591010aea3c9c2c28583168126be4d78ab5156610844d249af93aa281c4d78ae315d2287c2c190a505b62bbc2238a15277d26be2fa89af143a2b7c16d8583214a3c9c57282590cc2285638e86e9141f048c0468216935f1a8c21089af214a26d2503cac3157e2b0485286a3158927563ce87790e2e27544d48ac308422afa4eac5ff0322095c16d8a1d143e10844c449bf8d22169434992c708de54ec4f289bf15d626c42108ae0937f275459b8b45084226fa4eac9d5140e328c5078bd31b1a2a62503c321048e281c5ea8aa3142a070c16d80f12b0e03246a19030940f147c5d38a07133a0b6c0788f6d095616ec78f4ba7974e10845474ba7a176070c2108bc893ab2e9c5fc8a5313aa36360e190ba93cb279460f8421182d362e15082f9069936262fd82e72a45361e1e2853b070507462d681d10b61302e6158c7905b2302a6c1c4bb0a220d6c0194d218cc212a46904d7b8ac216dc2d64ba39fae55fc7c74785868a522226ec0410aae43e2001c2210f0a155c0018001040640949b144d989b2172c26e4a3185ba28c25bbcb77174535e668990529acf42243c94d5f893a35761f393509ab31b349514d578416164269fd13b2545349e1d491089a4344c48844d1b992a325c3528c3e866b0cd41684d1982f2021268bc3a50946442268ac79122fd14862658520993f505c2344c9d8442419a1bac6270c4a0dd22b7c6590add31162de94c6974b327464f86a518892e86222952296ef2e845bb869716e92e8634f869b17412e8e5d28b790d4a2e8a689c42d073a540a685c43926c1340e15082a9037503ce07987269a0300ec9fd4cffa456420267eccf9041656da67dc60d07d502de10693a113ee02dc4804cf98cda19cc8ae4cf7aba608fa673c03b24c9337e09a94d299af191c8a34cd584fa09bc0fd47618b1a162c32c84c10ec1334e01f8677242e1622668c32121fa04f43778730999f15842dc958e999b01841c08084998707749be4cc18e0e4a7a65cc3a925ed32d61ed84870879314631e82be979b0aa40e481f497830ffc1bd4bbf87b64d825dec1e326f92eee026905c8a1718ac5a3406b80d6142c1bc4bb58b7216c25a7c22326bd2d2e94f91ed27d12c1ea8d938a9607155c3334b019a7e0242226c03f022e109c2264af5871a4cca18ec245063a40c445f49f3865e464a45fc5fb05c6095a452c435091d1e9e18490a08f1b18248fc40fd81fa0b22153c609054e09a206ec0dd26010bde17b92608f075614866858c8ea30064085474f87520e9c71046f788ba0faa2f4c555076a1d42021cced008635c22efc3c70f2514c6033941489df12bc0a7914c8993019c999852f06f50e3e28d957a84a31e9c89c40af815e02cc45240b78d2e2422057c27904ee02bc11b88a50bb209b413d85df071e145ca898251016e27cc6c840b7914a177c1c786f726da22fc05b904919ce45846af40b7914a02dc37b4251815e229412885df071e1bdc9b688bf2a26132405b856d0a2e17a42ec84ef20b613b46af8af509f614c2277c7830f1a1d3ca9391552a7a00040488ce6899309e413b823709922bd426080b720be33ea264c56d0a2e17a42ec84ef1ab2077c2648b00917f22942ef86f726da0e3c128827904ee02bc11b8d0b2a2602bc68d84fb16062d3c0ef8d0115ea13042c18d192a7a49443c846f78bbe0e3c28b825104f209dc0578237114a17942ec826d0dee22fc68c8cb903c61a443189513160e2d2c58283c50d3a2bfa45fc6f70bbe0e3c28b827904ee02bc11b88a50bb209b413d8bb503c601345a98d910c62544c45f4bb58dee177c1c7851704f209dc0578237114a17641368cd519a608944f9c631117f0f245a546f7871e145c05786f7117e27cc66a95e1196a15c62aa85710f061e348139155208e000404849f383c601345a98cfb2a26447245fcd1b1972577c66b902322711bde1c78517015e15b4128827904ee08dc2f485d90dee13b468946f78a2e02bc68a86f7117e13246ac931116a522fe057856d0a2e17642f484ef1a2a544c58046f79a3632e42aa90771a0d177e67f88a5015e09e42f485150bbe16f429284f904a21bdc0218af50a62363c1108d57076a4d7a298c0af117e33ec6ac8d6d09a214c245fc225076a15542cd87910d8e44046908cdf249a338a37bc8a5015e177c2de852509f2094437b8cd519a608941da85550b362ed43c88cb52202344c660924d19891bde13b85e5015e22942ef86910b7a094413c826d04f622fc6c886f719f644e436290270d9a444ca898557222a27cc8d783b302722efa37bc5df04ee16f413d827904da36442928d132a1635649868d6d09a21bda1c7c8a507920e3a45fc04d044a2d4c5e0824103ba22fa5dad161198922fe8d286d30db21b1c8808795227222fc05c8cde917f22fc3da869b0add22fe67c8345008e3c9c10494cc871f09dc2f280af0d2222fc13c8237114a09b413d838f1b1a345c6688225234a1b64388824107962eea1c7cbbd114a16f413b80af04f208dca898bb519aa334c127824d24de1e0c38494bd0482333419f8345198604cc1c78310976b16f40578bc104820cfc13b85e5015e1a445da4bc1809a09dc2f2869104f209b413d870b0e12440481391a513e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec3fb87f30fd6205410a82910d62063c3e6923a906b16dc84b8b432191204e04390968dd71bac84b480f89c20852375c7bb083a201a113c32f1b16026416982ed05fe0c0419281650f8205dc348864d044e1eec1d046b18bfe17ec2fa8a9f29462aaa113c32f0d2219340328d8b01320b4c17682ff06020c940b287c102fa0e8420e84f7100d04fe064831f048e1bac3e6813f1512089c30f8c8c80cb0cbc6c5809905a60bfc180832502ca05f40bb8065101e266450e8a9514a208743588a428f9f1f3438bc715224d13de23484f68d630a4419080c9048e1ee438a87170dd61f3454785a518da4e242378a93027e186411386b08f730a449df406580ca0c941978d8b01320b4c17682ff060205943e0817d02ee1f641978713aac231a2032c32500ca03c41978d8b01320b4c17682ff060205943e0810d02fa032438994870d2211bc31c8cd08e2716a42d183a122ee22a41108e9080cb01941978d8b01320b4c17682ff06020c940b287c102fa2b64234883709ee31a210ec32f1b16026416982ed05fe0c0419281650f820872032c32f1b16026416982ed05fe0c0419281650f8204341a5817d02ee1a0c19f83e308da1c4c41b89ad157e2b9414886010c7a11249df87170d721ec4334806515720876ab0953a80cb34d41238623015e086c8e0821d1d3a031c03280aa8e27091c0788713141a112478247139e0a347c2248bf70d5a0a4430087b904b21c4c38a82430f9e09023e0c10d02fa0cbc0bb84691026521c34885d30c72572c3e088391022255c07895a11e091f062378469021a206441a90bf083a1f0241ac8350faa1de6078877890331ef420e8808902711a4012810d0b2616942d480ab11ba204c40c841d0f7920662228f051d3a03c4110882e9027237440987c1106a572c2108607107d204e47188190f7a1fe43fa88090c3a071c14895cb1356181c308877f10424b1440948e388d203c47828e91088e088445e48dd848e1f6c4a588391196255c45580c90c3a071c19082910c8340c49df44e98bfe0644a16432582ca026418082ed05a60cbc6c5832509d219045f388e515a23094471824505224efc38a88dd0c9e558246ed53b0d222ecc2d28c1f0f9b18744db464189d20cbc04c82ed1b1605f432086ab0bde174c30386052a761a442c987cd11ba2f8c20e8be091bb05f404c82ed05a623744d789b90e2a1ddc3c781c7175610745d449b9852209624d7c51720dd237614882450c3a2eb412c81c7135d1f363038acb083a2b22355c2ad0c651906156832f0c66174c30386910b4a305c20e8c1289d302641768177064a279c31b89dc864b0cbc0bb809906020bb46c587cd2a761a442d2817d0d560b4c14f832511ba13a2192c3250c822f8a192c5f5048a186412c8715064a2c445588afb136f071c64643258bea096438a82450c320c945678baf0f9f070c64643258bea096438a82450c3218a419281c5191a10845d547cd82fa026417687cd0f9d237604185472652082c85a47cd91ba10843e649af991a1c523e7c09906020bb43e78641884219023e7c64d0c9e026417688df07411de60648cd081330cbc8678d8b218a0d3404c864f0c9a178c0b8817702ca09cc0be89fb0ef21f3ca4349ab81924d5a3e7c49107420d5c8a847798c8a193432785d30bc61a241d095cb26351bbe2dc85758172085a135c5c30b7e0f242a74099865e362c867817102ee05944fb834d051605f44fd833f0d2654ec348846f258e169404c89e5137e13042c190a5222209ac3778c9317f22a8c5758cab088e15d42fd80f12a451bbe377877905be0b7452947799e4e19843518f6b15c203c454746ef954a2bb45eb8d8d142d15d616d82dd154909ae59b8b09168a27542ba4099865e362c86790c502ee05944fb953b0d221a4c1a6828b02fa27ec04c826b0b06429485b8c0d09d21aae4f086418d4627a2274c42118110c965688acb084226aa135c59304d60c9455d8ad1159a1e740c887790e2e1902192c1c50c3a164c2748c1d17ce279c5d9879d048a032419244e989d22f8c21089cc89d3071430e8593048a13a40648421182a2eac3ce8325864a1df2274c1c50c3a164c4f189c90f9e1e7419290970efe121c39580cf13bd09ae4dc8b0f08422c4a04cc32f1b16433c0b890c502ee05944fb953b0d22164c34992c708de0d34145827302fa27ec3118683015e0cfc4d786ab013216142c184e922ba425c243826a89d31a4c34885850b06164c4d7846f0c2e164c13595cf09d109ae0e289b70642091c30e89d3019209ac377813d01e22a1c20b8a8c89d348cc87b4099867e1a0c1978d8b13f6433c0b8817d02ee0d34145953b0d221a4c23790c502ca27dc9638593135e1aac31180af042e084c05c80992292171c9a484e113a2425c018915d09d2340a4e8c18f038a0c84123861d08de188c24395c5136e17bc27489d113a6032484a49d3942628143518a1093a3274c4e0c321048e1874064826b0dde04f407889bd949e105c52849b7838a18743ce877f26ae032406789d10f3a1de438b81910bfe096a355c321048e18744db86ab137a28b458289c1038e03248189586937b14644de898b084228924dec2db01e23db412185b70b761c2c3888f271e3e44043ac83c3077a1a8c8ec49b7944226dc5858a0715f11aae4ea82430e1e26f43ae8a2d1672) (ReplayFast.packedGroup 6 0x1a94618416398f60c942c2816318b211749d6416398fa30c419284fd1502172417a816289ff0f2c2e34163982213fc5f985f515020a6412c871d0dd21c6c3b9871521d61614315816315ae0afc07885cd0c72047c08e843f07ce023433c82150c16063c26d8c6e82c7107c0b189f48b9331f461884fd09fe2fcc2fa829904b21c743748585218210fc50744ff8b0a248c490860f060e191c33d44fd986231f427b8a810d4a31fc16b8c1123d22f0c1708bf3053e08e459544f782e60c921f7c0a9045d0c9663e8c310d52319a18fc09b04290aee05a8218853f0c1cac542638346098a149c605294507fe14a84b7038a06442ff82570e2a1c6c3bb87730f3a13fc26b82390aaa0eb48b494390ae507562158468827f1b3c049413d8dd21cc2053c32f01320d2c03289f3090e193c34885a502ca54ec2e4846f05fe0c04888843702fa0c940bb82d31b160fbc053806f027e04f40ea89ad136a111c2558f4283ab03c478281d513fe111c50141d581e2033c375863d03fe283209ec13d03aa07fc0788417157907fe78284a91e05075655f8bf701e203243e7413d848e0a4409e81d5063e07fc56d8ae515c2187c06587b9038e40c20ffc4170d622b720eacab9082e2ada09ec291064203c4064813d256a039a09fc0650c9e54ec4f9848702fa05dc04c82ff0e320cbc032864f0d2216944f9848702fa05dc04c82ff027e2a3c4ce8417151104fe192831f01320bfc03289f3090e0cbc32786910b4a07fc0be8165048e05dc18082d31b16071c0ea813f134626444cb80cf0c820cbc0bb809905fe362c4c8829309fa13da09fc9bd01920a443e686dd01cd029e1f780af0c460cbc04c834b00ca27cc243864f0d221694373859302ca54ec2e4846f05fe0c0421b8423073605f4192817705a6362c19f80bd041e0824a9786df014e075415d81ff0e320a7c5298aa5151e267414885fb027e108438a8aa304ae14e42a28a99032228a214fc517048e071c14f8991132e033c27e872b0efe1e3c4cd90b7132913f6149828f134215144c5429f838e145c27e829f138113f60e3824705221f344d587150efe13f42e582588e33290c4c78417148107fe30e861f1511029e0538f0f1e923a6ca268f36814f03c405383a306a61e843aa8759072a1c440ff8240814f3a641d480a68dcf48c41bd46df8dbe1b9c6e78f631d560774389c04d07524e02373c6e71ece543475346e787461b9c6ea8eaf00a61bb60ee93808dcf0e8c1a9925b27291b7e7b28f811ef6513475643ef865e0194327869113e6121c0be8177079216ec1f744f7a0de26821f7d06f13dd075650e8a1b082e2622032c06521660872032c099065e362c16982ed05fe0c0419281650f8213dc1138065069607542e480bd0e2652cc1f78841105a1ac622393c68b930cbc31180af00c513de10780b91026170a1f7c227064a03c4032832f1b16026416982ed05fe0c040b287c1021a0d2c0be81771e0a1114223849d09ee0fbc31c86eb019249e44fe43ef8d261a442d1849107de24d41d044f782ca026417f82ed021a0194113832501e23c1424e844706420cbc0bb830105a6362c27b8a1917fe032414886eb027a172438c86ec89ef0194113816501320bfc176810d064a03c4782844703aa0d2c0be832f02ee0c041698d8b0c4602bc21089d909ee1b7c2e986910b76018c05e44f781e256f20eac22700ca0cbc6c5809905a60bb417f8301064a05943e0810d02fa05dc05d81d50b8a1694234909720de1efc0788f05088e12744b588bb038e03c4782844712fa42ec3f241d5816a188c1978099069602ec11380651b160b4c17682ff06020c940b287c102fa05dc35884f70f5618cc16986df00de0754078877b088e1b9c628477b9432329c14885ff0ef51eae05785830a7a42dca1d92e88ef71c5c9e18a188e2f03c4223952283ab0b4c36f8aef136618f422385fb0522096435c87b10cd215b40ea46df88421b7c35189b48dbf0a4c21085f50c4602bc0788ba10dbe314415f89fd0c721a4c34885b7101e460c24846df8bea0a4ca4544f7865e362c169830106961ac417f834b06020cbc6c5863303aa15e41d088cf08421f2a0eac623015e017c2e1880f09ee0a240ea821489ef1b7c3448ff909ee156a36fc6230d2653542f646b18a2e01bc31185d70bde174c349869108de164c2d285b7257e1244a1d9151018e1ac436f877b084226a438b89d88ef72ffc38b8ac28dbf02bc9de854325d11ac635882910dbd1ac63d587eb063e1ac40e38293051e1fcc07886eb027a17343bd86ec8fe726cc9de89a48fd7269c38b89ca8f9f18f466847ab942e26c438bc63d0dd703c466846b1863e091c30e81c70e421c5a113c065065e362c04c82d305da0bfc180832502ca1f041a58177067e089c35887f70dd61eec84b46eb815e188c2d480630bde204c2d185a5048e0a4437587ab017a16e41d087f30fd61f3c40a47ab8b4616a42d28247017654bc2b6909710461fcc3f588150c7a1f343d584a70cd11bae14885a90b4a164c28b86eb08422a8c5238a1f0c3a071c4d5877f083a1e3c54286111539018e03180aa8dd7181c37547f78fee425a14fc29f053629549de8a208d630cbc6c5809905a60bb417f8301064a05943e08227102616a42d2817d106a425c0b28325048e0cbc0bb809906020bfc1698d8b067e)) (q (ReplayFast.packedGroup 6 0x13e428b8585041613ec314851913fa274c4b183c50d4a17144ff88f689f7277c4e1851709f627944f389d2917f0a3445f49ffaa62433c9bc44fb93d2082c2c289df138616e427d834513fe4ef44e949ff93fe4ef44bf49ff878a4ef44a989010d32433c4c149fd8a322524351896293d3145c4ef81f91386279404189d293cb4ef44efc9c30a2e00c400e835713be16144f2851b0a3a2584488879b27ae06ec1c1851b125624444b18397078a252423281df08863e3a4f2c51706ae214c1e4838293bf270c443851b1091270e2c184f913be145c4ec89c293bf16042c1886513be16e44f284eb035227a428b89e706b60d6484589bd13eb4f0486749e98a2e278c4f3c35701060e1a4f2c51703f221942c080831236247c35286a311da05f448749e39236247c34b892293bf21942c085830a2e277c2e249e18b9a227a4efc891111e21f435183c5110927764e0886889f70d5c7d684fb1f6527661ad8031003a4b344eac60509e5274e48885191235274628e8862939b3f8c1148ed293970e6486d86310c0a16224e4c26d0bb218c24dfc9bf12d9270e44788890a3a21224e0c8510d4a219a4dfc9690d4a23e24dec8ed12361a9448f49b792f625cc34f88fc936b218c0c888cc936725dc4b986a511f926c64a789770d4625ca4d7c97b0d3e25ca4d6c8cb0d4223524d5c97b0d3625da4d4c53f122d269e01f89a58442484a4d1c3af000526863449360882b1054486499d8fa6108448d499b844a15549b749998c1e06ea4cbc09b132b2364400884105b6562c4624991872e00bc40082e719fe24124c7c87905aa21c24c5c62505020a14311912a93130e64273955092fb13049fd496b86ae0e0a49ac90d272e1f4a490c9291266238e1ac8357084210543ea9331124911361f3844c91bb0e5c1ac83ed07e21834a5948419002236416f8904906f022421a959881cf06740d6803281930324073483580c2536203ec07d05aa0b8c530481384f609b4076480f811610c491947f3824e051c96347cd8ac22ed23e0c86525991efe01d94068ef71edc945929e8e57094c06193608e3309c413393588df7101ca9591508dcf088c88e457b89ce38ca0d5c04709ce06ac71981ab0f9a139c3738f4f09ce34e400e80170af6045c69e8f070ef60e82373c4e7035613049148f30835713042bd81ab0f7e1f04022801d002e48a41d0872b0dce045c65f877b1b6d1b9e3e680451b8506ae692801d002e15ec26083a103561efc3bd41ab8e32005c2bd801d0742108c3e081ab0f9a011401a865921ca1cac6f788351be106ae3e680450356007400b857b0b0213041d084370dce43943f9880f0df633123f9c6250c42513c0ac8aa08dcf005c2bd801d0742011401a801509821efc1b08813106e203c373873906f61d1465f8d29284235023e0c04709821efc3e08cdb101d1f060238e290f9a1f0402380350cb238c42128d5e8f970ecca88477b8c92342a3b0c49d1e891c66260857b0f9a1efc38c86250932007400b83a10c8e108c9b084390ec21dec87287ca8ef71f3402280350cb235743958dc28ec31f3400e80170b0e16042bd83a10846126401a877b0f821d843e5477b8f9a007400b857b09820e842118499006a196491491c71e591c6638c8045003a005c00a84e70af60e84373940c8e33210438c81ab09ce15ec2c084c10f7e23743bd84e309ce1fcc28648ddab1e53ba3bdc77b119f074484185ac90831f3402384e710823d3a3f9c017002a15ec3f99336908338cc9a68f308ef7005c2bd8581266e4bc43bd48378e3215ec2c088130b591dee00b857b0ef64cdc3249360906b12748e3482da9ce3caa40ac3e718a9204e312880f803a005c2bd83a10c8e1fde21993608fe71b9c1bb47e5886a4d823e6c7cd0fca1c642c385810f9d1fae1108ed68fcb007400b857b08a51f3e5cd8b9f0d3a2e3a3e6c4e70af61604ac7471989821c643dfc0450df632f238cc6450c4606cc00e801709c6139c2bd85870c164d8438c83a10dce0f5c8c989f3228a2614137867d21b61efc18647cb808a011c2738e670e56365a3e0c045008e139c6ce872b1d091efe0b987b182d61e4a3d5c07b19da358c90a8cca8f1f329453d477f84fa1444869477b802e00541bb83db24651cae2c385810356078c57b47198c4657141d046fb80de025c66c92151a451b9e3138649177d1b7e83e91d503751b761d9842523591b3e5a9822500024192358c6450c0619ea33ac2fd054233d2320c2d705c22f922fac60509d917be4e1841d08422e322e6c8bd0d4a22e22e5c08b00ba516a2e4c61121090a6e14d81e50df64f3a27ec4fd0b9205dc61845c98c122fcc3018c7f0bde0a34171825909fa2cd42e48b2b0a8a31ea2e4c7150eee172456b84fd166a180c63f860917e60a343028c6f0bae064463d852d18ea18749aa81c506ca0c7499880cf18bd17260af84fd93ea13f461885c905622cac139860917e6181c62c860318fe4ae438a87770c0a31bc2eb841318be45441b2935518ea175411c8c7b25922f0a2e4c4fd186227d488385cb0b922b5a2e5c60718b2175c2098c5f0b96107463345cb81b619d22e4c60917e6181c62c860318fe4ae438e86b70522181463780c901ce31ec9de852d165631d40c881d90c3a0c7227ec60718b227d420e817d18cd13de2ab8cf682c713dc63e816318fe) (ReplayFast.packedGroup 6 0x1fac3f792b720320ce42c5854b255247a414f87f50d52253c240894108221bdc49847f592c225a447288d1096e0a3416a85ff13d11fbe4e580f30fd61fbc3fa88670a8e246a3fac69f10d6151c49147ef8732162c15589728fd703cc29b8581135e14dc4e580fd0ada0d6431183390c8a437413c8669016608ba079c0f31396214447e87c38a8e23b2384c58511f91bde30686f68a6f03cc4e585370e111ebe4c1869b12fd1c2607989cb13ba218c2a1885281fb03cc4e5802501fa2144425870910d224f4353886310ba16dc98f86fe8e1303f443180fd0f5d1bfe05581f48b2b18841cc835b0056192c6d6915a869f24044848b2111f90aae352869f130e16144bd40fd81e6272c07e834f113e165415589e08b2b1654460862319f202bc45a45958d3e22d42a288b8869f03f407989cb07321bfc1a785950c42151467c85b1044635b21a7c0250c460d3c67c80ab0442341a2cac35b06ae1c2447e8909015e16dc84d8cf911f216546b7434f8ada0e64311823519f216dc2d78279069e19a2384c7090d3e25cc2c2888e8e1325ec2c28892846b0cec11a46ff81e6272c01287ef055607d405586750d0225fc354869f12ae4c7c4c3468193fa1a9434d931f130519d648289010d2e1a8c484931f11e903f607989cb01fa14de15583039366151c4de42ab873215142a08588847b241404d8841132202dc46241f584461faa0f4c2211d9d03f64e580f301fa07a40fa8737016a497a0fac0fd139603cc0f4801d03ea08f40ac809c847b161411e88b5044202b47604265856240e20fac265072e00940178111015607d411e8ec11ed2088444d882f01e2026c3fa423d868a265a0fac86f10ea263c1108ec083d30e5c012802f042219d41818879111e0994354869f110a224c4fb902b10ea0444055898f2afa3b0464e8e5481fb03cc4e581f103ea27dc07e85bd0f9a02cc37f88fc81fb139c0f7823d03d207c41cb8025005e02f405580fd0d020b2211ec3990062007410682ab27b507d64e581ef09ce03cc018801d03ea08f410682ab8eb606f211ec1f503de07a40f884e70ada0e6411e858b055602cc47e839903e20e5c017870902221bfc2d78537254e54dc0b987c28e130e640f481f1069e16bc37fc3451f66378c9be8ec0869f0d6c1ab85150a6e499c81592a68557009433480bd0156445c8eb8d5b068a265211ec1ef03d207c405785bd017a00941ab80ab222e35846638ce524f635920fac4e7073216242a38545137903ce4e58399072e0d6415582a903ea03cc1a6828104ee0cbc194865721ba16242a3854513c503ce4e582ab03ea0c0c19f8397069e00bc1ab820b05fe0bb408786ff1f163d8441587ef1f2a088c2ae83ad047a226c3fa80f30e1120ae19581c9045e02c45e647ef873216dc2d7852b0b111bfe4e582ab03ea0e6437f85b70b1215044f246ff86920c0c107833f22d625bc37f8e6b193a3b5a37fd38b04461bfa181c3990b1a14f4adb41f585560aa44e58031003a07d41a6830305fa0c04a84888d015e16dc2c08cf9037a35bc6a595b319c91f766918cf88ceb0e642a285410b1507d61cc835b00560094140827706560cbc19683291b5a33e4055867503ea26240f893b7005e0e5c08880bd0fba05c465288dd2b611f760ba87c3994a20720fac277050233e4154827d065e0cac012832d015619d444681f5016a084233ac35b06ae16dc2c2909b1112224c33a886e85570aac43187af8b0a2122334c07b1ac50aae4e5886910c616dc33488670d2e1a8c435885d065e1a4434a931f0c72194423784811056213c42c80cf0f5e0aac20c87c28f5f0cbc1a6817505a61bac3f746699396218c43484fb0ada0e642968539055a21842c7885f096e17dc26a87730f5e19a43ee834c8cd30ab416982ff05da1fbc427863d0cd2112493c885693fb1a94353895293d313543ba86b904b1272e27d8f3092df00940b280aa92bb22f4460869711711f76430802506560cbc196884b10d64de405586758b2a1faa27dc35b06ae145c27d89cb0fba27a42c2888f12ba19d428f891321c2214a33ac9cb13d216042c280af09f6145c1cc835b00620074015835712ba147c33a86230c8a36b467c90a1037a25bc286c5a50a1925be430808303f119d62c08585015e25bc34f869d13fa280c430894b0cea0f149bc85c48ceb0aa4018801d0cea06f4a474a0386b60d5c312851119f227fe138907292df0d6c1ab896f21c221aa4fec35b06ae23e4870885092bb1604057835b06ae2574312850d0a22169467c827104fa25941a6869f11ed27a61ab851706b613ec4e587dd13d227f428685b90b4a0e0c4f149fd86ae25a44b6851f0d4625744898d87129527a63ee89cb09f6145c4f48969137e25b4351817d129527a61ad83570a1a0d6c1ab90e10b4a219c434869710d51f7628b835b06ae1f742888271220d24f6434869b10d51f764e584fb0fba161444447dd8a2e13ec4b687dd12de1a6c83788f88fbb13ec4b689cb0a2e0e643ee88f90526029c2c747dd86b20d5c353894b166a4f5c3ee892d082624f44efc4810809272e28b84fb06b60d5c4b3851104e2272c4ef49e582fa26c24e8c9d112e513ee27d85170732563c4f249e78a36218a4f2c4fb13bf18ac4b949c38c4619148ae44fb9386277c28b84fb2b6e42444e983c913cd13ee4f489df1386))) (q (q (ReplayFast.packedGroup 6 0xd5c12d827f065610349bc852f13dd096e4ff8399006200741a6822f246e340a11bc17d046d08f60be8301046f029c1fd4231890a2612113c35b06ae143207ec0b706ae03f41138237047a096c05a823084b703f411380b7042d08f61ad835701fa089c4ff8511016e08dc4b38171103a00bc1cb8165021602ec05c90751952279c4e8895f0c0a2d0a11bc5c70dde16fa113c0b7111a42d443e40fd816e0e5c017835702e205940be810b01fa0c042348227043a02e405a85c704630e1c48b4227872e20744088825044e1a6441440fd8fe2007404e802f072e042c07e821da1ca38a207ec39706b2119c23480f38c1a0fc205bc9cb01e603f411e825b0b6e08dc05b40f381e603f411e80b706b60d6410e82ed2b6e139484584d4843b08c407980fd047a096c05b821d09ab05f41fdc3fb09aa256c34b895689ab1a74351898687f725fc4c1869912a508764b78397005608749e0423181e60b4c07e823d04b616dc05780b707320e5c1ac82f905d60becadb853b07f608dc4b78231050a05dc86e86390cae521c237814f02fa0d3c48f86a3111d0d3e41c881111be1de43ed4237846607d445e88b90d4605f445540f381fa08f412d85b7016e03cc150834d19ea0cbc4b781f512b903ce05b89ff01fa096c2db80af01e614ec1a783fb046e07d445143fb87320e5c1ac8281065e0ca432b90dc869f096c05b89ff0b6e0fea079c0f303ae14dc12d85b7016e27fc07e823d0b7a0d3c1fdd48d12dd0d3e1ab823303ea22b444b88bd117206443518f8b1f1a3e5475a8059268903f612d85bd0b6e02bc05b80fd01e6075c1cb802b0b0a16041fd93b929f6352c7c68f950aee3e3ca01828b8eb21c44a34423d84b616dc05780b70c420ab411e858519f233d44b781f510dd08f605b82ad01e6075c00e803104b602bc310828b22ba534430482930b6e0e5c017834f069a33d4196832912de04440fa88ad112e08f444d434f84b60a2c05b82930732163c2a185bd0b6e0e5c17f834928e61a440b2817d09260c867fc890e8517096c05b82930732163c1cb832105da029c32b425b816e0e6412d858909ca1aac1454321855a0e641cb89fb1a660d32145c25b13ca02da12dc88d016e4edc05b830113fe03cc0eb858709f615b41ad83570a960c8428a9267065633d46c5828b119a257c0c885ff09b21dd435c825a864303cc0eb8587016e0cbc6c5853712be0bc6466829d83223c2a05bc0fd11fa03cc07e82f112020a7430c854f069e02dc27d856d0b0a160c2db890511ee19d435185f1106223d437f884b2a764ecc47c86510902071425b88d911e2135412383208dff009437f889e85e302dc07e82f10dfb150c47642f181fa23f205bc0b70a9e082c07e80f309f635ac6b48f1519f20bc4462819111ee160c3f589b285e303f427d8d69016e35ac67c89050a9e0e5c017879b05e20c1448088d91002043c3518f7711ea03c40b388308a9f03f443c40b781fa02dc43c43fb806200749f240b7816e0fec108432186421dcc067872487f703f4384890507f602dc07984fb0ada0e64012818f035e23dc2c484d90eea1bf43bb889f0a9e240435195ab11ea01bc1e5935d0179153e1cc870907f606bc2c4879b0a5a153a3bbc4fb031e15b407e83fb035e23dc26c876f0eee0e643848589120a03cc42588f90f3a164c2a78fb10f3617143328901069e3f5435193b3095a23d22a7c0fd07f606bc47b80f309f6063c2b684d911f21dd437e8709073216240eb83570b7a4874480854f053a4b3c037838490970d6c1ab85a7202d1c2607e870887f702dc07981d70062007485680f303ae0e64018801d07f606ec29b85832b1e26ca1fdc211016f03f405b88fc847b0644abe40b781fa03cc11e80b7118908f62c188f70b0a08340c8823d1f0d02de07e8585120a160c47b85f7041a03cc27d8357274202dc480834f11b21a8c123863d11ea212c19d84850cea573463685930b6e23c447c87711f860fec7ed484b91b20e5c01788310222026c4208801105f03c47b4468191da0aac29f89b28b2b14fc48f43fd8b2a0aae29d8539137903f64e580fd07fa26ac15587af0a861a02375c6eb130e1a844ab46eb8d4e1a6c4ad4681923e1a6c49143fd939603f419f839907fa16242cac9a913650ff634189cb01e60d1407e84fb0b6e1a04296853907fa1a9c4b6896303fe487446943fd81fa272c07985b70d02150c1a2833f07fa255c0b3859487fb272c07980fd0b6e1a0429c852d068608e414a84fb0ada0d641ab86eb1156252c4a4953b0c3a07142fb84b70c72194426a88df0ede091c3bb87210d764d5406383fd22a224ea375c0fd139603cc2db86810a860d1419f931f0b2b48740eb853703ae0e5c00e8025005e05cc0bc810b010a165480e83108d030d1411c833f06b60d5c4f090192a764ecc4df86390ca211bc0e287f5105627f435286810902239441f894302e6033c3758820905725fc473895702e6059c0bc8825108642ec3f347f58d4e1aa44bf47ef93fa25fc35489568fd70e641ad858d0b12082c4ea42ab8d3e0aac44940fd8fd60b4c69280fc8fd70d146ad80fc8fbb104449d45959bc607747c345378062007427381ba81fb1f7478d40f38a6e03f431080f32072487413682b119f221342ca884f05aa3c6a07ec0f30a6e03f44e584fb0ada0e641ad835906ae) (ReplayFast.packedGroup 6 0xc8e0b987ee84cb086405b8031003a0c8c132926d054f0d6c302853909d909961328305046e113c05b82a708c21ac437f42a78646086407e80b706b600c400e921d054e06ea191d3bd0d710996132844f0a7a086407e80b706b600c400e9461054f18141fe84ec84cb086422786fd0d71086610c82a704320c1411b844f016e09943528541063f1184184860f215e0a72132c0b7063e113a10cc44f016e099410c831f863e223a10cc2650646130438b844f046e0c143f7845f0c2e03f405b835b06b21a9434f8987211608642ca830e84330864448471784ca0c1411b844f08c21c5c3b1c94f0e4b1aa44b94717860a0994227823708c20a743118463016e0d6c1ac80af0cde0bc4354888f043304c410c42f19252254c20f84110fb64e5c49d429d853a256c34f8952853b1aa4350898284cb0c1411b844f016e0a74230860305e214f4358826521fe2174350886a84cb099443146ff92f61a844a7453d8c4208dc1ad83590cde13d6136903885e30a74301844f046e118419184c1060a02dc17885e51a9219ec18594fa85e3180c310835b06b219bc8ae86b10c9626b40c88f8705aa237c35088e8853b0c8c14e88d3123e0bc4500886885e308dc0c882f11e2a150c4bb42f1872e145c9eb89770d02119214ec323060a1a9c27a82f10a7a0a74465453d816e113c340831f10f913d637f83050d4e4ef442e868110a50c8e1828237089e02dc27a832289e326cc4ee84f112c61a944b044f18a7a13c227ac35b08c213d494c85f192921aa44b044f586b60d6431084f512921a844af85f112c90c8e182832312c61a94353895f12c21bbe4a489110d030d5c2a185f5878a0e0a191c0b709e203f41fe430581fa21e41828237089e02dc1918305089e02dc80a4323826a0852182c44f0062007419185f5060a1a04184830b03790c162278031064600742fa946105a603f447b8305118a17fc37789010dfb1d8c5054305860a21e2377c8f7031e0d6c018801d06ae23140dd936521361c6c47c87730a3212dc26d45f581fa17d448280b71e66198c78d468181fa0c8c4d98681243a1c5a340c031003a4ea22fac323046e113c07e846108c623d447788fd01fa00c400e85f50836240484894ba8beb03f437e841b12010c8e11b844f01fa02dc1ad83230bea1184305867b11ea13b432289090d3a23f429c89008beb03f405b8681120a3ccc331835b1f6213b4302862b12010c8e11b844f01fa02dc1cb835b06460c2c39286810f02171c23283c511d90c8e07e8878846f113c19180fd046e241405b867f061621e211bc0fd016e17d437784f111ee08dc5d146ef816e17d4377878b01fa1ddc27a88f70ef21dd442847798a9223b23bbc0b70bea1bbc3c5865901fa26cc3e180fd0cb227043ba868111ed1dd60c88879060a23122fac0b70f16196407e8031003a17d44d987750f861a04a304775816e196407e89b312021a8c47a88ed078a171a2fac0b70f160d6c39287630bea02dc392878b006200749de94608ec700c400e85390a8a5182392c0fd11f91c5e018801d0d0223b4384c54903750c8e05b823d06451bfe35c88628ddf3e4c3308f8e8d73280448b45bf86b20d5c4ef4323889e0c8c2df80b70cfe0c2c44786a90d3e221444992bb0c1a220420f816f0f8d1aae44788490d3e224c44692b7231916fe1918541089d165605b831e8a831fd40b989568647113c19185410b2a16fc18293a08b7f16542df88d3016e13d44b1829d10d117ee30383ea89eb0d6c27a4595816e0d6c2fd86050b2a13b22fdc031003a48740dd85bf9402247a27ac60509e915064488323889e02dc33f86030cf2192c184830b0b7e15042fd888706120c2c4388309061600c400e86030a8206f4169828d0bfe3ccc446887521ae2124a7d8f8f04ae155c38a857321d61e24191905925bd15061ad84ed09ea1504a0945fb8c0602dc33c8645089e19fc18588928b7f180c05b86790cfe0c2c32286a11125113e07e80b7100216fc2fd8821089e1a9c35088251052180c95d444f8bf620842df80b707321aac412867f0c0619e41628f331e5a3bfc213844f0ec6155c88f46ab8b7e195e05b823c8c33198479645fb8b7e03f440080b70d4a1aa434f882510524aec3068809083e1ef40bc88108b7f03f440085750b7e2084354881108ba202420f81790f7916fe07e88010aea02dc1ad83590c4216fc40886a1103a20a42f8c0af0cde1ac22dfc0fd100215d441e87bd08ba20241cb835906ae53241399151082620322bac39706b2209423586a51042153e30383f081fb05f407e450d8826250207ec17101f90a4634e897281fb0a4405b839706b203f433f80f308cd03f607e89b109f605dc4a78931083a1f8227dc3970c0e572a17ccd230cdd0a4607e888d05a603f417c82ff05da0c04466881d11c225dc2fd816502ee05f441d87e1129e0a4438b44d982fa11a2190c031003a182c4cc425b8656533a11ecf2d046f198479940fd81fa08dc2a1825b047a14b415680b707320e5c0b8816502fa029c05c84930b8616d467a830108d20c82210c1770109096e11e80b7046e085c01880fd0a7200742a29086847b03f411b854310f908de11b888f02ee05f43e38421110908de05b823d0aea08f405b8237015a085a11bc0b7047a08dc33f817d02ca05dc05387b3042602dc2e180fd06b2)) (q (ReplayFast.packedGroup 6 0xaae018801d0a8a14e42de85bb03760aac22487871ea10aae1e58928853b044c22783ed1216112405a8e2e847b044c22783ed053a086411e429d93924874089844f07da0b94353833f2b423c847a7829d062108661ab82aa838f4874089844f07da0b94353833f06ae071c4e482191e423d3c188823d053a0aae1e38382853b188405b835b06b21bac84586051292131c2658f5119fa3c4211ec6a7121e242c4918b350b7e1f4c11bc41312190866ad0844912621a0448541c7a43a044c22783ed05ca071c22489310a86242a0e3c113089e0cfc7908317023a02dc1ab8f391e22479c6e189a701623a7208ec3571e7202dc10589a71d3a02cc03840fd82260e5c1ac82aa81df0fb449940b7816e086408981c7060a08dc2278f3301de18644c340ef816e071c1828237047a26ac1538f330432044c227829d01fa0e5c01783570d36234c4b1828d05c23ca478d93c906221c7415b86e907fa03bc0858143023a268c74b423d8432044c0e38237089e03f405b823d12090b063758909120a1a6447a4237853a0c140e386210432044c07e80b7072e0d6c018801d06b200bc30182370582348c8ae866f0c96043c162809d07e6435c153932e87e71bfc47e42c59e363bfc08a8e28858308dc0e386210432044c1cb835b06b200bc1ab84af0966059ca64810b04da19bc7948f1b1dfe3cac7978115292238a405a8dbc846f071c3018219022602dc1cc867f0cf20b1410e80b9015a08dc24c8f331e56563474b423784320e6408981c70c0602dc33c867f058a087407e80b526ee0d641f9830509fe0b0411b88ee89ff23d437f90d71b7a3c2c0ee885c85830a7435082c0860b0a7407e84ff060a24140e38219022602dc1ad8359089e1e2c188908b0c0e23bc2248f2c89ff071c10c8113016e0e5c3018645138619e426dc26d29910c1605b84db060a3cca26dc2190226071c32b844f872e0d642a7846a860b0864089829d005e03f446982e11e360c4415b898524e244441fe42f392ee1a9c4a7429da43a071a132c29d1df5071e10c811301fa09940e38901120a1a5c351890911ea111480e8219022603f40e38265120a240435188f50d2e242422280b713663ccc3308663072e0bcc41886750b52227c227830508d5113e012935d03d10c1610c811301fa09940e3890512021a5c48480b71e66198c33086a311ea111417988310676121434985d306b20fc2179c8d902260e5c1ac80f11ed23dcc1558310838f02dc07e8265136602bc10c8113072e1fbc17c8623088a0f2c2e1901d05e60c440e3868b0d1a457430a846b09690bce18287ee838f099417c821902261fbc22282f3203a03f44d980b70796170c2d485cd0fea0c449bb81c70ba6173411c89dd054609a20e3c219022603f418889b3016e0f2c2e185a90b4a26fc0e386231e6602bc1cb802522ba1a4c30a846f090a11ac05581e90cc220aa179c219022609943f782f9088a407417982650432044c07e8311089d0bce10c811304ca1fbc17c844505e5113e10c811304ca1fbc17c8445060b059c22786a511ca0c1441f444f91ce0c144214445872e00bc087823102150be63d786a50d3e261a179c113072e0d6410e82ab8f3211aa132c219022602dc1cb802f04ca0be4126860f0556043c4e184450d3e0a74474844f043a0bcc22e87e9083e24e2227c24d0c1e270c089801d013a0c1c182816710891116126860f1386086408980fd016e0074484869d11ea111404e83070cfe241c22e87d1083e23ba222c0fd049a183c4e189090d3a23d4017821902260e5c05b82ab021e0d641ab821d05e6117425787d111de101420988f0863f18341ac83ea85f303f418f88c505f20fb4477841f08221f449cb88f085f303f410c811305f23c6c16d899111b10c7e1ac869f01e60b0618f82c085eb49c44c242c1816e19fc10c811306ae3ca479982c1043a4ddc0568f0b289a3a5a160c0b70cfe08640898397005e043c16082f524e24aa444943fd86ae3ca410e80ad24d23a5a18fc21902260e5c23382f91e360b8416b88d5118612bc4c2430585ae20ba181c83b01e2238217cc35b06b2349417c4265843203f41ad83591202099418288d105c234946918302860b086407e8901016e0d6c1ac824d0556239416b8d25060719bc78d42f38c1e09341ad8359120e349433742ab8c1e192c179867a84cb02dc33f821901fa240413282ab05ea223a155c113072e00bc08788e51dfe03c40b3883e84cb044c1cb829d12a6188c3228725015e45743068467126608de2228f2c843303f405b839706b600c400e8359089e08dc182821904ca0c7c1fe82ab08c2118c14e86230c8a0c0c4a98725015e19bc85284db03790c0e07e844f046e0c1410c8265063e0ff41558461053a191431186a9129e02bc8ae83210a8e243a155c031003a26cc18182ab03750ff605b826501fa0ff41ad84ed0c1626cc18284ff0fdd0ff618f826504320c1411b844f01fa02dc018801d037606f41fe853d13661fbc25985c68a7b1aa41ad835721c2118418585f1129614641a28fb087fb0c7c10c8031003a06f411b844f016e0e5c1fe846108c60c2c26dd2bd042d0ff61ad83570432007418f803103764384132896912c212dc46885ff031e0c1407e80b713661fbc4bf88bf0b8e1c6c1e2877313a6136a18fc0b704ca113c11b8305063e) (q (ReplayFast.packedGroup 6 0x180c4e1424786b21bda122c60d138508c6139828303f507ae49081eb083e10744a941eb8fb607ac3f1422784621f5c11387d4846308c41138417125108c649d841d1249036e1cb835906ae10148a880db0925089e209840f0fb5032e06580c7120908661cd929a824709ec09141eb8836238a0e3c20f19bd070e01f836081a30344152416d8c062d0a063c659018d048e13994b6823f07c40f5408f8746023a07ec081070903bea7d8848819f070c0e288ae818f032c07780cf018e23d447e80fd056623b42a1910681fb23f43e880fd083a23ba07ec0fd11d9031e06780cb01de071c06389090b7e23c40bc88ef08261f42067c17d01de031c1cb835906ae047c13f8277065e0cb419480cf0692256c47488450926182420688d5128e0b74238411f81de0ab41a6816d023e048c07780c70c6e029c49141919e720aac717416d872e04cc234412381de048c0b688850f8e064420e888083230d642fd4123818e03bc091921d0629048e017889305ea048a08fc88d01de0ab41a682ff09f60e5c23482ed018e25ec169816502ee18cc2e995c708de047c46f863d069d047e0178397021e20644708931217e20ea077c0ef0d46031c0658191121223d408f8985090223c420c81790fa1047e07786a30196064447a81670196064407786a311ea05cc065883111b218f44008841057e03c439886e9023e10fc22483ed11dd064607786a302fa0fec4d880a71109058619482a105d60d32077c0c7019624044c1832f01de0a841a682fb104200bc1cb82eb021e23940be816512a611a441f8447217903be46880cb120203bc173819081df032c48088d102fa03bc0b087b90fc506460b8882082c3254c0658901018e260c1cb802f02c205b441f810b104211a42238123217a2392091c32f218d03be0658901018e260c1978397005e1c5487580ef0fc605840b6883f0216208462890c711c903be065890102fa254c1cb817108d2107407740c781961a0c06383fb02461a5c0be890082f7522c15f41238d06031c06584d51209033e1cc839705020ca4ae440c78062007406780c7038e24c490e817b11a61804837947b0a2e048c48f417b818e071c49885f9019e00c400e906f28f6145c48b8123940214cc0dd89770d060e642d6861b0c7623344af886312ce09141478191096e0714091939712820f3c35d87150ede095c33184d68247233414782450c361f849e7829b1e321c5434380e30e41031e0678637123e0a9c34c86ef019e18dc063811d838e242a063c699019e186c1ac8357121e41bc29685451226214c0e2921d118e09141478191023a24348a893970906031c3e98833279e0c9c818411d8d32243c209817b0fa5033e34180cb058223f434088ec81970cfc06586830d360b0417c89ab0d02247a065c0cb130e04743f7833f137a26cc1e28357019e16a44f083830a8e048a067c0cb130e04743f7833f12fe0a6410c8963137a16fc4a289b3078a0d641ab925311ce10441c28383126e01bc29785470f3226fc4ee80cf11a5086619f811d137a04743f7833f13660d5c6c3411d8196047415382f3123e14fc10c411d819604744bb41c786b2153a08ec0cb023a150c48f411d8196261c08e896d0f36247c50088d312c600c400e886903760e3a08ec52d044d03f62a193d6819f146c0e282d509d1032e35380fd038e033c06586eb05e654ec2e990ff0609032e06780fd038e0a7408e82310d02212c49185bf2a76174c31c865127c643fc429890b12221f4c48688db12260a540e285f90196187c1e7824706324cd2118c11d06b60d5c4d5893112be16fc80c85f9122e25044b38a010c3e0f3c4f384b710c648744668245032222fc38a871b0d761dcc32d84d6823b18149f182a7135624c43f085bf0a19033e07e81c7019e0c7414e8323023a26ac3408922823b0e641ab85bf04624c7c08e863907fa0fac84c82a70b5d0ff610c86810a664f521f5c593122e214c4858911121a236c2d285f9079e091c3b8891286472804491811d0ba643fc48b431d8d4e0c72182c3230609033e07e81c70d4e033c18ec6eb05e64ef41f58305860a2524153c2a706390fae17983238a86243a182c4c110ba00c400e879b044e06ec465838f12950a761ac8607053a15d41f540cf81fa0c14067431d90ca14e44ec40cf838e26ac45a883b0b7e250430f80cf063a257c432823910c50c7648b8a0110c6487414a81c3119a064418e430581fa071c340817310090a9e2c182a6853b0d6422f85fa838f1a941918820824708e44ee411d8676408207ec33f06ae071c4d987ef01fa04742fa89bc81fb1a941f6812301fa2342091c2e5051a4efc38e86e907da10fc1f180b721ea048a08ec11305ca1a9405b839708d624cc2248f21047a38bc14e8f11023a223a14ece2f06ae3ce419f89b30d4a02dc14e8f510b7a0aaea538f42853b063c17c833f136602dc2b684d112c213c411c84bd2a76278211ec3571e720074a8493771ea2547c788944d1d39071e0898031003a113c1f6921d038e08f414e853f0a8615244af81bb12622334431819108923c4214ec517243a044c22783ed05ca1a9c19f80b7053a245c29685450a720aac18286610cbe1124464892d10ae24ac14693bf096e0644a4c871a860b00741ab8f391e4238bc7a18dc306225424a8f83a300a60adc7a891a91d39) (ReplayFast.packedGroup 6 0x4ec90d86d30dca1c0400680fa852b0d145b7428f851e474a148c7550ea61c04813903b0012411a147d0270ea64f7a146c0f50ea509ae33284a922ea4c8a006c00d0401099692d92e084af1954167424da7161c1c1de424799824e2a122c3df26c105ee00e856120a616dc04388a102f6344c2808589047b56446bd4237865e4aa210ac663138d07fe108929683d70d1412141d383b22d2a0e6c3a52379064694292fa82f700742b080891af247aa09ec5d7087904868a58345226904760c581bc81fb088c0ee8b0681e71574111844b22fd03c60e5852b210503be045843b22cd036e1ed83dd2466143a067c6112305032e00e925311422612064c9ff27e1031e0788121027a0afa05bc5350c69023e00e81cd03a600ca032c01d23265584349402ba5ce420ca77401d816e0074065801d02fa00ac1cb817108d20fb2015c01d018e24dc12b8177005500c60e485ae80571f9c20e8956803b0074018811d078e0f241cb835906ae0a9414886452b8e019401589c280cb019400e8031023a0f241e382a50c1a05c477e4065803a00c408e83c707920a9418f817703d500c69db8603055a007401883c9023900c600e83f3078e0472015c27b02ca45442484025810607ea00ec031003a04740328025005609941f9829921ae150c15380c9015e1e6c17981bb01de023c2e38cf91e110326127864b019d00ae0b8802506b200ac0798efc805f09d4140834c805704741ab80fd004a019406d4025804a487401783070eb6009408e921d005e0a7c3078065073209c413782a1136e0bcc01585850a5e01c4895826a813b3c7c8858e26805f04740328025005e027486589b6813b1a04449869f111d00be012811d05f2091c865860f0fa223bc8fe841f120100ae1ad82c0804b05cc08e82f906ae05f4012802b0c96562440487f910021ef430082e1051a26e438e86b705f601bc06484130fda120c406402bab120094325863902fa00ac08e9589004a192c31c817d00ca1a0411b809d02ce00ba04ec09d1202231446c87d10be60b6c15f93c51371027617f89d7013a1a7c20f87e8813b2344472860102f500be41f88310d3e2112015c8e1119a23f418289310c020a3412c871521d60afc0b3883a804b00bc012802b015e027468e816706050276057881c805704741ab838502fa019406789b705d60094017811d072e00740158083032216142c0809d011e0c34a0980ef194a351c2bb4191819e0094990806502fa08dc08e89b709320d5c1f38d8703fe02d410a8190846f24e4499869f11dd08561ad83590cde0a548b88d3083ff00c408e8083003a06ec15d8031003a06ec04780ef1e110096032824f019e05f44db802f023a0e5c00e94f303fe0274012821b0662461410a8cf90cee44bc25a4215803a027408e8031216e01c4a9681bd010603bc7498f0f2a2e3892012c24f019e009405580bd01061aac43c41ffa3d2161417985c30a5e4de2017c397005e059c08540cf8c42180c8ae408f931e21d2032c065111a019411b82f50c461914126811d072e02bc2a3853b0a860914a0980ef019e07fc33f89f708ce05c4047898f053a2392047c11306ae3e2478f808f026239120ffc0cf00ca188c322824d023a0bd42a3853b01de504c05782450a860d6c1ac866f21260bc2067c0650c461914126811d05ea151c29d80ef28261964067817309321a0c2228f0f07861d643b386ad067e0cd418640cfa56e01943118645049a047417a85470a7614bc11b8517003a19fc4fb8461013a54b44248871110e21d4037817d019e263c1474065846e0bd428b86230c8a093408e8031003a08542a3852f0a7606ec1908213063a0e5c03286590d06188c322824d015e091416992b7064607fc1ad83590cde0f9c11e41ff919223bc49581ff10ad0c8e4578861047223e2190c031003a188c322824d21f50c76185933885ff0b843fc82d711850b8617082d50ff9085611b8645072e085430186b1138619e418584da842b08dc322811d05fe0204041831d06020c2c152902b064619e419080b504290c8e311835b06b219bc13b93a525510c76322867b0642084a182c64111f908de08e8357046e020c1c242ff823a0bee1ab838485f30d5c07e42378ada0be4aea823685f30be43118645049a03bc2c289b512bd0be63118645049a0bd429b856d0d0619641cc835b00560be467c8dad1e1e0d5c7848f0d21260d141d183bb0eb21d9c35642f980f6354217ac96b02390bce2c285c685d720a4410869f10010a6e112803f24250a46148897a851f0a3c274425782fa032a126c35b06b2093211bc60b1385047648b80af046e0474175829b04ae032a14dc11d0536243a175c8ed121e1a84491429b9236267448783570836242c9fe8414846f0474179823702ee245c057829b138508de179811d121e248c34e93b71235047648b811d10a64ef448d80af018e247c0be88ed0d3e248c4e1860d046d047608e891b018e247c175869f0472248c95b88a285e7031c48f42eb82fa23b211bc90b0822107c49a411d86b20d5c08e80c7123e20f481c87d304e6454411b42c18b0214ec27642ad89ea270a126c24d0557183c2f642278c8a456a06dc0db063e089a152c76311f90a760f58921272e106c3ee429b8c1a180c0f542998c42188c132429586b60d6466d8cd90cdd0a46148894e84af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197e35c86390146197a2e7c0590b9d197e0e98f4503a6468c362865e8ceb27cc2d840a38d720dac2e5808d03a60d942b082f32486502417884af1e3e1aec10886e101463b347b8811523b5028e21581d306ca4c541c186c50cea028c35b46e18052005c2db84e703e206ec90e8d8b21a11aee921856128123c7c17984af068a21dc0b28171069a4594ad4827321ed1ae6058836a8d6f18ac77446aba40607fa33ad3ab12310dae0e98dc123ca074c1b58dc08c4b40e413792a886d7074c33a836b173a3d1a1b5c0530ada164c28b836a850f34c469685ec823f189414382810c42355408f95ac8cf305446fc436ba62a40d490a90f50d8a1b240ec85fd0e8a1b048f6836b262d172e0e98f430b96074c2ff4399888a0e622e5c5cb0b9a1a2c2fc92e303a619e4787468b816a17e22e5c1d30b963a6a2e7c5cf23c11a1e71f813b1cf51a064fb92668cf34f446e0465fa5463c3a2e6c1d31e8e173432f85f9134e19d60e98f2a8cbf197c1b2838303a63cac10681d307da539c5bd465f83a63cac8ff8f0e8bff4d3479545cd8bfe074c74d85cd0162074c5ce8dc081b312ec288808f01b2550a325d40f0c95063621e818d07be00ca32bc30b2951192e650843d0bae13ca323c0810f2519063a586db23a5106e20d93628c7b553c2d7463b8be2464a09ec2f5027a19f231cc1d31d3518de26581e119cd0b9658a8b2905ca288a30fd1ff1cf9186604482f5214219f42ea86030c0a43841c4876c8c0b06ec25d8b3e8c03020c5b645ff83a63d1a2fdc03302a70f7c0624021860e1a4c0a9956d004204222fcc1d31c5917d6136827903f653322f9c31d065a1fda2e6c1d30b9a3a6c05c8e0e8b9b02cc2e645f184fa420c86945cd83a6172e0568e2c8b7f12d40bf45959b76046c6e145758416473a0e9c54703a60e8caa9854f1b7915a63a9902726c5153e98185470a9302c474b4547a94e074a2a2cd95241238c22a0c6771aad14e610594d689af1a243d1428f9c4604ec71841d3a60614e40e987a10ea61d142a0920909ad074e14781d3074614e42a294971cc515160e994751c5114e60e985391b290a3e0e9828f1c5d150e2ab91ae8a83074ca3c8e1289af074c1d1875328f21d1426b8e648a7b006499544498aca112229dc55d287d023e0478d828a7302c470745378162384a29ac2b910e5035ea04812901ad14be26081c28a5b03a4370450f9d8e502477b450da7ba394227fd2d51d0513ee923949489eb02c476a44f1a53e13b63aa84e98d8e1c0458044db807a49da26bd485223513561fb953e89174a8c8ef86c4890700f42548d2688bf027c05e435d886246e21a9c4bf02ce1d420e9c0b526060d4c0e9808706ca02b41ae8e9f015a52446d043a1805a0e8220dc6d90442549206bd071095e051c96380d72abd10668d5903e86bb41c417984af028e035c851435388320d7420d8353024a135220cc0ad0832106e05a835306ba0494911841b1e6651d46e4441b815a4f7420d43c5884a126c8ba92fa86a74c0c245424d80e236820e9c0ad03a6093474841d386ba02b41d181d3077a1d54880875302620d4c1268557138e509432c91111d3d09369ee81d386ba04c405a81d3031e488c0568dc909063cca0e9c0ad016a0e8c0e9845f0d824aba0e9c0b509ae0f141268f0b03a636e2126d3d1049a372a26bcdc927a23c5a1e2c35d016a021c18191d30daa1b043a39179078913569118f50897f04bca84435da6060d7425ec0ad1d2d122e05a87a10eae1b04056845f9d2640fc6d043c59b8a40fc789428d851a4bea1aec35d078a15b41db807108334f7474e435d878a0d742b683b700e24f74748435d878a0d4c21383a30f421d543af873b06ba49d21e2c3c508be122c7a8903d015a3d3c20c92e31ea5122e22f80b51b85117ea3a845e8907074c751445f878a117c05a8dc888bf488c089812f015a02d46db84271b4209ac6dd43c589060f1402983a308be3c42241d475078b02d41e24471a21a3d3a1e2c3c51b85118625183fc83a740f401d8cb923a61ea41b086d5204e17f436087470ea6074c93f445fa0821afc35e86c10e761d143ab924f0f510f161d183c488a7108c15d444fa3fe3772225d22720810d7625283e706b9112621a82ba888f00ec9b44445886a15a415d441b9d2e51d46d044198ef63a720ffc5610b6e0c7497781fe869f022418141ff83fe4c141a743f387e6474a20ac3b7082301c4751440f856e510a0bdc5610b6e4bbc0bd424d874609321fed37526a50fee33b820f2a5204d401a8f5e87eb1c04a5043f38442546436943eb8446495a1e7c01924d50f16a2b8db887773b048cd8ea88743140425f4399a5de0e5e82782ba871f0efc1adc75506b31c049c54357a276024a1a7c6770b11039e2529596803b00740734335803a172a196c01d106d0c8e00e91f08643007466b431f803a114a06cc01d01b1037600e80dc863b00748294307803a48b2182c01d25b50c0e00e88a085ff007491e405b803a016a17dc01d24090be600e912285eb007432342f3803a4a92178c01d20850bae00e909685c300741fa42c1803a406a15dc01d07410ab600e900c8067007401942a789160192152c42d085e4d84a0b429f84164d3a0ffc01d0b6e414c68981fe853b12ec2da400d8442003214cc5cf23a503ee2518ad522660efa006c2b90852) (ReplayFast.packedGroup 6 0x8ee01c8075099607740df81ffa6d23bc20dfcea103223d5203bc0ad000d01d6ab28ce680a30cec9544007800e01dc787400780ee014c79b807701ea148c6cd800727a2385a027d19f23024d4a003c4d500ee148c7308ceb19de03d46cd85032402086c03381ff06f639e41fb81dd233e0f9c0c187410e721d0c82887110e0a1b0c26984c5236a08041c9855f03ba4d4c11d8075000e013c028829706320f4c0df452381ea02f426a80770a4607fe281808900ce07fc18195328bff47bc91945238bfe3d0a27fcb3b0d362cf226dc06723e5135626a80771e55135603b80f509aa39f431b8d9a89ab48647a3807780ee389403b80f5268636e21a7c3a50752377c1a78da288f30db4869939e87230d14251913680ef0e4435c80f5017a01dc07a839101120c0c26d8dc487230e4402993431c550e4603b856d00f603d41c881ff01790e461c8934308f2128c1fe804d1c1d11e607a934307220c74ab28e3303f2108c03383a50ac24bf425187590ea61c4435a874d047e086c23c43918e2e4d0c03b8089060638c203bc0f5072236e41c88f110722389401b84a500ed0e461c884ab1a7d1236246837a872338bc1c8842509360e9436b85230e2e019c97d87530e9a38cc28184d51af50e4629187170dae1ae401c80670e3a4804281821b1af60dec1c8848706390e4601c8e6509fe467c1c8946e8e3b51f473344d589aa0dea38dc3f708e91b5e35c86d725f61d4c3a687590d6a1c44212849b074a03d428b85230e2e07e40f091d100ce158423c46d78e2e148c35c81e10dae3994ab3821b2a3a33da38bc0f501791ae607a8d948a47148c0298f388a471ae438b447988de0224055935d027205340b2847900ca2c5c2da869f0a4506460c892ec8a430104290471780a638aa07ac0b101e9112e75c844b1f3d1bfe3158e7c8d771a0c35d46d7808251f230fc0410c3d1aee10d92668c3f50148e245358a6a3b2a07ac0b501e911c623891ff1de111c61d48470831b063421e83db28fd14d67d68f6f001a3f0207ccffb0eca400207ac0f501f214d495f861f1e1e4afc90c8f468c3f187c72545359e5603d607c92bf0dae03d429a82d328121aec37f8ed32962143a37fc71b1d6a3b4426dc3a509b51aee70e8e111c26386c345c04109964fdc97e453581ea03e436b880f0a6a4d0475a8ec11d524504a7e453581ea03e495f8e1d1c2247fc70940f581f21b5c40792bf01ea14d48ca940907521bfca90868b1ec114d6a04880f0a6a1aec7218e8b0d174bf43a990270d151aeea0483a9077a1d543a9873b204e4eec71c8e4f0d17088490d45359cca391c733849f03be1a2c1e140f581f21b5c40792bf01ea46541d486bb07821d64388822115a903d629a80f50606490c42d821110e65484abe40f587521bfca908f8701ea3d8237fc4db1f2114d67238e671caa38ec0ef86ff1cca0c0c92185348dff0ea409d822124e51bf60a591c88daf03e436b86fd257e1c5c37f934d0e2d1c6e90c8e928e2f3b3c35c8eb48dfb1b5c8ca86d707521bf49ef87078442404207ac11501e91bfe75d92191de11bf626d8f8e8daf03e495f8e291c1e389402086f725a23a1235dce5b221a3912291c4f90a4503e636b86bb0e0e014c37e80f90b6e158466993150d921cf4108852f239d03e637e8ecb1f1600f495186c70eaa03e497e8fc081f315841788f6f044203e4a048fac8dfb385437e8e5e81eb0ea425180f5250d1bf67248041075216dc2b086fd0cee25f42c446fd8ac2395c37e8e710606490c1788e3d0a6b084442d85348dfb3924020849f26461d5439d836109824f8235dc0530dfe014c37e86bb007e014c38b824b1d6d1c5e951803f0d921cf48e295211dbd1aee7658fc30d763e2a383c0530e0e3ef40298e6d269a3f92383c0530e0e1c5c01f8053269a092c76d47179d963e2c2418fbe8e0f385472f8e6f2b2a392237fcf971cda3fa490c8fbc8dfb385472f8e731c921bde1d4910c8ddf127c69346eba10616ca374c273080d1b5e0298f368d77077c64e46b9aab64a8a35bc7550d8e1d4c813870128891a2e3ac865f8e224dea31cc3a507523b72174c2210572046417494b50e6517e601f80f88b9f503c2f88693119d173602f80c100650d76094835c8b97082ca0843a185ea4282051c5b70ac204a421880a3074248aa280c591252e4a0a23bc53901451066218831c814704a421886bb0b11014e02980a324464b8c09885cc87f3046471f40a3814617e2029c0530b950fce280863c823f111486e91ce80a7074c78783f30146047c2fc8561010e0bcc05681d31b563b9c029841887e7047c05180b503a6385c7258ced03fe187c730411f8146074c08f830707e60a642e743f3860e074c7a283af03a602d472583f90942060c8e983f304421b4c36b83930e021da423b820102720adca56411f8ac2028c31c865f010e0bcc0e9811f0b9f38149e88f9e823f18e42e781d3023e3dc232fc1d31c964f446cd463981461a2a225c00d1ec90dae1079398823f01640e98dd108963d92051c1d306ca0dac2e586b90146197c31c8431244204a40a0840b023e1ba435b8ee707f20e0c62e8a0b243a2cd483592388dd3074c14c8f44823f10c40c785610b6e13842738589023e14e435dc6710cd6532c91546398d7218e405189a70d751b8608a8f028d77074c7e585cf1ee1)) (q (ReplayFast.packedGroup 6 0x292c3528a5682433dfc1fc8e78823f39e424e8e7a81eb47bc08540a5835642e417a80290369028e51f8a311465026e0b98c6080eb326464a869f187d00865158a9b154d0056a05923106ed001e00a80531e6e001c0108087246610bc2b093f900ea083c09a867729ae01de03b82d100ee09bc194908d062d01de18a83130542423203ac01501ea370400a8f1f000e00842b093f9010e0c0c03b844b00ee005403a4035844200d203ad3d11d3500860038021010e48cc03a84d300ce073a03ac087246610dc3254021802a3c3c00a8020806b01341d9927f0da20292010cf2b23fe3d1a00ac007010e014c2b0856d00f600841818015006a16dc0bd836b00ea3e6475b8f89013600347b1409b80ea014c00a8007004200d407a8ddb0ada01ec0bd8eb71a9a15842db836b1f1600ec65c83610982028c2c4407581ea00540298dbf00a600540108007006a15b403d817b010e0c0c2b0809b03ba00e42db836b26d20e44761403580a600547868015000e021c010830301ea014c2b08075041e4c74a6b80350982047c6fe93fb1bd9047e2b0820f29ae130498e8035010e0c0c056863901364fec0ff8eca80eb005407a80531b7e014c00a8007010e008418180770c723cf40f0910d04d6014c1c88fac802b001c0438021060648cc26a8007004215849fc8087060603d400a811f041e4c74a6b803509820484056956500ea0e949fd8f61237a3ad2090c34f27f6376208fc56101ea001c010808727f201dc00a8303023e377c6e68dd7001a368a08fc007010e008403b80150606559403a83a502420ef203acf91088e3af200ac0f5002a371c8ff8dbc802b001c01080870ac20c0c03a82d3041e4c74a6b8015098202b408f81e1032207340f0803925021bd43ac92fc839b4f447684191aaae148424c84f9173217241bd411f807215849fc80870606077408f8ed31fb607347bb411fa6d24fec1d2850e80eb01dc03a81e1000e021c01083030c6e047c9e883911da1047e9e88ec080eb001c010807701ea07e42b093f9010e48cc12b813100ea0e340ee8a23161a0b6c16b870c80eb4f44763402180a601d478680070042083c2b6807b010e48cc0c8811f09a9064603a80f51b7201dc03a8f15000e008425f80350321077e339858e804301d402980211e19046632a82ca804315b403d800702320c1c0ef8021039d077e08c807501ea01dc0ef8ddd1bae368c18382e91b99077e03a81df1e21046608c80f500ea36e208cc0070c960462010c0872466019c01084d28233001c03a80f503be558c7d383a5015a046475d41df80ee01d48a58121aaca1d64388823f044204820dfc03b28f9064669b8e9282433accab281ea80eb03d402981911b7e0644003856d00f601d41078121023e03d402980ad037e46fc74c4191832203d46e180f5000e15b403d8075041e048408f8191097e00d46e38dbd09960f4a0c8c56d00f601d40908007041e064408fc561010e0aec21985b725de047a0c8c1911e9e01dc18c8039099612aca0c4191807203d40c881bf03c24da474b803928f906fe01c8ea1260e4da20c8c0f5000e01d40908561010e0aec2198445041e15b403d8067286614c428385ed0ce616342d390e309121ae2090c0f500a604846df80f50242370c07a80070242021c91984d51c0e064497d87590e2202b46e381df0c3e4dec6d341919c16555c6f8412180a6048479c8121000e01d410780530322473c26080ad0c72077404d87bf02323b2a0c8c1210072001c02980ad088606fc0c88eca8243001c043923309aa03d40909581015a118401c84c48243001c043923309aa02b40df95650e263a5a03ac0750242014c07a8dbe824301dc03a805308e201dc03a805302424f44761412183ba0482238d3d11db5110e76e8d371fe909ae31c8edd2aca0466026938081374f4476e407581ea001c238830700ee073c03a809b060e021c9198423088604640ef8120823336c46e9811904d5073e04392330ac248042db81ce88e3001c238864b810e48cc26ac5610b6e140caa5447180ee01d407a809b01ea0e342218e07096a2dfc3328c650b0a3182227c9f7275e0b2a221cdef089e382204dcda51bc61bdc6f44021810e48cc21c843b286648042db850321ba08b494b8d7b0596026c010423b818a570a03ac00700ee01d407a823b0b6e07e4ab283ed071a2c6c2218b290b0a2bca221c0872466192c58f844308e21352325c47d02f22c7420989ba89ff05443468494847708ec03b8007010e48cc07a85610d6a07e41c686d6831b13fc58b407580ee03d40c685b72aca01d426a418d80ee08ec00380872466158435a856100ee08ec0038087246603d40fc864b0b120bd421e83db28fe18f4361818d06e21b5eab28b248d87005435cc38d06ed1ad690081cf8a06134c0e7863c8d17169c29844d38a0635ec1bd864f196908ee11d85b7000e021c91980f500ee134a230cecf1fa607fe026846080eb00e403a84cb03fe00e40ee936902423b1a291c345226d134e2698f31237e3a5a26ac4d50a463b3c0f483a915f9148e8df81211d8113567698fb1075201341a2841a89a710dc01c81bf2b0213169b48ef10d163bba0dfc03907a6132c0df43d3895250620ffd58103fd0c669e88ece852f0a0c203947e8477001c2b08087246610dc03b954d0476559478d81211e59) (ReplayFast.packedGroup 6 0x2fe3a8856125de02dc0b580072aaa02f4392815f0e6e438c11582af017d02de0038561016e19640838113026e05c40b9808b01fe1614183933705ea04043d3801b03ae03e405883ef1ff204f207cc0bd09b6086c088813d09a603e408f911d1b8104f65b38b5f05aa2dba088ca6305e103fe0838137011605cc0ac80b7000e1584088804500c202c409e80ff03da4a5c3ad81bd005a1dd209ec061000e011409b808b010a0e841f68007026e022c2b0853d233a563c920863c82231584977810702b204dc08980b7000e02f426d80670ee608ac39b8111046255ac07f85010032519a07fc08b0ac203fc156411181160e8400395d70ac24bbcaaa853d21e2044418386032a961ae41b692e71ff20d5c1fc4107816e001c131826b0b0a435c1a7804503da1d6c0de802d00520bd48e1810705de05940848ca50da1041e2b080b704d616140038263069e01140f6875b037a00a499b806101060ddc083813d091211f40bf410784d602dc0038263069e07b4030808308e2079c0578307020e16fa1f7cf1f1e460f147628faf232a39621a7c0bd20ea02243af831d02fe053c0a1813c84d7098c05b800707de07b404180b1069e09ac1a6434f80c20ddc1fb8007008a07b43ad81e70ac24bbc0eb8a7b194a022c52c834f020e108c21b817f093211d42919186898b3c9471944759e3e3c8c1d283bf0eb21d4c388874d047e1aec23a43ef816e098c05e814919aa1cdc83a9431028610dc2df435781f20d5c71942f1a8a60aaa131c0b7000e098c2c2801b21420bd4164c017005206e2131c0b7276a02dc131856105e21d6c850827104de191416485b085e3001c1318061008a021405b82a7194a00841f6856103760624058863d06da1e4c24c817d07f20d1426242c9816208ba153c08b0742022c2b0853d2456467417a844f0212073c15383ef0b610aae1e18f1e84c702f405b8561000e555497787730e6e02fe05f8149871a1e3a05fc1432862042421c864904a60aac29e40b7800e05243a880b7026e05c40ac817304c607b4041936b0b4e169405f95b5220e143a131c13702260184131878d220e18bc13785d305961de4183864a84c70fb409b8471000e0664131941723f604444fb95b50a1d098e0458561003a03fe07f93368333022c05795550ac2185c8f79336816f05240308007008a158405b878d05e232940cc80850c3e05f40b282a1069a33d419785b505922a5a0ccc061008a098c0cc80832b720ddc94480328c3f0fb46528779068a299c4c944c5932629a453742f1816e1e34178817d02ca4e7415090ab02c20d342eb92c704fe4c6a24aca7314e21a5c53742f1816e1e343a8814905e205fc36b849d028e3fe2178c56105e212d205bc14900c2001c3bb8ca5016e05f40b284950106433c84e83772512131415695b50146298c53b44c5904e208a24ac0b702fa1ddc65280070ea2158400d90c5014e4cdc837825714ba189c30f8c6b07f10b267fc836d092902de3bb8ca50292001c3a880af00c211c43c081ed0106079c9b583770b4e169494482c902fe131410f833d059e174c05b8903055a2dda164c1670592005403e815114c653c23c0cca5000e01140dd80292466095c3bdc07d0ef33c7c25583c30eaa1b1c0498e268eef052405887770ea11cc625484a31d063bbc8ca8fd2828b1cc46078bdf05be2fc2083c145002902fe04580af00c211c41569233020e02fc19e821e8eef022c00380af00c211c4aaa9233060e0fb47fc91ef096a185c837817f020a0b8c78f8f2307860e943aa8753013a1b1c38090271d82511472a4775a33a04444fb844f0b620b1c1174681933e2a0c2098a8a869f018423880450ac20504087853d043e073c1a7810c821f042c087919d21ce1a023b9c1cf28911dbe5368a2b0472291238bc9f7275e216a0a4c0bd0ea2019c3b787730e2e05223b9c2a102ca33d487141498f1a02f43a8875f000e019c0bf8143029232943b98089003a054c18e4773947e28f43528a348edf02f43a880670e2e02f43a8875f0ec61da60b2868b8d16438a3b1c08902fe053c0a68143194a0b2403e8a6300ca53c23afc0670d164d723a8c5610b111cce53f94e514c91cc653f8a5b05ba293203ec07d1492295c16c8a4a8e4b02f40af944886e70dcc4f7472197262e443528b6e8e3b249c4a8841f0fb11c5e34591d68e272f3c5ab8bd08daf018436b470d859205440a584d5051217b41ff947e8deb3fe40b2849d0daf1694834837a8da32634a6e8a388d871a5c61746b587fe10cc1bd85a5092d192e7fc82e28c6f2a5c313caad155e2aaa30fd2f314a1148678f84ab0939143e7fc849c89ab10d4a3544d3894612a47038e83223a4022265c5a52b9e0dea262d1c9096912362d2848c893b2e94a9a8c9b0d363102238c62728551186a19898a8897110c22582dd186e27b42098c388897273c5f4841317d5110e60089db0826300a1fccf1f1f6245c472d42e385c6530c60d42e387f20b8c16e8c0487f32f8c16c8bec86c32fec65682dd18410d3e163844e866f318c629841f13e10ca61a28c2a8633074411785b0839b073478f40f99cfa03e47e642e9a3622ff416a8c22839b073479142d7ab4a3e147b681171f7504860908f1e806308c401881fa84d733d41979266839f0cec19b85b08063407c01841cd8946346a0c8c07d14aa))) (q (q (ReplayFast.packedGroup 6 0x6a4035813d0e3e27d2035c00704163fe40cd81a9069202c40a9858127820ad44aa89510d2e256200cc349000e011403080b1041615840bb8ff907da05c40b281530b02006438e81a11ace00ca00cc045299a01ac030847101624d6400c83150a5a08bc4c292dc82a7082c2b081530b1908ae25a82a704550ad6919865502150a9e2c08007005a082c0348ff909d60a4c3188883027a1272035c06108e201ac0748084845700b41158006852741ac135c1ed04ba0d2c07582b484cf4d84161821e84c705dc1f68c95190a107c504422b9ff207f61058b8e80d3001c016820b2aaa158403481fd0b16163c05786730cda08ac13183ff086651fc99b81fb059108ae2b080070416163c33686730b1602bcaaa82750bda10cc05f41fd80d2001c016822b2bae07f20e7c1cf0d1a125a131c4610bd909161ff843309224cdc247801f091907f60fe80bc8457483400341fda86617ca0efc4330fc906ce3cd8a0b0035036e01d803f1b2901a6003802d241a01a4003802d04161584aeb80db0b1e19b417e95c70292006a06dc007005a575c034820b2aaa158427581b30cda06ac2c082fd2b8e4bbc01881b50b5a17b4011802901b61ae20d9c007005a01a410592ab0ed202f20a4c2a9014901a625a8068817f158499b831d016f021c05e406980d2001c016820b2aaa1584045923308c210e421d95d723de4d840ef4069800e00b41058561016e162c2c780af0ce619b405f8149246610f42ee83db071a0ddc961806922fa097466a91188293005c01488f30372335495440b7800e00b41058561016e19b40d585810bea4bbc0a4936124660f6c57a8007035612fc05e4153a5520c6205bc007005a082c9558141246613ac0a980b716ee1e6c318830f04de19541684153800e483405e4149a75643420a0c01700521f0447f40ff95222a9c3548a6c817f1e6c31a801a814b335411881fb203e07242da40819ff2346a016c02d016a00b40439233000e15842b680812baa11840528433017d02961c6808101fe1604003802d041a021c9199223024a095c7008171014a1e3498c8a6316fd0296035808101fe16040038561005a083404392332446049412b816b015a38040b884eb021e099c139826f014a08bc8c983730b69043e98c8a630e4103fe0038561005a08340439233244602b4023856d0102575427584610b1a0bd49b083df233a0f5c1ed816b1c021e4c11385b1045e09bc31840b78b5254048c94081805a021c003820d244615849ed858b05ea04040b890a119aa1cdc700838d0102028e5b68b5d05aa2d92040cf1f09562dfa016c007005a011405b84eb2aaa020485580ff0b061604149817101f205dc0be8ca5021e020c0da8029027a48cc12b80a31e3e12ac54b410f800e5554275804501f201841bb80852512066cad740ff8102001c05b84eb1686001c05b802d0102158412d80b101fe32940be817113fe0d34136810f0ac2096c2759555045e0e6433a9232821f0fb4ad3410b80c211c40228a590066091491940ff808a13acaaa80f8810300b40308007008a02dc275955501021e3413394b904e60fb407c8137194a029407ac81f100e107c3dd40a585fe054c9194081805a01840038045016e13acaaa80810b06160407c8137270a02940da80f5005205e4919810b04ae2d62052c045270a555427580f90b0201840cd808326d60ddc2d29289014903d62c08583015e11c400384eb2aaa158415a81b5028200a438686b5017f11149b040a5920600ca040c02d00c211c400380b709d655542b080bf02d62ccc03f808102f2057c035810f2bae006405280e901ea50d46fc871701fd043e02284eb2aaa161c07c8ca5155102fe01680b1000e011405b84eb2aaa07f400383ed00c211c42b0822b2bae06cc08781ed01060b049b5837702920f7405f908925124d8421b82c70219043e003935900c201142b080850032029431e943506da043c65286808457001c02284eb2aaa15842c380f9194a1c5c3bd41fd81f204da0d9c08b0333329440d414980c211c4022808506ee066c06e821e828312d437a817e821723fc09e852081ff192c0e640f980c211c40458a59033100b600380b709d655542b0802d015e11840cc8137194a03e48558293000e555427580af033216042c180bd02fa0594033831d0be655b4265885b0146298c54b40f9816e001c27580f904ce06840d98273017a022403385fb063903e605b802d0b0202f407c875f0ec500b605b80072aaa158497795d709d600b40cc813680330064a25403199aa0aa4018402d800e02dc0fe80bd2bae0524044856125de13acaaa91ef028650c41918141021627dc07f8019005a08ac3c690ab196108ae0da82b1055232c20fec561000e555405b84eb25de15b426087ab033206c40cf80bd0112019c01992890d71066604585fe827b01842d282e106f5047e8c38f1e822314f408441078b0a4a32080c5850742006a07fc44f0ca20b1c0e8908e81a7301c5f782dd189502fe0e781fc802b01ac00a40b7800e02dc05f80f900fe034c2c28b270035034e05b80bf01f201840408377166a05e49b585a50b4e01ac0038471015e05ac0bb815f01d603a41f6833d01a6329412b8a971bf23fe2069c0d30ac2066413385d70df503e605e815f0d1502fe05b80bf00fe001c3a8816b008a0a9c652808114f5) (ReplayFast.packedGroup 6 0x25a054c561000e033c9ed80bd014a06cc3cd820b002a041418e80530152175c2e981430879029615880a4828702f40a1932d0a7a47cc084821b02e6192c09ecfb71cae44746f240a9800e158406793db017a1e6c00a8751063a18d499680a928e2328428991f2815318c41598271000e158406793db017a06cc3cd820b002a041418e862100a614448f785b5015204f40b981451e3904f609b817e820b082c18e8655020a0b2c66a932d2ad9033e00380cf1c02083400a838701a9048e19280f92a6a4dc207ccc6718ca1a5c63140cf802a033c2c1838701bb12d406acff916fd03466748d611ae635d400c8d76819f00542b080bd011217c403288ce817f3fa46ff8ff11fea1efc7e1405b81ba1032021c79b16864c6200ecf1f1cae3ed47918fad003300fca034015800e15b400a80192baa140c6bd86450b6e158486992ef09ce555400e8123036e152c90e8603265a2f042f6401d8b6e1584281823c803300542db8561000e139c2c4401580a615b400c880f002a0074181808900b619dc05f807b008619a46a295d10bf23c7a05fc561003a005403084710032016c3358671000e55542f683ff08560c0c013923f08ba091424893ab02ca434202dc019003a0c0c044856d00b609b413b82790bb201ecae8822f0c623604035c62b116d016e00c8007003a0c0c0148027002a203caaa85612812490c42d84d5085612bc232911124860184238804502d6056437e9165043e034406781ba803b001c00a80450032203c2b6801d04f609dc13c807b00b629646bf8d451a1e57440ab822f274d007600a806108e2001c00c95550ac2007403586710cd636b48a285ed00520184022817102fa119c1ea90cb06ee020c0dd8587036901ae00c801d00d602de0b884d880d7158400c8007085e00540308471085a4d8400e880f0a7227cc05880b5067e05c40be816508da0f8c9eb80930c6e03e403580b70dc21a1c70b40b789562a5c1e182c50eb243d438882410442383a00ec015016e001c00e8029017e011406a85810b0a06f40dc82a30eb5035600c80b7000e00749d580d4827709c431e40d5a1a211740bc892f12e2107c3ef40d1a746119205bc01d000e006400a8561016e16249d58061120616941bd8007275623fc4818c73073a05cc842846a816f001c275801d0c5e02dc2c18974816f001c275862f002a4aac04e808326d61694481409d920616a405b401d800e00540308471016200642b095551b5a4cdc217842d26c2162409e9145017e203c217806108e210b49b0858f04ae4f6c04e80930296185400e95c101a24a2406a813b09321e4a09dc49d08aa0d1424a82c502a61b8437f8e171c7e39ec09d8ad282a70f0c3aa86c7262a110c16f8e330c56313a0a5c61708b211440c882e301f312ac37084a11cf50276217806108e210b49b0825727b610b48838273080e2cd49eb879b01260d1422540939e3e3c8c53182ab074a1d5404e86c71caa0b1404940bf802a01842388007003255542b0820b0a7219dc9cc84eb228a48cc0308133062e11ac0d4908506f6169c05bc877108e08e443640158032005405b830280d3340c921834c805b096c18c4015802a00b4003827704fe03e410680690bae054a034c069017d0056003802d01f2083400c85610a72203c2b6801504da09e4057807b19da27240fd85891e3e3604370814b08b6008200ac007005a03e41068019002a08c40a5842d02a7101c1c693330179052e003820d012d0056003802d01f200642b0820d00d202fc3388589071a052c9188015017a564c1bc414b8bae09cc12f8407265a0dda05fc007041a0064aaa80be81f3001c00c856100d255542c5858f015e36b405bc089016d01a61408068817f451404bc31d017900b600384eb00325554016828104ee451405f402d800e13ac26080192aaa15b403480bf005a4512034c561050a50cc1178c5a805b025c3d54019800e01a4022802d04160064a1b806108e2555407c83ed036609ac0a9814b0d1a05440ae85ed07fe536a0aec5610cda0b0c26a414b808a082ca1b95bf00c211c407482890296100c8e48377010647ea012c0e9004a0fb419b40f9896a03e20a9c2610ce6185a07ccff900d2001c016820b01f2020c5bf410ba676271207cc00700d20064016804507da12d410581b90052006c3cd826100c211c4a1b95550ac2163c919866d0bda0f6c323837680d72b9c572869715c50066003955500d213ac02280f9005a014c2b682930c62006403583490216054c03d80430cd235f46a284a70899054e03084710ac205dc0ef821f266e052c01391c88217082c0308471008a1584a6681df266e0fb40be8165004e48fc4d0849280d7001caaa84eb008a0184238856d00d6042c0a985eb0bca01ec143415383ce018423880b10ac2077c99b802702a619b42c0936107fe073c29684850631054e2b0806108e2077c99b80270352082c9558317061e05bc0ae91c90d6a099a085c20b0ac253340ef9337004e0fb491f93610cda1a24481406b800e082caaa84eb008a0184238856100d606a40f3810b015e160412281df061e4d8433c908b114a100c847410b800e01140308471041601ac0cd85610b1a19b4868810a80d7082c2b094cd03be4cdc868858102810066003802d09d601a41498631045612d400380b10692054c2c0820b0032)) (q (ReplayFast.packedGroup 6 0x79c10f957900be03a420080c101bd0486003801d0ac24bbc0ef82bb20d625d2055c0150716014c00a8007003a02ac04483030ac203e49ed81570242082c183832d19aa46140b14157803a055c05580f902ba0c1c003820b065a0b3c2b093db01120c0c00a805302c704dc78e8ca514b629fc16c8a64827b086c289813d164639cc7e185f91ef90576003801b22fa1e6ca4e85a916ed055e2b080f90b1105560a7946481f3001c00e80ab01120c0c00a8053098217cc6648d611ae6055401d83d28157001c2b080ab27b602f2055c007003a158405e80870576262c0ef409da65a14f40dd808f031218f204cc27d065e0cac37540199fd239cc7f88ff500323f0a03ec04503da066c2e6821e80b7016c7388e6d1cde38541468e3c80b748a4794401d80b602d400e80b100b50076029801500fa001c105815d0ac2007404c805b02fa05c405b93f3085e10b44f9898b26c2027405581430c6e04542558f7a813b0e0c83780f88133014c0038015003a01f410580990932298c05593f3013a055c2508fe682af18e409f41438f360e0c5058b352471034e7388e15001a38f204ec1151e0102662b08053000e005403e80990b12082c0ae8345013a034c2d28383028630b461385191851034e1c181630d8630b204ec01d00b60054003879b01a60b8c4c2809c81a71e6c0bc8383141648e204ec79b04160b8c6218bed05ce18bca7885d302520b3a04cc20b035e160c04c8a63068a034c62589850d32313204cd06b19622614069809880fb007400a800700a615842c784c109c613ac03e831d228a33a43598d6080fb007403e80070ac2163c27584e3016e262c8a2407d8ac2014c00a801d000e163c27584e3255601f45bb8623130a451408682eb03520272091cd0d19d235848ca8d7280fb1584835858e803b016c05a805b0162048c00e807d00b5033e29e80ce81333c7c72b8ec30e0e0aaa03ec053002a001c1058045036603740ae807d02fa05c40ab8161065e02646c591590c0905860b7863682af1e6c5a185d32b3e05bc97a407d80a60054003820b0366057406e834502ae26140b0819d02e606842d2816f00fa068c52f41a1989629b416f8c06833b346c2d28345187a30ec28c8c4082c31e6c25a82e282af014c00a8007041603740d9815d068a058424e8173092a06340ab8e6d1c2a0f0c110939282af046c0ab8fe4831b397c08d8fbe82df3ca408f8639285e38aa0b0c3450c5205840eb81eb0e1e1c443ae87590d5e19941e18fe482c31e6c02281bb097612d40c68c3d0a3630ea0aecfad1e3e395c0abc639285d05165ca8b6f0d362e4a091c01d024315842c7410da63254547d68f1f1cae465476140dd8e62298c7368fe71f7a1d947f240638ac206f486f829c803b001c271801500a6158403180dd041606bc2c1801d01121dfc032401d898200740d98985068a034c0b8816513e605f44fd89ff021a2aa41b0908302421cc489b851d1921034e1a280d2821f01149748085054245ea06ec01507060372082c015070502a61ef85ec80c700541c18015000e014c83580630416160c0d381b3196227fc0154063800e005483584c100a6018c0d480a902fa05ba054c0a9003a2d6c09181730e65018e02980150982001c068805b20d613ac271804500c604140b8816502fa05dc1508161079e4ba48788349146e048472084a301f10416835815c80c701140da8023010a05dc082405b80a600540038063070e06842b0810f0b12029405e805b01120c7431185a500ca10b4a38827d19aa0cecab682fb14fa182499640a59fd239cc7fa94b11f85016e2b0800700c600541c381a1021e14e42c780bd08320c7412b842d0112014c052817102fa05dc23683e302a605143cd81ad033a016c4f740a58ac2001c0318015070e068408785390b1e02f420c831d04ae014c0528123093211540ab81a3028a024a0abc14314f2024c1628e2b22e21b820a1cfe91ce645c47e140a58ac2001c29c8015070e068405e8419063a095c216808900a61e6c052932d0286055c0db91d682af11b41f18156836f18842c48539070e086c289813d28e20b8c17d84fd0d321a8461741a1aad2001a087c007002a018c02980bd09d6138c260831d228a33a466492151ac1018e00a838b00c5033e0848ca4815739c42518e6c812f3fa42548ff080c7043c00380970ac2033c9ed801500a602f40b281a1065e018c105809922b24b9c0d94063865e188c2c885a90156018c154917c8343043c0be809702df3fe407c410f800e025c2b080cf27b60054029816f021e082c0d081a303662c8c2d292e6836739cc7f88ff51f861d947db41a1800e15849ed80bd011206849968cd500c90686003820b130a02f4044801500a6050c0c885a900ca0cec055419198160732087c16f130a188c0038561019e4f6c05e8097002a16442d285a90322043c0d08cd50546018c0b395cd02be27ba0d0d17d164647cc8eb82d7146d043e961935d021d0646a8a825d062605648eb806319aa45f20b7c09702bb12d4091415782a60b940ab90f51ce6078c6cc41579bda078c7e141539cae43d47d6414b9e3e395c79194b11f59050e05e817326ba051410d813c820b12d428740a9862e05cc0914097802a0e2c83780070ac2033c9ed80bd0f3602a404b919319aa08b419d932d0155025e003856127b6) (q (ReplayFast.packedGroup 6 0x7403f8303070621ec2c2891480ff01fc0588015070615b4029801500460074003801900b601fc02280a30b0a03c484885850ac22e1c5b6887b0d521a7c5bf8305171103c62b0801b0372183c4c58029031611241cb40a380fe15b402980150046007400385610146079c078820b0c7a041687081038baa178433e40f18032412a074ce2b043a029e96b90f48147001c2b68053002a008c00e801900fe028c022904b013a007c86883831a310276105856107420272051c56121b6424413785cb044e0c6203fc05b003215b40298015004600740038561070e02f4044807f012e028c2c28449057610cc053823119aa035405f80d98b0a175484d8b81170e14645c140d584ea0a140fd40bf8bda51c428485132ad64b0ca4e40a7870e2c8c8be85132939028e003856d00a60054011801d0032016c03f856125de4b9c3b6823119aa072c870956b0bce17542f0867d04164a5c961949d0b56055204bcfe91bfe39cc04b808f8e5a0f0a03fd0db2122180c2e5832d0cf9016e003807f0ada014c00a8023003a016c04780b500fd023e700820d212202fa03fc56d00a60054011801d00b6424400c856100fe023c044831f014616140589091070e335495480a68147014c00a856d004600740448561063e0352047c07f0ada014c00a8023003a19dc02d808f0b0a028a047c053002a01fc2b68023003a19dc02d808f017903562b0858b000e15b402980150046007433b814b052a03541a286230b4a21dca388dac80ff15b402980150046007402d8019000e01fc1058585034a06cc05180b10c31028e0a580bd068a020c615407f80fe02c42b68053002a008c00e805b212212d405f407f80a6005402d80bd00fe023e0a583450c0101fe2b68053002a008c00e80a3061202f425a856d00a60054011801d000e016c2b081e7008a424403c807f02fe439c02885b511e6023c06c81030575028e25a8007017a011400c81bd031600a42b68053002a008c00e866d0ce6016c848856d00a60054011856113160aec2f683d707b601fc3c9409b8ac206f425d863c80b7014c00380150ada008c00e86590032016c2c2801b0f36026c02395a323f645f404392c1014503561a28b750d3a2de2051d223022602d4098838714fa3fa47fa83c51fe1026e003809b011200642b68053002a008c00e805b0b0a006c3cd85610146040418f80b1017f0e1c5bf8b870d522db2051c0070ada014c00a8023003a161400d879b22fa158429c80b1070e3cf4591851326ba035204dc007003215b402980150046007402d858500361e6c05e8045037212ec051814b01362e5c1a28b710a362bc2051c007002a15b40298023003a016c2c28019017a158429c8383008a06e40c595bf00361e6c8be808514fa05e41f68ff91f864b5c629405b8032001c2b095510032014c00a805b014602c41c392e70149028e02d8019002a001c029904b0416052c04d8345188e312428f8b1881373fa47fa8fc31ce618e4a57405b8ada014c00a8023276a007200cc56d00a60054011801d000e158427184eb0b0200641cc808900b603c42d781c90c79016e003856d00a60054011801d0356161c2b0858109c613ac00c8399005206d43cd88cf0d12016c33e84af21a1016e3cd867721a20e0c1f6848116f9006600a801901e2001c0d4856d00a6008c00e809b0b02161c05a805b015602fc04180a2817f261419885b28147028c0a540a7864a041403a405b80a600542b68023003a16040918007013602d426086770cda02ac05393e700b5029e26080d10e56016e053805a803300541c1801880b7016c715821d007e506479b40198032158400380150ada014c011801d0b0e1604074809b09d602fc1948fb6817f1c6401540198ac200542b68053004600742c080e90136130433b80b5017e09f40158018817f014c00a856d00460074055c5810ac202aa04dc0150ada014c011801d0b02048c04d8cd501e24aa486c85b28137158400380150ada014c011801d0b0203a409180bf0135048e2b0831d0c76233a04dc3870b02026c4c2864525520cec85c827d295a00ac7fa8edf1f6e2b1c7be409b870e02f49118e01064a026c082c6a1185502fe2b080150ada014c011801d0b0203a41c384c10cee02fc015827d015503a686d826f01574aa446740a780ba1d847f2405d8952128c7f7402380f635c200ec105002a001c2b080e9014e0074055858f041602c44ff8307008a008c0cb915921be433c13f85b50a22179c0be867900f208ea011c561002a001c07480a7003a02ac2c7820b0162262c4ff80450842007c011805d0576340c144843302fa454427f40e9814e02c405380ab003a158405a80e91316007c00384eb09c6011400a856101f204861c1842081f3079c07890df09ae16d434680c0814f02ac00e8015000e014c2b0906f07160c1c07c93db0b12163c1059075027a02f418e814f293a10cc0be80a7231504360c581ba818303042f640df875204fa055c105003a001c06f80ab00a600540a1810d123a23ac3528918821b15842c7820b060e4f6c18182bb04ae058a06fc0150706037c05880aa81bf001c055801500a604842c180b501d2037c43281a912061c7c08640df8242160c00380ab01be03a600384eb09c6007400a80530ac20aec22284330246077a06fc045003e34640a040c183da) (ReplayFast.packedGroup 6 0xd041574043824e53a2017cc2b18ee1a7c63d40239ff212d403a40198952128c7e94015800e005427380230b1256141cd934f041a0a7c05e81f10032018405b8345196216246258c4d0d3230fc0b9921d008614f41ae9482804700549a78007041a0a7c017802300c21cd4119817d02e2017402f82231ff22f2a02ec1d300ba0efc5488c970eaa01f40c6402f802a4d3c106829f000e00bc030873504660d1403f805f04462eda02fcfed00be3f4203fc3450466074c02e83bf176e312c3aa81f500fb199436393151cdd018678f81d31f5a395c7dc91611d8500be00a8023a69e083405e80198702018441a804503e2021463880eb1976404a00ac0192ad2008c00c8015005e02dc034c39b085e10b49b0858880c711940ba846a80a70a4494f40238032001c0118cb112ea188c34785e30ba6178417d404385d20682012c3f90c5631245a3823917b1008e011906b028602f2011c007004602f200cc043004a010c00c801500a5017e74089a71dd9014e0be817120de001ca438637023e074c0b040438032005400380532446380405a820d0f06163409285910aca0b3c275838700860642029c00700a61a54ac2868f04de174c327863100b725d415d4053996202f400c906b0285006600c8e01041a3fe45c740438086298c0a2401980a641bc00c4053800e02f40118ff9096a346a018c11910b6022c15d4023a0d6282c3cd804500c206ec83e862f220e0dec2eb86e8802b082c00a802300624e6409985d129c100c6906820b0b22130405e80d10a9e359467889a71a21008e00a920d04161644275800700464e6409994e10f060e7c90893d7070632c41a480bd00fa016a011c0230692082c9068015017a014c10f8007046601142c8819b066a06a42758b430692001ca43859102e20c5416885e3236e05f4018405380460d2c9068015017a0d2402f8045024100c60038aa901d23fe4643854f0e263b941128ffe8047082c003859109d6008c137863119624f2c0b980808047001c34a8cb104161644275862e802b483400a837508e201841c64015841616442759435002a4e6409994e1073e48442b2846907b2008c1a5834902d253d491882d105fe0c52011c31705fe018405e40199ff212d413140159ff212d40fe400780a6005400c80070b6e15b4011803125c6158497780bf00fe3ca2018c031003216dc00384e700c61504034924306060d3400b80291a0502fe0bd86aa815704941a9402b8a2e00aa053c4e70ae902966678018814710cc91f409d874618e204dc71f019502660578576812f571c0164031800e006427084e725c616dc2b68053002a008c2b08031008a07c494780630a721624338866b228a17b40348303245e113c01481bb243a025c04c809b21ea054c71e83450572235a04dc02707c60f8424090d081333ef47658e5f0752088480883c0812f00642b080630b6e01a4921831880d3014c00a8007003200c497180630ac2139c2db81f1251e13842b6802308ee14e429a8069262a1b1c3aa809707823cda04bc6391fce0ecc76c406981a6395a031c053002a001c00c92e300c601a40298015000e0064971807f814e38aa034cfbd1d96397c7d6818d01bd018e00c800709ce00c40f885b700a60054971820b053e36a41849297293e03a451d4031800e006497180bc803b487481c81ef003500660038019003a00960b89222803b15b402980150046007400c816d004a19dc03480890606018c018858501620e1c83a80a5170e2e0428f8af2806300542b6805300460074034802501120c0c031801902da1584058838700620292034c56d00a60054011801d004a19dc00c800700fe0c0c00b802900d20c0c2b68053002a008c00e8587070621ea03fc56d00a60054011801d004a19ac00c95c700fe0e0c00a856d00a6008c00e85850ada014c00a8023003a05b42b0887b170e2e2418f869d16fd01fe2b68053002a008c00e8025003219acae385610059009601280b1000e15b40298015004600740128089013601fc00c816d0ac20e1c04b80310b0a026418e832d01aa08c466a80d9086602fa04dc025016200542b68053004600740128063000e0064044816d0ac20e1c04b8031063a27cc0a480998b0a006c17e8100806300c497340638b02048a012c0190ada014c00a8023003a001c01280bd008a026404e81e70136161405582fd00c6188c05140ab8b0a54c486787a32142018a051c0450ce619b417e8349023a030204ec099008a02742c280f0813b01142b0825b2096362c04e802903750266022856109c613ac2c38581119e01fc9778689005242e417e80f9036901fe2b084e309d616041cc40258ada014c00a8023003a001c00c80bd008a01fc04c81e701361614041817d004a03745bf402580a6001c00a856d0046007400c80bd013205b41a48d2902fa079c1548ff90049026e154809b041654c48ac832f020a16ca04dc56101360bf412d834c813301fc0038053002a15b4011801d003202f4083804502da412c10589ff03662cfc30285110bc2428203fc053002a15b4011801d0032160404c80aa80b705dc087401980fe02b403f80b5000e01fc023801900b6021c181856d00a60054011801d0892488c3d38561041a06f425d818900364244aa8838719aa0abc1178e010b6a0b844f7407f80b615b402980150046))))) (q (q (q (ReplayFast.packedGroup 6 0x32e026804e8193074c72f40c583c64f62061c1d31c55030699993ed21c502fe3db9006816f013436e40aba7a644e2041c3b3000502069ee8ed080fb4b4403cc001255901de73280711c3501562aa8225076a15c436790470f6a1edc92c93910b3607149aa8055064e1df2030c6db0bd100f62ab89c704425174892401980ce1a141d284a30ea601dc2cb874d043613e4871847b06f5005600c8f45003200540568e31000e00647ac93ef26b6458c7ef401980f2018400c803d0d0a005400394932956030c929807d0252507c33b812d0ba20fc430886072a0a0bb46584079803200f4342800700f201f678f8345044602049d980aa80f300f400c807d06a20ec434280070446020c01180790852082c7b2406180c200f400c8015015a39e4730842506a2020a055cc4d13fe088ca468bdc81070ec4079406180c2006203ecf2b007b0054003803d0d2a521c86693b30162053487192cb070a31dc63c86a5185500f600c84a30d0a005464c807d016200f203ec4a300ce4d7410d83c300ef019c25183b10d0a1d643a985970f2a1d3427c917f06f60e4c38d40618aba088c2748d14807b0e1463d401980c2005405683a50946001c79a910b1c6d005600c803d1afe00547cf8007200601dc73d80b501fa381203bc019007a001c8018ee722c23f2a01ec01900ee00f43428223000e01f478f834501024ecc0648c4c81032f74a438bb680fb001c0404077803200f434283b100ee020c03e4085a546418456a40838446008a012c6850049008e2ae8023271501f603e8d0f002a3ae203ec07d22c2392a03ec01522c233b203bc03d07621a1400c856d0cd23b3400a80251f1900f60308019800e15b403d8015003200f403e80b500ee3c8c0418345010a3af46d781dd048644cc94f4085844a33cc6ef8ad506b21c2a041cfdf1f563be47068041279901f601e856d00f60054003807d01063bbc0428ebc8107001c2b6807b002a006401e807d016a4a7c3aa87530e02409c8d2938b1bbd01f67ef8fab2016565477c403d803215b403d801509460e9401e8083016a01dc03e80ab068a0a2c1df40ab9d6603f46d24077826219dc107836b286a16442b28469015601da041c03d0d0a00642b6807b002a001c0418081074a128c1df87550eb21c0438880b7068a51a205bd38b1d65020e34283a5094608940408083077e1d4c81391a5208e000407d902f016a379a041c225074a03ec7d792fb0ea602d481391a51bc5020610780798f062e7a01ec3a5094600642b6807b002a001c01e80b500f23b5c75f8db500820774a0d93fb07c613040e383911d9101e600380b5074a128c03c8081077e1d543ab873b0d820fec97680831bd5020605a83a51bee01343764079874a128c6f0804d0ad20f0a01ec0190ada01ec00a8007007a3bd476b8007074a515c75f403d9e3202d40ff8dca803315b403d8015000e00f403c801900a6386a00cc56d00f6005400c803d000e01e40408ebd01274a8c3668705271502061d38007044a020495195970d9a1c4456a824114c61a9c33b823317b502068b08f9080ff463c98a40799f563a34a908ef8807b00642b6807b002a001c25183a5007a0e3c003856d00f6005400c803d1c4a0e9425184ed077d00f61d284a300f202041d284a3007a39ac020807f1cba020e11080fa80ff19dc099941b27f60f8c26094e2807b00f469340799ca63e5475f803f1a4d00662b6807b002a001c00c807900fe0e9c04180931c36039c7774093a2c23a0c042c35b2805020e72791611d7901fe7d58e8d2016120c77c407980fe00642b6807b002a01e41d284a3071d01fe2b6807b002a006403c835100fe3aec2ae84fa80ff15b403d8015003201e403ec3a5094608941df87590f2a01f203cc3a50946001c03c807f0103565c710407f8082001c03f92d11d1101fe02086ee80f3394cadd8fa8803315b403d8015000e00649ad83bf0eaa1b1c03c8e6525463e4203cc019000e15b403d801500f24d6c1df87590f2a001c0fa807d8aba45fa03cce6b1dae3f642418f9480c3001c7a540258aba08a48d080238f2e167200ec5ef0215005600e920d002a488c003813121aa05c41068e01219a01d43108603241e139c835401d802a008c33b80bd000e433400e8025010601e401782ef02fa05c40b29159288225e413f87cf055a570406283d908cd0096011801d002a19c433b80bd008a001c866802509ce31c42a5838100fa15fc030834500fe27fc865810d0a2901fe03a88fb063d01f638c858b0ac61452012c023003a005433b80bd008a001c866802505de05f40b8816513fe432ca2086df0f9e161c59f809300fa12ac7a3407d9522306416d8bf4804b008c00e8007002a433403a8179000e00548668023003a01d422e84990cee08cc0128345189227ac20f8c3480eb01d403e86a90d4232ba03ec075189a1a74624401d802a19dc05e878d003a07c4848401d8c4202f4022801500fa139c00e81bb0afe00a40c591ea80fb19c43174023804605dc0b2817102fa0054177807d21aa4edc03f915904fe33ec98d407fa1964edc7fc807f019e2a4203fc007219a161c3e7407d800e0054866802302fa082c1a590cb017a36a486d87ce8047001c00a90cd004602f402280150c0601f427381f1003a082cacd878d0cfa06ec3248029057501f69da801480bb) (ReplayFast.packedGroup 6 0x4cc9f5405fa10a0dda02ac1472959011610d9462807b0edc0038dca80630b2c3298030804b3b8c0038ee0801f109c1d3855d004a1b4c3728395001e4d9a012c04d04524c4a00dc13308564444257912d0cdd004e058801b002601f405a8149004a074c01e80bf1cbd00f6022803d257e0152012c0b500363984766811900363b3405a8e610292001c95f81271e65006e05880250026011403e803d010a052400d813301264afc06f838102f24dac292805e812702d4061401b807a006c05a80e7016a024c3a781d31cae39dc1a287850012106a049c0b501ce001c05a854727ba39d2042c0d5004b02c4012405581be0e040bc816b26d6149402f801b870207c402280df02f205ac9b58525016a472c00d82170b0a444402a846c80ff0e94085405f810a170a012d3411d360094009804500fa017c0a480df02f205ac075813f09ce01fc78f8085841619dc64f405f804a02d48b0805e804b00f401292bf0279009674d89a71e6d004e0098025016a38a2012c0b10026009404e80a1010a3ad40498ed6810b004c012807d013a02840fa83a90192034c8088f95077e02142518fb328123f7a064c03d004a004c04e85c30143001c95f8f330aae0474769927d1d6902767958013804a02d40098e25007a02c405a809d019204f41c0874f01b202845a740d9816a38da064c007257e03242868e108193032470e84dd1c3d032637b950f1d1d02767258e170306543c73f80071d020ed48d08b4f0e0613e437990371cfa0e049b54013a682004a02ad07f1069004e058802500fa027402a80c90126060c009803f1dda361409480910442076c36686c5010a1c4438290271e3e09048da8201205250241a1855f0e46400c397921b21f9032675c91611f49015601e80550b81027601f8365000e4afc04e8fa329363e8204ec121200a043c8944025816a00940648025016202740e980bf9d960ea400180d31e66001c7e3409d9d9a3ef42458f8c804b02c404e807d016a036406e80070e9e02fca0481d31c2a392473b80251ce102fe05a80be81bb074c70a8e492a1e39d206cc09d016a385c7258e6d00b2543c1d78e7f000e0414740409d816201f405a80dd025a074c06c81432812027475b80d31f35027604e81d32546565c36684a30e0a4e2c7fb414381b203ae2e1803c81b301f405a80dd025a001c07580d8825b00fc0a1812d000e502402f87350446458401186851dcd050e75c89a51f2d04b601f81211dd626947f5412189a2511c6ac40dd824202d478f812d00be03741118084825b001c01f80910d9a444c3888ad5042a043e1108eea8193032473040f1893e3f7a05fc0e7016a074c0878e7680ab4c543669113017e01547758eed249a3ae202ad3150a2e01547a440bfa62a1b2439e81c3262a1b1481380dd09a23fac05f8eea81d702d4075919501e101f605a80b100fa04b47318ecf028a034c7ec412d825a01f40e981431c26397c1d481451cd605241c0929d0eb21e549b584f92879052609e803c828b04b403e81431c26001c9ee8e68828701f474b814300fa034c79a414380fa3a5c03e80071e660474096407d80fa38bc03e8e9d028601f40a24143828600fc09681d300fa001c95f8edb25f23fca0a1c12d00fa050c0a284f11de905168b08f52828701f40038f510f3e3d3a03ec12d028605140038e0f00fa38da0a2c143025a383c9ee8e34828756ec096c0b502590506a3f9089233904fe003822304423bb209ec5c7000e1712096cf2b1c5a20b487a4129a62a197c36640dd9f2e3ae414d8fa4807b00f400380150162037409480b5095e08cc09681f509562f2a096c4af025a04f42558223179504f69a08e20825b12bc2558221179501fe1a2807e825302d406e803d0162001c09483a7046604f40968e6303ea500c254855d11661d545e5839502e629141f68441178d04b60968e0e827b00f400380b101ba04a409e80d31d9e13a43aa9402827b4d0406e412d80fa38ba094c0b1025a04a476b412d9c6e465479a41299c4256ec77a410f844a0ea40e980b5021e395c6408ad4821f0894a8b40dd81623a6c01e80b5021e38b2050c4f926d500f605a803d0142037489e84f50d6e39a206ec0a1007a38d403891951d4503660e993411f89028601e80a101b212acac6853681b302842a4811d0079028605080711c1e4f7401e40a1a68200f605a8f49007a0364795403d9c5a04a401e8f2b0cb61984169806f262a1b3436291130e221c148138f43026608842ab89a322ae40cc924937b1f06080c1209391098203740eb81c103ca00240c086a5008a06ec37c80a1243a43ac15f8aa681bb1b1481386cd0f2a1c4409640558d8a409c36687950e2234ac697805501b904b66a78d531f4201547d241299c5a3c7c331803c824f268c7de4123a7ba384a090c1d322a650ba08fc3e7190904761d48002821f001c087411981a63f42087c0d31e950436110914e80f301e496a410b8752537a069c225076a157427487a50da6034a083c3110626082c134410584464112080c557074a4bf43aa82650e02004410340f98f2214ea079d4331ac103c60e992b11d6d03ae0e992b11c91039e0e98e1481bf07c466640dd9e8e4afc7a540d980e23a6a036c27b04f201b417c40d5816a38b2069c001208d0346ac68eca819f0adc12a812f062101861a880612349)) (q (ReplayFast.packedGroup 6 0xedc01c403d801200140008e6703c60edc731803d1cca0e9497d849b0ea61d34a2a821b071a030201ec0090002398c0028e6703c6003cab3821b047e155c3859101235d00e6ab38531043613e43214025a322554c04786a72261002600493dd001d002600084bc800b0014029800103a6003c05680091f82128c0684009815a014c0078009004a140c9ee80390002003c24f92fd0eaa1d6488087110ece00f49c780451d8100f62a18ece80730004040800e804b002405680530a2e003c03f803927ba063c00081d3001e3b5c97e87550eb244043808795004900e60008ed119e63f7a004c0ad00a600f401c81dd00ae4da41d2800103ba00e40078d091a0a127c97e83fd0a4644dca2a875500120c6c1a386f1032a064c99e84cf0e2a096202bc00103ba00e49b48ed0801707740054053800a021c029842b0576154c09891110cb2450c0074053801e4f7405680530002003c767914b0eaa44045818ec1025e4dda029c0ad007a077401c93690002077401c800f1d9e155c0c184a5229644dc3aa833f22021bc43808667138e064c96c8ec10cb2033a01ec001001e4f7475a4025a066271c2fb83eb287a061402940058002074c00293431cbd0016000800f000a4d0c091400b83b2014a002c067007a00049a18e6b28da0fdc281800f0ada338404f83b7004a01dc84483a525fa127c3aa87590ea61d5c88087110ece1b040228e550aae45cc4e391af0bee196c7319493026638ec214942321da0404002800b06aa031c0398771102d00960009343007a39ac033946d0a0600940078ce303a603ccab384030436491489e84ab0aae1d543ac91010e021c443b389c7235e081412080450cb2398c15b833f1caa04cc12e831080a71dac9a5403d8002531471440258002074c1db80251cbe3e2c01b8053007a02f2029cd171f8100f689c86c90d82498c10d81dd006e45bca4e4025876e02f400080252686391a012c067013e00f4000800f0ada0edc0ee80531cd651b41fb805721c6559c26d813900ee009471d4057843613da029c00f22721b34388938722721b1c3aa83bd07861a9c89f403d80020e9c01e4019874e00641dc400f83a60004029800f1bd9014e0e9800f1e7e003c06c805303a6003c05680dc80a7003c06c800f03a613c4715400f801e37241db800700ae003c6e580531b41015e056800f1b920edc00380011b2e13c46fb400f810a000402b80791e66011c0438001076e001c911820d097e04c4092809326b6028479a800f0ea6409c8d283ba81433b3c7e98faf001a3dca007d2fb1da23c8c0078f74812700041db800703ea08cc22482cf014202fc7d980931ef102fe00094030ea6409c8d28e9681433ebc7b9809385722d22042c0ad00f30edc05e800100f23cca03dd553223a4d6c10d956680f30edc003800100f239ac01b80910d8e1d5403d935b01e20efa03dc3b7000e00048a580bf1fb101e61d3800122c638a202bc0011e6600047858001076e001c07e8f34807b03f48b18e46804b10a487640238a0646cc8e68406800300049ee8022800300040124023804600041db824c80034c2c01183b700e2074c74c802300f200ec1db80710126000401183b700e200f4958805700f23a9403d85031d3e0e941de87550eb244043888767093e3a4c9c78e95008b198c1a2857304821ab42a9804480f70edc03893431c1d01e602b803d00f212bc215808702625574179846907c6154c32c87a9223e1d0203cc023076e54b202bc023076e01c40df8e9c807b008c20a4001807a0edc01180710002368201ed3dd000200960118dc880030004011803b074e18b41f1929f0eaa44041db807119e610440128057084600f202bc1310ade11aa01ec35125c9009601d83a70c5a33cc83d4001804a008c1db807127de367c65b8cb31b260894aa381d3074e0d4494f92ad25ca190c3ac800100ae1e549fd862d0f6a1334261934b07a21b8a012c3a700460edc67980711c1e00ec93b4023804a074c6df83b7000e00946e5803d00f2008c9c78025048e36e2011c03d00f204c491183a7004a0d44061807b0142008c0428da48143028497e408584460e9c07d40238446469c0118473246901ee061803d00f204c491183b7000e15b403d8085004a3c8c6d78ddf044a2b5438587012341030e056803c81430a446d14079807a02b40128dc3074e01e46d0403d8142009401e40a189e23654012c0c92686028406f83b7000e04c491181d301863e6c0ee856d088e02b401240df876e001c0e980c31ced03766798e9881b3074c1db80071e8103261db80070142037406c80c9026a0fec33b873d22221d5c03f83bc81930edc00380dd01be01fc06c80c3014204c491183bd0eb21d4c3ab8711204e1b0407392ed0191039ea888ebe81bf0364050856d00f60edc0038085810e10ac15d8563089204c42578219225a021206ec0ad01b30edc00380c3268638da064c1dd04860d1474a40a18142030e01d856d06a20e9c94f8d010c5a1d543ac87110f2a1c049c585fd0aba030c1e8839481871c0411193f5287a08fc28d80c2814302841db80071ea5028601d83b7000e0282061c0c30ab20e542ce859b0c7e12dc39440c38c3618742cf40bf89de022422480072a72559a050c24925a9027609891112aba021c19040939d3e0e9475093091d4502161ff925480fb) (ReplayFast.packedGroup 6 0x45c54081800600f4026938f0102031c03f83b30dd90206001938f007a01de82b807680971b74064403d807a000a01ad1130a85008e2ab91248007000c7998003004605bc07d80350b7602da01ac003004603ec01a804b0102268c794408189625522025c0810046000c0b780fb006a12c402595db1e61020601a80fb0962000c01180810106552409a40838046000c0b780fb006a12c4aa4808322721b149698f288107268c6f640818006008c0b780b6809737cc2538080806b008c00180350106012c7ee408381060a647e240b781c63cc2025c9a31f8100d6011800301f600d405b87ad00963ccc95f8dbd01ca1b7479740e5813e3f4c1d981e904a102de05d80e51be63f847ed80b71fa9039605d80e3abb636f2040c6610c56049a01ac023000603ec25980bb2a9202046fa8fdd1fc2078c01b8034810303ec25995490176008c00180812bb6020c7ed4081810637c2011ce29000703ec0408023025a038c001817523123cfa001c0fb0102008c09680e30076024487a910f0d9a1b141f184130e0a1d14993813109624a5403e8f010006043478e40e381c605d4258803b085655241b386bf294a49fa071c03b1776024487a9215221e1b241f183e507d2130426180e501c61074360927f03ae07642a694eb0962490c9f580cd252a01f417b8d3b1e0e085c9128b66825b020401180fb025a04f479f8f572aea04e209ec03b012243d488784130d8a1d14993902707c604c425992951e76457c780412d8102008c07d812d027a05d6a7690f4827b04b401d804d096655247ad813903c6487a09cc7cb1ead04b601d8bbb012243d490a86c50d920f8c26090270d8249fc0eb854d29d612cc94a8f5522be3c1a011c08101f6008c09684b1009a04e409e8e751d0e0f9c8cf8c8f0e723a3c2dd9570827b04e42588bbb1c5638cc2dd95710e72467c7174139807638ac1d792d30d7a1ce41af8641030d04b60118081027238bc096919e827303ec2598081004600ec71583af025a0d7c1f1929523be1af40c3874b0db60a3c92e412d8e7204b481387ca804738d407d81390b760df49a3837d236616ec83c802307aa2054717413981022eec719408182de37240b7817501f604e409e8179269a02020bcd1891b7d04f63cf84b12a92371a09cc13d134e04e209ec79f02f216ec1be87ad20f2012c09e41798106382a0bacd9502df02ec07dc0fb00de117a069c08b01a60c8a070c0e107c6107438e416d8b5a0db499f4169a20a499a0b1c1010ac2042c185858882c304042b0814b0b9e082c955415d8bbe15420abc60b097213ca0aac47f090e1e4a0a9c4e5213204ec319414d84224aaa0a5c8cf0be24aa20a4c37d297d0516080856105760c7c08c8457248204120a1c76f079629ac5218239144904fe5e28239165d035661983cb186902066ce89a31bf501e606480d50102415c03c413d9b861b746e241399e760ecc001413593463efa095cdb32ade035a002c12b271a0014949860d13022d841f84131a69a268c79c412fa2f23d32096c7390e86409c8aa931523a639c2001cf3f000638aa094c0451b95049e64a93b5192d048e0228e36824312b4179837f26da16841e6411d808a030207ed2d71f7d034e21c843b26c24a5a022c0d30172031404f80d3011a0114a3b80fa81a7027c06980fc81df178c07741198736552a021c4390085043e3e68006821741340034105ab06001a080c5b9000d03be2ed80ee81fb011407b8e2928ee365207dc013007103de05d801281e7229c45484170f91035e25681d4808b011406b80b9001d035e0228e2e80af398ca7c836280a712b46d9832103a9011602980450172018401c91a5044a015c36c938f0e222b540754057998601da022c04500ae002200cc0190921015e0298e0f0966365402b80fb06fa4a9c07b40578966015ca0492a706fa035c8d286d31c4e0fd47114057896638d407986831c524e0c0ac805681f738ac2a290ef234903de718868501e701344cd8e348003000441640f180021b82075c0011e3d039e0008e8081bf00046cd40dd80023d1a06cc0011e9103560008ffc81a300047e740cf80023ef2064c0011f91031e0008fca818b000479540c380023d12060c0011e9502fe0008fd0817b00047ff40b580023dc2050c0011e05024e0008f7a811f000479b4087800239b2042c0011fc902060008e0280ff00047c6407b80023e7a03cc0011f3901de0008f0e80e70004730406180023a6a029c0bb00020352022c0450172014a02bc03b234a1b4c39d91bb00c1014e0298e331c1e2ef46ca40538176011600080091e8e000474d8bbd007b000405a8dc0807300046e04025a4a60b343d94019846a123a007c0011e8500260008e2c800b10c4095846880030edc00980011b7a00040e980050012003c72f8fc303c6554c07b911d1de60e94765821b009652747e0400f801e006401b80250002006401c80051da600dc1254039801e006401b80250002006489c86c70eaa001401c92fd1fb500e601e800f0002006401b8005007234847ea403d80020064002803d00f63f8a01ed4c50033002400080192616384a00cc009000a000473381e3001e00f400c80391cca0e941de87570d82515410d84db1c7610a40628264807300141db95670a6216ac27740198012000473580390032399201cc005001e))) (q (q (ReplayFast.packedGroup 6 0x141c13f80bb04de03b466a8277046e01443228659021626140528003087e4bbc0bf8499078e4b9c0348dc7098a013410586731e2a17b4021804f043900ce01e8001000e040405d80a5000610fc1f6856125de00cc95586590c8a4aa402882370c1609fc13b826f21a63354076850702ae17b40d580d300ee1e9c0204077898210fc0bf8499078e29ec10e888b01b60f9c1b182bb0e7e108c9484033807a000400380bb014a000c21f83ed0ac2027c70c8079006601ec09b808b0576019421c807680f7027c0008003087e00f4003810101763864052807900660fb42b0820b281e1a4c13f826f21a603b428384f30bae011a03cc1010ac2571c12d940f00ca082c0374033814a01e410885870202158400392ef2aaa13ac0cf81b100de0aec032803304ee0ce408291ef093232940a140798b0e26141058311281e184c134826f0d2501de13f826f01da011e0b9931a807b00f4001843f00ee43540008047021604042b0800703a2043c05d80a507da027c108822f04fe09bc66a840701da1d6c9968793078e0dda03bc03d0002043c023810b23d219640808561000e16b428381d101760294001843f25de027c10581630ce619b40fc90e7045e09fc13b826f0bda03b4021865709320f1c9738f1500d208740658dc680d310fc1f680f508a601a2023c03d000204042b080070b5a074408780bb014a000c21f92ef013e161c0ab81ab0bea034c03b8137005a011a03bc03d0002000c0808561013e19b403c809700ed01e600081010ac2001c977803d0b5a055c2c380bb035617d4336936103a2043c0528003087e0fb404f8309045e09fc1378cd501da01060da905507b6010203bc1010ac2001c97785ad02ae161c05d81ab0bea034c0e8810f014a011a034c43f0096471c02cc037007e36f2025c3ed29f229d2023c43f07da439c117827f04de03b40bf8499078e29ec10e83e71916315cade844d0af500f6000809f014a00f2020c1730f2500f60808561008d0086141834128bd000e00080070202158400183ed007a0524020802102163ce48fb92a904fe09bc869840b0a5240e45be40218082000c00080070ac2040401e8149017600841f68587009647dc954827f04de497c205903901da0572020c0030002001c2b08101007a052405d80210b121304025805924161b1435e873900823c4498a93531b7900f6010800300020404052803d03f23d3cab1850a80af0fb472694f91b3a078459840419c9a398c02080568043000c00080070202158401081490096474c36a8747025d012e7df80fd21ea39ba010c09f0002000c01e80770202158497780a51e9e01e4010810502e6012c973876d19aa072c95480688097161c85c85e505ea034c65288028043000c04f8001007a01dc0528f4f00f243541f68007020215841c48297009618f41b6807b21aa01fc652802104620abc1e3931a80ff022c17a90a1089e0f1c3c982af02be0442025c101217213ac2f282f501de012a03cc00100060fb404f803d014a01dc33681010ac2082c085814b03564bbc33984e30bea17b4069807f00f204140b3817302fa02044c2802e810327e4782407980f20db4013839d07c101fe08085612b2216b203cc0010416042c00381010ac2027c15d811907b60f7c1b882ff012e01e4186807b878e1ec203cc9852762043a03bc1010ac24bbc95585890416139c27584e30362067c835806f057601dc082817302ce1e3c8f7825323de093c084407780660e22037c08b009704dc0cc4033857600cc3278047805a32c201ec0010176001a019d2ef0576050431e837100660be405440038002001c0808561013e41e40028003007a011c3358211021614a40258d7a808f04040a6403d8ac2001c0808005017641e41c4803d0ce204042b082110216055c279863d0bce0a5a01ec00702021584002814c800700042b08007020202ec83c84b3013e000c0b5803d06fa139c2c4866b08c6116c0239055002e00d43c9840b04fe0a0c3498069845e043a01ec0010202001c001816b017641e425985610712029401e866b08c611e43c9404ba1a61a4a01ec001014a001c080907901760e240018171096623fc08092ab0ac216240d892ef057601a408c837105f1000e00080070ac2040405d90790966027c001866b012e00f42738047002e00a401a90d0808f04042b092ef057647d408c842d08ae09ec4098533263500f604f8001000e158408080030cd6025c05d9079096602941c48101001a43444098144800712cca598589000611b201ad21d0e110036080856125de029400690d100d20aea006c1010ac24bbc1c480a52aaa43446d6400589662e6433b813329661624001c42d2839000600180b901b2000c05c8001007a01dc0624001818a00f40018001000a003c8cf80350e8100169c7809c800300f40268005009600f400180051ff212d403b808301d619fc3318000800b0014001803d009a011c06380b522be1b54360935300fe4e3c00680ea808f000c002803d008e03ac050800d0185011e9c78076800b01bc07580050cc619fc7fc84b500030fb40008c88800b01bc0018005024a084c9b9835c800b000c01e804701860ecc026800502ce103c8d4406f807a0134040806f0097012c063406f800600f404084b51ff2020c037905700f501be026806f0dba01e2041c20907da) (ReplayFast.packedGroup 6 0x86c34885e30ba6178400682fb00e202fc0688dbd0aaa44e401b9125223a1b3432e91130e221e540f9823f00161662008c0b10072001c03a868300ee01d43418007002201c406780bf075a44e436680798f2a14ea008d11b07ee001c03a92532956502407580f1232e1b3436287050e8a0304a13801080ef02f404283ad09d203e203ac00709de0032037c00704ee179434884ef01660032003c0b3000d00be059802e80db4c5415e86c907361cf4297858880d310ac25682bc80cb02b4030c0b9005501769eb93b5019900060008e0e80b7000474f405780023a42028c0011d29013e0008ec8809b0004754404b80023ac2024c0011d31011e0008e92808b000474b404380023a82020c0011d4900f60008ec680670004760402f80023682016c02d0055001e003802d80e20312006c001001900ae0008060804f0004003800c80430004751401d80023a72009c2bb0432123c21a864d05750046a508092801f2e141e38b8e801b0184001c00f001a030400e8013007200dc008855d0446000c04886cd0d921c1439e8205233e0adc3f980c68023028408b8010803b02b4004800f01d6046c008d0f3018900360568008800700dc1d88425240e024400891dc8003000c0068001008a3d741108250800b12cc33b820b19ba04cc2ad94b30ba20a92001c00301720012006c00d0176000a006c00102510016000812280070474000c001000e02e400080070202158404f800309620f3400280a50a6614fc2c4813b207100160008007000612c408083cd060e1584006802102d605c400283ed026e058c2948d7b02aa434415d4005800e04040ac816b09621584179800522ca00742c484630e3a1f7c20e892e803b139c2e48211003900860008003001a001c2588c4502020f342b0802104b605940bb802707da1e4c015850525d6042c2c48301069a4354204402b8002001c258879307ee311408083070ac235ec2d7815504360aec07a954101d1009e09591648043027c0008003001a001c2588c45020202ec1838561004e162401083ed00563294053867300ea4344024802d00da0d041f98398805700040018007020212c407f4027800e040405d84b1079a15842948d7b0b5e434c01083ed005a0d041174021800e12c4080856121a20bca006c00100060c1c00680270082000408080070ac2009c2c4810b001a0fb400184b1079a02ec1c48021060e00ac0bb830102aa329407a92328057000400683ed00061584003810109620f3405d838900421a3404f8307005600b41a0805d01fe087425383e7045e04fc06a402d82fe41a43c9402b8002009c085800d0006001c08080bb09620c1c7a780ff194a082c31581f92ac62d1a013c00d07da000c0008561000e040425883cd01760e24010802702d605c40aa90d12465009e00683ed000600042b08007020212c41e680bb07120084344809f25de009c0bb81550f2648cc1ff836d0e3a16bc31e90df04f2129c42a93612ac5009e00683ed00060004003810109620c1c01380ff043a129c08f4027801a000c0008561000e040425883cd01760e240108689004e42e42c3948107da1a3497790d105760554ae781df06820abcab18b2c804f13040008003000e040405d84b12556386401384a71a35009e00680010006001c08080bb09620c1c7a780ff194a0874105862b0d66015a006c00300021584003810109620f3405d838900421a24977809f05e60014013800d0216162410886712aaa00ac0ac846322ca028c1b685ed04f218f2015c0010ac2001c08082f309620f34010868d013e04ac8b2947f02be08bc11080f2801b00040038003096200340b5815922ca172406685870039003600080070ac2000c1798017003e040425883cd01760e240ea812b0ce2161c8b292ff09e617d40b2800c804312c42d6816d06da0fb43c9815f20d9000e00081010ac2027c0158003004200b43128588805b001c2b081010292054a010c1010ac2043c6bd81d10a4e1624aa2903880070004003802b017615840808149000610fc04f802d004204140be849902e600bc08585890aa2196495481d724be082c019803d0236165481a8f1c807b0fb4a7c8c54806710fc40182bb08461b2c025402f930a001c2b0810102924bbc27384e509be012401780330b0e4aa484f826f29ed00ce4c2805b2326320c13791ef020e3292017c02f0b5614ac3b74021805a26140008007005602ec2b081010292000c21f83ed013e00cc01e81010ac200840b5863d0f264bac925804182c604da01ec09f0002000c015802d02e600ce00385610202052421f83ed0066571c12d85e300ca1014045880b043a0f9c4974033800e02ec2b0810102920fb41e380210c7a4bac2c492a900a209fc1379572805f046486982bb2552208c40f86a50ffd00b600085610202027c0168001020200bc000800702020f1c03a402b800610fc0008007020215840528033007a042c2c48041255209f413790d30a22040c10581f701760e240158f1527a2371a020c0010202001c2b08003087e0294019803d0b12042c04f810f03a255dc081820b21d202ec1c4802b23ee3cf201ec1010ac2058446785f100de0192019c001014a000c21f83ed000e04042b080bb007a00cc2c492a904fe09bc076804102c643540234041800215840808007007a00cc2c492a921a6)) (q (ReplayFast.packedGroup 5 0x1ac407040138256002a008c00b001e003421584af011a004410b813300fa52cc009812b085600648b6805d13dd004e30684af003e10ac0af849100be4ff2008c87b001f002c257842b0576004c2b3800f079a02bc2d19383091e0564008400f801610ac0098017004a048402c800f29661964011400f8016006c0068013004a048402c842b0576154c00b808d022604cc0b88095042e1b34889800f0ae5006e00584af00260094aa4805d001a048402c802907fe10ac15d85670aa6005c04680af0b46006c0088217022605c4890865916ed0096014800b08560aec00985670aa6005c006808d004a014c10b817101760f2402c9125001f2dcc353800e8053002c21582bb0aa6005c8b280bb02b2016401494b2804b12bc099807d002209ec87b4013895e002c006842b00260aec018856b0baa009433d8133025500c62e982f5004900a632c9124804b42140664011885644b400840178006003401040119b660f5492a400d80165024008805500060034012801706061124027804b0d220ae41978036802f00340059409000600c4027801727360f8c87a8032802f12bc08281010052005ca04800b011a05c4868805d243a280429f90c3111500c600580032812004402a800d00620d1401a939b0ff60f8c87a804c806b12bc08281010052005ca04800b011a05c4868887700ba14fc01a82108063012c1a287fb057205c446b4025801a002ca04801100aa000c9c18151004a00f4018804e807b04040b4403180960d143fd82b902b6235a012c00d001650240088055095e10ac0018303009e012c15c8115006e05c4a398a5c8023026c018833327050036a04800b0006164c119800d089200f4008809b004a051c9c1403d8856003415d9409095e44b40018223007a2d445a680990b7a035c5aa805d02e21a8c3538bb8807b15fc034803280230154005842b0006164c119800d0576004415c8115006e05c4a59857f146500de21584af225a00dc5b38b630d4e2da404c8b6a806f01540058449095e10ac00982bb000608cca04808d042215e42be857f079a01a4a1480d706de05641ea938325121a44807827f04de43dcace9279188a2cfc4e68bb08023000c02b400da81210ac001800d04460d1400888b110da2274854806301ae22ec9ff82dd112900461118345113242c444e400d844622c42de805d00d600f2005c0030055001ea609124800702cc003800b087e000a005c0070016003403a8683000e02c4056911b01ce037c03983f70022021c1d6942700f21d22008c075000e0224033940100e21124348400b80ea188c341806f000e02c40a7808900220d9403390e32802) (q (ReplayFast.packedGroup 4 0x4400580130b7a0314032800906a2002c08080130b7a001c00180c101860ec40078001211200340508429240d003e005810101820ec40328009001e023a009c005000e0374002800b0202019400486e701810026002800880170014005800508de0052008c0050059003e01d913921ea1b1436487450d82061a000c4c900010036a4980008017000c0614005816600060008045269a001400e400781ee002a002c045000a0004010800f001a000c005804100b600ac259803f0aaa44e4362835107621c9c2118006801f001400080210056003c02184c7242a02ec005400f805612cc001805b0176552400580ab009100060308000800b00ac05d802b0966000c02d8061000200fc2b6800b000a010c2de8c4500920eac8f3806d0cee014404890f5242a40d436686c507c617f40ec87050e8a4a541b48057294247b2002c0610002002c01581e32432011c002805122721b3438881ea801b02ec01540078aaa001a005c02f0071000e00180450006002c030934d0001002e001801d0006003400080b900150036007800b095e10ac008800d02be05ac24894b32ade4e6a006c00b0792003c257800d129a1f7c20b893e801b002c1e4800f001a023400980d70266085c44540138016003c006808d095e004c099815908c6085c9c1887f0f8a) (ReplayFast.packedGroup 0 0xa0004013802c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31800 : (runProg 6 (evenMask 217) (s31800,get4 s31800 0) p31800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h64 h72 h74 h80 h85 h98 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,Z7808,(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5033,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨(R u57 Z2956 57),Z6853,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4336 u22 22),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1389 91),(R Z5156 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z5789,Z2414,Z2414⟩,⟨(R Z3210 u128 128),Z7014,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z654,Z4544,Z654,Z654⟩,⟨Z1541,Z5334,Z1541,Z1541⟩,⟨Z2621,Z6114,Z2621,Z2621⟩,⟨Z3519,(R (R Z7179 u10 10) u74 74),Z3519,Z3519⟩⟩,⟨⟨Z830,Z4726,Z830,Z830⟩,⟨Z1854,(R (R Z5467 u22 22) u36 36),Z1854,Z1854⟩,⟨Z2790,Z6614,Z2790,Z2790⟩,⟨Z3799,Z7374,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4180,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5075,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2242 44),(R Z5702 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6899,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4382 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1421 91),(R Z5183 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R Z5853 u56 56),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u64 Z3274 64),(R (R Z7049 u10 10) u74 74),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4586 u36 36),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1565 27),(R Z5376 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6178 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3572,(R (R Z7242 u10 10) u74 74),Z3572,Z3572⟩⟩,⟨⟨Z918,Z4918,Z918,Z918⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5506 u22 22),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2833,(R (R Z6731 u10 10) u74 74),Z2833,Z2833⟩,⟨Z3841,Z7542,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5107,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2336,Z5735,Z2336,Z2336⟩,⟨(R u57 Z3118 57),Z6927,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,Z5241,Z1476,Z1476⟩,⟨Z2541,Z5974,Z2541,Z2541⟩,⟨Z3353,(R Z7118 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z751 80),(R Z4636 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u24 Z1608 24),Z5406,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2688,(R (R Z6228 u10 10) u74 74),Z2688,Z2688⟩,⟨Z3639,(R (R Z7263 u10 10) u74 74),Z3639,Z3639⟩⟩,⟨⟨(R u27 Z938 27),Z4949,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5548 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2908 u88 88),(R (R Z6756 u10 10) u74 74),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z4056,(R Z7736 u98 98),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4296,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,Z5136,Z1351,Z1351⟩,⟨Z2371,(R (R Z5770 u36 36) u56 56),Z2371,Z2371⟩,⟨(R u64 Z3172 64),(R Z6993 u98 98),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z565,(R Z4500 u56 56),Z565,Z565⟩,⟨Z1512,Z5293,Z1512,Z1512⟩,⟨Z2571,(R Z6061 u98 98),Z2571,Z2571⟩,⟨Z3437,Z7142,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z809 80),Z4684,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5441 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R Z6536 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3746,(R Z7310 u98 98),Z3746,Z3746⟩⟩,⟨⟨Z1005,Z4995,Z1005,Z1005⟩,⟨Z2112,Z5589,Z2112,Z2112⟩,⟨(R u121 Z2939 121),Z6804,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4108 u56 56),(R Z7763 u98 98),(R Z4108 u56 56),(R Z4108 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4156,Z7833,(R u1 Z10 1)⟩,⟨Z1138,(R Z5038 u56 56),Z1138,Z1138⟩,⟨(R Z2220 u108 108),(R Z5665 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),Z6870,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4352 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),Z5167,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z5800,Z2421,Z2421⟩,⟨Z3251,Z7025,Z3251,Z3251⟩⟩,⟨⟨Z665,Z4552,Z665,Z665⟩,⟨Z1545,Z5347,Z1545,Z1545⟩,⟨Z2633,(R Z6131 u98 98),Z2633,Z2633⟩,⟨Z3545,(R (R Z7204 u10 10) u74 74),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z859 65),Z4904,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5472 u22 22) u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2800 u102 102),Z6682,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3814,Z7513,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1164 21),Z5083,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),(R Z5712 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R (R (R Z6907 u10 10) u74 74) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z334 72),Z4394,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1425 91),(R Z5188 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u64 Z2449 64),(R Z5863 u56 56),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3283 64),(R Z7058 u98 98),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u80 Z701 80),Z4596,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1580 91),(R Z5380 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2676,(R (R Z6200 u10 10) u74 74),Z2676,Z2676⟩,⟨Z3578,(R (R (R Z7248 u10 10) u74 74) u98 98),Z3578,Z3578⟩⟩,⟨⟨Z924,Z4924,Z924,Z924⟩,⟨(R u37 Z1962 37),Z5523,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,Z6739,Z2841,Z2841⟩,⟨Z3868,Z7555,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4256 u22 22),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5115,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,(R Z5747 u56 56),Z2348,Z2348⟩,⟨(R u121 Z3137 121),Z6950,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4436,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),Z5249,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2554,Z5996,Z2554,Z2554⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z755 80),Z4652,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1635 80),(R Z5419 u22 22),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2693,(R Z6362 u98 98),Z2693,Z2693⟩,⟨Z3649,(R (R Z7269 u10 10) u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u91 Z967 91),Z4967,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u72 Z2056 72),Z5567,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2915 57),(R (R Z6761 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z4066,(R Z7742 u98 98),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4308,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1357 u74 74),Z5140,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2379 u102 102),(R Z5774 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3183,(R Z6998 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z596 80),Z4512,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1524 u22 22),Z5300,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2582,Z6068,Z2582,Z2582⟩,⟨Z3456,Z7148,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z813 80),Z4700,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1788 u36 36),(R (R Z5450 u22 22) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2740 101),(R Z6554 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3754,(R Z7343 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z1019,Z5000,Z1019,Z1019⟩,⟨(R u44 Z2131 44),Z5599,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2943 121),Z6835,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z4120,Z7772,Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4164,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5044,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R Z5671 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2980 121),Z6887,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4364 u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z5174 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2430 u103 103),(R Z5843 u56 56),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3259 u128 128),(R (R Z7037 u10 10) u74 74),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z670,(R Z4568 u36 36),Z670,Z670⟩,⟨Z1549,Z5358,Z1549,Z1549⟩,⟨Z2644,Z6140,Z2644,Z2644⟩,⟨Z3550,(R (R Z7209 u10 10) u74 74),Z3550,Z3550⟩⟩,⟨⟨Z898,Z4908,Z898,Z898⟩,⟨(R u37 Z1880 37),(R Z5491 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2805 u102 102),Z6704,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3820,(R Z7526 u98 98),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5089 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),(R Z5716 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u128 128),(R (R Z6912 u10 10) u74 74),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4406 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1429 91),Z5196,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u80 Z2470 80),(R Z5871 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z712 80),(R Z4608 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1590 91),Z5387,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R (R Z6204 u10 10) u74 74),Z2680,Z2680⟩,⟨Z3595,(R (R (R Z7253 u10 10) u74 74) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z928,Z4932,Z928,Z928⟩,⟨(R u37 Z1972 37),(R Z5528 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2856 u103 103),Z6744,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3879,(R Z7693 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4272,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5120,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2356,Z5752,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z6956,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),Z5255,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2560,Z6016,Z2560,Z2560⟩,⟨Z3382,(R Z7132 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z760 80),Z4662,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5427 u22 22) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2699,Z6370,Z2699,Z2699⟩,⟨Z3670,(R (R Z7280 u10 10) u74 74),Z3670,Z3670⟩⟩,⟨⟨(R u91 Z980 91),Z4983,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2070 57),Z5571,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2930 121),Z6771,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4080,(R Z7746 u98 98),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4320 u22 22),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),Z5146,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R Z5779 u36 36) u56 56),Z2389,Z2389⟩,⟨Z3201,Z7004,Z3201,Z3201⟩⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨Z1531,(R Z5316 u22 22),Z1531,Z1531⟩,⟨(R Z2590 u98 98),Z6072,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3489,Z7159,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4710 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1801,(R Z5459 u22 22),Z1801,Z1801⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6570,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3776,(R Z7354 u98 98),Z3776,Z3776⟩⟩,⟨⟨Z1031,(R Z5014 u36 36),Z1031,Z1031⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5615 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6843 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4132 u22 22),Z7783,(R Z4132 u22 22),(R Z4132 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z5054,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2233 44),(R Z5689 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6895,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z285 72),Z4374,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1401 27),Z5178,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R Z5849 u56 56),Z2435,Z2435⟩,⟨(R u64 Z3267 64),(R (R Z7044 u10 10) u74 74),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z681,(R Z4578 u36 36),Z681,Z681⟩,⟨(R u27 Z1554 27),(R Z5369 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2649,Z6158,Z2649,Z2649⟩,⟨Z3566,(R (R Z7213 u10 10) u74 74),Z3566,Z3566⟩⟩,⟨⟨Z911,Z4914,Z911,Z911⟩,⟨(R u101 Z1899 101),(R Z5496 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2828 u56 56),Z6722,(R Z2828 u56 56),(R Z2828 u56 56)⟩,⟨Z3830,Z7534,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1206 24),(R Z5093 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2320 101),Z5730,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,Z6918,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4412,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u21 Z1455 21),Z5228,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),Z5958,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,Z7087,Z3339,Z3339⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u91 Z1597 91),Z5400,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2684,(R (R Z6218 u10 10) u74 74),Z2684,Z2684⟩,⟨Z3632,(R (R Z7259 u10 10) u74 74),Z3632,Z3632⟩⟩,⟨⟨Z932,Z4940,Z932,Z932⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5539,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2888,(R (R Z6750 u10 10) u74 74),Z2888,Z2888⟩,⟨Z3892,Z7703,Z3892,Z3892⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4284,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u10 10),Z5127,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2362,(R Z5760 u36 36),Z2362,Z2362⟩,⟨Z3158,Z6986,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z555 91),Z4472,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,Z5278,Z1504,Z1504⟩,⟨Z2564,(R (R Z6034 u10 10) u74 74),Z2564,Z2564⟩,⟨Z3388,Z7137,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4670,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5431 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),Z6394,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3694,(R (R Z7285 u10 10) u74 74),Z3694,Z3694⟩⟩,⟨⟨(R u24 Z995 24),Z4989,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u121 Z2100 121),(R Z5581 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R Z6796 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4094,(R Z7757 u98 98),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4328 u22 22),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1384 91),(R Z5151 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R (R Z5784 u36 36) u56 56),Z2406,Z2406⟩,⟨(R Z3205 u128 128),Z7010,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1537,Z5327,Z1537,Z1537⟩,⟨Z2594,Z6090,Z2594,Z2594⟩,⟨Z3508,Z7165,Z3508,Z3508⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4718 u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1814 u103 103),(R Z5463 u22 22),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2783,Z6586,Z2783,Z2783⟩,⟨Z3786,(R Z7360 u98 98),Z3786,Z3786⟩⟩,⟨⟨(R Z1038 u88 88),Z5022,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2175 44),Z5644,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),Z6848,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z4140,Z7803,Z4140,Z4140⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u36 36),Z7810,(R u1 Z6 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5034,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2214,Z5655,Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z6857,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4342 u22 22),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1390 91),(R Z5161 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z5793,Z2415,Z2415⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩,⟨⟨Z657,Z4546,Z657,Z657⟩,⟨Z1542,Z5335,Z1542,Z1542⟩,⟨Z2626,Z6126,Z2626,Z2626⟩,⟨Z3521,(R (R Z7180 u10 10) u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4728,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5468 u22 22) u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2792,Z6618,Z2792,Z2792⟩,⟨Z3810,Z7383,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4182,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5078 u36 36),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2276,(R Z5703 u56 56),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6901 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4384 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z5184,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u64 Z2443 64),Z5854,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3276 64),(R (R Z7050 u10 10) u74 74),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4588 u36 36),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u27 Z1566 27),(R Z5377 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R (R Z6194 u10 10) u74 74) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3574,(R (R Z7243 u10 10) u74 74),Z3574,Z3574⟩⟩,⟨⟨Z920,Z4919,Z920,Z920⟩,⟨(R u37 Z1959 37),(R Z5507 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2834,Z6734,Z2834,Z2834⟩,⟨Z3854,Z7543,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5108,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2341,Z5736,Z2341,Z2341⟩,⟨(R u57 Z3124 57),Z6928,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1477,Z5244,Z1477,Z1477⟩,⟨Z2547,Z5986,Z2547,Z2547⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z752 80),Z4640,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u64 (R u24 Z1615 24) 64),(R Z5408 u56 56),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨Z2690,Z6251,Z2690,Z2690⟩,⟨Z3641,(R (R Z7266 u10 10) u74 74),Z3641,Z3641⟩⟩,⟨⟨(R u27 Z941 27),(R Z4957 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5550 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6758 u10 10) u74 74),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z4060,(R Z7737 u98 98),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4300 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1354 u74 74),Z5137,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2374,(R Z5771 u36 36),Z2374,Z2374⟩,⟨(R u64 Z3173 64),(R Z6995 u98 98),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4502,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1513,Z5295,Z1513,Z1513⟩,⟨Z2574,(R Z6062 u98 98),Z2574,Z2574⟩,⟨Z3441,Z7143,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z810 80),Z4688,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1737 u38 38),(R Z5443 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),(R Z6538 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3747,Z7311,Z3747,Z3747⟩⟩,⟨⟨(R u24 Z1008 24),Z4996,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2117,Z5591,Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R Z6829 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z4112,(R Z7764 u98 98),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4158,Z7835,(R u1 Z11 1)⟩,⟨Z1139,Z5039,Z1139,Z1139⟩,⟨(R Z2221 u108 108),(R (R Z5668 u36 36) u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z6874,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4354 u22 22) u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,(R Z5168 u56 56),Z1394,Z1394⟩,⟨Z2424,(R Z5811 u56 56),Z2424,Z2424⟩,⟨Z3252,Z7027,Z3252,Z3252⟩⟩,⟨⟨Z666,(R Z4556 u36 36),Z666,Z666⟩,⟨Z1546,Z5349,Z1546,Z1546⟩,⟨Z2639,Z6134,Z2639,Z2639⟩,⟨Z3546,(R (R (R Z7205 u10 10) u74 74) u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z866 65),Z4905,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1869 u108 108),(R Z5474 u22 22),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2802 u102 102),Z6690,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3816,(R Z7522 u98 98),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4192,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R Z5084 u56 56),Z1193,Z1193⟩,⟨(R u101 Z2304 101),(R (R Z5713 u36 36) u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R (R Z6908 u10 10) u74 74),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4396,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5866,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R Z3286 u56 56) 64),Z7059,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨Z706,Z4600,Z706,Z706⟩,⟨(R u91 Z1584 91),(R Z5381 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,(R (R Z6201 u10 10) u74 74),Z2677,Z2677⟩,⟨Z3579,(R (R (R Z7249 u10 10) u74 74) u98 98),Z3579,Z3579⟩⟩,⟨⟨Z925,Z4925,Z925,Z925⟩,⟨(R u37 Z1969 37),Z5525,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z6740,Z2850,Z2850⟩,⟨Z3873,Z7559,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,Z4260,Z88,Z88⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5116,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),(R Z5748 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z6951,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4444,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z5251,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2557,Z5998,Z2557,Z2557⟩,⟨Z3376,(R Z7128 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z757 80),Z4656,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),(R (R Z5421 u22 22) u36 36),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2695,(R Z6364 u98 98),Z2695,Z2695⟩,⟨Z3651,(R (R Z7270 u10 10) u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u91 Z971 91),Z4977,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u72 Z2057 72),(R Z5568 u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2916 57),(R (R Z6762 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4070,(R Z7743 u98 98),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1377 27),Z5141,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R (R Z5775 u36 36) u56 56),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3192,(R Z6999 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z608 80),(R Z4514 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1527,Z5304,Z1527,Z1527⟩,⟨Z2585,Z6069,Z2585,Z2585⟩,⟨Z3460,Z7149,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4702,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1789 u36 36),(R Z5452 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2748 u85 85),(R Z6556 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3756,Z7347,Z3756,Z3756⟩⟩,⟨⟨Z1025,(R Z5008 u56 56),Z1025,Z1025⟩,⟨(R (R Z2164 u98 98) u108 108),Z5600,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z6837,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z4122,Z7773,Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4168,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5045,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),Z5675,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2981 121),(R Z6891 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4368 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1398 27),Z5175,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2432 u103 103),Z5844,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3260 u128 128),(R (R Z7039 u10 10) u74 74),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z671,(R Z4572 u36 36),Z671,Z671⟩,⟨Z1550,Z5360,Z1550,Z1550⟩,⟨Z2645,Z6146,Z2645,Z2645⟩,⟨Z3551,(R (R Z7210 u10 10) u74 74),Z3551,Z3551⟩⟩,⟨⟨(R Z904 u22 22),Z4910,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1885 37),(R Z5492 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,Z6713,Z2806,Z2806⟩,⟨Z3823,(R Z7528 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4216 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5090 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z5718,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6913 u10 10) u74 74),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4407 u56 56),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1430 91),Z5201,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2476 80),Z5953,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3322,Z7084,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z713 80),Z4612,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1591 91),Z5390,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2681,(R (R Z6210 u10 10) u74 74),Z2681,Z2681⟩,⟨Z3598,(R (R (R Z7254 u10 10) u74 74) u98 98),Z3598,Z3598⟩⟩,⟨⟨Z929,Z4934,Z929,Z929⟩,⟨(R u37 Z1973 37),Z5529,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2857 u103 103),Z6745,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3881,(R Z7695 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4276 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5122,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2358,(R Z5754 u36 36),Z2358,Z2358⟩,⟨(R u121 Z3149 121),Z6957,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4464,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,Z5265,Z1500,Z1500⟩,⟨Z2561,Z6018,Z2561,Z2561⟩,⟨Z3384,(R Z7133 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z764,Z4664,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5428 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z6371,Z2700,Z2700⟩,⟨Z3689,(R (R Z7281 u10 10) u74 74),Z3689,Z3689⟩⟩,⟨⟨(R u91 Z982 91),Z4985,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2086,Z5572,Z2086,Z2086⟩,⟨(R u121 Z2931 121),Z6775,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4084 u36 36),(R Z7754 u98 98),(R Z4084 u36 36),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4322 u22 22),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),Z5147,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,(R Z5780 u36 36),Z2398,Z2398⟩,⟨Z3202,Z7005,Z3202,Z3202⟩⟩,⟨⟨Z628,Z4526,Z628,Z628⟩,⟨Z1533,(R (R Z5317 u22 22) u36 36),Z1533,Z1533⟩,⟨(R Z2591 u98 98),Z6082,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3491,Z7160,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4712 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1811,(R (R Z5460 u22 22) u56 56),Z1811,Z1811⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6572,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3780,(R Z7356 u98 98),Z3780,Z3780⟩⟩,⟨⟨Z1035,(R Z5018 u36 36),Z1035,Z1035⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5616 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2949 57),(R Z6844 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z4134,Z7784,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4174 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R u44 Z2235 44),Z5691,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6896,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z287 72),Z4376,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1402 27),(R Z5179 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨(R u64 Z3268 64),(R (R Z7045 u10 10) u74 74),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z691,(R Z4580 u36 36),Z691,Z691⟩,⟨(R u27 Z1558 27),(R Z5373 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2651,Z6162,Z2651,Z2651⟩,⟨Z3568,(R (R (R Z7238 u10 10) u74 74) u98 98),Z3568,Z3568⟩⟩,⟨⟨Z913,Z4915,Z913,Z913⟩,⟨(R u101 Z1901 101),(R (R Z5503 u22 22) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2829 u56 56),Z6723,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3833,Z7537,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z5098 u22 22) u56 56),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2322 101),Z5732,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R Z6922 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4414,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u21 Z1461 21),Z5235,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2529 121),(R (R Z5961 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3341,Z7089,Z3341,Z3341⟩⟩,⟨⟨Z739,Z4624,Z739,Z739⟩,⟨(R u91 Z1598 91),Z5401,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2685,(R (R Z6219 u10 10) u74 74),Z2685,Z2685⟩,⟨Z3633,(R (R Z7260 u10 10) u74 74),Z3633,Z3633⟩⟩,⟨⟨Z933,(R Z4942 u36 36),Z933,Z933⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5544 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2891,(R (R Z6753 u10 10) u74 74),Z2891,Z2891⟩,⟨Z4050,Z7719,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4286,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1331 u10 10),(R Z5128 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2365,(R Z5761 u36 36),Z2365,Z2365⟩,⟨(R u64 Z3160 64),Z6988,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4476 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1506,Z5285,Z1506,Z1506⟩,⟨Z2565,(R (R Z6036 u10 10) u74 74),Z2565,Z2565⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z806 80),Z4672,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5432 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),(R Z6496 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3696,(R (R Z7287 u10 10) u74 74),Z3696,Z3696⟩⟩,⟨⟨(R u24 Z1000 24),Z4991,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u121 Z2102 121),(R Z5582 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z6797,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4096,(R Z7759 u98 98),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4330 u22 22) u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1385 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R (R Z5785 u36 36) u56 56),Z2407,Z2407⟩,⟨(R Z3206 u128 128),Z7011,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4538 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1538,Z5328,Z1538,Z1538⟩,⟨Z2600,Z6094,Z2600,Z2600⟩,⟨Z3512,Z7167,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z822 80),(R Z4720 u56 56),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1817 u103 103),(R (R Z5464 u22 22) u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2784,Z6590,Z2784,Z2784⟩,⟨Z3787,Z7362,Z3787,Z3787⟩⟩,⟨⟨(R Z1040 u88 88),Z5026,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2181,(R Z5647 u56 56),Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z6850,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z4142,Z7804,Z4142,Z4142⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u36 36),Z7812,(R u1 Z7 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5036,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2217 u108 108),Z5656,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z6858,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z191,(R Z4344 u22 22),Z191,Z191⟩,⟨(R u91 Z1391 91),Z5162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z5798 u56 56),Z2418,Z2418⟩,⟨(R u64 Z3219 64),Z7023,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z660,Z4548,Z660,Z660⟩,⟨Z1543,Z5337,Z1543,Z1543⟩,⟨Z2627,(R Z6129 u98 98),Z2627,Z2627⟩,⟨Z3524,(R (R Z7182 u10 10) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4730,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R Z5469 u22 22) u36 36) u56 56),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2794,Z6623,Z2794,Z2794⟩,⟨Z3811,Z7384,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1158 24),Z5081,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2278 37),Z5705,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6903 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4386,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z5185,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2446 44),(R Z5857 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3277 64),(R (R Z7051 u10 10) u74 74),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u80 Z699 80),Z4592,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u27 Z1570 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2674,(R (R (R Z6196 u10 10) u74 74) u98 98),Z2674,Z2674⟩,⟨Z3575,(R (R Z7244 u10 10) u74 74),Z3575,Z3575⟩⟩,⟨⟨Z921,Z4921,Z921,Z921⟩,⟨(R u37 Z1960 37),(R Z5508 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2837,Z6737,Z2837,Z2837⟩,⟨Z3861,Z7544,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4252,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z5737,Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z6948,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4428,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1483,Z5245,Z1483,Z1483⟩,⟨Z2551,(R Z5990 u98 98),Z2551,Z2551⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z753 80),Z4644,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),Z5409,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2691,Z6262,Z2691,Z2691⟩,⟨Z3642,(R (R Z7267 u10 10) u74 74),Z3642,Z3642⟩⟩,⟨⟨(R u27 Z945 27),(R Z4959 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2054,Z5552,Z2054,Z2054⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z6759 u10 10) u74 74),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨(R Z4062 u22 22),(R Z7738 u98 98),(R Z4062 u22 22),(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4302,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R Z5138 u36 36),Z1355,Z1355⟩,⟨(R Z2376 u102 102),(R Z5772 u36 36),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u64 Z3174 64),(R Z6996 u98 98),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u44 Z585 44),Z4504,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1516,Z5296,Z1516,Z1516⟩,⟨Z2578,(R Z6064 u98 98),Z2578,Z2578⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4692,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,(R (R Z5444 u22 22) u36 36),Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R Z6540 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3749,Z7312,Z3749,Z3749⟩⟩,⟨⟨Z1013,Z4997,Z1013,Z1013⟩,⟨(R u44 Z2119 44),(R Z5594 u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2941 121),Z6830,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z4114,Z7770,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,Z5040,Z1140,Z1140⟩,⟨Z2222,(R Z5669 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2978 121),Z6876,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z247,(R (R Z4356 u22 22) u56 56),Z247,Z247⟩,⟨(R u27 Z1395 27),Z5172,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,Z5814,Z2427,Z2427⟩,⟨Z3257,Z7029,Z3257,Z3257⟩⟩,⟨⟨Z668,(R Z4560 u36 36),Z668,Z668⟩,⟨Z1547,(R Z5353 u36 36),Z1547,Z1547⟩,⟨Z2641,Z6136,Z2641,Z2641⟩,⟨Z3547,(R (R Z7206 u10 10) u74 74),Z3547,Z3547⟩⟩,⟨⟨(R Z878 u85 85),(R Z4906 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5478 u22 22),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2803 u102 102),Z6694,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3817,(R Z7523 u98 98),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,Z5085,Z1194,Z1194⟩,⟨(R u101 Z2307 101),(R Z5714 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,(R (R Z6909 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4400,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2463,(R Z5869 u56 56),Z2463,Z2463⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7060,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨(R u91 Z1585 91),Z5382,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2678,(R (R Z6202 u10 10) u74 74),Z2678,Z2678⟩,⟨Z3589,(R (R (R Z7251 u10 10) u74 74) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z926,Z4930,Z926,Z926⟩,⟨(R u37 Z1970 37),Z5526,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u103 103),Z6742,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3875,(R Z7688 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4264,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5117 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),(R Z5749 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),Z6953,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4456 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1496,Z5252,Z1496,Z1496⟩,⟨Z2558,Z6006,Z2558,Z2558⟩,⟨Z3378,(R Z7129 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z758 80),(R Z4658 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5424 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2696,Z6368,Z2696,Z2696⟩,⟨Z3661,(R (R Z7278 u10 10) u74 74),Z3661,Z3661⟩⟩,⟨⟨(R u91 Z977 91),Z4979,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2058 u102 102) u103 103),Z5569,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u57 Z2923 57),Z6765,(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z4074,(R Z7744 u98 98),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z139,(R Z4314 u22 22),Z139,Z139⟩,⟨(R u91 Z1378 91),(R Z5144 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R Z5776 u36 36),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3193,Z7001,Z3193,Z3193⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4516 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1528,Z5305,Z1528,Z1528⟩,⟨(R Z2588 u98 98),Z6070,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3463,Z7150,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z815 80),Z4704,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1799,(R (R Z5454 u22 22) u36 36),Z1799,Z1799⟩,⟨Z2753,(R Z6562 u98 98),Z2753,Z2753⟩,⟨Z3763,Z7349,Z3763,Z3763⟩⟩,⟨⟨Z1029,Z5010,Z1029,Z1029⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5601,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z6839 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z4124,Z7774,Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4170,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5048,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),Z5687,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2982 121),Z6892,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4370,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1399 27),Z5176,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2433 u103 103),(R Z5847 u56 56),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3262 u128 128),(R (R Z7042 u10 10) u74 74),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z679,(R (R Z4574 u36 36) u56 56),Z679,Z679⟩,⟨Z1551,(R Z5363 u36 36),Z1551,Z1551⟩,⟨Z2646,Z6150,Z2646,Z2646⟩,⟨Z3563,(R (R Z7211 u10 10) u74 74),Z3563,Z3563⟩⟩,⟨⟨(R Z906 u22 22),(R Z4911 u36 36),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5493 u22 22),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2824,(R (R Z6714 u10 10) u74 74),Z2824,Z2824⟩,⟨Z3824,(R Z7529 u98 98),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5091 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),(R Z5721 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),(R (R Z6914 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4408 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1446,Z5205,Z1446,Z1446⟩,⟨(R (R Z2482 u108 108) u128 128),Z5954,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3326,(R Z7085 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z717,Z4614,Z717,Z717⟩,⟨(R u91 Z1592 91),Z5394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2682,(R (R Z6211 u10 10) u74 74),Z2682,Z2682⟩,⟨Z3613,(R (R (R Z7255 u10 10) u74 74) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z930,Z4935,Z930,Z930⟩,⟨(R u37 Z1974 37),(R Z5532 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2858 u103 103),Z6746,(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3890,Z7699,Z3890,Z3890⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4278,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z5124,Z1307,Z1307⟩,⟨Z2359,(R (R Z5757 u36 36) u56 56),Z2359,Z2359⟩,⟨(R u121 Z3150 121),(R Z6982 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4468,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,(R (R Z5273 u36 36) u56 56),Z1501,Z1501⟩,⟨Z2562,Z6022,Z2562,Z2562⟩,⟨Z3385,(R Z7134 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z770,Z4666,Z770,Z770⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5429 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2703 37),Z6372,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3690,(R (R Z7283 u10 10) u74 74),Z3690,Z3690⟩⟩,⟨⟨Z985,Z4986,Z985,Z985⟩,⟨(R u121 Z2093 121),Z5578,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z6776,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4088,(R Z7755 u98 98),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4324 u22 22),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R Z5148 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,(R Z5782 u36 36),Z2403,Z2403⟩,⟨Z3203,Z7006,Z3203,Z3203⟩⟩,⟨⟨(R Z640 u5 5),Z4528,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1535,(R Z5321 u22 22),Z1535,Z1535⟩,⟨(R Z2592 u98 98),Z6084,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3495,Z7161,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z819 80),(R Z4714 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1812 u103 103),(R Z5461 u22 22),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6580,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3783,(R Z7357 u98 98),Z3783,Z3783⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5020 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5634 u56 56),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z6845 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z4136,Z7787,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4176 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5066,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u44 Z2236 44),Z5695,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6897,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4378,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1403 27),Z5180,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u64 Z2438 64),Z5851,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u64 Z3270 64),(R (R Z7047 u10 10) u74 74),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R Z4582 u36 36),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u27 Z1559 27),(R Z5374 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2656,(R (R Z6170 u10 10) u74 74),Z2656,Z2656⟩,⟨Z3569,(R (R Z7239 u10 10) u74 74),Z3569,Z3569⟩⟩,⟨⟨Z914,Z4916,Z914,Z914⟩,⟨(R u101 Z1902 101),(R (R Z5504 u22 22) u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2830 u56 56),Z6725,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3835,Z7540,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4242,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5099 u22 22),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2325,Z5733,Z2325,Z2325⟩,⟨(R u57 Z3112 57),Z6923,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4416,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u21 Z1467 21),Z5239,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2532 121),(R (R Z5962 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3351,Z7090,Z3351,Z3351⟩⟩,⟨⟨(R Z747 u16 16),Z4632,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1603,Z5402,Z1603,Z1603⟩,⟨Z2686,(R (R Z6220 u10 10) u74 74),Z2686,Z2686⟩,⟨Z3635,(R (R Z7261 u10 10) u74 74),Z3635,Z3635⟩⟩,⟨⟨Z934,Z4945,Z934,Z934⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5545 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2897,(R (R (R Z6754 u10 10) u74 74) u98 98),Z2897,Z2897⟩,⟨Z4052,(R Z7733 u98 98),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4288,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,Z5131,Z1344,Z1344⟩,⟨Z2367,(R Z5765 u36 36),Z2367,Z2367⟩,⟨(R u64 Z3169 64),Z6990,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u91 Z558 91),Z4486,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1507,Z5290,Z1507,Z1507⟩,⟨Z2567,Z6038,Z2567,Z2567⟩,⟨Z3432,Z7140,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z807 80),Z4676,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5433 u22 22) u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6526,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3697,(R (R Z7288 u10 10) u74 74),Z3697,Z3697⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4992 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u121 Z2106 121),(R Z5583 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),Z6800,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z4104,(R Z7760 u98 98),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4332 u22 22) u36 36),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1387 91),(R Z5154 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,(R Z5787 u36 36),Z2409,Z2409⟩,⟨(R Z3207 u128 128),Z7012,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z647,(R Z4540 u56 56),Z647,Z647⟩,⟨Z1539,Z5329,Z1539,Z1539⟩,⟨Z2616,(R (R Z6101 u10 10) u74 74),Z2616,Z2616⟩,⟨Z3515,(R (R Z7177 u10 10) u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4722,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1850,(R (R Z5465 u22 22) u36 36),Z1850,Z1850⟩,⟨Z2786,Z6606,Z2786,Z2786⟩,⟨Z3789,Z7366,Z3789,Z3789⟩⟩,⟨⟨(R Z1041 u88 88),Z5027,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2185,(R Z5648 u56 56),Z2185,Z2185⟩,⟨(R u57 Z2954 57),Z6851,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z4144,Z7805,Z4144,Z4144⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4154,Z7815,(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5037,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2219 u108 108),(R Z5659 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z6869,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4348 u22 22),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1392 91),Z5166,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,Z5799,Z2420,Z2420⟩,⟨(R u64 Z3220 64),Z7024,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z663,Z4550,Z663,Z663⟩,⟨Z1544,Z5339,Z1544,Z1544⟩,⟨Z2632,(R Z6130 u98 98),Z2632,Z2632⟩,⟨Z3525,(R (R Z7184 u10 10) u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4732,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1867 u98 98),(R (R Z5470 u22 22) u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2797,Z6666,Z2797,Z2797⟩,⟨Z3813,(R Z7512 u98 98),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1160 21),Z5082,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2285 37),(R Z5711 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6906 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4390,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),(R Z5187 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5860,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u64 Z3280 64),Z7054,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z700 80),Z4594,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1572 27),(R Z5379 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2675,(R (R Z6198 u10 10) u74 74),Z2675,Z2675⟩,⟨Z3577,(R (R Z7245 u10 10) u74 74),Z3577,Z3577⟩⟩,⟨⟨Z922,Z4923,Z922,Z922⟩,⟨(R u37 Z1961 37),Z5516,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2839,(R Z6738 u98 98),Z2839,Z2839⟩,⟨Z3866,Z7552,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4254 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5112,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,(R Z5739 u56 56),Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R Z6949 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z512,(R Z4432 u36 36),Z512,Z512⟩,⟨Z1489,(R Z5248 u36 36),Z1489,Z1489⟩,⟨Z2553,(R Z5992 u98 98),Z2553,Z2553⟩,⟨Z3373,Z7124,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z754 80),Z4648,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5412 u56 56),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨Z2692,Z6360,Z2692,Z2692⟩,⟨Z3645,(R (R Z7268 u10 10) u74 74),Z3645,Z3645⟩⟩,⟨⟨(R u27 Z954 27),(R Z4963 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u72 Z2055 72),(R Z5555 u56 56),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6760 u10 10) u74 74),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,⟨(R Z4064 u22 22),(R Z7739 u98 98),(R Z4064 u22 22),(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4304,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1356 u74 74),Z5139,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2377 u102 102),(R Z5773 u36 36),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3178,(R Z6997 u98 98),Z3178,Z3178⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4508,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨Z2580,Z6066,Z2580,Z2580⟩,⟨Z3451,Z7147,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4696 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1787 u36 36),(R Z5447 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2738 101),(R Z6550 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3750,Z7317,Z3750,Z3750⟩⟩,⟨⟨Z1018,Z4999,Z1018,Z1018⟩,⟨(R u44 Z2128 44),Z5595,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2942 121),Z6833,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z4116,Z7771,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4162,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,Z5042,Z1141,Z1141⟩,⟨(R u44 Z2224 44),(R Z5670 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2979 121),(R (R Z6884 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4360 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),Z5173,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2429 u103 103),Z5820,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3258 u128 128),Z7031,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z669,(R Z4564 u36 36),Z669,Z669⟩,⟨Z1548,Z5356,Z1548,Z1548⟩,⟨Z2642,Z6138,Z2642,Z2642⟩,⟨Z3548,(R (R Z7207 u10 10) u74 74),Z3548,Z3548⟩⟩,⟨⟨Z883,Z4907,Z883,Z883⟩,⟨(R u37 Z1879 37),(R (R Z5490 u22 22) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),Z6702,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3818,(R Z7525 u98 98),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5086,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),(R Z5715 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6911 u10 10) u74 74),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4404,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1428 91),Z5192,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2465 80),(R Z5870 u56 56),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7065,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4606 u56 56),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1586 91),Z5383,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2679,(R (R Z6203 u10 10) u74 74),Z2679,Z2679⟩,⟨Z3593,(R (R (R Z7252 u10 10) u74 74) u98 98),Z3593,Z3593⟩⟩,⟨⟨Z927,Z4931,Z927,Z927⟩,⟨(R u37 Z1971 37),Z5527,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2855 u103 103),Z6743,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3877,(R Z7691 u98 98),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4268,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5119,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z5750,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),Z6954,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4458,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),Z5253,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2559,Z6014,Z2559,Z2559⟩,⟨Z3380,(R Z7131 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z759 80),(R Z4660 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,(R Z5426 u22 22),Z1659,Z1659⟩,⟨Z2697,Z6369,Z2697,Z2697⟩,⟨Z3663,(R (R Z7279 u10 10) u74 74),Z3663,Z3663⟩⟩,⟨⟨(R u91 Z979 91),Z4980,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),Z5570,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),Z6770,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z4076,(R Z7745 u98 98),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u22 22),Z141,Z141⟩,⟨(R u91 Z1379 91),Z5145,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z5778 u36 36),Z2382,Z2382⟩,⟨Z3194,Z7003,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1530,Z5310,Z1530,Z1530⟩,⟨Z2589,Z6071,Z2589,Z2589⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z816 80),Z4708,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1800,(R Z5457 u22 22),Z1800,Z1800⟩,⟨Z2758,(R Z6564 u98 98),Z2758,Z2758⟩,⟨Z3775,(R Z7353 u98 98),Z3775,Z3775⟩⟩,⟨⟨Z1030,(R Z5013 u36 36),Z1030,Z1030⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5604 u56 56),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2946,(R Z6842 u98 98),Z2946,Z2946⟩,⟨Z4128,Z7782,Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4171,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5049,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2230 44),Z5688,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2998,Z6893,Z2998,Z2998⟩⟩,⟨⟨(R u72 Z284 72),Z4372,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z1400 27),Z5177,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u103 103),(R Z5848 u56 56),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u64 Z3265 64),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z680,(R (R Z4576 u36 36) u56 56),Z680,Z680⟩,⟨Z1552,Z5366,Z1552,Z1552⟩,⟨Z2647,Z6154,Z2647,Z2647⟩,⟨Z3564,(R (R Z7212 u10 10) u74 74),Z3564,Z3564⟩⟩,⟨⟨Z910,Z4913,Z910,Z910⟩,⟨(R u101 Z1898 101),(R Z5494 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),(R Z6721 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3825,Z7531,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),(R (R Z5092 u22 22) u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2317 101),Z5723,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6915 u10 10) u74 74),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z392 72),Z4410,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z5955,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨(R Z722 u74 74),Z4616,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1596 91),Z5398,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2683,(R (R Z6214 u10 10) u74 74),Z2683,Z2683⟩,⟨Z3620,(R (R Z7257 u10 10) u74 74),Z3620,Z3620⟩⟩,⟨⟨Z931,Z4939,Z931,Z931⟩,⟨Z2011,(R Z5538 u56 56),Z2011,Z2011⟩,⟨Z2886,(R (R Z6748 u10 10) u74 74),Z2886,Z2886⟩,⟨Z3891,Z7701,Z3891,Z3891⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4280,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨Z2361,(R Z5758 u36 36),Z2361,Z2361⟩,⟨Z3155,Z6983,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z554 91),Z4470,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,(R Z5276 u36 36),Z1503,Z1503⟩,⟨Z2563,Z6030,Z2563,Z2563⟩,⟨Z3386,(R Z7135 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z776,Z4668,Z776,Z776⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5430 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6390,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3691,(R (R Z7284 u10 10) u74 74),Z3691,Z3691⟩⟩,⟨⟨Z989,Z4988,Z989,Z989⟩,⟨(R u121 Z2096 121),Z5579,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z4092,(R Z7756 u98 98),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4326 u22 22),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z5150 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R (R Z5783 u36 36) u56 56),Z2404,Z2404⟩,⟨Z3204,Z7007,Z3204,Z3204⟩⟩,⟨⟨(R Z642 u5 5),Z4532,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1536,(R (R Z5323 u22 22) u56 56),Z1536,Z1536⟩,⟨(R Z2593 u98 98),Z6086,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3496,Z7163,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4716 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1813 u103 103),(R Z5462 u22 22),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2781,Z6584,Z2781,Z2781⟩,⟨Z3784,(R Z7358 u98 98),Z3784,Z3784⟩⟩,⟨⟨(R Z1037 u88 88),Z5021,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2170,Z5636,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z6846 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z4138,Z7789,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4178,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5070,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2239 44),Z5699,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6898,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z300,Z4380,Z300,Z300⟩,⟨(R u27 Z1404 27),Z5181,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2440 44),Z5852,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 Z3271 64),(R (R Z7048 u10 10) u74 74),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4584 u36 36),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u27 Z1564 27),(R Z5375 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2662,(R (R Z6171 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3570,(R (R Z7240 u10 10) u74 74),Z3570,Z3570⟩⟩,⟨⟨Z916,(R Z4917 u56 56),Z916,Z916⟩,⟨(R u101 Z1903 101),(R (R Z5505 u22 22) u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2831 u56 56),Z6728,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3839,Z7541,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5100 u22 22),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2329,(R Z5734 u56 56),Z2329,Z2329⟩,⟨(R u57 Z3117 57),Z6924,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4418,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,Z5240,Z1470,Z1470⟩,⟨Z2537,(R (R Z5964 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩,⟨⟨(R Z749 u16 16),(R Z4634 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,(R Z5404 u56 56),Z1606,Z1606⟩,⟨Z2687,(R (R Z6222 u10 10) u74 74),Z2687,Z2687⟩,⟨Z3637,(R (R Z7262 u10 10) u74 74),Z3637,Z3637⟩⟩,⟨⟨Z935,Z4947,Z935,Z935⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5546 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6755 u10 10) u74 74),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z4054,(R Z7735 u98 98),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4292,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,Z5135,Z1348,Z1348⟩,⟨Z2368,(R Z5767 u36 36),Z2368,Z2368⟩,⟨(R u64 Z3170 64),(R Z6992 u98 98),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨Z2568,Z6046,Z2568,Z2568⟩,⟨Z3433,Z7141,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4680 u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5436 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6534 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3743,(R (R Z7290 u10 10) u74 74),Z3743,Z3743⟩⟩,⟨⟨(R u24 Z1002 24),Z4994,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2109 121),(R Z5588 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2938 121),Z6801,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4106 u56 56),(R Z7761 u98 98),(R Z4106 u56 56),(R Z4106 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4334 u22 22),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1388 91),(R Z5155 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R Z5788 u36 36),Z2411,Z2411⟩,⟨(R Z3208 u128 128),Z7013,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z651,Z4542,Z651,Z651⟩,⟨Z1540,Z5333,Z1540,Z1540⟩,⟨Z2618,(R (R Z6102 u10 10) u74 74),Z2618,Z2618⟩,⟨Z3517,(R (R (R Z7178 u10 10) u74 74) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z826 80),Z4724,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1851,(R (R Z5466 u22 22) u36 36),Z1851,Z1851⟩,⟨Z2788,Z6610,Z2788,Z2788⟩,⟨Z3792,Z7371,Z3792,Z3792⟩⟩,⟨⟨(R u21 Z1057 21),Z5029,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2207,Z5650,Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z6852,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z4146,Z7806,Z4146,Z4146⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31800 ok31800)
