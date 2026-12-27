import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372026976508780085344) (lf 57349) (lf 57349)) (lf 3825639465) (lf 139104127639725) (lf 3228003)) (node (node (lf 14429659287) (lf 6493884492663606050824) (lf 14429659287) (lf 14429659287)) (lf 811075) (lf 2056403) (lf 136350717116456)) (node (node (lf 990895282651873420) (lf 9445453618654073847820) (lf 990895282651873420) (lf 990895282651873420)) (lf 8120885273) (lf 139104664527037) (lf 8855274908481676066840)) (node (node (lf 792726454291169416) (lf 8781587015776552484896) (lf 792726454291169416) (lf 792726454291169416)) (lf 123709890896033) (lf 3293461) (lf 8265096200508301541416))) (node (node (node (lf 872488965) (lf 806241099449761800) (lf 872488965) (lf 872488965)) (lf 4228341787) (lf 140203907735783) (lf 3252619)) (node (node (lf 101165808427144) (lf 6051252706886319079432) (lf 101165808427144) (lf 101165808427144)) (lf 1712329) (lf 16980549845) (lf 123157785346106)) (node (node (lf 15101075617) (lf 8781496932788888633356) (lf 15101075617) (lf 15101075617)) (lf 14698569883) (lf 2105473) (lf 9298239960631389061144)) (node (node (lf 130304812884109) (lf 9445669804630327558180) (lf 130304812884109) (lf 130304812884109)) (lf 15906676963) (lf 3227941) (lf 864793394579767354))) (node (node (node (lf 9740061028098481635332) (lf 990868890009886732) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11658630518499585720348) (lf 8657969261) (lf 1144046255204073539)) (node (node (lf 2214830107) (lf 8117360100739585015816) (lf 2214830107) (lf 2214830107)) (lf 1513271053890756686) (lf 1153058410315284664) (lf 138553498501216)) (node (node (lf 10773348927598900822020) (lf 8781370839695903424538) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 123709890928797) (lf 70926620958785) (lf 9298023790048298139676)) (node (node (lf 12953460909) (lf 8707800054874742849596) (lf 12953460909) (lf 12953460909)) (lf 6913040425) (lf 3522871) (lf 1135039059036438640))) (node (node (node (lf 94568470126724) (lf 1112503468981616688) (lf 94568470126724) (lf 94568470126724)) (lf 35738356162593) (lf 132507191877809) (lf 102265050841116)) (node (node (lf 4093878285) (lf 8781713103371979554824) (lf 4093878285) (lf 4093878285)) (lf 14430134419) (lf 2072701) (lf 6641584554839210524696)) (node (node (lf 15503532199) (lf 7674584212968361459744) (lf 15503532199) (lf 15503532199)) (lf 6510321697) (lf 3547567) (lf 1080958479844114472)) (node (lf 9002857885867424759972) (lf 16040960235) (lf 3293521) (lf 9298276011418640646208)))) (node (node (node (node (lf 155655) (lf 9150666049822886068324) (lf 155655) (lf 155655)) (lf 12416622761) (lf 1135039063399416036) (lf 3244397)) (node (node (lf 1253401) (lf 8707493781512778776584) (lf 1253401) (lf 1253401)) (lf 15369674885) (lf 1728691) (lf 15302230116)) (node (node (lf 1269911) (lf 8117306059743079727116) (lf 1269911) (lf 1269911)) (lf 8120967193) (lf 9445872513899808129212) (lf 8265096191712208519192)) (node (node (lf 19999309858) (lf 9445795903220870905888) (lf 19999309858) (lf 19999309858)) (lf 123709823778976) (lf 3244315) (lf 8486529186987256873000))) (node (node (node (lf 2483134469) (lf 990890333439754248) (lf 2483134469) (lf 2483134469)) (lf 137451571470514) (lf 17114718439) (lf 3391869)) (node (node (lf 1270064574820999186) (lf 8117288043145546956808) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 745551) (lf 16443416757) (lf 131954281152576)) (node (node (lf 123708011454617) (lf 8781587004781436207116) (lf 123708011454617) (lf 123708011454617)) (lf 12839492374438441861204) (lf 70927023808625) (lf 8855193845887406506012)) (node (node (lf 1062952877965025420) (lf 8707709976285125509168) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 134706081079461) (lf 3162411) (lf 1008911881190768704))) (node (node (node (lf 1188972293469052932) (lf 1153019920293822476) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 139101174472877) (lf 70926084186161) (lf 98966247473176)) (node (node (lf 1946378253) (lf 7674692286165279014920) (lf 1946378253) (lf 1946378253)) (lf 1513271053890756686) (lf 8523849851) (lf 131956831289446)) (node (node (lf 125905692565667) (lf 7674638252865355120666) (lf 125905692565667) (lf 125905692565667)) (lf 1008927827197329564) (lf 141304224751841) (lf 9298239962830412316700)) (node (node (lf 1080969475564863656) (lf 9445723861019995635772) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8121098341) (lf 3375425) (lf 9150666023434607001652))) (node (node (node (lf 221203) (lf 936852084572684348) (lf 221203) (lf 221203)) (lf 70922862469153) (lf 1153054011731837136) (lf 125354795368476)) (node (node (lf 88521223397517) (lf 6936669403027247153164) (lf 88521223397517) (lf 88521223397517)) (lf 761941) (lf 68726792364093) (lf 7822176175558769311768)) (node (node (lf 1384489) (lf 6936768493214165762080) (lf 1384489) (lf 1384489)) (lf 8657838161) (lf 3293449) (lf 8412526037910170271784)) (node (lf 93696104730989123072213014) (lf 16846282987) (lf 3195229) (lf 1117018065336205412)))) (node (node (node (node (lf 548883) (lf 9372081028500401651824) (lf 548883) (lf 548883)) (lf 12953526425) (lf 1135039063399366828) (lf 3211631)) (node (node (lf 2214797321) (lf 6051225685288554807304) (lf 2214797321) (lf 2214797321)) (lf 125358554284164) (lf 8389566517) (lf 102266661453876)) (node (node (lf 1297089473536073756) (lf 6936768482219049484300) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 1794139) (lf 8658083951) (lf 8855401009271242670104)) (node (node (lf 97318390243469) (lf 8781442902787499622436) (lf 97318390243469) (lf 97318390243469)) (lf 15504023779) (lf 3178785) (lf 9150620980841263448104))) (node (node (node (lf 1122437) (lf 806234502648332300) (lf 1122437) (lf 1122437)) (lf 35738222026805) (lf 70926084202605) (lf 3383707)) (node (node (lf 12550643867) (lf 6936714436824497684488) (lf 12550643867) (lf 12550643867)) (lf 876635) (lf 2089207) (lf 15034024032)) (node (node (lf 11208532131) (lf 9445723834631716569100) (lf 11208532131) (lf 11208532131)) (lf 12839492374438441811996) (lf 70927023743041) (lf 864785696924631068)) (node (node (lf 1958055) (lf 8781587024572645507120) (lf 1958055) (lf 1958055)) (lf 1892455) (lf 3309867) (lf 963886880033259604))) (node (node (node (lf 109961364447364) (lf 806234503990509600) (lf 109961364447364) (lf 109961364447364)) (lf 9298023808194401697964) (lf 7583965233) (lf 123155503644696)) (node (node (lf 51129237069837) (lf 9445579717244617195528) (lf 51129237069837) (lf 51129237069837)) (lf 15034097864) (lf 16980599019) (lf 138555109113976)) (node (node (lf 125905424130181) (lf 8117414153830718210074) (lf 125905424130181) (lf 125905424130181)) (lf 12913288357932333449294) (lf 9482770506747171700960) (lf 9372080982320913285148)) (node (node (lf 1532083) (lf 8707854109065387671632) (lf 1532083) (lf 1532083)) (lf 1621361844068073572) (lf 3195211) (lf 9298167921729048674362))) (node (node (node (lf 5704687641) (lf 1112510068198965328) (lf 5704687641) (lf 5704687641)) (lf 141300197728433) (lf 1153054011597390000) (lf 139648446742556)) (node (node (lf 121508719730843) (lf 9445426597056309575692) (lf 121508719730843) (lf 121508719730843)) (lf 134155184283858) (lf 139105067180221) (lf 8855193843688383250456)) (node (node (lf 2751766537) (lf 8781442900588476366880) (lf 2751766537) (lf 2751766537)) (lf 6510321697) (lf 3244301) (lf 8265006128515753967656)) (node (lf 2023609) (lf 1639371844329750628) (lf 3342685) (lf 8265105231896812109908)))) (node (node (node (node (lf 1335429) (lf 806229004821676040) (lf 1335429) (lf 1335429)) (lf 16711622809) (lf 13503584177088541573198) (lf 3342703)) (node (node (lf 87971199107208) (lf 8117261021547782684680) (lf 87971199107208) (lf 87971199107208)) (lf 1753288) (lf 16712114405) (lf 125356405981236)) (node (node (lf 12953329821) (lf 9445525676248111906828) (lf 12953329821) (lf 12953329821)) (lf 745499) (lf 1153061709118619886) (lf 9371954879332323426328)) (node (node (lf 130304007577741) (lf 9445579732637779984420) (lf 130304007577741) (lf 130304007577741)) (lf 15772442787) (lf 3293473) (lf 864790096044884020))) (node (node (node (lf 1543577607) (lf 936825693676134412) (lf 1543577607) (lf 1543577607)) (lf 68723570860085) (lf 7584211025) (lf 1008889885857701912)) (node (node (lf 14698111123) (lf 8781388844198808289288) (lf 14698111123) (lf 14698111123)) (lf 663631) (lf 991349) (lf 131955757547606)) (node (node (lf 1351717) (lf 6051252716781923729434) (lf 1351717) (lf 1351717)) (lf 139103053766869) (lf 70926889525313) (lf 8855247889082935050268)) (node (node (lf 167133284016168) (lf 9445723854422925869104) (lf 167133284016168) (lf 167133284016168)) (lf 16040911015) (lf 3244337) (lf 1080987067414872160))) (node (node (node (lf 147336437276676) (lf 936847139790258212) (lf 147336437276676) (lf 147336437276676)) (lf 9298023808193998979228) (lf 132507192107217) (lf 139648178307096)) (node (node (lf 6241394717) (lf 9445669789237164769288) (lf 6241394717) (lf 6241394717)) (lf 14430150867) (lf 17114816731) (lf 8264843990133075312664)) (node (node (lf 8412526037914533249156) (lf 8781587012478017601562) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1843297) (lf 9482770504547611443392) (lf 954857690277511208)) (node (node (lf 4094074917) (lf 9445795929609149972560) (lf 4094074917) (lf 4094074917)) (lf 893035) (lf 3178833) (lf 9371954901322555981888))) (node (node (node (lf 10182981059645553131524) (lf 1153035865829670992) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 869298094524989600) (lf 2007251) (lf 116559507521576)) (node (node (lf 121508719730829) (lf 7674566187574735667212) (lf 121508719730829) (lf 121508719730829)) (lf 8120885333) (lf 141304224653533) (lf 954857689203769368)) (node (node (lf 97318121808009) (lf 8707709967489032486944) (lf 97318121808009) (lf 97318121808009)) (lf 6510223393) (lf 3178773) (lf 1080973873006903336)) (node (lf 2023591) (lf 139104396091627) (lf 3277151) (lf 9150593984532266614870))))) (node (node (node (node (node (lf 155653) (lf 9372063005305799114848) (lf 155653) (lf 155653)) (lf 4362543145) (lf 132507057823917) (lf 3309929)) (node (node (lf 1237139) (lf 6936606350433440595976) (lf 1237139) (lf 1237139)) (lf 15369674953) (lf 2056371) (lf 12081004596)) (node (node (lf 990895282853224588) (lf 6493992581253686394892) (lf 990895282853224588) (lf 990895282853224588)) (lf 8120967253) (lf 139104664395965) (lf 1035937875659374616)) (node (node (lf 828759099802173576) (lf 9445669802431304302624) (lf 828759099802173576) (lf 828759099802173576)) (lf 141302345474209) (lf 3326229) (lf 8265105207707556298792))) (node (node (node (lf 73733) (lf 1112485874110955528) (lf 73733) (lf 73733)) (lf 8254873627) (lf 16175194343) (lf 3187075)) (node (node (lf 1269787) (lf 6493974564656153624584) (lf 1269787) (lf 1269787)) (lf 1646729) (lf 16980549813) (lf 131953878499386)) (node (node (lf 106113677893785) (lf 9445579719443640451084) (lf 106113677893785) (lf 106113677893785)) (lf 16846119067) (lf 70927023841401) (lf 9372026936926361485336)) (node (node (lf 846773498580074636) (lf 9445795905419894161444) (lf 846773498580074636) (lf 846773498580074636)) (lf 130307497681061) (lf 3260709) (lf 1008908582655885370))) (node (node (node (lf 1188963496369373188) (lf 990868891822161932) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 103916399599773) (lf 7584194641) (lf 85772107743256)) (node (node (lf 18143888236557) (lf 8707655911099364409352) (lf 18143888236557) (lf 18143888236557)) (lf 184724396580942) (lf 1153058410315284664) (lf 139653010145376)) (node (node (lf 95119098552483) (lf 6493992588950267789338) (lf 95119098552483) (lf 95119098552483)) (lf 139103322218653) (lf 70926084087873) (lf 8855464061865049227292)) (node (node (lf 16174686381) (lf 8781587031169715273788) (lf 16174686381) (lf 16174686381)) (lf 8121098343) (lf 3359035) (lf 8855274923874838855732))) (node (node (node (lf 10470137988) (lf 1062947930162167856) (lf 10470137988) (lf 10470137988)) (lf 35738221944865) (lf 141303419347121) (lf 105563585773596)) (node (node (lf 6241361933) (lf 9445795890026731372552) (lf 6241361933) (lf 6241361933)) (lf 14698569875) (lf 70926889492573) (lf 6862945483724127797272)) (node (node (lf 1368227) (lf 8117306070738196004896) (lf 1368227) (lf 1368227)) (lf 794705) (lf 3211529) (lf 1116987276863143976)) (node (lf 1098981675520925874) (lf 15906726115) (lf 3342673) (lf 9372062987713613070400)))) (node (node (node (node (lf 286727) (lf 9150666050922397696102) (lf 286727) (lf 286727)) (lf 12416622745) (lf 1080994218402152620) (lf 3260781)) (node (node (lf 2214797321) (lf 8781280757807751200776) (lf 2214797321) (lf 2214797321)) (lf 15302557896) (lf 9224480056518695862450) (lf 15436447846)) (node (node (lf 10738679958) (lf 8707601870102859120652) (lf 10738679958) (lf 10738679958)) (lf 1549291054145634328) (lf 9335178535360133824700) (lf 8855392002071987912728)) (node (node (lf 19999309882) (lf 7674638258362913259556) (lf 19999309882) (lf 19999309882)) (lf 140752589553824) (lf 3277083) (lf 8855464068462118993960))) (node (node (node (lf 303109) (lf 1062947927477813256) (lf 303109) (lf 303109)) (lf 1126003273486450842) (lf 1144046262788374758) (lf 3416479)) (node (node (lf 1270064576834273307) (lf 8707583853505326350344) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 876623) (lf 9298276040562678857908) (lf 136352327729216)) (node (node (lf 1008911880453062808) (lf 9445669791436188024844) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 12839366271999406669852) (lf 70927023808609) (lf 9150341751067296202780)) (node (node (lf 1062952877763625100) (lf 9445579739234849751088) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15906676901) (lf 3195179) (lf 1135012670757371968))) (node (node (node (lf 92919001325701) (lf 936847139119169562) (lf 92919001325701) (lf 92919001325701)) (lf 103915996946589) (lf 62129722499121) (lf 102264782405656)) (node (node (lf 4093878299) (lf 8117414143935113560072) (lf 4093878299) (lf 4093878299)) (lf 184725470445649) (lf 8389615675) (lf 136355548954736)) (node (node (lf 99517413531813) (lf 8707655920994969059354) (lf 99517413531813) (lf 99517413531813)) (lf 1135030266232520860) (lf 141304224751809) (lf 9372026939125384740892)) (node (node (lf 434227) (lf 8781713131959281877052) (lf 434227) (lf 434227)) (lf 7584129065) (lf 3522881) (lf 9298239976024551850036))) (node (node (node (lf 14161240211) (lf 1112503469786923068) (lf 14161240211) (lf 14161240211)) (lf 96718788228421268288241696) (lf 1153054011731837104) (lf 131951865233436)) (node (node (lf 121506840682651) (lf 7674539165976971395084) (lf 121506840682651) (lf 121506840682651)) (lf 958549) (lf 114852675792889672658419772) (lf 7895963151853741735960)) (node (node (lf 2751782921) (lf 7674638256163890004000) (lf 2751782921) (lf 2751782921)) (lf 6510223393) (lf 3326217) (lf 8855247895680004816936)) (node (lf 1515699) (lf 1126030764565946594) (lf 3244381) (lf 1080990367828803686)))) (node (node (node (node (lf 548899) (lf 9372081032898448162936) (lf 548899) (lf 548899)) (lf 16711688377) (lf 1957999) (lf 3260783)) (node (node (lf 88520954929289) (lf 6493947543058389352456) (lf 88520954929289) (lf 88520954929289)) (lf 15302557828) (lf 7852564533) (lf 105565196386356)) (node (node (lf 1297089473536073752) (lf 7674638245168773726220) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 761947) (lf 8523833455) (lf 9150548914451132366872)) (node (node (lf 130304007577765) (lf 7674692301558441803812) (lf 130304007577765) (lf 130304007577765)) (lf 15369789603) (lf 3211553) (lf 9150666016837537234984))) (node (node (node (lf 11074117765) (lf 1112479277309526028) (lf 11074117765) (lf 11074117765)) (lf 35738222026781) (lf 62129856946257) (lf 3408255)) (node (node (lf 14698127515) (lf 7674584199774221926408) (lf 14698127515) (lf 14698127515)) (lf 1486246157188972610) (lf 2023655) (lf 16107765872)) (node (node (lf 15235063971) (lf 8781713105571002810380) (lf 15235063971) (lf 15235063971)) (lf 123709890978005) (lf 70927023611969) (lf 1080958479038808092)) (node (node (lf 15973351590) (lf 9445669811227397324848) (lf 15973351590) (lf 15973351590)) (lf 7449927779) (lf 3326251) (lf 1008922876307046484))) (node (node (node (lf 109962438189188) (lf 936847139521822752) (lf 109962438189188) (lf 109962438189188)) (lf 9298023808194401697948) (lf 70926083956785) (lf 131951596797976)) (node (node (lf 51131384569883) (lf 8117504215927661133832) (lf 51131384569883) (lf 51131384569883)) (lf 16107839688) (lf 16980599003) (lf 139654620758136)) (node (node (lf 99517413499013) (lf 8707709964190497603610) (lf 99517413499013) (lf 99517413499013)) (lf 1576312652178309198) (lf 9482770506747171700928) (lf 810742502201393192)) (node (node (lf 1466531) (lf 8781641085360360095824) (lf 1466531) (lf 1466531)) (lf 1621361844068057128) (lf 3260747) (lf 9298239979323086733370))) (node (node (node (lf 10182836931263069306884) (lf 1062963873282097232) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 141300197728417) (lf 111830139851395718072385586) (lf 11544100904)) (node (node (lf 103914654638221) (lf 6051252709085342334988) (lf 103914654638221) (lf 103914654638221)) (lf 1761367) (lf 139105067049149) (lf 9297915701458217795608)) (node (node (lf 3288670217) (lf 9445525687243228184608) (lf 3288670217) (lf 3288670217)) (lf 53332555735073) (lf 3260685) (lf 8412580081105698816040)) (node (lf 1466535) (lf 1639378441600868458) (lf 3162463) (lf 9150548947436481200212)))) (node (node (node (node (lf 1335443) (lf 806232303356608520) (lf 1335443) (lf 1335443)) (lf 9150449853405299277976) (lf 132507192090855) (lf 3408241)) (node (node (lf 101165808427158) (lf 8707556831907562078216) (lf 101165808427158) (lf 101165808427158)) (lf 1884360) (lf 16712114389) (lf 136351522422836)) (node (node (lf 15100813469) (lf 7674692288364302270476) (lf 15100813469) (lf 15100813469)) (lf 14832853203) (lf 140754603163894) (lf 8855464059666025971736)) (node (node (lf 103915460010125) (lf 8117504231320823922724) (lf 103915460010125) (lf 103915460010125)) (lf 1053968771944571042) (lf 3326241) (lf 1008905284121002036))) (node (node (node (lf 2617319431) (lf 936847138179645452) (lf 2617319431) (lf 2617319431)) (lf 35738221977629) (lf 7584210993) (lf 1080947480969371672)) (node (node (lf 14698373275) (lf 9445471630853560107016) (lf 14698373275) (lf 14698373275)) (lf 7449747535) (lf 1056889) (lf 125359358771296)) (node (node (lf 55528894308389) (lf 6493974574551758274586) (lf 55528894308389) (lf 55528894308389)) (lf 121510733455517) (lf 70926889394241) (lf 9297969746852769595420)) (node (node (lf 167133284139057) (lf 8781713125362212110384) (lf 167133284139057) (lf 167133284139057)) (lf 1108016365720846502) (lf 3309873) (lf 1117015864433901664))) (node (node (node (lf 17985282052) (lf 1112503468176310308) (lf 17985282052) (lf 17985282052)) (lf 4362592315) (lf 132507192107185) (lf 92369446043676)) (node (node (lf 33537319477261) (lf 8707854069482969071624) (lf 33537319477261) (lf 33537319477261)) (lf 14698586323) (lf 17114816699) (lf 8855139800492854706200)) (node (node (lf 8412526040113556504708) (lf 9445795899922336022554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 794717) (lf 9482761497348356702400) (lf 1008900885806055464)) (node (node (lf 93091568025198314593337380) (lf 9445804936808404729936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 909419) (lf 3211601) (lf 9150666030031676768320))) (node (node (node (lf 10182981059645553180676) (lf 5682227753418909384712) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 1153027620096901296) (lf 2007219) (lf 123156577386536)) (node (node (lf 846764701413228684) (lf 8117288045344570212364) (lf 846764701413228684) (lf 846764701413228684)) (lf 5839167513) (lf 141304224653501) (lf 963864888458526744)) (node (node (lf 101716168319113) (lf 9445579730438756728864) (lf 101716168319113) (lf 101716168319113)) (lf 8657838113) (lf 3195157) (lf 1117002670025932840)) (node (lf 1107986675349635222) (lf 132507057873069) (lf 3293535) (lf 8855464099248444571744))))) (node (node (node (node (node (lf 286725) (lf 8855473108646722584676) (lf 286725) (lf 286725)) (lf 8120705081) (lf 139104396091565) (lf 3178861)) (node (node (lf 14429642899) (lf 7674476113383164837896) (lf 14429642899) (lf 14429642899)) (lf 14295834757) (lf 1859795) (lf 12483657786)) (node (node (lf 1319067) (lf 6936714439023520940044) (lf 1319067) (lf 1319067)) (lf 6510256153) (lf 139104127525053) (lf 1117002668952191000)) (node (node (lf 828759099802157192) (lf 9445723845626832846880) (lf 828759099802157192) (lf 828759099802157192)) (lf 141302345375905) (lf 3162395) (lf 8855446054063609479208))) (node (node (node (lf 2483101701) (lf 936847137911209992) (lf 2483101701) (lf 2483101701)) (lf 94905178124558541550665754) (lf 16040943847) (lf 3219847)) (node (node (lf 50031738724379) (lf 6936696422425988169736) (lf 50031738724379) (lf 50031738724379)) (lf 14027399305) (lf 16443547861) (lf 138550948364346)) (node (node (lf 123705863938201) (lf 8117504218126684389388) (lf 123705863938201) (lf 123705863938201)) (lf 1126020867820241050) (lf 70927023841393) (lf 7084306414808068325404)) (node (node (lf 1062952877965025444) (lf 7674692308155511570480) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15369789605) (lf 3309861) (lf 1080966176693944378))) (node (node (node (lf 1188972292462395396) (lf 1062947927746248716) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 139101174472885) (lf 7584194609) (lf 92369177608216)) (node (node (lf 33537319477275) (lf 8781442887394336833544) (lf 33537319477275) (lf 33537319477275)) (lf 184725470322766) (lf 136905708437688) (lf 131956697071716)) (node (node (lf 125905424130211) (lf 7674584209669826576410) (lf 125905424130211) (lf 125905424130211)) (lf 139103053717661) (lf 141304358904033) (lf 9150611967044938924060)) (node (node (lf 16174686377) (lf 9445669817824467091516) (lf 16174686377) (lf 16174686377)) (lf 7584145449) (lf 3178813) (lf 8855301945472603127860))) (node (node (node (lf 11543879812) (lf 936852081955274803) (lf 11543879812) (lf 11543879812)) (lf 70922862567473) (lf 132507057660081) (lf 116558702215196)) (node (node (lf 6241624093) (lf 5903651734897633214476) (lf 6241624093) (lf 6241624093)) (lf 1744981) (lf 70926889492541) (lf 7084306412609045069848)) (node (node (lf 15503515811) (lf 8707601881097975398432) (lf 15503515811) (lf 15503515811)) (lf 1056865) (lf 3227913) (lf 7084360464600666636328)) (node (lf 1098979476296319140) (lf 16846266603) (lf 3227993) (lf 1080987069293920352)))) (node (node (node (node (lf 548871) (lf 9298276037806919712880) (lf 548871) (lf 548871)) (lf 16711622837) (lf 1135039063399415980) (lf 3309933)) (node (node (lf 270361) (lf 9445363544462503018504) (lf 270361) (lf 270361)) (lf 14228717700) (lf 8389599349) (lf 16107536496)) (node (node (lf 1318945) (lf 8781388846397831544844) (lf 1318945) (lf 1318945)) (lf 1549304248956272664) (lf 9445872510601273245884) (lf 9150539907251877609496)) (node (node (lf 163834346553378) (lf 8117360116132747804708) (lf 163834346553378) (lf 163834346553378)) (lf 1153045214430625952) (lf 3293467) (lf 9150611973642008690728))) (node (node (node (lf 9463472261) (lf 1071955126732570632) (lf 9463472261) (lf 9463472261)) (lf 137451504287898) (lf 1974385) (lf 3539325)) (node (node (lf 10404369013426366930962) (lf 8781370829800298774536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 745539) (lf 1040503) (lf 138551351017536)) (node (node (lf 1335331) (lf 8707854071681992327180) (lf 1335331) (lf 1335331)) (lf 12839492374438441861148) (lf 70927023808577) (lf 810742501396086812)) (node (node (lf 1450151) (lf 8117504237917893689392) (lf 1450151) (lf 1450151)) (lf 16443547813) (lf 3244331) (lf 125357748748388))) (node (node (node (lf 110512261243017) (lf 1112503467505221658) (lf 110512261243017) (lf 110512261243017)) (lf 139100905906333) (lf 8657969233) (lf 105563317338136)) (node (node (lf 6241361947) (lf 8707709954294892953608) (lf 6241361947) (lf 6241361947)) (lf 132506252353737) (lf 8523833403) (lf 138554572243056)) (node (node (lf 95119098552453) (lf 9445525683944693301274) (lf 95119098552453) (lf 95119098552453)) (lf 1135028616763703452) (lf 141303956119745) (lf 9298275991627431346204)) (node (node (lf 483379) (lf 9445795918614033694780) (lf 483379) (lf 483379)) (lf 8120999977) (lf 3547567) (lf 9372026952319524274228))) (node (node (node (lf 945853788618670227) (lf 1153024870713393212) (lf 945853788618670227) (lf 945853788618670227)) (lf 106115557171361) (lf 1085498367919390896) (lf 136349911810076)) (node (node (lf 103914386186381) (lf 8117261023746805940236) (lf 103914386186381) (lf 103914386186381)) (lf 14832804051) (lf 114852675792889672658288700) (lf 8264898033328603856920)) (node (node (lf 26940786647049) (lf 8117360113933724549152) (lf 26940786647049) (lf 26940786647049)) (lf 8657838113) (lf 3178765) (lf 7084387486198430908456)) (node (lf 1515687) (lf 1941613) (lf 3277149) (lf 1117019164847833190)))) (node (node (node (node (lf 9518817198302440767492) (lf 806221308240166920) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12416524441) (lf 110621361578709332567834702) (lf 3285391)) (node (node (lf 101715631349897) (lf 6936669400828223897608) (lf 101715631349897) (lf 101715631349897)) (lf 15503909065) (lf 7852433461) (lf 116560312827956)) (node (node (lf 10625756967207516209176) (lf 8117360102938608271372) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 6241869851) (lf 8523735103) (lf 8855446045267516456984)) (node (node (lf 103915728511117) (lf 8117414159328276348964) (lf 103915728511117) (lf 103915728511117)) (lf 15772475619) (lf 3244321) (lf 9298239969427482083368))) (node (node (node (lf 1155205) (lf 806241099718197260) (lf 1155205) (lf 1155205)) (lf 68723839311931) (lf 62129856946225) (lf 12080144436)) (node (node (lf 120409073885339) (lf 8117306057544056471560) (lf 120409073885339) (lf 120409073885339)) (lf 1925339) (lf 2023639) (lf 123159530176596)) (node (node (lf 15235080355) (lf 9445795892225754628108) (lf 15235080355) (lf 15235080355)) (lf 139103322218715) (lf 70926889590897) (lf 6862999529118679597084)) (node (node (lf 1450033) (lf 8707854091473201627184) (lf 1450033) (lf 1450033)) (lf 7449927719) (lf 3178801) (lf 1117009267364134996))) (node (node (node (lf 900812294652502148) (lf 1112503467907874848) (lf 900812294652502148) (lf 900812294652502148)) (lf 9298023808194401632412) (lf 111225898279995991998988336) (lf 136349643374616)) (node (node (lf 2214830093) (lf 8707800026287440527368) (lf 2214830093) (lf 2214830093)) (lf 16107962577) (lf 16980598971) (lf 139654889193596)) (node (node (lf 8412526040113757855906) (lf 8117504225823265783834) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1576329145255411790) (lf 9482770506747171569856) (lf 837764099965665320)) (node (node (lf 1466515) (lf 9445723872015111913552) (lf 1466515) (lf 1466515)) (lf 1925227) (lf 3293515) (lf 8855446067257749012544))) (node (node (node (lf 10182981046451145162756) (lf 1112518864292118608) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 106115288670369) (lf 2056437) (lf 98967321215016)) (node (node (lf 121506840682637) (lf 6493974566855176880140) (lf 121506840682637) (lf 121506840682637)) (lf 135254360342678) (lf 141304224719085) (lf 9371702677753190219800)) (node (node (lf 97318121824393) (lf 7674692299359418548256) (lf 97318121824393) (lf 97318121824393)) (lf 70925010313249) (lf 3293453) (lf 1026930677478359080)) (node (lf 1466519) (lf 1639378441399517284) (lf 3211615) (lf 8855446078252865290324)))) (node (node (node (node (lf 10872832132) (lf 806234502379896840) (lf 10872832132) (lf 10872832132)) (lf 1531963) (lf 140203907735787) (lf 3391859)) (node (node (lf 101165338640520) (lf 8781343808202534502408) (lf 101165338640520) (lf 101165338640520)) (lf 15436792008) (lf 16712114357) (lf 138550545711156)) (node (node (lf 12953329817) (lf 8117414146134136815628) (lf 12953329817) (lf 12953329817)) (lf 16846135515) (lf 140754603131118) (lf 8855473066865280729112)) (node (node (lf 130304812884133) (lf 8707800041680603316260) (lf 130304812884133) (lf 130304812884133)) (lf 1876069) (lf 3178789) (lf 1080962878159061044))) (node (node (node (lf 1122313) (lf 936825696293617676) (lf 1122313) (lf 1122313)) (lf 68723839311925) (lf 70926084202577) (lf 102266124656698)) (node (node (lf 981886983818403986) (lf 6936768480020026228744) (lf 981886983818403986) (lf 981886983818403986)) (lf 909391) (lf 991289) (lf 131956428636256)) (node (node (lf 10773132748219717271556) (lf 7674566195271317061658) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 139103053766813) (lf 70926621089889) (lf 7084387479601361141788)) (node (node (lf 1369155863667154984) (lf 9445795912016963928112) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 7584145509) (lf 3522869) (lf 1135030262943416416))) (node (node (node (lf 17985404941) (lf 846775148047990832) (lf 17985404941) (lf 17985404941)) (lf 8523358271) (lf 141303419363537) (lf 11544002588)) (node (node (lf 51129505521677) (lf 8781641045777941495816) (lf 51129505521677) (lf 51129505521677)) (lf 14295916691) (lf 16846250171) (lf 9297861658262689251352)) (node (node (lf 8412526040113757855876) (lf 6493992592248802672672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6510321745) (lf 3227907) (lf 1026915284315570216)) (node (lf 103916265447589) (lf 876643) (lf 3244369) (lf 9298239982621621616704))) (node (node (node (lf 10268893331) (lf 5903588682303826657288) (lf 10268893331) (lf 10268893331)) (lf 1153027620096901280) (lf 2023603) (lf 125355600674856)) (node (node (lf 990879889489084556) (lf 8707583855704349605900) (lf 990879889489084556) (lf 990879889489084556)) (lf 8120967255) (lf 141304224522429) (lf 1008900884732313624)) (node (node (lf 6789194545579406164104) (lf 8117504229121800667168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 70925010214945) (lf 3227925) (lf 1135017068535447592)) (node (lf 1515577) (lf 139104127639781) (lf 3318163) (lf 9150666047623862812768))))) (node (node (node (node (node (lf 548869) (lf 9150621013826612281444) (lf 548869) (lf 548869)) (lf 12953526453) (lf 139104127590573) (lf 3195245)) (node (node (lf 1761431) (lf 8117197971152999383048) (lf 1761431) (lf 1761431)) (lf 15369576581) (lf 1859763) (lf 15033794656)) (node (node (lf 1319063) (lf 7674584201973245181964) (lf 1319063) (lf 1319063)) (lf 8120868889) (lf 9445872513900345000124) (lf 7896161310237346398232)) (node (node (lf 19998916642) (lf 8781713116566119088160) (lf 19998916642) (lf 19998916642)) (lf 140752589652176) (lf 3195163) (lf 9150593959243499175976))) (node (node (node (lf 106501) (lf 1112503466297262088) (lf 106501) (lf 106501)) (lf 103366643826842) (lf 17114718443) (lf 3375485)) (node (node (lf 1270046982634954770) (lf 7674566185375712411656) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 14027399305) (lf 16443547829) (lf 123158187999296)) (node (node (lf 123708011454621) (lf 8707800028486463782924) (lf 123708011454621) (lf 123708011454621)) (lf 1810525) (lf 70927023841345) (lf 8412471988117571960860)) (node (node (lf 1062946280693858444) (lf 8117414165925346115632) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16443613413) (lf 3326245) (lf 1135009372222488634))) (node (node (node (lf 9740061028098481635332) (lf 1071955127001006092) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 106115557073053) (lf 70926084186193) (lf 11543969816)) (node (node (lf 51129505521691) (lf 9445525674049088651272) (lf 51129505521691) (lf 51129505521691)) (lf 1513271053890756686) (lf 140754200477880) (lf 136354743648356)) (node (node (lf 99517413499043) (lf 6936768489915630878746) (lf 99517413499043) (lf 99517413499043)) (lf 1135030266232520916) (lf 141304358772929) (lf 9150666010240467468316)) (node (node (lf 106114751766697) (lf 8707854098070271393852) (lf 106114751766697) (lf 106114751766697)) (lf 8121016361) (lf 3350935) (lf 8855392017465150701620))) (node (node (node (lf 11544002701) (lf 936852088599216188) (lf 11544002701) (lf 11544002701)) (lf 70922862567457) (lf 141303419117745) (lf 123155772080156)) (node (node (lf 51131384569869) (lf 6493947545257412608012) (lf 51131384569869) (lf 51131384569869)) (lf 6241820755) (lf 70926889361469) (lf 900812294651707416)) (node (node (lf 1892519) (lf 8781388857392947822624) (lf 1892519) (lf 1892519)) (lf 794657) (lf 3260681) (lf 900818892795314216)) (node (lf 1098981675319574692) (lf 16040943843) (lf 3178845) (lf 1080989268317175908)))) (node (node (node (node (lf 286739) (lf 9372063014101892137072) (lf 286739) (lf 286739)) (lf 12953526441) (lf 1135037413930598572) (lf 3342701)) (node (node (lf 204809) (lf 5903651732698609958920) (lf 204809) (lf 204809)) (lf 15302459524) (lf 8389566565) (lf 17047060606)) (node (node (lf 1297089471455658008) (lf 9445471633052583362572) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 1549304248956256280) (lf 2089087) (lf 8265105198911463276568)) (node (node (lf 103915728511141) (lf 8707655926492527198244) (lf 103915728511141) (lf 103915728511141)) (lf 106993846205060452603936802) (lf 3326235) (lf 8855473075661373751336))) (node (node (node (lf 11074084997) (lf 806229005090111500) (lf 11074084997) (lf 11074084997)) (lf 1548349) (lf 7584211053) (lf 3359103)) (node (node (lf 10537361555) (lf 6493992579054663139336) (lf 10537361555) (lf 10537361555)) (lf 876611) (lf 2040055) (lf 139650862661696)) (node (node (lf 303139) (lf 8781641047976964751372) (lf 303139) (lf 303139)) (lf 12839492372788973043740) (lf 70927023743073) (lf 837764099160358940)) (node (node (lf 1958065) (lf 8707800048277673082928) (lf 1958065) (lf 1958065)) (lf 1099008066820260004) (lf 3260715) (lf 131954818515056))) (node (node (node (lf 92369178402948) (lf 1062947928685772826) (lf 92369178402948) (lf 92369178402948)) (lf 7084401006900703232156) (lf 8657969201) (lf 13423018008)) (node (node (lf 33537051025421) (lf 8781496930589865377800) (lf 33537051025421) (lf 33537051025421)) (lf 131956429430984) (lf 17114833147) (lf 139654083887216)) (node (node (lf 125905692598437) (lf 7674692296060883664922) (lf 125905692598437) (lf 125905692598437)) (lf 1135030266232471708) (lf 141303419248833) (lf 9372062967922403770396)) (node (node (lf 1482931) (lf 9445804925813288452156) (lf 1482931) (lf 1482931)) (lf 8121098281) (lf 3162443) (lf 9298023806540972556346))) (node (node (node (lf 5704491033) (lf 1153057306910392380) (lf 5704491033) (lf 5704491033)) (lf 106115557105825) (lf 1153054011731607728) (lf 138548935098396)) (node (node (lf 121506572230797) (lf 8781343810401557757964) (lf 121506572230797) (lf 121506572230797)) (lf 16443482325) (lf 139105067180253) (lf 8412471985918548705304)) (node (node (lf 3288670245) (lf 8707655924293503942688) (lf 3288670245) (lf 3288670245)) (lf 6510321745) (lf 3195149) (lf 900822191330246696)) (node (lf 1515671) (lf 13429788193594314408036) (lf 3293533) (lf 1117024662405972080)))) (node (node (node (node (lf 1204357) (lf 1112466082901360648) (lf 1204357) (lf 1204357)) (lf 16711622825) (lf 13503521126143666995278) (lf 3309935)) (node (node (lf 828750302635278472) (lf 7674539163777948139528) (lf 828750302635278472) (lf 828750302635278472)) (lf 15436792008) (lf 16980582645) (lf 123157382692916)) (node (node (lf 10805813401) (lf 8707655913298387664908) (lf 10805813401) (lf 10805813401)) (lf 1007707) (lf 115457138711704186634747966) (lf 9150593950447406153752)) (node (node (lf 130304812916909) (lf 8707709969688055742500) (lf 130304812916909) (lf 130304812916909)) (lf 15504007331) (lf 3277089) (lf 837768498280611892))) (node (node (node (lf 1351813) (lf 846775145632071692) (lf 1351813) (lf 1351813)) (lf 33539064504349) (lf 8657969263) (lf 16107044931)) (node (node (lf 12550627475) (lf 8707601867903835865096) (lf 12550627475) (lf 12550627475)) (lf 1917146) (lf 2039929) (lf 131955623329876)) (node (node (lf 1017911383462019235) (lf 9445804899425009385484) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 123709890977949) (lf 70926889590849) (lf 7084360458003596869660)) (node (node (lf 62126769446953) (lf 8781641067768174051376) (lf 62126769446953) (lf 62126769446953)) (lf 16040911075) (lf 3211569) (lf 1117010366875762774))) (node (node (node (lf 1155085) (lf 806241101328810020) (lf 1155085) (lf 1155085)) (lf 9298010295745849426076) (lf 141303419363565) (lf 138548666662936)) (node (node (lf 4093911069) (lf 8781587002582412951560) (lf 4093911069) (lf 4093911069)) (lf 1728595) (lf 17114816747) (lf 6641530511643681980440)) (node (node (lf 8412490009117514285188) (lf 8707800036183045177370) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1576329145255379022) (lf 9482770506746634698944) (lf 109962706878504)) (node (node (lf 1482805) (lf 8781713142954398154832) (lf 1482805) (lf 1482805)) (lf 7449976939) (lf 3342667) (lf 9150593972437638709312))) (node (node (node (lf 10182981059645553180690) (lf 1071971072536854608) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 141300197695649) (lf 2007267) (lf 13423149096)) (node (node (lf 121508719763613) (lf 6936696424625011425292) (lf 121508719763613) (lf 121508719763613)) (lf 6510272597) (lf 141304224719069) (lf 810742501127651352)) (node (node (lf 101716705222821) (lf 8117414157129253093408) (lf 101716705222821) (lf 101716705222821)) (lf 8657838161) (lf 3326221) (lf 1035937876733116456)) (node (lf 1368215) (lf 1639378441600868452) (lf 3244383) (lf 9150593983432754987092)))) (node (node (node (node (lf 1089541) (lf 1112479277041090568) (lf 1089541) (lf 1089541)) (lf 4094124059) (lf 16175194347) (lf 3539315)) (node (node (lf 828750302635278472) (lf 9445426594857286320136) (lf 828750302635278472) (lf 828750302635278472)) (lf 1884374) (lf 16980549861) (lf 105565599039546)) (node (node (lf 15100813465) (lf 8707709956493916209164) (lf 15100813465) (lf 15100813465)) (lf 14832853147) (lf 140204511772910) (lf 9150666008041444212760)) (node (node (lf 130303739076749) (lf 8781587017975575740452) (lf 130303739076749) (lf 130303739076749)) (lf 7315693605) (lf 3195173) (lf 1135006073687605300))) (node (node (node (lf 22541666164743) (lf 1112503466565697548) (lf 22541666164743) (lf 22541666164743)) (lf 68723839311901) (lf 70926084202545) (lf 1080987063388209219)) (node (node (lf 1286173) (lf 7674638242969750470664) (lf 1286173) (lf 1286173)) (lf 1712209) (lf 140754200477940) (lf 136354475212896)) (node (node (lf 10773348921001831055364) (lf 8707583863400931000346) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 139103322218709) (lf 70926621089857) (lf 9297996768450533867548)) (node (node (lf 11879686313) (lf 8117504244514963456060) (lf 11879686313) (lf 11879686313)) (lf 8121016421) (lf 3408183) (lf 1080989266438127716))) (node (node (node (lf 147336437276676) (lf 936847140595564592) (lf 147336437276676) (lf 147336437276676)) (lf 1581121) (lf 141303419363505) (lf 98966515908636)) (node (node (lf 51131384602653) (lf 9445723832432693313544) (lf 51131384602653) (lf 51131384602653)) (lf 14698602707) (lf 16846119099) (lf 9371648634557661675544)) (node (node (lf 1384615) (lf 6936714450018637217824) (lf 1384615) (lf 1384615)) (lf 8657838173) (lf 3318163) (lf 1035922483570327592)) (node (lf 846777897163571364) (lf 1007723) (lf 3260753) (lf 9372026958916594040896))) (node (node (node (lf 1253527) (lf 6051162634893771505672) (lf 1253527) (lf 1253527)) (lf 1153027620096835744) (lf 2056419) (lf 131952670539816)) (node (node (lf 990895282853224602) (lf 8781370831999322030092) (lf 990895282853224602) (lf 990895282853224602)) (lf 6510272537) (lf 139104664527069) (lf 1116987275789402136)) (node (node (lf 828759099802173604) (lf 8707800039481580060704) (lf 828759099802173604) (lf 828759099802173604)) (lf 141302345474257) (lf 3277077) (lf 7896161319033439420456)) (node (lf 4362543157) (lf 130307900350637) (lf 3342687) (lf 9298240000213807661152))))))
set_option maxRecDepth 524288 in
private def p18920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a26dc4db0451171e00581888a2f0c64256c027144d0bf618482fc83b712b428b41cb8396076a26ac1d109a916ce2e385b28b4f171c2d3458f8b8e163a2c1c5c70b05173e31285ce8b3f18942cf45e58c5618722eac62b0c510e3e310838e802b188400a45d38c4217922aec6230ab9174631185f288e7187c239438f8c020e3a159c5d30565173e2e882b28b7f1754159455d8b9e0aca0f4c5bf03d100562ae801494130b8451b4a07895e282a30ac4af140d184e2598a08845b0744116451f8962147a262c4af098912fe25784be8a3b12c428e406d83aa01b20f1c1cf03c50536259814c877712cc1dd413783a604da17ac4b505e911f623e8a4e8bf310641aa86130c2a17e2513c0c900d2289c02f4ae58546014a571c03705de2b861d68292959b0c745664adf89761b2a30bc1ad03f517f62fe861695bb0f6451c4adb8a22106256cc56d00bd2b560118ad495af03d4539456b8b8e15aa2bbc5770b8e178c1624a93868a2a4a56ac08f00852b4e1bf82d493d313a4196415d81220dc408a415583d211cc4f485be8033057400c815495a30b6c1924acf821207ea566c31b09152b2e00780ac954b062c2e6c5b10b1917060f485cd0b8129d62ab8a750ab1161e31285868b2f2a942cb4ac98b260452563c5630adf18942b74ac5829e0602561c0990ca52ae60118ab8958300dc1474abf89b2146a55ec4e907e50116010804495770ba403a4ab784c62ada115c1d104552ae6048804294bf0aac15484e914bd2ade10f869e956b1abc353852b0d5516162c280750c4615e2559c26303752ac607080e512492abe07f806294bf297c1f9461d8c3a11ca554caa901592ab610f8896955702443264aa9801e0632213c427056d2a9e1ce83f0954b18542b34aa385d20caa04dc07f01352a860488a8293cb0d9c4f24a9f86562a762f485da8c0f181c31285da86170bcc1854a9b80ea16e62b1857b8c4a15ea2b2c6210aca2a0a024c023009206f42b286210b712a6617782ed07d12a5e02f808f0ae2283c0244a95806e0a4a549c34705de2a461768a7a951f023403a4a8d8aae154410982788afb18842be4a8b80d202b2544c15f03652a1e0b98a85811e2a0e0118048845307441144a818b0a188c2c84a7f805a014a53ec5e30b37171c2cd4a7b856e0fa61f483e709150446131811094f301a40394a7787020b4253ac4970a15135626a822894e700b40314a7186ce024408a4a6f81d2018a536c21104f129ae1af832c8bdb27fc302445d8c1618542f68a6a870b0e1422e4a6b85d20cba534c1a90d19299e2e3857694cb18542cb4a638b6e06ea2d4c5a90c4616d22f4c6250bd129861bc82ca94bf182c4fc832c86fb0df41654a5d81be0cb252dc5770b8e178c1654a5981ea018a52bc02100b5295616581bd14a716ec2f04a518bb60b2a527c1f3090e0eea022c0590ada15bc31186250b0a158c0548009008928ae07b812a8187030c5158a3e8b1718542c54a4d82de2812525ca4700b509de13b81fa949307540e9801c948f277c1f9467782e619da501c02102e6280a522c4e107e516ee2fe85ba9487178c2f882c305520caa520c36306ca0d6c4ea4a3f804e035402c409b80a6014410a809a947b041c0fd4a3b80620a3a51cc02700be277c1f8460d8bfa183220ec41d056d28de04282f48ecb12c43b2451b8962146a51ac1cf0416078a22ec45d05a928ce09789dc8baf175c1594a3180b628be1618a2d8aee171c2f14a0f8c421592318c4af141d131e25784c6844b189430341cd839a0892317c6310c5d28ae2b686230b0a28a603480a8944f02a44f0856c8b97172c2e6862c8b8718c42e144c1895e1302512c453089210fc4eb44c3895e130a2dec0e511d915862b085bc8a3312c42678518848b073c12282070946078a0f3c1cf03cd288e087856f0c4a164a510c4a30a0d1db6257849d041a13023b2c4db0a35079625381e483c3073c0f041e5839e0792392c3d907e515fe37f83030df1143630a857e83bf073c0ef45098a1a11d4284470d8e4a1d9411b876c810312d404082d905e9126625784990e19089e0e88226943712bc50d4a1f8942142a387c4af0e1d28762598165072e0eea050c47509020bc204cc0a103de026250dc2170936131250cc7d9100214fc401480d8fb62034293880e942f03d450ac03500c5180e10a81828abf157c3014a13833e00cc0324a11841e09ea507c213098d283601a828e8e2712bc3894717806a0192389c217098d06160c88064830306040f681848e1b085c26247078e0e1c3438982f70e2d282e10c84c68e1f0864262470785fa1c3c17c870885fb0bf418187069413059c1c883ba940f126425f4a058052280e02d81b9140315bc31285b682a3014c0288087042a05424ffc6230b5127f60b981b893f715cc4fcc6150bd927de0b8813e93eb0b6c24545b18abe16c24f9c3e1056d27c623282d48b4b17f42d249ef88b20f8420545ab8c4a16aa4eec02913ba016a4f6c3db0311130e24b84c293d708540bf49e98c5618724f3c3d907e105e60bc805293cb022c08749e38b52188c2b649e18c4616124efc60d0bfa15d24eec13f0ae2168631085a090170e7c1f84151896605840fd4145828a054400e4793842a020404e804d05351e463c9880b07961e423c9c3bd07821e4a0a6c1610775050e0a1814d0039) (ReplayFast.packedGroup 6 0x13262648b6f09da175431947f383d613123f8c3630fdb0ae416447e982e605bc45b462788ae10222e1c5c30c4d1f9e1e783c50fd91c1e25984b108550bf638382fd0fce0bfc17d87f68fcf1fcc18287f885fb0c1c17e83010fe11dd63ba87e90fce0f343f747e987960f3c3f447758ef21dec1e4877496fb0ba45be4b8387ae0aec2ae4b8188960b1a5bfc43507e52df6071862313f60caa5bdc5db05892de61b782c296ef03e40ca8066948f291c02f4af3862a2bca5bac2e915c9175e10f85d70b66062a5b9ca2d058d2dc61ec818c89a7108c0fdc1670775058e00e8a4902c607ea268c4d109a60ada4efc029073e277a1c0c38105a92dbe26481da96db09741354b6b87c21032535c31314d52da6014805a96cf0aec21c82c493bb0e7c4ee434981d60c7c1a44b65856a0d220bac1750bb5299e5338a4296c7008406e8058963b104420584d116390916122801890cf2b94189886696c312141f54b5f87ca0f8c17782ed09152d76047807496b70dcc1614b5988862d5e1ec839f07e22d442d3c5a70c1d2d562b585e296a713e41a34b51825e04fa5a7c02113bf0fc44ef805a969b28b402d4b4b858a180630085da96930e4414d491b851a0a6417682f48077246c505803a968f0e4c0b1813696630f642ae49bf844a164a4d2c3d90b9d264e1ec818892eb07dc0d94043808601d236fc5110dbd010e0048042815301a405441e981de018a01dc91b006a07a401d48c9833201920a8c3cd061d00ee01d89751192022c0a889bf0132264c4d281731506159c5328b308b2f165c08749c386460c844a7c3a1074e122a433c9f90565054648d803510ce054448d8b45129e01a4464803b013225d40468993134a05cc54185630b0e02a24e0c1810c89264e48d8035030a01944c98199035e06fc0e181711382270c21786f08137026c0284b4581de28521cbc035030905960b28397026d0546151829902a20a6a5a1c39d13b9289e18a80a906c227845134b4196660caa59fc49f075d0c2e185829e967b0c6459dc2bd0ab92cce2c185f082f300bc0bc4aef86c22bba48dc91b007625d406a891b004e2cec2b98a65007625d40468b329677016448d4b39881e0ce415b4b3380762ccc4ba4b37812203543108b358ae62994599c367021d2cc601d897506c2043a061c319018502a618c80a8965f2a040874b2d871a1b02547c2e9151d193e046864e965702643214b2980d201d2590c08b0c9f02643274b0f869a135405e486b8756124a0bac56f147d00ee01d8a1502e918760cf803300c116be0cc806682eb16bc5908b29012a05d430e803100a6057c0bf461d96422c3a0bac86b10ce16bc5948095164e05d430e4b29964216bc0188050964f06c451e4b2587060d2a591cb1f02662192590c2a30b5d2c7e1f28b1d87c6122a58dc4a703cd2c6618f82b6962f0f6c52b8a670bad2c56071822296272b3424583e5056d2c4624282f4961f2bfc30e401b8036055a57fc3ab15812bee10681e287bf0f7c0c545af923623242d789a515eb05cc5808a5695d7032402f4ac782e610ec5144a3787fa0ada514c08f150615a42dd81b88b5f1874433886b035e270c08283db129e0c645148993025e06242d7858b0bc928a61d5803703262bfc14949f78642122a4f1cac700b521a627f8865959a0ada2f2c0c91451124e1f0819315f500ee01d811707bb00c457a42e789f2102214ec2a3075628ea111c029025e017c110c9e313d907f601881e9854628da0bac03105462bd451d8053074205d41dd829c807727dc30e8a131326232401180f5137e03a44a7831500d202fc1f6886710ca21a4435812f15d616342c489e10b4a16c42f381870312088411182af07b60f7400a89c3007200ec0d881af147a26940fe816d03d204fc09e85d509261794173832f06560d7c2754b0d841212a40f14b0b83321c5a4fbc9f71192246c01080bf0c3a2c2c4e183e1035e0adc4d281a3062200dc1d5817300be0a4c2ba857305ca0cec2dd89f9137e06e4197842d09c21022585c91b004202fc1ed8b0b134a017c2ba85bb087627f2585c0bf0c3a064c4c98b05825e2c12584c03707560a4a583c1d700f1133e267851e96070e441dd49f792362c0c4c9812f017e27dc1ea8105129e062418c80690b5e162c05449f792362c0c4c9861d119202fc4fb840f056e0cf457c4b0580be278c0c449f7825e008402f839d0aea16944fb4b038c3a232401080bf10ce21ac01b83ab05262bfc4d28173152d2c062b88a0f15092bfe0d781ad020e28f40bb8157143a0a7c57ec2d905e92bee22d840a95f304140804af7895228d2577c31306552b961898ae48f27299c02c429d8f260a72283c4a10a0d187630e891b142a187448d80e915de0aac15489c1057a2bac4e1858d0c1a16c401a8107035e2694222818907e204b41ce801d05260b7616e806c95eb0a8c0284af380d203340544aef8c3a246c50a8105129e0c6430e891b13822bac2c5858d0b622bba578c4df04552bbe1ec861f05652bb6041801c95d702fc0748a29129d2ba607a806695cf04bc0c44ae586b60caa527c4a5075d28de146805101020a62513c5e70655282e05f8a148c57003c0c4413182620072314c2b106590eb61d283ad091518960188ae48c47038c02e46218042016230fc013031118760828517129d18062b785f3804e)) (q (ReplayFast.packedGroup 6 0x1b262d085ac8d7326942ed4603866a0ada2c1c2b916f115ae15c806e891b0bcc18640a9818202a2235c19f081d0b26521856b0b06010a0c2c0c1165105860c2846b00760b244e6872d02c211c43594185891a00d4235803b059206144e64161891a11ac01d8035059227340b08185830a2664281c0250a050586235803b05922734221848d0e2e00f44d5847102e619fc0c0814f0e261b1436583bf0d920a540b086b90c060c04329446b891a11ac4d58717038619d2235c48d08d621b61508a0c8cf3126c25f446b891a1c5c0b9897b036a00d401e846b051a1854562867f0cf21a0416683030cf511ae1ce848d006a018c05f846b02e625ec16489cd10de21b41728283094a0b441ac83331392273c2db81b8939f17a4112832b05620fc2235c1b5059211ac33a497b859211144e6433385da0ccc53d4923857610cc162448d9246123401d82c9139a0084221897b135606bc4e78b3985762eb24bdc4431405123649182a1091a266456083a50536134c169448d859227340b8848c8f33159c023450382e22d62167c32b057227e428142c98f32248c16489c9059e00ec1b7897b161226640b88b0b1356282e5cc89e396aa2a124bdc2c913920b3c01d836f05ca25ec521856b0b062716011808f008525ee3cc8a0b12451e6616489c9059e00ec3abc36f0c46038c1748a66859f0a8416982cf08ca26ac1508aff133205b401e8798859f0a8457f82cf138a19d615082d2859319d415082c9059f119416942c992f621bc43682c905de2c7c33a82a10eae0b3c19982b68eaf19d41508aff12f621bc43682c905de2c7c3ab89c5880628340d14757807a271423289ab030205cc3ab49c5859e0cfc206467592f60b24437886d05de2c7c33a817302e226ac4cc83ab03262ce233ac03b10de21b41778b1f056e0c744a78a8516aa0ce420482b906c619d24bdcb09133200940b8897b0d32248c4d1c9e3150925ee164886f10da0e9c1fec3a116250b2624282ed06362c244cc81710592271415089a3053627cc15b814d07fe1d5a164c2ed161226640b8831b13e60adc4e782bb08722f8c1fe834d068e0d6408d897b177a0b225f1c6991696248a5f0c03105460a3205dc0bb15e1277601882a705a2047c02845cb86262cea246c12f13b909ae26584ec840b08142468235099609ac2e584ea8a97152c10984c29597125c25f418793fe27840c5818705622b2a5efc4fd0695083624e820d09890786106849d03c12f7623184fb08190846282840c824708440918278815b0c5410f80ad0b9a2f125edc3db082d080e0dc820303752f6607c8bc697af03bc0304bd581ce01725e9c36f058d2f4609789ec8e1f1c3c0954bc780662f1a5e7c373058d2f36019819b00c92f2e18a8b8d843e2e325e4c26301be05725e3c19b00c12f161ed818a9787283c2ee8a60842b08540be4bc196aa0b2a5dfc29905e60d4a105c20b03bd2ef62ee8a0f15412ece1bc8bb2977702340874bb987b604bc20b8619031110562f08b9f0bfa0ac420a4bb786f20b025dac31501590cb654e832c976705d41654bb1943a0a6a30cc5b30c312ebe02385b900e52eb65a682c4945709bc51542af86de0ba419585e713c202b2156c2ad00220abc056821f175716342d8818c975303cc0ca8060815b087c06980ac841308240ef4ba781e601825d2c0df02212e8e19689fb93f601721d4c3a90746122a5d0cb730c452e7e2ec85d106a91fb61ae87ec973b082c04e4b9b857610cc1634b9988a20b2a5cbc2bb05890ace1ec821f056616fc2c585b1015a003c5b84b958342019a5c9c26303792e4606f8361062627a25c7c0db00bd2e364f080aa956f112c1ec8a2f858e26f630383f093470a84145498984d219924adc3a1074e2b341a3493585b21f9e04382f48f670a8414647938f2617c23ccc1810ead128625082f08e630de4044c09101120b2a36bc4fb08211a6e2288a028d3300d414946958f760c1c3d94675885a0b1a332c37b0229140e2ef82c284fb042c0f7827c89ef28bc02c449f95aa2d54164429183b21b5a044cb55150501c63368669079a196a037c36b0585012e251849f0096125c03786750d360f3434c406f89ee13fc28189cd03b22b8c4d1404b8a0613fc27b84a30942127c23a804b052201bc016829280df27344718089131203d403180710066268c0ec869500de1922044c023139a035c04580890ac615bc2bd87308523140c27b84ff126a19944718021139a038402c8571141e0a42332c4a1093e00c414940718c86197c03886648523023c044c1691505012e27f84f70096238c04481690a062734250849f1506158c2b782908e63273402c89350e6207644d18397006626f403180f501de262413f895b04562ada398c65f00e603bc034895a85230a4c00f8035126a038402f404b8942127c026804b05211cbe07c80608e5b112c22389aa84671cbc119872d04621cc2119c72f046608dc3cc47778fce1dec1e187768f430ae41b182c28c6701a4013863301591e5e17a829e8e5f1cbc3cb823b0f412e1e0ec88568f5707440e78b868f4f03dc12a479f971a1eac3cf82310f4d2e365c687a104721e625c6c235047a1e5a03ec07d00392e2e211829a971303dc27e834e970f03dc13984fd04a52e162c585de96df115c5b547f9810a00723fbc3b7053d18ce2c5857300bd) (ReplayFast.packedGroup 6 0x147c2a84bb789f610225dac05b0ade176c3f846ad81f2285234fc0910c891a4e349869f04721ab23e1c23d046a1f0a5d8c035033e206a5c1c2e5073a1a620a0c12f005605025b0c19501fd214627d82509037074c0e783ab02b507561cf844307e1025e04b81fd1036074c0ea82b906c60b0c2ee8a0f003a00dc4288b3782e22a1259ac1d9043e1a422b5c9e115e5025e0fa810b0ad6025c414c5830bb617a406c8b748ad707f444180bf01de0dac15c84f7102a022c0878a650bbe15aa27bc02709ed025e0fe882906d60afc0f581f50116025c1c48650959f074c0ea803500391d0607788828e7b1d0411c873c95730234324406183420182441c31f17ed20f64f08bb49073131417e463982e22a0a2e0c2991762305a2cbc597150511ce06f8c7a82d7083412840b78b8205ac1eb81fd013231541bc808d016e221c1c480d908e502de0fe85c102d631540468379102a026421982bb07da104c5db85db0bc6161c2cd80a910f6043c05f80d7110628bc43f8037016e11a41c58714816f063c601827109fa096412a81dd016e2b3a246c3b1078e123414f45c182d60de45cd85dd141e17642e08ab9056e00341888b828b830fb420985c1053e021c2e5c2f509022d822e0c379173617842fe8599876230ca0b5c1fd02d6221424ac08d166911ce5ba86390b9505ae0b58357811607f404c831787120a061b3865082d707f459b80991076300c045841302d602fc06b80c1007623ac18f82b705020a7c64581f703da185a140c367191213f4043820195fa0d320b5c16b053e0ec44f282bd085e0f5c2cc85fd082d05ae41e883907ae0bcc1b382bd0046022c04389e505ea164c2c8859505ae15ec2e88a0f0ba6010c1a9835715062ae45fc830d092a0c5c28a816b0402002c01c83cd078e1704140847299170e541dd4b3581aa2cd451f4c89882624ac1c5851d0a221c62643c36113a930ce2198c329577003c55d4c858bce0cc2641cb0b1155310e621860d0bc22d9a640cb0b116d272618d89c898ff01bc455420b8d06082c3234bab843e2eaa2e5c5cb0bcd31f60728c7b89d20cc263cc4a303cd31de58f8c5898eb13f44cc4c7380522d365a687a0854f27741534a9d953a2dd2638c39d16a128be1ec839f088628ba637ca3f0ade176c2b54c4f81c6188c627857298db00c45244c6b8052017a2e6c5cd151531762318c5c98d3287409b8b11053d319e0348bea8bff163c2ff4a2d945a2d9a5a5c439169531961e5813c9673009c59c4beb8056035c0ec8072975704bc5f541758632032c10f812f07b62eac545414183b20502037c17500dd181e3038c42989f27e45ba4951889a24da3f7c0c912a11e5e2268c4e8913122423e87968fd7141461f47778eee1fbc3f583c70ef1225607080c91129318e158818c98c30c54197403f827a002401f807298bf035407088a48553087c15482ab1551317627c83830aad1b5e0cb86d698b70ad41a64c598a0a103a62bc17116a12b3e0988ace814f087c5b8800f014d15262a4876c98ab05d44914ab58a1e2ad429685330d7d1b263648b5098a70fac15b4c51864a0ada5f8c18f17e1313e1b482c0989b27e41974c4b81c200ea624c60d0e4931161128c44988f12bc258855880ff01fc0954c4587ae10cc1f94c4387ae10cc1f84c41843e033c0c38ad8987f0c7c078834a967310cc59c4b3d81922cf456c4a4781c6138c5234c3d826600723a1c3cd0e8530ce15d8c32974f00cc5d34c3b853630e60b381b2986f023c0668074986b06a43d74253843e2f1210ec21d09c2094a619c3d7082d1ae635c87ec9863181c1604ba783362e9a2e7c3190b9e1842617c1a704b130b6504829e94f3031404581d914f12a061eb85ca822309944c140ab818a02ac5408110985710d40dd4c2997b200ec608c263179702346084a4581de0c7c522834c81a7034c5e5422b89ba08aa613c3b9053d02ae10f80aa984b032c5454c2382660e6a1e8c2f907a12a9655280a69843073c0e98158983f03e40d24c1d858a294e52981b898370e744f34c0f8106303a60cc3d915cd2ede21982bb176d0ace18a80d3056504460628110982f282400e4c1587b22d442d383f4960f2c1c0ad4c1381de0c7c1a64c1181ae04522c2c08b015203040348584981f02dc0854c0d84d206f24dec9bd14c1006e0178a48802f005c00d4c0b839e074c0ad4c0984de0962603c2b5081930160838616980712cc25a829e92ef038c07089769803065c1084bff88120ad41a34bfd857610e41604bfb8152225a2aec2b9063215720e2c1c500312cee18983db16752fe60458ab9001201ca5f8c17717e102ae18c80aa97ef07540e880bc93ef0c8c4fb4bf5856a103a5f9c4a303c52dce5b9805897e3077400c4bef8d9204f256dc2bd15b5081629b82048c6703243194a27818e289a156c01305592e3e0108b8e871f119c569428185020e3a5c4c38317112fb601a828c941312d45044beb87b6063236ac5110d5f1b4c35785370da92fa60f1801882f30a940bc4be7854a0b4a5f2c31f01d60d2a5f1c50513312ef6189835296b30e440a64b2988860b12521c08b00e5273e2ba85f2939b0a8c51d49c9863a253a4d5c44507e1266618f80f1069901960d08064854f0a9c018809a91a3176c3d0416182c207f4468497b86f22e62437c56b170a02a2396c1a50e2d))) (q (q (ReplayFast.packedGroup 6 0xaec21c8bce8dcf1b9c58581908dcf0b4c01d81af119e10cc1ec83970dce22c44ff860510150b4e15082d28dcf0e5c57388b08ccf0e0c27c834e8c53009402045b58b6a26340b988b48b6b05bc0b888c0814f161c2d580a687270e7c4af4137872604da23fc48508fe0c921e3c5e9044a18a21e2c02518ad0e6609b848508fe0e6462843c3878a1e321dfc3c3078e1e2c1df878e878f0f341e3880487870f3c1e183c90f11027e01e809e8837163c30743f98b4e279a157c3f9056d031e06389e4809b01341578919020a145c4a642af8836013433389b30b6a25340348ad713720c5450a80f302c202fc157466788362774026441b809a199c20d870514ee26e2333c9b30dce199c48c4705918e013438289b30eae246401a810500c6253405f87028dcf1b9c46347058836313c48c82d385a628322ffcaf30bfe2ef2381c069062a008c46646e78046013401a8a17142a29bc4dc80f3129a0ba40b08069186e1ad641e85788837106c46386b51232285402680bf01ea0b244dc46b5854226cc333c04d05720d8c27b80c9020a2532026c04d0dce106e15089b2809b25cc04686b500620a34153870305ca106c0b08973009a246406a8027136628fc1bc85710ae615f4532807b17960e2c11e8667068a1b02381c41b12e6013448c80d51372040c1b88667054e0e3235ac70312e5106e4b9804d1232035420d89b90d6a26cc51f856d13c20dac054894d01e20e2c33347039642231a373c04d123231bc4b946b5854e106c4dc8973009a246406a88c7011628fc2b689e101522534358c0f11655106e1748973009a246406a841b136628fc1b98a66883725cc026891901aa0a9c463808b146501360268675009a00d43d986b1118e25cc01a82e5083607a42c2894c8837013438b80a108360a8450684a508060bc424282db18a5106e4b986b10132023402687170cf221b414184a5158a1c1417886e705b60f1c15b841b0e051ac6153804d936600d44b9804d03d221bc4a6404d942a02fc4d9897313720dcc04682c905d20e3446386b50d6219441418679009a1aec35f83cd0cf52a8e28486c08c0f181c5cd4a7f81b20b22519cb63139715c42e1ca0f0afa010a0e6c5c30399271e21486128a8f151c28e47e183da07dc04f405580620a8c02a450f8a1e1f82229c03708a51616011858484b7300c602420584b608124d4c3a317751b5e23186d690a7025c4294873803e21ca2fcc2bd0bf1105615e8414932f008c5d740438046010a4bcc4d7056d0b4e14d8b5905a515960b9856492a70bc416c8298923f05b4519419183222c4401d48cd85d21cc45998c368e630dbc551419192a625e41bc808d03222aa448f41918e6223344cb81910e2d265e38b8731119a273415181a5029e29fa0c8c19110311cc64a98979132e272c0d789c70e6226a24cbc95312f20de44cb8bfc938f06bc0b989a8932f254c4bc85db0ade265c51f891e932f254c4bc80910bba283c541817313520e5c04885dd141e2a0c0b8899692a72bac48f81fd119a254c4e38a15017e0b22575cc0712a70ae41b182c30bb615bc50b891f03fa2334010810515d6254a603c757138d2cbe054836b0182022c597468f825e05bc3474bf981660ada5e3c1730e612eee09983b707352ede23184f9180e23425d1c02117591cc622887308593008c1b7808f05911a3e21d868e972b2afc2154b8b84d205825bfc3d716fd2e1e2278c0c96df121423b82f096d30a8453b4b598846184a48dc7b306820b42408c0311236021c14c480d81c62e8a29cc8110a722032409c7e10d5d14e640885388fc31f84406881116b11f8629485310a4a1f8229cc5391025204629f852d10212d6629485230fb9204629b8810966b0d9c5dd4b1185420a6414d82d3010e2c442694b25884a059c6454819939a0a8c5a48818955303545118a3e91d303bc2d748d189f22c9242ec69900ce101c1a64851929e2832424c0e11471211e0d0872e85930ba4164484596be0ada41bc29b16b2014a418c3d7086a2af2417c2710aad20b6230867490372e2c1694819939a293c5f0480383421c5a3f1c0ed178d1f6610f81870faf171412046298c520fd22d9c4bf098e11dc0f683ba8a8716cc2a187d70a62200a2a1c52f0a861f8a2d9c53f0a7a14a43ec43e3923a0334474439b87c60e6a16ec083015e0b72170c4f916dd0216170808500d9163e2c785b315511dae00289ec890705c4241475381e62e52350c1d90ed51a0e350869704721b022dac0e914e512b65c3885c88a707cc0f5881b08a6064c0c1448382de2082229c1d3039e0eac0ac401f803e292201fc00b007d007e018801f105600c401b881d006a20545b485750b6204bc4f6882d07c20adc18880350062205404b8105095a206200fc845006a234401b8831006207cc0f58483108e06bc0be883502da007c41881cf034620dc0ec8752803f00d41f08451006e20c40b6812f003e114c4ff818905563072229c5b50b3a06e45a8842d08a60e745db88488907025c34184828d1f27b42d4c5a903711a0e20981f3106204144178683106e065c0d9468383a2073c59a44839062120c209851f03a2073c5fc86830d1e20d40ec8511106e2124137885091a3007c5a6484f8ade2342422c035012e21140828517109d30ce0d3867297f306d40f981eb027205b40be867297ef) (ReplayFast.packedGroup 6 0x922373c1fd0dcd143e12f850e8e070334381403f85be1f9a000c001007d1eb60138b3c8a73009c523450f8a1e14e23d3c0d9151d13060118a42816f043405b42cd804a29e20ffc2cd0719072e0ff81ca88f707ac23d84c082a712a40f34147828e054c00e473f91d60334492473d8e7a08c411e873e8f2f0c7c4f94731862a0334398478d85721e5a3c5c44d009915fe2bf80d70f1512ce25984af0eed1dae3b587ef122915fe4bb878b01ca23ea184c57f060a0c243da478b8f16035406c891c8f1725dc47b40b1848602c20e3c20f038e09e2215c57700b9059e0b3842a8efb0eac20546c98d922f423b2cacd13e51b560ce8410890f067463b4259863a13441a6413f827e032458881fd112a1dac06a80ff004e02fc24385050efa09bc0cb82590f4e2edc3b4876d0eca227c36a889c8efb225c449870f88a21b460138bb4890f225c243889a8d570e0c5ef449b89361c3a293c4bb0d5e1b4429386aa8ef72f8417682ef139a0a8c018831d052e29245a4848a86ef0ddc5cc477988962eb23bac6150cf20a4a3b9c16f16a11d9e1b18a30896b2fd41a54297896a12cc14b41dd93922fd209fc0d5019203fc3b3877515ea2524070803b04de073c3b58027017e096c0d7895907b607744a28171025e2b9c2d685a1027e04f41cf81d712ae065c3b941dd84de063c0ee87728eeb1dac06a80c916d203fa3b9c24f181213cc116476f85ca0c3a3b5c7670192038c58889548ed3116c5b54767804e2d323afc3b718451d765668a908423141410843ef85620fba352c10b010e19de15082988c3b0e040e18ae8859f0d7418982ce8c370d745d045d5806220da169cb5f05cd0b46050869881ff0b4449e82a705a224f415082d311ca175449f80ff1276223c30d8ac112720e7c48f461b85a623942ea893f01fe24ec52b85750c1a111460d45d585a224f415380ff1276223c1508aff030219da1fec2ed07f90b4e16882d312790ee61dc829a8b5305bc1b1853f94a62e6229aca9f05810b4616882b901fe24ec0b9845113c60b12275c17313c512b62d48bd081ff03fc168448381c213da07fc48311ca0e5c07f449d87b22af207fc0ff127a24e424188e5006a2324281893e89130d0419d8a92890f110c5da448381fe24f4010805b0ade176c5b381af1281117e1f0845b18010cce38b8b6114290b460fe888e82f30bbc19940ff82f2239415082d117da1c5c50a8195068203fa0bcc46b127e19d4230894107ae05e449c842d13bd05e60bc882d128105e6235893f07ae0e5c472842f02f2223c150845f158111ae232867488ab1dac02d440782e225921dec081053d072e248823d03950a9624e8afa816302c411342498c3a0eac5848b5f068a11aa11cc717183e28520e8c0690f1d073e0e881ce83eb110c35941d1835e07d20e7c91918da04e4152848708f6120c12483af080e0fb400f885f054211ec24383af07da007c0f981eb02fa074c0e881cf077a1ddc23e84130ece1dbc3bc877d0ef6124426582390a6a115427585d50c350ef623d87f2849307cc09c81eb02fa074c23d8249073e007c42f82a1098a1dd2124c3bd10c6120c0e981f3027207ac0be8821054a0f142ce89ff0912068c124840907aa2b9a124c1d30f1611ec0f584fb0492130402687730a7e1e32244c1cf0ed20a9409c81a109590ef609c82a507da2b3c0d342a58272121c23d81f303d605fc1de8863075e0e7c15284830eb90a961de8863073e04e423d8487075e122415287ac89130ef4431839f027211ec24383af03a6217c22187be877b0ef41f6801f10be074c5f343bd82721c5c41a812f03d607cc0bf84831686074c3b081f308161d741f08c8b077a1d7a0e9c1d303eb07d4244445f873a2d3a0e9cacf085a07cc0f581d3039e207422f82bf08c21164431883507b2277c42b8c6d0d4a060c010805b0aea00dc3068aa702b1117e636881d105621cc22f81af1042140c48cca49006e215a43cc0211769117e40e882b10e610b4352883b10be00841ec845f00b6277c52588790aea2164272860d006e00ec1f8818f073a302a415c3ed08b6007c42f481d885a20741f6845918da20ac1f6801f140620ea40ec1eb036a07cc6368183149200dc40e8c329057007c4128459105524460798a14903b05cc0b7881c919b100c38b46a5904a1184410469d8d3a08c435248c786ee013245ec6bf0d82148c361483d9182038c44047518ea225b2108cc5b04212026292874e900f112422389ac8fdf03344734791863e0c6c036420185be080230bc1f90c2d09ae44081711205073626581cd04d51d461b0835d12d51d3618f83468e9705841b4803a87c716f429a85230e950f0e1e183e301c61fba1f1c3c307c5154625784b10aa116f63a4874d0a521d421e1c0e1019616f21dfc3bf0f2220241e188068f1f008c1748c368c9f193c4b481fd117a1e3c50b8a15134e02fc07489471023008c034808f05d201d42bcc56b0af1202e01980628f1f24443278969020a1e3a327c83d1222193c637803a8c9f202c4d3810d05422044327486d93c2164459a483d9016269c50a8035107a0a8448d483d9016269c50a80ef128e07f401d8b2f1179202e405803b10370a8440d8c3a9017202c50a80bf05722a745ad480b8eae2442402c4f907151e3e28b8946892f12fc30a849708111e2600989928e0b)) (q (ReplayFast.packedGroup 6 0x1d9a02cc26b03fa06bc01480451552241c45980210ad501160fe81af04d600a44c58907116601142168a02808b09ac014890703fa22cc0d7899b03022aa402c83ed0fe60efc022894480b309ac0148907133600ec07381af04d600a448381fd116600844c580590aea16ec01d8aa90d02268422b818110b60fb43f983e10346102c393853f128903462908386805309ac01480d1107e20ec4f981af063a0c6c4a784970d3500a6014805b03fa09ac06880290b3a117c554850507c215d42b885bb0b4a283c3aa876703a620ca3b3c9f306360c74601845f129e1a6c21681b88eab2a1445f459d84d600a406881fd035e2aa42b5c1fd035e09ac01d87970f1e15ac09f805f0aea15c42dd8a0f0d022a1446c456b917e25240678a9681a327cc068849788462b12068c1fd035e06041358aa901a2125c489875511d6249444283e10cfe113c49584fb08120e741e2856b0b391d564f9892510760c841df8457084624ac14f835f070e0bd457581ef098e1e1a24bc1a30ce503460fe81af030209ac554849711a61d5444b80d1134622fc3b3802900be15d42d288bb11b2113c52649a384d600ec0fe853f112d1d560fe826b035e2aa40c08497117e20944d181fd04d61d5446949a38ece0efa24bc1fd035e09ac554849691770f8427d883398e2102224bc02913450efe1f08c030e4e27cc204850109f627dc24b83b7077d1d564f9826b0076039c3aa4767885a29323aac0b30cb514fe10f81a3044e1d521bbc03f056d09ae29f83770ece07f443f81af04d620cc1f6801f13e60c7418d894f12f2247448747678a7e1e5c1bb81fd0ece06bc45784510572207c1f6801f13e60c7418d894f12f222ec1b4802714cd1d9e29f81af0ece10b443c476793e60c6c18e8c0307da007c4a7869b87c21a6a1bbc1fd151e1d9c29f81af11021dbc40b83ed003e27cc18e831b129e25e41bb888c951f14fc3cb8c0313e606bc18e831b05720fb400f8a8f129e25e4026836915251d9e0fe853f0ece300c1f6801f035e27cc18e831b04d6253c4bc8b2116570d8c5054b21809a24765428b550f191d9e15c80250ecd1a6e2048505123914fe0fe853f0d3622d443f81af115e114430dc2b90c351a6e29f8b21121206bc34d898c964314fc3ab81af120613ac2c1453f98e614fa57dc2b9173e0b0a155c02900b615d42d88ae7055628c2022c0d1062a011229fc36303fa2bec4438171035e14fc48a4afb96422bec2c1435185e60d4229fc4510a7d2c860fe81af110205bc228812f037216dc2dd85ab0bc206241558bd2961f108c14f4afb8bba283c59b45ff85720d742ff4aeb897624aa0b2c165053d2ba606b8b3485c7250433142df85c60c9416f8c268f1711443c54ac5807e0a7a1eec1a308210ee615183dd0c4a0ee44f54abd8626039429a491b825e0764015891a944313445104633843e318c31940ab86ce02aa3c7c1a305c116e6034808f0f1e16e4541486380da058a171c32507320b8c00e477d8efa141e2838b088edf09ac0b7887e8e571dbc34c44a186421c9c34c84a108111c9e4e182b68d03113c431411180762504088896a87931ca439383c90e5519f633f867d07921a02554caa9117e05bc4594aaf87320074171806c955305cc0b8898a84d705cc135477d87c206743be4aa586de236a54fc3ab0da92a760eb8002952704fc27b46d58a0a1b524bcc45712f112f61768b0889730f6c20c4155897a12e40aa4a9183fa22e23dfc50508c609c43df821109622d7a547c02908a22eb253ec1dd069929e618e82b694ef07f445a4a6f863e1aaa533c13f16e524761f0891c8ef3009c3bc482b82e620aa52ec31306ba0cb43f64a4394862e6203bc45100ed27764ee864e814f030405385da948f22bc0eac3d903a9290e53e8c1093d30dac4f480a8946706d44dc49e9970a2e624efc3d51579277607282c89393110c21c89ba894f129c34c47318e620b124dcc9110e5926ce0168065155d00560658069025e087c00a85891515269e2c785e2932713a40b0498588961af24b2c08d05d225921f7c3ef08e72e0c239495f85b20df21f7c4e907de257a4bcc3e105cd25de1f38b3e8fb3076413187d892e70dac055494192820134133864e92d307b40b149658bb6178c2f4857b0b360cc4001823d0229257e2748a5c9193026404686528b8b23242e2494783b20ba44a3494d83b2000a4a3c08d000525061318b8a85a70a0c169493f83262c241d582ed16be103c277837c927b032c07f493b873a0e9456682b707aa0fc249cc94f05cd17b61ec8c190bda07521bbc45114a60dda48fc35d130911562b785ab08a924760d1840a923731940a0406b81de01ac5874919800a264a398c5db0bd21cc2472c21f11c923de22589a516f523960348aa485670ab415948c993fe063244fcae3051e0a341d2875c8e5f0654397488f86ba23ea431c2650379217e1d5841090af1d5c47a44ad81ce27a2245c4e907e6297c618444d82da12b21bec157003204cc254848a80f711341be407787121af2001c07b000601da41bc1a90df9146e55f89790a351b1636283cd0d9520d6013813f00bd20ae0b788b890430e7c62145998b320a7a40ec2730ab51ae618982b90d711fce00f885880c303b403047ef843e252213cc1f104f112c625784b10aa51aae07b86aa8f7f065c5ee42499762) (ReplayFast.packedGroup 6 0xeda04dc0310546026a1d4c89f07510ede22586b2875b0264047865287530e241b187e486db112c1a8c38906c61af219ec08b0ca501e603c8b33065d04ce27e8ae3006e09cc3558b8907060c7418d8acd0ab60eb4099820d14360562192c03709a2142c50f8ae0861306d40e7819315c60c9216fc5110611091600b852105be14641b28244864b0eac25e8b1c848b091405c430986ca0c2216fc2df06ca1af216fc0170a420d9428e82de8647256c5ff4321939a050c5f043098a42147440042e3804a0052170c4bf15bd0b7e36185250d810b6e22a8a62859f0e2c3f542a5819e017c2ba85b104a501f621e8369057a14442f085d9082a17f42e883b115b60a7c1588350802b076418c8015043e032c545858d00fa162214ec3db17a2186420c41a18f16068207cc30901f109ee19f8b08846f1ccc3ce82370f49059e2a1816704f61504299880e84f7059c2a187df0a561f6a122c54b0169084e520838702cd08161a38127069907ce0c9885e834310dc22789b0817702ec15b40b5834202d4365852b0d9d068636186bf0a521af2035c31b00d5040630a8100824b07cc092414385061752092c1f70c2d048625b83e280530b3c01d401780520a7400b411f86d60d9448040178052068408f819f002e124c4bc83e10f2e0fb409081eb03e6074c00f883b08f6060c204813f13e60cf408841218052005c6018ae30052005c4d48764823f00a400b83e1180626a4205840f03a621a200bc029053a005a07cc6950df90116022836901f104763fe87f5060e1c52080c76d0e26006200bc017020101160228c871305005e0148017033a26a41f089f318060c84191845313ee0ea420141018052005c0ce83e10342103c27882db13e503e61b6835f12f902f61b5875081731a9c35e85310d8502d629e852f0da5005e0148a13002d01c6119803a802f00a41d583250052115c00b84d10a0d0166558803a802f0f840388101002e02d415b401780b2115c00b8713142200a41f080bd081d01c602c8457002e1c4c508802907da02e429384db00e20f0c17182048173058407c80b90cc619bc0a5823d0cbd02f628d814b0a4e07fc0b040b982c203e432e407180520f8420789f30172050a00bc05908ae00a416f83c9024211d408e84570242281c00b810105be27cc05a80590052300c0908457079204940388af7161101c61db845f08420ef200bc1210052016422b82df0792084c5fa8019002e0a9403883c3017a047c26d82e101f20efa109c1210052016422b82df079204341f682130786281c1028af113e5084e4f9802908ae02ec05c851b028e00a402c845705be0f24090811f140e12aa090c2df00521284090840504890486250802900b2115c16f83c9024209ec103821313e602ec55f84ab8956290434144ab82c21d2c45e44a1894204041f08bf8877f05843a583be894300a402c845705be0f240958457070d0f2613f857f0206198c32d866912820f2c23a866f047a197c15283c888eb101451080188797193c0b988a485bf0f2c22b8a0705bd0f2e1e584570c620b7a1e5c3cb15f2115c1e5838702550f2e2bf810307950c9614e802885b70c9416d8b0888af00a414e84a108ae11d21e5c66b0cd20f2c32d44a187c2189a24bc7a30f3608c43d4447589a20f8415b802913521c1c3be84f508a627d4584445f83a626a41f084ab13ee0ada22dc73d0e6a1cec11a873687930f3433642058cc219b433782050cc50efe3de87bb0a6e1ea21dbc1ff02c20b8655a86ae85bf19f436283cf07961b1a135c4510d65095e3e187cb04621f4a0ffc6930d3a08d411e869083430eac01441678a8628643fe852d0fa904461e48111079e1d0a088c74707961d1207cc0e101ca24c202cc86b005101161b5891e805300a402289f3063a0f8458c8059034203e42828c59045a095c12a820703c90166014803500b200ec0fe804502ce2aa40c089f306360c741f08b191806285c524894f15e225e434c811104fe122417781e70e19059e0da81cf05c101161df804482770b445688698808b04ec022805903fa2aa40c08029159e00d413589f300b20b7c1c484d909a2059c1db413b805227cc190832300b207f40228aa90302300c0828acf0276214422b81ff076f044413f8a410ee1016601489f300b2300c1f6801f06360c7401a894f05260bbc566803f0fed0b864f983e108b606643b4870705c221a41db8b9480b30efc02c44038a02103a02cc1fd00b2100c458805903fa0fb400f8029035e22bc22888b5103e27cc3f685db0bd200d413588a112e6037c577889105ca270c34c440380521c5c014803500b20fb400f81fd0332100c4ca898d0b6a114422f826b12c5117e131836b14a9100e014835d033227740b98a0a84d7041413543bf900600a2178c8a30152224a135cc0313e62c9c0d881ef155d059e22b8a8c80fb16942be800080b300a401a805913e60b7c03e88cd05a101f601489f300b200d416f84d109b211d460183ed003e0f840b3840907322abc0f7807d0ff22c9c14c8283071220e202cc1fd008a09ac0c08457005227cc190871708061a64520838705e212a402c426b80520fb400f813b87c21c1c25089f280b31a5c33d813b0d750116585802984d600a448380450f2e04fc022805904d607f40d780291552241c459898b00420fb43f9805f1402)))) (q (q (q (ReplayFast.packedGroup 6 0x20415c804300aa073c02681f500fe0d8c0998443122a0b0418985db06da2204221849e86db0ae400689a480ff07d40218055009a01fc1b6413389fa09cc258813308a90db60fa808100aa0ae43ab88c106c60d260108a3083eb020415181f48103010c02a8913010225ac04d88bf0692035451f808b0ada278405486b112910d260408055013622fc4b58913135a09ae06e826b16c5020602a8043009a020419089ac81030c4c489835b16f9010e02a804d0086110c53440438102193c489804312d6036c04d88bf058f2e3c135c57314ca2792021c91303fa0e0c32788bf14ae15c42be8a0f0aea16c4070808f15aa010c00582e5069218cc4a440818102193c135891509d2110c0728a5c84d70ae4327826b08862e8c4608443054630d2040c9130c9e26b4189835b010109ae189835d0101095e02e857314ca08e61b38c1083730d4c179859882972f64521819080ef213c52b405580ee050c03b81b90296015450b836308a208e211fcb1907ce0c7c5ec8ae314f61d740354239847222ac4bd85e30b3622ac04c8c11011a06445ec81810fd21bc211cc4eb059506e60a58055037211441b1838901321c540478203811a22aa0dcc05508a201540a5807703722e9c0c883630596177450785e10abe0ae410182e5150e08e2101c699073a080c35b4239957a236a101c20305d2236a101c17307a60c1c5414185884e26e203bc1fd00aa052c03b845110e606e41b186bd006e06140edc1b3187230b40984185980600dc571817905260e941f181490d1901de03b82a304d6015203bc14b00aa01dc0c2845105720b1c2ed85e10ade16ec0ed819117aa27f444441b983021fa433f4077830a015403b805508a2015415c8185058e176c2b7822f0296076c18982b9058e17642e885e10bfa16ec2ed85ab021a08e414f83b117b606ec1018afb04ba06e45b6423985e62ef20edc92d14ae236a0dcc5c90c5e076c26683de830b0d8c02a414b8296050c0c2414b830a052c11c81b8842b0d8c55b41b9830a052c02a89b9089606041b183890c7e1e1435c85b48297061410a825700aa0ae41b1814b05722e042f085bb0bb6089401a8bd91492300c225898506da2acc15c8b810bba174c2f085fd0b76112c5e388cf17b6023424681b882972e042ee8a0f0bc217f42ed8225006a2f645248c03089626141b68ab70e4a0e7434c834100ce0edc0a583c102e62f6c456414b94aa08fc11e872902961ce21dbc8a507962a121b6cae302f224ec34c425780aa0db410ac18500aa112c50a811b142e1af42138a40830b01541db8055042a06142258257119221f212bc2b906c613ac5c0424f86d6223a10ac055042a0614446823b82e62caa0c2c18500a9085602a8215030a112c0c0876f0cfd085602a844b042a0e0c23d836303521ee210ac05508960ae410a8359170208ec127888702e6294a127c2b908960d645c085db062618dc4d2423b857218045c0421580aa112c15c82c50bba283c0c28215150e221a10ac2b908960d74189863f11ed061615c877880ab015411d8257042a061440c421580aa276411d8257030a26744bf88d502da0d9c10a88d512fe02444ce816d1506159c53285630b0e06041b3887310ea02641278c1101521bb421d819112ae275c27e841982f2266210ac8d512fe02441c48214830b07f44bf88d502e60d9c0488a830ac6159c2bd8a65030a30a44e841858122008c17481851822255c3f1819084af08ec0a1823b00aa095c50b89d111aa26740b6818106b6285408d867a84af015411d89d9142e109a11dc05504ae08ec04d899d11aa05b40c08c3286430e0c07b82730832126c5c4423b80aa276411d89d103fa23544938383087a038409f819109fa2f9212bc05504ae249c4bf809b11aa05cc550856714ca03544f2425780aa276412b89d1124e11ec01d80e1087a0c8446a443d82e6100e580862084af015411dcc4f124d01562228054813b171c56a40558806027450b843d080602745d3803b00aa08ec46982570c1627e40728b7484af00ec24e88d2847710f4201809d174e00ec21389d50a1213a40b987950f82052c50887cb0fba08ec12b874901d2089a213cba7006e041450a871702360464083842702920074504806d053e12044e38a74884f0b4409d8a75084e147a23dc7ab04e60e0c6238132813b100c02a843d013a29a423d8af511b2209c412813288f720ec495883f0265027602a809c88eb2d040e8409d88ae027222fc57903a1115e0b98a28813b0274442443d888a10f222ac273083213f407b820d185d10f602a8181155219fa210c1d913350206073842080ab20644e682a317c20a645048081028a0152210c9fb095910661c184fd103910560478714849f06045548099011a1bc20a1cbe1139a1c5c312824f0285100e04d84450132194c046808f114d0f8e6018a49003a2b341f0ca09056e0ee6592829e86432f8417682a3147612943bd8c6d180629ec190424f829e0ee2038c24f00e10f262c985950af6283c02143c381220264328432986260d6c27483288523035c14842158ca219ec3f08214813b313c469407f870603dc13984fd00fe04ac2ad821901390efe04c8714877b0bb43ae83af87d21d7a1d4ca0d17da0e4614d8391149d025e6018035012e28345f6829905362d242528c17075e0ea450e43b78546) (ReplayFast.packedGroup 6 0xfaa0dcc3ed08661fc42f085fd0b32011e01b8ae31806282461e8acd008e0ada0aac03704b607bc23d829f143a2c9400e8791056d01fe15f807f02aa02dc281890c82ab140c479407f8572096c0f7815500fe24320aac43307da11ec2cc85fd0bc21fc2044cbc10c71011e1f584810fcd00e60e781b900ee0afc497892d03fe00e44848b0907560b941b1804711f60e2404882cb0bba01f450785d312622a0c1878463079a1fea023c3ab1612064c01b8c0304b604140bb83d10142257a01cc1ff02e200e4127808911f500e60ff892f07b6096c08281ef11da0c641e882f302e2009415d884110860d8c2fc85150a26023c17a835305ae17ec2fb85fd141e174c20b8047061a0ed41d9803902a906e603b82bf125e02dc47d810511da0c6421982bb06c61fc42f085d90bfa17440dc4295973a3022109c43912a107fe21c892e828f14140cb87bf0716051c25a4185881e300c58f414786960d3c0ee8283052d046603480cb03b2265a031c29500c604640a38185057e005c461835d06d2224a0c2c2bf002e230c1ae810511460ae423785e9044a2e440c2414780c60a5408c8881057e005c1b688c282330a540318147023102be0d98109015e25a20a3c8c5028e224c21c8368828f0414451836f028e230c2198b9b0bb617a411283ef030b193c3f18a46828f04141b788a3006a018432780df12ca1c1208cc29500c60c9c1b78881118a0aec41e84f680c70a5403140bd8bba178c507859b15060454164406380c60afc193838906920f8a031c0bd057e005c6018327039e115401a810513722c9c38b806303de046404b829f084a108c21482b7030a010c09d86150425025e01a8a0905ea007416c8096817300d403181190236300c15f81cf164e07bc0828911044e193c38b80171372051c3fb829f09a610a40c28043118e02e20a3ca0905ea051c23c848103fd115605e82bf002e160c2ed85d90bba15bc5078623122e2b5415c831308a9122e048896e86930c9c15f8348817b02f4241c03502c5111e5928c2c82c725d46018162859305c44ae40bd85920afc19380bd07120264328809110ad0b261648035088d0b2608283270ed60b22223cc03020e058e0d98c3903da0a7c504816286e701f404d435d857e10b4223804286930dcc3a842dd945a017214ac2dd06ba1c5c01a8397161606bc0ca80630dce02fc1b783c3052a238415d8348878700d403181af072e0f0a1aec1af06b911fe15d887b08721cc21d4c889016e21f21aec2dd08fe0ea43ab82bb06ba21f4189843905d2036429a447f989e222a1d4c327020a0f4417983a90bfe227223dc2f5007e12042428c5287530c9c1d444718a2e2272169c2d30bdd11be2ed8bce88ab003459843df81ca036445243498322226c1a488b6878702bc1e1801c85bb0f7c16e41c789ba071a213c09111f90f7e15f83df064e0e241b183e38132023c32843df864e104c1d4c10507520f4614f81fb164a0f421d4c2bb05e60ea45bc43d38466100422d43a98bb217441d443d188fe0ada05dc22909ba02ea1e5c1ef03da31a21e1c1ad021231a21dbc4e313250b7616e81af076e1d5c53f83bf91fe0e5c2818966876f1d5c53f839991fe2c2c4c342dd864e06bc3ab83b7010b06b40828035072e28541cc801d010a0b7414f8b030d310ab615682e2876f041438188ee87530ae41ae8bbc852b13a414a436d8886186a1b4caf30b16177c3f64349862a0f6c5d585b1055a16fa14ac44305290cb62218878838f137c15b4123838e048c02742f196622b620a8c0cb04a60c640a8427784ee1552169c60d093907fe28581fe853b144414e42c388e2005c23742c182de2d5a14ac48b14be0ac419682c083eb0da45c041a581c6138c31185390ae60ac46264151843e1732099c0690159031e19182d30fc902061518be1139a0e9c4a9404380aa013402189af013602044b780c710de252a063c04300aa013404d8b45135e02044b782b9136a07f4461809116f217742f18a0f0b36031c4a58639131e1f8c32780df0591026e02a8043135e0ae448b809b00de25ba04dc04300aa013404d89af039e0d8c48b82b90266120c327409b808601544d789b506ba0c4c5be8916812f052434c404380aa010c04d81f5009a06940fe82c306c602640a8844314c2025c2ed85e10bba161c2af8a0f0ba60bc40488a83091a1c7414a871106921a64385839d07a10d261728283061e0f3438d41518136010c02a81f5009a06940fe809905860d8c077831f056e0f542218a61137a17741ce839f141e174c34c82e5069202440a88a82869322bc0468bd906921b6a161c363057207f445182c30bba174c50785db044a110c1b680ff06320264047863b13490db618f82b7011e2a141ea8a4507e20b940a841a592d607f445f81a5129202a406089e10b2227920d2c96b117e024404c81a509fa2f644cc898b075206045548283073e1bba0d2c03517ae03bc43081cf0c9e035c36d842f136208fc0d2434981ae193a0fac09b00aa07d405e8389069207f441488c10122110c1df4349871202f415c896d06262de422185db0c7e26920fac09b00aa25ac4d68361071207f44b583c3117d026e0218055009a020650b818480ff0d8c517404380aa0204021807f11ea026c440809108862b0a03fc043010201540fa8c6f06c60ae41a488a28087)) (q (ReplayFast.packedGroup 6 0xaec44588b91056281204bcc03164e285438b81ef0236025c58786bc811300dc5718c030846107c14f82b7141230f45664087857e00340da8017006e076a041ca1d029a0eec0ac815703da12a40ce81e280ff0a4c5a3801c80f7005c61c407784760032037c4510019018e0da8173030219fa01cc3190bad0056085808702ca2bb2006c00d002a018c4608039142e228c1bc806f00ee073c411823f1126284c461844317b202243274077801a005403188c1007201bc5098bd9142e00d415f807e80df003400a82bf00ee231400b88c300c6230401c8a171146110c1bc8a51002a01dc00682bf118a005c03788c280ef005400688af00c6230401c803500f6230c423804b001a005403188c10072285c4518035108e01dc327407b802a018c00688c1007222bc50b88a306f2031a037c225148d00e600a800d11020afc01c80171186110c3684039802a003446282bb16962202006c015001a00e404180351806296415f8017039e01ec11f806f12de2cbc4a5406f80f62f6432782bf039e300c11f803514b2005c1ae808f00de03fc3d083d90196087c18c89a680f700d452c82bf002e026c245898f12de18e41bc8a0f0bba0b2c03d842d0085026e15f8017006a29641ae808f013601be1bc82cb0bba283c2e98a8300de051a04dc50312b9020e00a803900c6003415f8017136a02e44b6844307b20de404882cb0bb617741128a0f0ba62a0c1f8806f873a0f343954039801a0054037803880ff11b402185210eea14741c5827f02cd01be0378a1313920afc236803514b20eb203bc099028101be01a8a5900de060403b88470c9e012c047809900fe25c40a0899080ff193c21c807f12ba2ae41bc80d7165e0b2c05e8943128208f407784f90db901fe0b881d90dc101de24589bb131e01fc4b7406f806a296415f83ed08da010c29087750a3a0e2c05a4039801a00540318038808f00d40ed40398072011c50989b4808f26dc15f83ed124611b403e8042807326dc01c898c801b005402382bf002e003403b8916801b003415f801714ae15bc2ed835d0fe1003622183d905721fc41b185d90bba283c2e98a85011e2b54246800d1662157418888e7056e109420f810501321c72023c1cf002a01bc023808301360272041cc0315c600dc58484bd16be2c4c15b8c3d01061e4204ec2bf137627242368373172d026e00a806f008e2b8c15f83ed088611b404d852105c1011e00a809d008e264204ec2bb023a00e4481406f80c6005448a806f057e005c4da802107b2016c2ba85710b62283c04e406f802a018c4db82bb023a245201cc363011e00e200ac1af00de00540aa8397021e05dc01a872f0096285c04c818f028232020c7c0350e5e1b9a0a0c1d91571043e0bb80350e5e043c46788b9073e0502087c379011a2e6c2f1859b0dce035c0874177942e22b44508821190505560d7816a828f0f644de414183aa169c0a040c7873e181a037c1af039e018c00a806f02aa05dc601811f018e051c1b182ab1521051e15f814705b905de0638105106a15bc2ed836317fa11c20aac0c702aa05dc47082bb18fd05de0aa80c708862ce45d988ac82ab031c0aa81050a2e226a0aac0c71672041423840c7902e0554444888b018e21f41bc8439023e07fc43f40c787b6205c21c810510f60c641b180c70bf21444446415591160afc1f683a902aa17b443f4147817e051c62f406f835e221c46e82bb02ee01bc4544177820a145c44c4015835e0052025c1e705de129a00ac04b002902c60cc86848097015c38b8397161628540ca81c10162070c0df816b142e02640bb808f03221934322864b080e08d411882670cae192402581e682ef05dc04884430ca505de1df8433172e310c35186a90bb60e4c11a8c4482d70f0c0428332814f0b342c085b11755022605382ca802b06bc00a404782e2278c3d040398872022200ac0630072011c03b8014823b10e45d141138536184c1454015839e300c0898015023a047e57184bd0612064c1d58177038a121c0f1411d9806047c04c811d073224340b88b3710de24742b18a0f11de24dc2cf85dd03720b2c078891b1241047e1ac811f09f2118c0c78322823b300c15f816b063e0adc5af824f0716084c3a682af15960472127c16b18060c7c15b8b5f17c613e423181b9017e10e416585db0bba178c2bd8a0f0b362b540048b3711e624140488a71098208f439041ff8596176c2d58bd082d7300c15f81ff032e14140ee82b707ca2d7c1a3838b08c609c428f822d02d6154a0ffcc0301f606e40ff807d0f1906e627c8463031e0d3412c8c5b063624e20c7c2ef05da2d7c58983a105cd005660181cf04b604140f78177079606e408c818f1242243400a88ee83ff243c4788161002b05c404780148233065c28280f714f900560128119001a00520dcc2ed00da0bd400e82850531031e27c84630706031a0bbc03702ee24fa0c7c363057210e416585dd0ba6283c2f085fd011e063a089c9330872073c08988fd06d60b2c2ee85d3141e17842fe82b9084e063e541848d17b5044e49984390572096c0aa81ef121611ec14f83b1177101fe21c8bc30c71011e01c81cf065a0fb415c807f006e05540dc83bf06f22ca42f1859b008e0a7c50e801d143a024401b8aed181e044c4f2879104be02fc06b82b712420e540c7825509e6) (ReplayFast.packedGroup 6 0x88a012c10502660652000c03b03fa0004020802503aa031c16e8023020a13a40728079031d01064dc81fe804b00ec0208141076a0854082802501ca13a403c8158808307f44dc803b0576042c1558831011e0ba4304857d0691000601d81fd00ae0164627802704060554087832d00be05b404785750ae21694507857d00020102073c0e706ee0f1a03ac57b0b5618ac03a43c7942602e40fe82ab158e0afa1bbca1303fa313c0aa805914ae15c4507857d16120b944e2422385d227b4007837681cf00ec0fe80e703aa0714082818f00d21ad40e840e781ce00ec111810f020a04cc0bc4223807607f411183c5820a05d40b142238076120c0978025017205b45e881d917dd039e01d822303fa043c08e80e7004201742ba85710b6215f44f6808f1575088e02b80590445055e59181568443008415e8313162e016c0098220878319ac12686cc86e70dcc0b142b38076040c131866314da190a154c2a905650efe0b1830d07b2163c30783f481eb03d4405434f81ae24f20fbc03503ee0d3a1dec4670ce90dce1b9817880f30ba403c43bb885a1124021437382ca13a41b941e389ca13a40f1407f851607fc184807e876b07f40a34331989217ba11eca99163101fe174808f00fd05761b882e901b2158c2b385e90af629941988003047a05721d8c3b117910ece2228aa6876315942ca43ad888a113c47143a98bd213a423983c680d70c7c15b83e706c601ac1f44399873e0f121cac0d5011a0dc4511862287270bcc02f43919636079c254869885a70b4c03e437d8f262b921bcc60b13f201f216fc41305bd01562168a2500a90dde072836e86e70e7c0128171182902260e980888247091c0914063807a018a11fc741047d0dbe0118b5c810b285c0424055836a0152092c1ed02490db6416801686d727bc00b436988b2005a1b1c2ef0eb90d76610837c82b700dc44f415782ae2c340ad435396ea179c2f58b3b0afa004403a43518ab2133c2ad434f85421ecc1c8828e869731840b1434980b2253401d407188621444038429181de00ec14881e7094612a4609407f80d201fa0fbc2a1158200dc33b87b3074a0b6417a81f707760a6a038c51d0e4500360068070865b00342104323801a1fba02cc00d00b10c3e0068aa8861b00345564309801a1cfa179c00d18950b9e0068bfa85c3003441242dd801a275a16bc00d104d0b2e006884c8593003443a42c5801a21c201dc00d00750afe00689288577003449342b9801a2602157c00d10ed0aae0068884852f003447c428b801a23aa12cc00d125509560068854849f003446a423b801a267211ac00d13b108c6006897e842b00344d74213801a26c2101c00d13590806006886083ff003449241f5801a27420f1c00d13a9075600688d6838b00344e941c1801a276a0ddc00d12d506e60068982834b00344be4195801a255a0c7c00d12b105e6006894482ef00344254165801a25520b1c00d112d0566006894882ab0034469414d801a23620a5c00d114d051e00688be828300344c5413b801a268208ec00d1165044e0068960821f00344cd410b801a241a063c00d133d02f600688588173003448940b5801a20fa04ecad714b200cc45b409b897614443a7409781be251a043c027188101f61748c7c80f3076418a806900f101ee17481a4805313e41c18346803f118c173400d83fa0ae4006801f089615dc2f9802880ef11b4021402980ee007c006844b036a0fb415f8029102a0ae403d807d110e021c43f82c506c602242ed85e1156e010c11285bb073a148439281bb152a146c33c84e10a1d021e15c801f001a0e7c10a407d803e003422587ed0bb616ac18982b90f1223da03dc077001a06d400f83ed057e11b403e888a8053007c006844b00f600a41b180871732176c1128c1b15c62b3c60183bd0d31021e014807b159e300c0068b990bb6089450b8077003e003422589e703aa1c941ce88a109c21a642448179069627a418f8890805301ec00f800d089606d41f6836300522b3c04b89b880530afc1c4800d00ee0d8c5cc85e30b36176c112807b003e112c4f381d5073a1a641728087013600a44548c11119500a624e83df0051026e3f186bd0276107c15b408780ee22d418985ab0572007c3c489a480ff008c54d8a8280fb010c15d807d03e901be59282b6803f01dc006806f00fe021c50b88ab06f2052c03b807f00de021c50b88ab06f20034601801f036a22dc0c084510fd225ec2ed85e10b5616ec5c9819117a22e1c47088e309fa0264101886f0dda106444d408780ee01fc04d88ab154a0034037808708a2236c3f685db0bc6161c2cd8ba503221f8c054889a813701fc03b800d08a2236c08283691135021e03f807711b601bc00681b5057e26e41b781810fd20e2433d407f80de0afc00b807b801a06d4241406f80ee007c006806f0e1e2222037c087016a0afc00b800d036a01bc282807b187625d40b1810b050a266203dc50501ee005c4ba807b053e080417a406f857e005c60180b5001a06d40c081a300de0c7c15b8b5f164a044c14f8a0900fe0a1c344867307821a2a037c2bf002e01bc04d809c816b0d8c15f801700de02d408280b914b617ca05cc88b08fe221a05ac2bf002e00340da838918720d44343829f07f60dda04ec00d013a16a443f409d912a10aa04dc06f001a))) (q (q (ReplayFast.packedGroup 6 0x4d6601884481b704d40d94065806a019406d40f3839e0abc34780bc81b72c2c40d803a800b001446e40d782e61d6a008c0111501000e02e81790116076400186f703320562058c58500bb07f408680d701320234005803b012e02c4155864300ba03c42b689e105cd035e05880d5055503160c0830f05861bc2058c00b00761ab404b4061894a0ff2005c1fd0016047416b82e1012e08bc571803700c2005c127807505260e741d28acd056e02c41ea8147088a03140358849055503160fe80b1028e02ac0b140b1835e018203ac15b15c60bb41b18283075d018600581fd023a00dc04b8ae305ae0b841178075072e018458484bd0756064c0ab407583fa025c005811d05ae051c03a824901620aaa03ac1fd028e098c0ea800b023a00dc127843500ea0a4c1ce80c50b6e08941fb84e500ed03160a38c2b03a901d60fe814703aa093c13182e5011a035c03a85b7185501d61eb85ab123201d2058c0db04ad002e00581fd012d002e0fe800b049e04bc1ec80b102c60c340c685ad0afa023463340b1801604e4117810d011a026414881d903561bdc0f081e702a603cc23c87e68017002c05888e9055600ac11783930ae6299457440b1801604e4117810d011a026414881d90346082a005c163018a002c3ec81468017058c117830d044e002c05882aa8017005c0ea8bab0b6215d40628c6a8007076406b802b02da022c0048003027a143400587988013022c2d185a50a1a15a45f580090c5104ce1ec849d062a106a091c3ed0775040e2b98a6506f62f2a07ec2bd087e0a72079c0f30df61edc18387b081e703cc37c83010f6903ce17d82f90dfd039e27c895a81cb1e7c13c8b1281bf068400b80dd889e110410a40c1818204fc14b40c1818204fc14540c790da02a2059c02b015f11141604097812e021c12740a5823a0c3c5ab409782aa025c62782aa812f00d438b8a15012e00ec079819b01da005204bca15017e0c4c274809717220cbc0a582e5020a1a641ce83be812f285405f85ef0bce18342d889e10552058c50a83ed078602cc0a383bb13be0ada043c0170001021606c80c102c9020e39085230e3d00160fe800480270d9446f400582aa020c460800508d6236a002c08311820f6c15e80850c2217f42b785ab183229dc1cb88870312062c002801300be16fc0528899020a03544544085810623040aa8025077a237a041c08308260a9c000408382aa02060da881a80ff0f6c56d407d890a11dc1d1848680ab08240ef8207039100961eb843115b50006000802500aa0f0c02a8333010a01560fe8155038a023c02a81050132069405b81f500fa00ec0cb81a507120d9c37e407d83fe07f40aa8105034a0354163405583fe010628b8164804b00040b58001004a01540208073852e0aec05b82be80c307f412780b703a901560128041052e02341b882e901b2018415f81fd01320e2438480a10a3e1c64288825908c613ec417404183fa010406e808d00aa0754174802706a501860fe8099020601fa02ac26b008300940fe82b90442052a012c10503fa313c155828b06122042007c08702c500060008041004a050c0074047889a043a012c1a5040607140ff80d5011a009c02381f507ae10d42f98a4b147215d42b9848f0b6229944c48055045e009405182db178a09840e64025840606940ff81f50be615c42be81c501aa009c0b280fd00d201cc0eb802480ab080c0d281ff0be615cc53282390075011e0408055034901060008041008e06ec1b882e901b20234030807d02b203b4539809900ff0e2436c407d80d2289a030c1bb072a02e2023c00103fa01540238041057208c40a5843500fa01fc07f87e300c101fe15c814b0046023c17480cd06a501f6627829680c3113408940478102011c0dd80d905d20dc4020814700fa00d40308159062a11d203ec1bb017203741b881470122288c5b140478102011a03cc30f03021bb2023c04700ab02640468316808300ec03c8041042606ec10a837109d20f5c03e85ef0c1a10bc1f9404180f2313c01d804106e2098c03f8083005a29cc38b846d024601541c487d4810700ec04680830762093a041c26301be0dc41d48ac880ff0aec15f83791061010611880410c160ba44fc832880f3313c03f80b9040201e403f81bb189e02e401d8147011a080404b8033033e05741d58b0905a22dbc0418a85053e05a416c835c812f051c011814103b2025c09785810b4a0c3c09e407f8102011c01d80df011a0acc04c826306e204542ca85d3006a01fc1d58b0905ca2dbc041830a80ff0c3c4e04047989e0a5c12a82b9008e01e601689b3015e29ca023cac70295010615c88310461000600081fd001f05541018ac703890006000800f189e010403c8047122202e203cc1fd12220aaa023c911057e10d422b404192220aea012c43505b6017412f85750ada18340c3821d16fd003e000800f0ea607f415580b9020a05cc03f400f83fa003c0ea808f05d2038c4e58622801f0004012819d07562c2401b82e501c6009c1ed86230aea15c42d8857d0312003c0968b06804b07f41108b15023900060738001004a010402381fe8083080c0fe815500ae016421e4025989e009402382be804b313c0fe8025008e02e2012c03b004a13a4418860b13f2010408282e901ca0d2a020c03b106218242be860513fe) (ReplayFast.packedGroup 6 0x29601d826702062e3a04bc1b904b204ec0108008811b06bc1e18025162207f40028469011a025c1c5809906ca1052022cb11010e02040128509162200ec02280a5046a07d42738b2c808b00945888044814b2c44012838d16220094040803b03c62a8a003c2bb000e042a040c1af162202045bb80008103009458880a501e204140558469011a025c1c5836505be020415c40ab962204140528025059d02965888000812f110421b82dc811b009458881b9038202dc11a407d86ce0d6c0d24025962200940d78000804b0c7c0da81cf004a04d403e4025968a2c440fe8097011a04140d78025000a01cc06a80a518ea0b941e489e4814b0d6401d81fd000a2e3c1798a2280fb0c7c27c834d017e2c445f1803b004a118c03e8003012e07f400280a50216008c004c1d9025e05c4004813c814b07f404b808d004a0d640028a230c41025e58881af020a0ae41e18297063e0adc1ea85f30aea16c45e88189022604b401b8447003902060fe8005012201cc04c80ca804b0c7c0d78109024a0adc645829f004a2bf45a9406781220a02019cc8b004b172c14f401385ee1baa008c6530c9a06dc322400f937e1c92005c9770c05001e1cf83f90731001601289cf004a001c069802700160f6400788c1000a183400980111169004e00780af118100461d98a948017001c012800b189e236a003c025000e1254055400796d2004c1558027001e002c0a3824f024600140038a950149001e007800b00ba02ac00982ab049e051c09183d9073a015451c4005800a0394019800f0016001c02e824f03aa048c05583d70022010c29085110a3a19043d680808023003c005803308d9001e1508935053100160098033000a0aac00782ed05420a644ba82f4800b004c033803311160b94002800b1112025c05583610626036419585e70bd600442be87a7000e2a0204bc0130066019c44582bd000a025c17280cd020a21ea066c35b0626033419580ed0bcd019e019806681cb00cc172800f0016230c46283d7057a0394002800f002620f407440ed8ba20a845df40e98026003c4408867000e0df2072c00f028e03945b480aa81cb003c0a38033118a004c440810d011a035404c80e506fe0d0428e86df0099039608680990026003c44080d5011a0d9c00586d9068a04cc61f88368197035436c4033804a2c4417082d7012e00cc03a8027023a002c057824e8067003c019409d88923032012c01316220aaa007c00b001e2c44127400f813a06bc007800b004a2c44234400f871e01740558105070600940d681c3019607bc007803b09fa03dc14a8a2a801f004c00782aa804b004c58882ab00ba02ac01281050642003c01d40cb80ba02ac17082d7147900960d78b110296017405581d507ae0af42888431020a14740b186410b9e009204dc1c7045901f613d81f28017002c0a180aa8017004c03e8b11012e0aac00b81d50076002c1c184f917ca03cc0b1400b9622052c588801703aa144415e807d0076002c019843f097218442d582530101002e58880970016047417082d7023d01f6588800b012e0b5c170811d0a0a03dc0ce807d013623445c48acd094a2fd204dc097001604740ce8505002e052c28e8a9f0136051c13781010a4d026e0da82c280172c4400982ab00ba02ac02a805d0156002c01d8097002e075417082d70136065c34780328137141407b801703ba1aac1a6814b0a3a19e404d400b9622002c00b83c503a90206082816280cf313c0024055820a04fa019c81b028d004e009808100aa00cc00188c280ab0204001824e8067034c1cb803300ca27c41b684650b5e0664072822f000a2b4c0778055044e09f40334033872e034c040801311b622dc5bb838f168a1874097803311c6226c1a780ab03b2099c10f80cb04820ac42e240d3864e027658880968103020404e809707da07da04ec081012e0274230881a813b020433a80968103285c0a9406780ce0d0c3cf40338dce193a009c0030102004c50b8096802702040768033070a004c45b809d11c604145d3880b11b60d6c44d8191017e0ba406984e71909004e0408033070a055407a880b179a03a4113850902ae226446f80131196087c27282650fa2049c3e7415782aa02040198385179a202c05f8313076e0eb422e872482ab28cc0404033810206d401989b8810302ac040805c82a702ac01a81e9026503b60a980ab02aa2854076813282ab000c09c81b50e59054e00181391465032e065821f171a1f5a0a6c13f061100ce019839703b5052e0fe814c82872c4402e413380ba043435240a181422b42079c0270549036e17782ed00c22c4c06d839a81cb046c2d740b186ca17e2055cb110295029e10f81328017002c0a5404b807a0262001cb11002e000405381d3000603bc18f813510b9000e58880170002285c585806500060924165820101560952001c065045e2c4400b80010096054c1728a170162002c01e8099000502c658880170002285c03282b9022605d407f40a783fa019458880170002050c50a80e5033e054c19d8a17014e04d2001c0b10005029e0bb80bd05c2214c05382ae81cb2c4400b80010286054c17782ed142a0d1450b8b0b00ca08bc208840d07420eac58d822b01e603920a9cb11002e000401a869907420e9c6018a49159a0adc1ff871682872c4400b8b450001)) (q (ReplayFast.packedGroup 6 0x16e40ca40859622021402e8033001605cc086804b0d3d0216588805d01620084003805d0016012401d819b17b21f8c0428a830ac615a4112857b0b7606f412f89e70e4a0e74270869901360b9454e404984c6012205ccbcd007502c6048805c81470174086804b1555013e051804e8137026c12840a9829e0032053c76306061d6202fc05d052d015e0f680aa807b00f402f4051807a015a019c03d00650016028800480a7014c002404f809e001204ac0950009028e0bd800481330a8c002409381260012018c031000900b60168004805f00bc002408188ae002a004c4e10011018e031800a80f310f40054075958e002a038c0211509006e00d8452800f001c00540258a42037a010c1730015005602e823080172c4400580b1002a04140534015962200540108000802b2c4400580b1142e145c00a40219622002c0588105014e2c4400b80cd001602c401280c3142e005407a80b9039e028c06488350aea169406e839915ba00841ce80751529009658880f5004a117c05340259622002c08280b080172c4402e808b0016030c06c82e916ea170c2f5400b9622017401e810d01322c44005801501aa01740458643004a005c51f856d13c202a405380f1012e191a012cb11018e017401e800b002a03540458643004a19641b385110ca2165c03b8341161203b2005cb1100ba022c01e810d0172073c00180cd00160b9417782ed0b0a0264053831f14f601c4063400b8d322c4400180cd064e0174045803d021a037404c836700e2031c077802101da00cc06280790dd21bc4290854f0a8a002c17586e50dea304c379825d014e020426440ef962201740458003019a00f4086809900e2031c06e80b9039e2b8c5ec83a500762b3415b823f044e03bc20f870080e3104c03b80b70a4201c206ec42d01ba010a07dca1d0039001e0038122818b001c06240db800e036a06ec00701b901de003807680f3001c03c40f5800e0ed2079c00707b9010e003804281bf001c06f40ef800e0c8a076c007061d03a60038a8881cb001c4f540d3800e201a026c0070099033e0038974819b001c10a40cb800e0b0a063c0070425030e00382028173001c10040b7800e11b2058c007037502ae00381b2814f001c0ac40a5800e09fa04bc0070351020e00381a280e7001c0bf405f800e060a02bc00702f900ce00381808043001c0a04015800e02e2009c013002a1e0417d8782803f001c00189b88027004c3764015860a0bfc3bf401380261ba2006c1a7000f2c4400340098a4a020a003c05f00660db400081b5039e001c02b8009001a0054504803f056e04d41f28b25045a0a6c00f80fb032e14141a3838b0dae09c41438251003a07940f68136803f00cc1b68001036a073c0068015007e04d415b834d100a2d9200ac00d00be002414f8299164a0adc00f82850029007e14f81fd001a0264601803306da00040da81cf056a0c7418d894f003e0e2c2d982fc801b00cc1b680011806008402f81b5039e001c004825b00de04940f78275004a026c0228c5d00e60a7c50e8b03164a07ec00e82b708ee0a1425f81190076079c067809708b6003420281bf0221025e19b811705f901ce019836d000206d40e7825b04ea009462e8009013607bc601802100be001c01f8afd05ea0adc08c84790076079c25f80cf07a6045c08d821b037e03e2010c00900660db40c783db000e017c010817880df0a6414d803f00dd017e019836d000206d40e78b09097a0eac5718193026a0ce40c240338066145c00340458f220f82019cb11001200cc00381af031e04fc0224033835e0c440048b1100be001c15b81b5039e015c0c780b701fe096c09281ef0065008609f802080bf2c440038009032a06bc16e8319057a017c11a83650a220d542fa85870bc9017e0d782dd00be0f6c00481950632000400381fd000a04fc03485e50b1215f41b782e5171223940c8405f846200240ca80c3000d00860fe8005000e0084582404587b607f40028007004200240ca82bd00be0bc42ba85b10c3d00e6189831902c9008e09085bd10121d1a003cb11000e01140e18716800f00e40fe8005008a008c2168006807306bc0118045072e01cc01d800905160aec15f82bd043e0f6411381c30c7a00e2039c023008a06d40e78073035e096c5f88b5905360a0c2348b89000101ce0118397035e01ca046c2cb058a029c1644045808a0e5c0118045011a00240fe803514b22ea401d809706e6008c022808d006a29645d4803b012e07f40028a15017e0e44052831309d20f6410f858f0c1e17c41fa8b83065d0296087832d0c6a0b8a04bc00903fa00140ca823b055a07d2046c009072e00d400a4081825e087c5b885ad0afa0b32022c0230576002414580b5036a073c0d78125057e01cc51e83d704ea0c640008045010209641a88219064204ac01d80bf11c902061eb8511086202c2022c3d706b20e0c12c8511086217e2011c017000200240da80030516008c18c8017057e073c12d827507b6009462e82590a2202c40da80030046073c12d8275002e009462e8259086e0afa012c51f09ae29e2011c003052e002414580c1018d00260828045063e0f0c5888081007600940da81cf03fa001404681351612025c0048297022600840b8812f03b204f42d28575072500265848005004600ec05280090215) (q (ReplayFast.packedGroup 6 0x7fc27182ba800b2c4400380050096023c32380050026001c047800900960c9c00a80190272025c117824d048e090c12586570c9a192c32484910996072c2b0862d09da148429d838b0ca10066004800c802b004c004800d000e0014009808f0096005432286430182220c004800b006e053c1498a830ac615a42b785bb0032035415d80b5013a08f403b4019800a295c14b401580420012009c009003d001e0098015000e0bb406782f50771001e003803700260a4c309829f141204c40554015800e00dc5248c0315c6005414983a510c9005617680131806001c01b8057019e04144314013800e00dc5248b1115c600140048c03011203740098a09187a00741b18293028a052401087608027300c14f87f7084a2192003c0131622001400380808027002450b8b11000a002c15d823b02da00bc01d8013019629bc09f807880272c44002800901ba018a002c0310009004605a85170595001604c801100122c4406e802d051a0a3c029800505da004c05487ae802700440498b11001202dc08281b100da051407240118012007c588805f004e016c2ba860d00122c4400a83d90062002c4d5839d01320a3a004c009013201ba004c02100120da458880cb011e00440258018802301bc6018383020e011400880290cce2c2401f81170066004a008c00906d2074c06d828501f5002658880090016005c008801b0046052c0e0843b0071008e004822f00ca005c008801b0046002c01a82b900ba09a406a808b0c4215cc5328664806b002c004801b087e00d401c805c806b006c01a8a9f001100e60058017089a1a3402b80cf033a027c19e81128047002c12c82bf052e017c21f808b0ca6015c067809e8037004400b8009045e019400d8a9f0071006e00880170016006c0a58ac70381006e00b80110036147400480f70a0a09b42638055004500e60058259057e03f4085401b807a002407b8011002e002c11780650a0a00e462d82110812067430a839d1026006c0a5403d8022005c28e40398012004400b85050cf2204c0a580750381006e12c81c1027605cc01386c88023005c0048505003600443558383063a147c2ab4011807a0044004822f00ca0a5c0138a9f0072044a008c01b0012017400b8091009600440ce8646807b006c00b80090daa00f4008c00b00ba0244025801100ae057c028403d80121b5401ac035022500e600b82b900160f6c57385ad0b420e743b9401b801209cc00d8035153e044a01ac01705721a3c005401b801209cc117806500ba005c048804b0ca6006c3f580c10c86091c323401b8a9a19541e7801981d21912004c009021a2c4402e8019003602440258653006a153432a83cf0c8a083c01e4035821a0174025806680370024588800b0076098c051401980120434588800b0076098c05280a280132c44001801900362bfc07983a1074e2c6c01d8017006a01240268039070618543bb800908fa0182026caff000600640248033006229241468b5f01061032024c1f103f201cc259401b80060124601801a809300d4026803b002e00641d58283074e0e8458d804918060022024c03900660262004c01700160e0c024802504ca01a40ec87c70f8a1f243e5804f02520c1c0044069804a02f456684bb040a1f6a027c7c50a8e1f3201cc03900150136001803b002e002c257820d00360eac24c8615070600e615c8113087605bc350401b80321024079801b152900d616a82450006005c00c80350aa200e4026840901e6006e00d8b5e809b005c01c82830512170201cc551068e2ffc073831d074e07ac2628bf68033006427c80390006091401ac035007500e616a801989f20cd41a1803902c201241c082b7146e029420080190a92013a024c003006b00d40a54039866a27cc27c803907020adc51b80a50802006402b84c2807313bc1a1833f09fe000c01d8b0903ce020c1148025046d00d612c80e100f1006627f84f906d61474024803906860d1401a8057007a006451a80f88073012427c836b09fe013401c805700d100e628e8039006901a65f4803d82be00f2026c38100761354119805717e5012627c836b0a3a102c27f8049070200ec0f3804d009f1354119404d870200ec00580eb06860d141158035092e00cc0b980a6809313e41b5851d01d201240b38035009a035c0b9804f068a029a027c4f902c2135463c8232809313e401ccb11071500d60b382d5029500be0708402805b00b452c402b805e021200fcb11009200d400f8113005600e4057800a806b00d40248b11009e000450b8bd9057200ec0a881e901fd013e0248b11009e285c5718bd904aa214c035803b02b603fc18c821f184a162450780710131013e5888039000e012402781a500fa0b4c05c404f80722c44488803b064a01a4290804f03a6010a034c0071482078c1c380cb0ffd013e588880b017e041401c8007122200ec04683250a42010c08b8b2703de0414488803b101602ec0d88717006a013c034814f042e1a64050811b083a09da034c06902ca008410f808f0dc501a6003835b05a500e60248b1110e60b2411880351222041450b801f007200ec0ca81f5043e01a461280ad0b120b742be8b2703a2021604a804e80932c4402e810d00962c4402e8085009200cc010869e80930174010808b0016026c01d80dd0091026e5ec87e303ea) (ReplayFast.packedGroup 4 0xa00040868b1106ae0172000cb110006001c0028087000201dc0068001000a07fc15d80b50086074c0058b270166042c015810508be0a2a003c003189e0014082804080072c440088003003e0a5a001c005002900065888005010e001400181f501a6000429080cb0d19000e001801f189e0aea001c00b0892007c001800700f60a5a003c4e30016112406c837500ba09a4045800f0229000e00284e3003e0d7c189880d002604140a64001801a14840008007004a0022000c0050002053400180d9020a0a5a001c0e30003001400380010016006400b8003038a10fc00d8059000a071429085110a3a19c200dc005002e0714005819d008d00660028007142a07fc00c814d01aa04140d24019800a001c0fa80d30a420026065866a800f001400080bf001a001c0ff86210aea17f400c80970a42032c0044019800a002c00b81c5087e01fa003c005010e001a008c005010d001e003800d017e0044009c00b057611241988a6a8023001c05f800114ae15cc4fc8a6a800f003462780068013091c05f801300110006000800d8006007a000c0050032000400b81b1001a0414018802b1492004451e4019800a017402f8015989e0692009c00501a1002601286a9078214ec35e4007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18920 : (runProg 6 (evenMask 217) (s18920,get4 s18920 0) p18920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h52 h71 h72 h74 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u79 := (R (R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72) u103 103)
  have u87 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72) u103 103)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5849,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z1396 27),Z2788,Z3769⟩,⟨⟨(R u91 Z548 91),Z6719,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2940 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z722 u74 74),Z6945,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u44 Z2233 44),Z3202,Z4998⟩,⟨⟨(R Z1038 u116 116),Z7466,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2476,Z3418,Z5383⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5982,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1461 21),Z2837,Z3854⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6779,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u99 (R u98 Z1845 98) 99),(R u121 Z2978 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u79 Z813 79),Z6990,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u101 Z2320 101),Z3264,Z5052⟩,⟨⟨Z1141,Z7545,Z1141,Z1141⟩,(R u98 Z2573 98),Z3491,(R Z5443 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6077,(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1521 u22 22),(R u52 Z2870 52),Z4719⟩,⟨⟨(R u10 Z672 10),Z6823,(R u10 Z672 10),(R u10 Z672 10)⟩,(R (R Z2032 u36 36) u38 38),(R Z3100 u116 116),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z908 u22 22),Z7305,(R Z908 u22 22),(R Z908 u22 22)⟩,Z2368,Z3283,Z5146⟩,⟨⟨(R u87 Z1229 87),Z7709,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u52 Z2651 52),Z3579,(R Z5504 u22 22)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6464,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1614,Z2895,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u10 Z688 10),Z6881,(R u10 Z688 10),(R u10 Z688 10)⟩,(R u121 Z2106 121),Z3158,Z4939⟩,⟨⟨(R u91 Z971 91),Z7403,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u47 Z2439 47),Z3339,(R Z5323 u22 22)⟩,⟨Z1355,(R u101 Z2729 101),Z3694,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5857,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1422 91),(R Z2800 u102 102),Z3813⟩,⟨⟨Z565,Z6728,Z565,Z565⟩,(R u98 Z1758 98),(R u121 Z2944 121),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 (R u71 Z761 71) 79),Z6953,(R u79 (R u71 Z761 71) 79),(R u79 (R u71 Z761 71) 79)⟩,(R u44 Z2242 44),Z3208,Z5022⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23),Z7487,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23)⟩,(R (R Z2483 u108 108) u111 111),Z3445,Z5403⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6006,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1495 u85 85) u95 95),(R u87 Z2850 87),Z3874⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z6787,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u37 Z1879 37),(R u121 Z2982 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z822,Z7014,Z822,Z822⟩,(R Z2350 u38 38),Z3269,Z5084⟩,⟨⟨(R Z1145 u85 85),Z7640,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2585,Z3517,(R Z5457 u22 22)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6098,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1541,Z2874,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u10 Z676 10),Z6831,(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R Z2036 u8 8) u36 36),(R u57 Z3106 57),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z916,Z7335,Z916,Z916⟩,(R Z2377 u102 102),Z3302,Z5188⟩,⟨⟨(R Z1253 u72 72),Z7722,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u52 Z2658 52),Z3614,Z5647⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z6503,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1626,(R Z2906 u116 116),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z699,Z6921,Z699,Z699⟩,(R u44 (R u10 Z2130 10) 44),Z3178,Z4943⟩,⟨⟨Z989,Z7423,Z989,Z989⟩,(R u47 Z2443 47),Z3357,Z5346⟩,⟨(R u27 Z1377 27),(R u101 Z2740 101),Z3743,(R Z5776 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5871,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1426 91),(R Z2805 u102 102),Z3820⟩,⟨⟨(R u44 Z583 44),Z6765,(R u44 Z583 44),(R u44 Z583 44)⟩,(R u98 (R Z1762 u97 97) 98),(R u57 Z2953 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R (R Z801 u8 8) u15 15),Z6971,(R (R Z801 u8 8) u15 15),(R (R Z801 u8 8) u15 15)⟩,Z2276,(R u47 Z3219 47),Z5032⟩,⟨⟨Z1133,Z7510,Z1133,Z1133⟩,(R u121 Z2516 121),Z3469,Z5409⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6046,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1501,Z2861,Z3881⟩,⟨⟨(R u79 Z647 79),Z6795,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u37 Z1885 37),(R u121 (R u91 Z3038 91) 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7026,(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z2355 u38 38),Z3273,(R Z5091 u22 22)⟩,⟨⟨(R u87 (R u71 Z1193 71) 87),Z7665,(R u87 (R u71 Z1193 71) 87),(R u87 (R u71 Z1193 71) 87)⟩,Z2594,Z3524,(R Z5473 u22 22)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z6294,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1548,(R u52 Z2878 52),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z680,Z6838,Z680,Z680⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u121 Z3136 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z925,Z7347,Z925,Z925⟩,(R u47 Z2403 47),Z3311,Z5192⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7805,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 (R Z2668 u36 36) 52),Z3663,Z5691⟩⟩,⟨⟨⟨(R u10 Z475 10),Z6608,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1647,(R Z2911 u116 116),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z707,Z6931,Z707,Z707⟩,(R (R Z2166 u74 74) u108 108),Z3193,Z4948⟩,⟨⟨(R u52 Z1005 52),Z7432,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u44 Z2448 44),Z3375,Z5366⟩,⟨(R u91 Z1382 91),(R (R Z2776 u22 22) u38 38),Z3749,Z5789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5966,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1430 91),(R Z2830 u23 23),Z3825⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6773,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R u121 Z2974 121),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u79 Z806 79),Z6981,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u47 (R u37 Z2291 37) 47),(R Z3258 u111 111),Z5041⟩,⟨⟨Z1137,Z7521,Z1137,Z1137⟩,(R u121 Z2532 121),Z3473,(R Z5432 u22 22)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6069,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1507,(R u52 Z2865 52),Z4095⟩,⟨⟨(R u79 Z657 79),Z6804,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u47 (R u37 Z1960 37) 47),(R u52 (R u44 Z3066 44) 52),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z883,Z7293,Z883,Z883⟩,Z2361,Z3279,Z5123⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z7677,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,(R u99 Z2639 99),Z3547,(R Z5490 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6370,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1552,Z2888,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u10 Z684 10),Z6862,(R u10 Z684 10),(R u10 Z684 10)⟩,(R u121 Z2093 121),(R u121 Z3143 121),Z4914⟩,⟨⟨Z933,Z7375,Z933,Z933⟩,Z2435,Z3315,(R Z5318 u22 22)⟩,⟨⟨(R u10 Z1324 10),Z7816,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u37 (R u21 Z2710 21) 37),Z3689,Z5737⟩⟩,⟨⟨⟨(R u10 Z484 10),Z6626,(R u10 Z484 10),(R u10 Z484 10)⟩,(R Z1653 u95 95),(R u121 Z2933 121),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨Z717,Z6938,Z717,Z717⟩,(R u44 Z2226 44),Z3198,(R Z4957 u22 22)⟩,⟨⟨Z1027,Z7441,Z1027,Z1027⟩,(R u44 Z2453 44),Z3412,(R Z5378 u36 36)⟩,⟨(R u91 Z1391 91),Z2781,Z3754,Z5820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5851,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z1399 27),Z2792,Z3799⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z6720,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u98 Z1752 98),(R u121 Z2941 121),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z723 u74 74),Z6947,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u44 Z2235 44),Z3203,(R Z5016 u36 36)⟩,⟨⟨(R Z1040 u116 116),Z7467,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2477,Z3420,Z5390⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5984,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1467 21),(R u87 Z2839 87),Z3866⟩,⟨⟨Z618,Z6781,Z618,Z618⟩,(R u99 (R u98 Z1848 98) 99),(R u121 Z2979 121),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z815,Z6991,Z815,Z815⟩,(R u101 Z2322 101),Z3265,Z5053⟩,⟨⟨(R Z1142 u85 85),Z7565,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2574,Z3493,(R Z5447 u22 22)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6079,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1534,(R u52 Z2871 52),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z673,Z6826,Z673,Z673⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3101 u108 108),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z910,Z7308,Z910,Z910⟩,Z2371,Z3284,Z5179⟩,⟨⟨(R u87 Z1231 87),Z7710,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u52 Z2652 52),Z3589,Z5594⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6482,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1620,Z2900,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u10 Z689 10),Z6882,(R u10 Z689 10),(R u10 Z689 10)⟩,(R u121 Z2109 121),Z3172,Z4940⟩,⟨⟨(R u91 (R u87 Z973 87) 91),Z7405,(R u91 (R u87 Z973 87) 91),(R u91 (R u87 Z973 87) 91)⟩,(R u47 (R u44 Z2440 44) 47),Z3352,(R Z5324 u22 22)⟩,⟨(R Z1356 u74 74),(R u101 Z2732 101),Z3696,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5863,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1423 91),(R Z2802 u102 102),Z3814⟩,⟨⟨(R u10 Z576 10),Z6729,(R u10 Z576 10),(R u10 Z576 10)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z2945 121),(R (R (R Z4808 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z6956,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,(R u44 (R Z2245 u36 36) 44),Z3209,Z5025⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23),Z7504,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23)⟩,(R (R Z2486 u108 108) u111 111),Z3446,Z5404⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6018,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1496 u95 95),(R Z2853 u103 103),Z3875⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z6790,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u37 Z1880 37),Z2998,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7015,(R Z829 u72 72),(R Z829 u72 72)⟩,(R Z2351 u38 38),Z3270,Z5085⟩,⟨⟨(R Z1146 u85 85),Z7642,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u98 Z2586 98),Z3519,(R Z5462 u22 22)⟩⟩,⟨⟨⟨Z181,Z6262,Z181,Z181⟩,Z1543,Z2875,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u10 Z677 10),Z6833,(R u10 Z677 10),(R u10 Z677 10)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u57 Z3112 57),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z920,Z7340,Z920,Z920⟩,(R Z2379 u102 102),Z3303,Z5189⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7730,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u52 Z2660 52),Z3619,Z5648⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6504,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1629,(R Z2907 u116 116),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z701,Z6924,Z701,Z701⟩,(R u44 (R u10 Z2133 10) 44),Z3180,Z4944⟩,⟨⟨(R u52 Z999 52),Z7426,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u47 Z2444 47),Z3359,Z5348⟩,⟨(R u91 Z1378 91),(R Z2748 u85 85),Z3745,(R Z5779 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5872,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1427 91),Z2806,Z3822⟩,⟨⟨Z596,Z6767,Z596,Z596⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u57 Z2955 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R (R Z802 u8 8) u15 15),Z6974,(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,(R u47 (R u37 Z2278 37) 47),(R u47 Z3225 47),Z5033⟩,⟨⟨Z1134,Z7514,Z1134,Z1134⟩,(R u121 Z2523 121),Z3470,Z5412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6048,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1503,Z2862,Z3882⟩,⟨⟨(R u79 Z648 79),Z6798,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 (R u91 Z3040 91) 121),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7034,(R u65 Z866 65),(R u65 Z866 65)⟩,Z2356,Z3274,(R Z5098 u22 22)⟩,⟨⟨(R (R u87 (R Z1196 u85 85) 87) u95 95),Z7666,(R (R u87 (R Z1196 u85 85) 87) u95 95),(R (R u87 (R Z1196 u85 85) 87) u95 95)⟩,(R u52 Z2595 52),Z3525,(R Z5474 u22 22)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z6318,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1549,Z2879,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z681,Z6857,Z681,Z681⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R u121 Z3137 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z926,Z7350,Z926,Z926⟩,(R u47 (R Z2404 u15 15) 47),Z3312,(R Z5314 u22 22)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7806,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 (R Z2673 u36 36) 52),Z3666,Z5703⟩⟩,⟨⟨⟨(R u10 Z480 10),Z6618,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1648,(R u57 Z2929 57),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨Z711,Z6932,Z711,Z711⟩,Z2170,Z3194,Z4950⟩,⟨⟨(R u52 Z1008 52),Z7433,(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2450,Z3376,Z5367⟩,⟨(R u91 Z1384 91),(R (R Z2777 u22 22) u38 38),Z3750,Z5793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1446,Z2833,Z3827⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6776,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R u121 Z2975 121),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R u79 Z807 79),Z6984,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u101 Z2307 101),(R (R Z3260 u95 95) u111 111),Z5043⟩,⟨⟨Z1138,Z7540,Z1138,Z1138⟩,(R Z2537 u97 97),Z3475,(R Z5436 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6070,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1512,(R u52 Z2866 52),Z4107⟩,⟨⟨(R u79 Z660 79),Z6805,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u37 Z1961 37),(R u52 (R u44 Z3069 44) 52),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z898,Z7295,Z898,Z898⟩,Z2362,Z3280,Z5125⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z7685,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,(R Z2642 u116 116),Z3550,(R Z5491 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z6372,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u27 Z1554 27),Z2889,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z685,Z6871,Z685,Z685⟩,(R u121 Z2096 121),(R u121 Z3144 121),Z4917⟩,⟨⟨Z934,Z7396,Z934,Z934⟩,(R u47 (R u44 Z2436 44) 47),Z3316,(R Z5320 u22 22)⟩,⟨⟨Z1329,Z7817,Z1329,Z1329⟩,(R u37 (R u21 Z2716 21) 37),Z3690,Z5747⟩⟩,⟨⟨⟨(R u10 Z485 10),Z6715,(R u10 Z485 10),(R u10 Z485 10)⟩,(R Z1654 u95 95),(R u121 Z2934 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R Z718 u74 74),Z6940,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u44 Z2227 44),Z3199,(R Z4958 u22 22)⟩,⟨⟨Z1029,Z7443,Z1029,Z1029⟩,(R u44 Z2454 44),Z3413,(R Z5379 u36 36)⟩,⟨(R (R u91 Z1393 91) u95 95),Z2783,Z3755,Z5839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5853,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z1401 27),Z2794,Z3810⟩,⟨⟨(R u91 Z554 91),Z6723,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u98 Z1753 98),(R u121 Z2942 121),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 (R u71 Z752 71) 79),Z6948,(R u79 (R u71 Z752 71) 79),(R u79 (R u71 Z752 71) 79)⟩,(R u44 Z2236 44),Z3204,(R Z5018 u36 36)⟩,⟨⟨(R Z1041 u116 116),Z7478,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2481,Z3441,Z5399⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5998,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1470,(R u87 Z2845 87),Z3868⟩,⟨⟨Z628,Z6782,Z628,Z628⟩,(R u99 Z1851 99),(R u121 Z2980 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z816,Z7010,Z816,Z816⟩,(R Z2325 u111 111),Z3266,Z5077⟩,⟨⟨(R Z1143 u85 85),Z7635,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u98 Z2577 98),Z3495,(R Z5450 u22 22)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6090,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1539,(R u52 Z2872 52),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z674,Z6827,Z674,Z674⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z3102 u108 108) u116 116),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z913,Z7312,Z913,Z913⟩,Z2374,Z3298,Z5180⟩,⟨⟨(R u87 Z1234 87),Z7711,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u52 Z2654 52),Z3598,Z5604⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6501,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1621,Z2901,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u10 Z690 10),Z6917,(R u10 Z690 10),(R u10 Z690 10)⟩,Z2117,Z3173,Z4941⟩,⟨⟨(R u91 Z977 91),Z7408,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u47 (R u44 Z2441 44) 47),Z3353,Z5341⟩,⟨(R Z1357 u74 74),(R u101 Z2734 101),Z3727,(R Z5770 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5869,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1424 91),(R Z2803 u102 102),Z3816⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6730,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u57 Z2947 57),(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨Z777,Z6957,Z777,Z777⟩,(R u44 (R Z2248 u36 36) 44),Z3210,Z5026⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7506,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R Z2487 u108 108),Z3447,Z5405⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6022,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1499 u85 85) u95 95),Z2859,Z3879⟩,⟨⟨(R Z643 u5 5),Z6791,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 Z1882 37),(R u57 (R u27 Z3012 27) 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z830,Z7024,Z830,Z830⟩,(R Z2353 u38 38),Z3271,(R Z5089 u22 22)⟩,⟨⟨(R u87 (R u71 Z1180 71) 87),Z7661,(R u87 (R u71 Z1180 71) 87),(R u87 (R u71 Z1180 71) 87)⟩,(R u98 Z2587 98),Z3521,(R (R Z5467 u22 22) u36 36)⟩⟩,⟨⟨⟨Z187,Z6264,Z187,Z187⟩,Z1546,(R u52 Z2876 52),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u10 Z678 10),Z6836,(R u10 Z678 10),(R u10 Z678 10)⟩,Z2054,(R u57 Z3118 57),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z921,Z7342,Z921,Z921⟩,(R Z2380 u102 102),Z3309,Z5190⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7731,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2662 52),Z3620,Z5649⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6530,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1644,(R Z2908 u116 116),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z705,Z6926,Z705,Z705⟩,(R u98 Z2148 98),Z3181,Z4945⟩,⟨⟨Z1001,Z7428,Z1001,Z1001⟩,(R u47 Z2445 47),Z3372,Z5352⟩,⟨(R u91 Z1380 91),Z2753,Z3746,(R Z5780 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z1428 91),Z2827,Z3823⟩,⟨⟨Z608,Z6768,Z608,Z608⟩,(R u99 Z1799 99),(R u57 Z2956 57),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),Z6976,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z2285 37),(R u47 Z3231 47),Z5038⟩,⟨⟨Z1135,Z7516,Z1135,Z1135⟩,(R u121 Z2525 121),Z3471,Z5413⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6054,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1504,Z2863,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨Z654,Z6800,Z654,Z654⟩,(R u101 Z1901 101),(R u121 (R u91 Z3041 91) 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),Z7035,(R u65 Z872 65),(R u65 Z872 65)⟩,Z2358,Z3275,Z5115⟩,⟨⟨Z1201,Z7675,Z1201,Z1201⟩,(R u52 Z2601 52),Z3545,(R Z5478 u22 22)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6320,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1550,Z2883,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u10 Z682 10),Z6860,(R u10 Z682 10),(R u10 Z682 10)⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R u121 Z3138 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z931,Z7371,Z931,Z931⟩,(R u47 (R Z2406 u15 15) 47),Z3313,(R Z5315 u22 22)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7807,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2700,Z3668,Z5734⟩⟩,⟨⟨⟨(R u10 Z481 10),Z6620,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1649,(R u121 Z2931 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z712,Z6934,Z712,Z712⟩,(R (R Z2219 u108 108) u111 111),Z3195,Z4951⟩,⟨⟨Z1021,Z7436,Z1021,Z1021⟩,Z2451,Z3378,(R Z5376 u36 36)⟩,⟨(R u91 Z1385 91),(R (R Z2778 u22 22) u38 38),Z3752,Z5798⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z5974,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1447,Z2834,Z3835⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6777,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u121 Z2976 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u79 Z809 79),Z6986,(R u79 Z809 79),(R u79 Z809 79)⟩,(R u101 Z2310 101),(R (R Z3262 u95 95) u111 111),Z5047⟩,⟨⟨Z1139,Z7543,Z1139,Z1139⟩,Z2541,Z3488,(R Z5439 u22 22)⟩⟩,⟨⟨⟨Z141,Z6071,Z141,Z141⟩,Z1513,Z2867,(R Z4323 u22 22)⟩,⟨⟨(R Z669 u69 69),Z6818,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u47 (R u37 Z1972 37) 47),(R u52 (R u44 Z3072 44) 52),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R Z904 u22 22),Z7299,(R Z904 u22 22),(R Z904 u22 22)⟩,Z2365,Z3281,Z5127⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z7686,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u52 Z2648 52),Z3570,(R Z5492 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z6450,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u27 Z1560 27),Z2893,(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨Z686,Z6872,Z686,Z686⟩,(R u121 Z2100 121),(R u121 Z3149 121),Z4919⟩,⟨⟨Z935,Z7399,Z935,Z935⟩,(R u47 Z2437 47),Z3321,(R Z5321 u22 22)⟩,⟨Z1344,(R u37 (R u21 Z2719 21) 37),Z3691,Z5748⟩⟩,⟨⟨⟨(R u91 Z541 91),Z6716,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1655 u95 95),(R u121 Z2938 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R Z719 u74 74),Z6943,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u44 Z2229 44),Z3200,(R Z4959 u22 22)⟩,⟨⟨Z1036,Z7462,Z1036,Z1036⟩,Z2455,Z3415,(R Z5380 u36 36)⟩,⟨Z1394,Z2784,Z3756,Z5847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5854,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1421 91),Z2797,Z3811⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z6725,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u98 Z1754 98),(R u121 Z2943 121),(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 (R u71 Z755 71) 79),Z6951,(R u79 (R u71 Z755 71) 79),(R u79 (R u71 Z755 71) 79)⟩,(R u44 Z2239 44),Z3207,Z5021⟩,⟨⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23),Z7486,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23)⟩,(R (R Z2482 u108 108) u111 111),Z3443,Z5400⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6000,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R (R Z1494 u85 85) u95 95),(R u87 Z2847 87),Z3873⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z6785,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u98 Z1857 98),(R u121 Z2981 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z819,Z7013,Z819,Z819⟩,Z2329,Z3268,Z5082⟩,⟨⟨(R Z1144 u85 85),Z7637,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u98 Z2584 98),Z3496,(R Z5452 u22 22)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6094,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1540,Z2873,(R (R (R Z4736 u8 8) u22 22) u72 72)⟩,⟨⟨Z675,Z6828,Z675,Z675⟩,(R (R Z2035 u8 8) u38 38),(R (R Z3103 u108 108) u116 116),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z914,Z7332,Z914,Z914⟩,(R Z2376 u102 102),Z3300,Z5187⟩,⟨⟨Z1238,Z7720,Z1238,Z1238⟩,(R u52 Z2656 52),Z3613,Z5621⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6502,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1622,Z2905,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z691,Z6920,Z691,Z691⟩,(R u10 Z2124 10),Z3174,(R Z4942 u36 36)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z7409,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u47 (R u44 Z2442 44) 47),Z3355,(R Z5342 u36 36)⟩,⟨(R Z1358 u74 74),(R u101 Z2738 101),Z3742,(R Z5775 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5870,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1425 91),(R Z2804 u102 102),Z3817⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6764,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u57 Z2951 57),(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z6958,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,(R u44 (R Z2249 u36 36) 44),Z3211,Z5029⟩,⟨⟨Z1132,Z7509,Z1132,Z1132⟩,Z2511,Z3449,Z5408⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1500,(R u52 Z2860 52),Z3880⟩,⟨⟨(R u79 Z645 79),Z6794,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u37 Z1883 37),(R u121 (R u91 Z3029 91) 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7025,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z2354 u38 38),Z3272,(R Z5090 u22 22)⟩,⟨⟨(R u87 (R u71 Z1184 71) 87),Z7664,(R u87 (R u71 Z1184 71) 87),(R u87 (R u71 Z1184 71) 87)⟩,(R Z2589 u116 116),Z3522,(R (R Z5469 u22 22) u36 36)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z6282,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,Z1547,(R u52 Z2877 52),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z679,Z6837,Z679,Z679⟩,(R (R Z2058 u102 102) u103 103),(R u121 Z3132 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z922,Z7345,Z922,Z922⟩,(R Z2381 u102 102),Z3310,Z5191⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2665 52),Z3661,Z5661⟩⟩,⟨⟨⟨(R u10 Z472 10),Z6532,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1646,(R Z2910 u116 116),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z706,Z6930,Z706,Z706⟩,(R u98 Z2160 98),Z3192,Z4946⟩,⟨⟨(R u52 Z1002 52),Z7431,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u44 Z2446 44),Z3373,(R Z5353 u36 36)⟩,⟨(R u91 Z1381 91),(R Z2774 u38 38),Z3747,(R Z5783 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5956,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1429 91),(R Z2829 u23 23),Z3824⟩,⟨⟨(R Z612 u74 74),Z6771,(R Z612 u74 74),(R Z612 u74 74)⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R u121 Z2973 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u79 Z804 79),Z6979,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u47 (R u37 Z2290 37) 47),Z3233,Z5039⟩,⟨⟨Z1136,Z7519,Z1136,Z1136⟩,(R u121 Z2529 121),Z3472,(R Z5431 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6058,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1506,(R u52 Z2864 52),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R u79 Z656 79),Z6803,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3052,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),Z7036,(R Z878 u85 85),(R Z878 u85 85)⟩,Z2359,Z3277,Z5116⟩,⟨⟨Z1219,Z7676,Z1219,Z1219⟩,(R u99 Z2632 99),Z3546,(R Z5485 u22 22)⟩⟩,⟨⟨⟨Z247,Z6354,Z247,Z247⟩,Z1551,Z2887,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),Z6861,(R u10 Z683 10),(R u10 Z683 10)⟩,Z2064,(R u121 Z3142 121),Z4908⟩,⟨⟨Z932,Z7374,Z932,Z932⟩,(R u47 (R Z2407 u15 15) 47),Z3314,(R (R Z5317 u22 22) u36 36)⟩,⟨⟨Z1307,Z7815,Z1307,Z1307⟩,(R u37 Z2703 37),Z3670,Z5735⟩⟩,⟨⟨⟨(R u10 Z482 10),Z6622,(R u10 Z482 10),(R u10 Z482 10)⟩,Z1651,(R u121 Z2932 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z713,Z6935,Z713,Z713⟩,(R u44 Z2224 44),Z3196,(R Z4953 u22 22)⟩,⟨⟨Z1026,Z7438,Z1026,Z1026⟩,(R u44 Z2452 44),Z3380,(R Z5377 u36 36)⟩,⟨(R u91 Z1390 91),(R (R Z2779 u22 22) u38 38),Z3753,Z5799⟩⟩⟩,⟨⟨⟨⟨Z35,Z5976,Z35,Z35⟩,(R u21 Z1455 21),(R u87 Z2836 87),Z3841⟩,⟨⟨(R Z616 u108 108),Z6778,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R u121 Z2977 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u79 Z810 79),Z6989,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u101 Z2311 101),(R (R Z3263 u95 95) u111 111),Z5051⟩,⟨⟨Z1140,Z7544,Z1140,Z1140⟩,(R u52 Z2554 52),Z3489,(R Z5441 u22 22)⟩⟩,⟨⟨⟨Z149,Z6072,Z149,Z149⟩,Z1516,Z2868,Z4659⟩,⟨⟨Z671,Z6821,Z671,Z671⟩,Z2011,(R (R Z3099 u108 108) u116 116),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z906 u22 22),Z7304,(R Z906 u22 22),(R Z906 u22 22)⟩,Z2367,Z3282,Z5136⟩,⟨⟨(R u87 Z1228 87),Z7706,(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u52 Z2649 52),Z3574,(R Z5495 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z6462,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1606,Z2894,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z687,Z6873,Z687,Z687⟩,(R u121 Z2102 121),(R u121 Z3150 121),Z4920⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z7400,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u47 Z2438 47),Z3326,(R Z5322 u22 22)⟩,⟨(R Z1354 u74 74),(R u37 (R u21 Z2720 21) 37),Z3692,Z5749⟩⟩,⟨⟨⟨(R u91 (R u79 Z544 79) 91),Z6717,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R Z1656 u95 95),(R u121 Z2939 121),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R Z720 u74 74),Z6944,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u44 Z2230 44),Z3201,(R Z4963 u22 22)⟩,⟨⟨(R Z1037 u116 116),Z7465,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2475,Z3417,Z5382⟩,⟨(R u27 Z1395 27),Z2786,Z3757,Z5848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18920 ok18920)
