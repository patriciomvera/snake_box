import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s15833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 87970057289736) (lf 90119) (lf 90119)) (lf 11215908654132681343016) (lf 7181475939) (lf 13087752250)) (node (node (lf 774704907278172292) (lf 76973062275084) (lf 774704907278172292) (lf 774704907278172292)) (lf 68723570860085) (lf 16980549845) (lf 98967321215016)) (node (node (lf 270365) (lf 107762877497376) (lf 270365) (lf 270365)) (lf 1613893) (lf 3178773) (lf 9372080988917983051816)) (node (node (lf 10773132750418941878306) (lf 901228) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 7852433477) (lf 3293521) (lf 98417297113124))) (node (node (node (lf 1335443) (lf 882780301003620360) (lf 1335443) (lf 1335443)) (lf 103916265447589) (lf 61029808136231) (lf 17047249022)) (node (node (lf 10403111059) (lf 738668411462385678) (lf 10403111059) (lf 10403111059)) (lf 106115557138589) (lf 8389615675) (lf 125356405981236)) (node (node (lf 52229017165851) (lf 11006427172) (lf 52229017165851) (lf 52229017165851)) (lf 40136939708425) (lf 3195173) (lf 806222408020246540)) (node (node (lf 11745435815) (lf 882808888440160316) (lf 11745435815) (lf 11745435815)) (lf 15101239449) (lf 3457381) (lf 884787))) (node (node (node (lf 9597689991) (lf 6936669403027247153164) (lf 9597689991) (lf 9597689991)) (lf 1564823) (lf 59930565189677) (lf 107213927415852)) (node (node (lf 14429642887) (lf 999877188910628878) (lf 14429642887) (lf 14429642887)) (lf 12953575599) (lf 2089087) (lf 6641584557038233780252)) (node (node (lf 87421577519247) (lf 90167336026148) (lf 87421577519247) (lf 87421577519247)) (lf 1794253) (lf 3473719) (lf 806234502782550030)) (node (node (lf 828755251310133384) (lf 122053173428294) (lf 828755251310133384) (lf 828755251310133384)) (lf 8389353501) (lf 3309935) (lf 107764152664132))) (node (node (node (lf 900803497552822404) (lf 9395896332) (lf 900803497552822404) (lf 900803497552822404)) (lf 12953526425) (lf 2023635) (lf 102264782405656)) (node (node (lf 85232590957988797898440714) (lf 84667093352474) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11806208974138999439392) (lf 3383707) (lf 7084360464600666636328)) (node (node (lf 106113677910173) (lf 122058407919676) (lf 106113677910173) (lf 106113677910173)) (lf 5302181903) (lf 3342661) (lf 98416626024474)) (node (lf 12617883788) (lf 8265145767599913156766) (lf 3416479) (lf 135804584968272)))) (node (node (node (node (lf 286739) (lf 738665112927502344) (lf 286739) (lf 286739)) (lf 1466419) (lf 1876069) (lf 14228676692)) (node (node (lf 1171471) (lf 76973196574732) (lf 1171471) (lf 1171471)) (lf 68723839311917) (lf 991351) (lf 11275272232)) (node (node (lf 499741) (lf 10738319392) (lf 499741) (lf 499741)) (lf 1459221260487139394) (lf 3326229) (lf 8412499018511429255212)) (node (node (lf 99517413531813) (lf 107759522054192) (lf 99517413531813) (lf 99517413531813)) (lf 16443416773) (lf 3408215) (lf 98417297440804))) (node (node (node (lf 9463472261) (lf 6051171644292049518604) (lf 9463472261) (lf 9463472261)) (lf 1098979476296319140) (lf 1892581) (lf 878300894658461736)) (node (node (lf 1243022086335823890) (lf 9530114062) (lf 1243022086335823890) (lf 1243022086335823890)) (lf 9298023808194401697964) (lf 16980598971) (lf 12483231802)) (node (node (lf 34636696870927) (lf 11006754852) (lf 34636696870927) (lf 34636696870927)) (lf 1477224663142137864) (lf 3457321) (lf 12013633548)) (node (node (lf 8486285992611741450374) (lf 107757508804676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 123159531028632) (lf 3457383) (lf 1466478))) (node (node (node (lf 11208351879) (lf 8191048000041778364428) (lf 11208351879) (lf 11208351879)) (lf 4362543157) (lf 1639378441399468076) (lf 1135014320964337722)) (node (node (lf 10330428900450345598984) (lf 78072708202510) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17114325179) (lf 17114587327) (lf 9297915703657241051164)) (node (node (lf 122608365592719) (lf 999889284478255140) (lf 122608365592719) (lf 122608365592719)) (lf 1794255) (lf 3440955) (lf 78070023610382)) (node (node (lf 59926672416805) (lf 7382859856) (lf 59926672416805) (lf 59926672416805)) (lf 1567305452923551772) (lf 3424627) (lf 107764152909892))) (node (node (node (lf 900812294652502148) (lf 882782497342357516) (lf 900812294652502148) (lf 900812294652502148)) (lf 11585104751533025091634) (lf 1859763) (lf 138548666662936)) (node (node (lf 8043618172539944263818) (lf 882790194058133530) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953559225) (lf 3326217) (lf 7084387486198430908456)) (node (node (lf 1008911880453079196) (lf 13153992772) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14966972559) (lf 3375433) (lf 806234503990509600)) (node (lf 61026184060967) (lf 9371950412022486253726) (lf 3441023) (lf 5682227753418909384712)))) (node (node (node (node (lf 1138821) (lf 9127460872) (lf 1138821) (lf 1138821)) (lf 417811) (lf 59930162274341) (lf 15033524320)) (node (node (lf 783713206178758790) (lf 7231817309306648477710) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723570745373) (lf 2089207) (lf 102266124582956)) (node (node (lf 103914386186381) (lf 846764695573987360) (lf 103914386186381) (lf 103914386186381)) (lf 8412634141899923931268) (lf 3244315) (lf 806234502379896840)) (node (node (lf 8412526040113757855906) (lf 7382548528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12618104422856248672278) (lf 3195229) (lf 16577495108))) (node (node (node (lf 13221601413) (lf 639588117598289932) (lf 13221601413) (lf 13221601413)) (lf 1564857) (lf 1876137) (lf 92367030124555)) (node (node (lf 2080579607) (lf 78070023585806) (lf 2080579607) (lf 2080579607)) (lf 4362592287) (lf 2072701) (lf 126457259802696)) (node (node (lf 88521357615255) (lf 999889283538354212) (lf 88521357615255) (lf 88521357615255)) (lf 1646729) (lf 3326257) (lf 882782497342382092)) (node (node (lf 31338833158153) (lf 107759387934788) (lf 31338833158153) (lf 31338833158153)) (lf 1007707) (lf 3195245) (lf 7986528304))) (node (node (node (lf 40134926082057) (lf 6936696424625011425292) (lf 40134926082057) (lf 40134926082057)) (lf 4362543129) (lf 13503516619794991923246) (lf 1135030264486920288)) (node (node (lf 101715631349897) (lf 738675006653104154) (lf 101715631349897) (lf 101715631349897)) (lf 1581121) (lf 2089153) (lf 6420241649148895789096)) (node (node (lf 53330676293663) (lf 573488) (lf 53330676293663) (lf 53330676293663)) (lf 13758931085) (lf 3440961) (lf 135799216373774)) (node (lf 33538124849165) (lf 1826911) (lf 3408249) (lf 122052099489843))) (node (node (node (lf 1155211) (lf 76973062094860) (lf 1155211) (lf 1155211)) (lf 855787295844221082) (lf 8389599349) (lf 98966515908636)) (node (node (lf 2214830107) (lf 84669777887258) (lf 2214830107) (lf 2214830107)) (lf 1597507) (lf 3260685) (lf 9371783751342576058408)) (node (node (lf 11208532131) (lf 655430) (lf 11208532131) (lf 11208532131)) (lf 184724396580942) (lf 3244363) (lf 98417028759584)) (node (lf 61026049777679) (lf 53332689952801) (lf 13087506460) (lf 630578719991365640)))) (node (node (node (node (lf 1138823) (lf 882780298319101960) (lf 1138823) (lf 1138823)) (lf 1466515) (lf 16443547845) (lf 983107)) (node (node (lf 7600842271574514024582) (lf 90169483231246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 103916399665309) (lf 1693419988264583224) (lf 126455380754476)) (node (node (lf 103364630364300) (lf 87968178634784) (lf 103364630364300) (lf 103364630364300)) (lf 98531217785703672605851654) (lf 3522847) (lf 98415418064904)) (node (node (lf 8412526040113757855876) (lf 122053039210544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14430150857) (lf 3318163) (lf 1466448))) (node (node (node (lf 4764803079) (lf 5903651734897633214476) (lf 4764803079) (lf 4764803079)) (lf 1564851) (lf 7315742819) (lf 878307491996762156)) (node (node (lf 10268893319) (lf 846754799969337358) (lf 10268893319) (lf 10268893319)) (lf 4228243487) (lf 14020088513050675347516) (lf 126458870415456)) (node (node (lf 88521357582479) (lf 882795694166409252) (lf 88521357582479) (lf 88521357582479)) (lf 876635) (lf 3522869) (lf 1112511163147206668)) (node (node (lf 11342766217) (lf 122052099571782) (lf 11342766217) (lf 11342766217)) (lf 16846151899) (lf 3342701) (lf 103366106071100))) (node (node (node (lf 9740205152083657170950) (lf 738667310071709708) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12953526453) (lf 2023669) (lf 138551552344184)) (node (node (lf 828750302635278472) (lf 10335420442) (lf 828750302635278472) (lf 828750302635278472)) (lf 11806208975238779568176) (lf 139654889996480) (lf 6862972514117985091624)) (node (node (lf 10625612834976808796184) (lf 901168) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7449747535) (lf 3195205) (lf 846775146571595802)) (node (lf 103915460010125) (lf 69825364451359) (lf 3539321) (lf 16576774214))) (node (node (node (lf 147336437276682) (lf 8191237151226128269324) (lf 147336437276682) (lf 147336437276682)) (lf 35738222026805) (lf 8389566565) (lf 125354795368476)) (node (node (lf 237595) (lf 90170691190816) (lf 237595) (lf 237595)) (lf 811075) (lf 3211535) (lf 1008898683561574440)) (node (node (lf 29140078370853) (lf 14898937936) (lf 29140078370853) (lf 29140078370853)) (lf 14430150867) (lf 3178833) (lf 98417296932900)) (node (lf 12752117902) (lf 15101321377) (lf 13087604776) (lf 7231763262812585050120))))) (node (node (node (node (node (lf 155655) (lf 90169080578056) (lf 155655) (lf 155655)) (lf 1369121227842879528) (lf 7181492323) (lf 13087801408)) (node (node (lf 918820095354028164) (lf 76973196492812) (lf 918820095354028164) (lf 918820095354028164)) (lf 68723570860061) (lf 16980549813) (lf 102265856147496)) (node (node (lf 2214830093) (lf 10737991712) (lf 2214830093) (lf 2214830093)) (lf 55531042054213) (lf 3195157) (lf 6641611587432091074604)) (node (node (lf 10773348923201055662114) (lf 107756837699632) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 696389) (lf 3342673) (lf 90167940005924))) (node (node (node (lf 1597587) (lf 882780301137838088) (lf 1597587) (lf 1597587)) (lf 846777897163571364) (lf 13208400242012121219110) (lf 900827138327379996)) (node (node (lf 14161240211) (lf 9529851918) (lf 14161240211) (lf 14161240211)) (lf 103915996946589) (lf 8523833435) (lf 12080578612)) (node (node (lf 18144022421519) (lf 11006509092) (lf 18144022421519) (lf 18144022421519)) (lf 44535120453641) (lf 3227941) (lf 693631311851765772)) (node (node (lf 11342766215) (lf 999902477678067772) (lf 11342766215) (lf 11342766215)) (lf 123159665344664) (lf 3359079) (lf 1466476))) (node (node (node (lf 10134560903) (lf 7231817308207136849932) (lf 10134560903) (lf 10134560903)) (lf 1368215) (lf 68726792429613) (lf 1144021519279570988)) (node (node (lf 1253401) (lf 78072573902862) (lf 1253401) (lf 1253401)) (lf 12953575583) (lf 14093884496544902529086) (lf 6862945485923151052828)) (node (node (lf 105014032031887) (lf 999889283538616356) (lf 105014032031887) (lf 105014032031887)) (lf 1925325) (lf 3522871) (lf 12013649934)) (node (node (lf 1417261) (lf 7382859846) (lf 1417261) (lf 1417261)) (lf 8389402709) (lf 3482023) (lf 999906881429028932))) (node (node (node (lf 900812293645844612) (lf 122055186694156) (lf 900812293645844612) (lf 900812293645844612)) (lf 12416524441) (lf 2056419) (lf 105563317338136)) (node (node (lf 102815008792731) (lf 84667764441114) (lf 102815008792731) (lf 102815008792731)) (lf 106115691421857) (lf 3178761) (lf 8264952085320225423400)) (node (node (lf 864779649745649816) (lf 12617351228) (lf 864779649745649816) (lf 864779649745649816)) (lf 7449862223) (lf 3162439) (lf 84667764465690)) (node (lf 103365704188044) (lf 9371954918371161194654) (lf 3539325) (lf 12013371472)))) (node (node (node (node (lf 548883) (lf 9127198728) (lf 548883) (lf 548883)) (lf 434227) (lf 59930162520101) (lf 14362001419)) (node (node (lf 9961593097067773902854) (lf 999876090338721804) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 68723839311901) (lf 1040503) (lf 138549740404776)) (node (node (lf 4093878285) (lf 87965628235808) (lf 4093878285) (lf 4093878285)) (lf 125908377247941) (lf 3424537) (lf 1035922480349102124)) (node (node (lf 95119098552453) (lf 5369282608) (lf 95119098552453) (lf 95119098552453)) (lf 134154714497220) (lf 3424599) (lf 1466416))) (node (node (node (lf 11074084997) (lf 78074720927756) (lf 11074084997) (lf 11074084997)) (lf 516153) (lf 15504023721) (lf 864783491727163403)) (node (node (lf 1243039678521868306) (lf 9530343438) (lf 1243039678521868306) (lf 1243039678521868306)) (lf 9298023808194401697948) (lf 17114816747) (lf 138551351017536)) (node (node (lf 52228882915343) (lf 882795691481890852) (lf 52228882915343) (lf 52228882915343)) (lf 1646789) (lf 3178801) (lf 16577036300)) (node (node (lf 1384489) (lf 999906875724578884) (lf 1384489) (lf 1384489)) (lf 1794139) (lf 3506535) (lf 107764152565808))) (node (node (node (lf 747680011046158471) (lf 693631315811188748) (lf 747680011046158471) (lf 747680011046158471)) (lf 3825639449) (lf 69826438324327) (lf 1008916274136809483)) (node (node (lf 88520954929289) (lf 87971265249306) (lf 88520954929289) (lf 88520954929289)) (lf 12819226783) (lf 1148555360443547838) (lf 8265042150715703230492)) (node (node (lf 8191210140627843072142) (lf 90167336337444) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1925327) (lf 3522875) (lf 98415820718094)) (node (node (lf 33538393350157) (lf 122053173543006) (lf 33538393350157) (lf 33538393350157)) (lf 1567320846489042972) (lf 3473779) (lf 107760126378052))) (node (node (node (lf 106507) (lf 76970511958028) (lf 106507) (lf 106507)) (lf 94905178124558541550665754) (lf 1728691) (lf 92369446043676)) (node (node (lf 8043618171440365453450) (lf 8191237158922709663770) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12953559201) (lf 3178765) (lf 8264979106917989695528)) (node (node (lf 1008911880453079192) (lf 122058944790596) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1513262256791076936) (lf 3424585) (lf 12013797408)) (node (lf 34637904994319) (lf 1843297) (lf 3539327) (lf 76974940848136)))) (node (node (node (node (lf 1204357) (lf 122054918258696) (lf 1204357) (lf 1204357)) (lf 1482931) (lf 13134604257418382426148) (lf 15033983072)) (node (node (lf 927828394254614662) (lf 693632412638461966) (lf 927828394254614662) (lf 927828394254614662)) (lf 106115557187757) (lf 2023655) (lf 105564659515436)) (node (node (lf 103914654638221) (lf 87966299504672) (lf 103914654638221) (lf 103914654638221)) (lf 8412670170696942895236) (lf 3277083) (lf 12013600776)) (node (node (lf 8412490009117514285188) (lf 122052099571760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14967038163) (lf 3277149) (lf 1466438))) (node (node (node (lf 13221798021) (lf 639588118269378572) (lf 13221798021) (lf 13221798021)) (lf 1515687) (lf 1646761) (lf 92367030345768)) (node (node (lf 5838675991) (lf 78070694674446) (lf 5838675991) (lf 5838675991)) (lf 8523358271) (lf 8389615725) (lf 13422755912)) (node (node (lf 88521357615247) (lf 90167201628196) (lf 88521357615247) (lf 88521357615247)) (lf 745551) (lf 3375413) (lf 882803942651101196)) (node (node (lf 10920724719606218145828) (lf 107759522152516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 745499) (lf 3244397) (lf 16576544816))) (node (node (node (lf 1188972293469052934) (lf 720652911562194956) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 8120705081) (lf 13503584176538449985582) (lf 125357412778084)) (node (node (lf 10805780617) (lf 10335158298) (lf 10805780617) (lf 10805780617)) (lf 35738356162593) (lf 2072801) (lf 7084324435803647606824)) (node (node (lf 35736342732825) (lf 655408) (lf 35736342732825) (lf 35736342732825)) (lf 1695823) (lf 3522881) (lf 98415821045774)) (node (lf 59927477723173) (lf 69825498701911) (lf 3424633) (lf 122057803939910))) (node (node (node (lf 1171595) (lf 7231970430594467725324) (lf 1171595) (lf 1171595)) (lf 1126004373065261234) (lf 8121131109) (lf 105563585773596)) (node (node (lf 18143888236557) (lf 999883785980477466) (lf 18143888236557) (lf 18143888236557)) (lf 565315) (lf 3293453) (lf 864783495485456424)) (node (node (lf 15235063971) (lf 14898937926) (lf 15235063971) (lf 15235063971)) (lf 184724396580936) (lf 3260747) (lf 135800424103968)) (node (lf 61027123585039) (lf 6510223393) (lf 13087522846) (lf 630578721870413832)))) (node (node (node (node (lf 1204359) (lf 74774038839304) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 15369543845) (lf 1597560)) (node (node (lf 1204243) (lf 7231862345302922264590) (lf 1204243) (lf 1204243)) (lf 103916399599773) (lf 206716307161144) (lf 11543707692)) (node (node (lf 103364831715468) (lf 999887085589217312) (lf 103364831715468) (lf 103364831715468)) (lf 98531217821735768159698950) (lf 3277089) (lf 98415418146824)) (node (node (lf 3154452519) (lf 122053173428272) (lf 3154452519) (lf 3154452519)) (lf 14430150809) (lf 3514795) (lf 974928))) (node (node (node (lf 1543626759) (lf 6051225687487578062860) (lf 1543626759) (lf 1543626759)) (lf 1466535) (lf 8255283307) (lf 954870334929666092)) (node (node (lf 14429659287) (lf 882783597659455502) (lf 14429659287) (lf 14429659287)) (lf 8523341871) (lf 16980598973) (lf 15301804132)) (node (node (lf 105014166282383) (lf 90165322760228) (lf 105014166282383) (lf 105014166282383)) (lf 12175328519692063621130) (lf 3359031) (lf 135799082156044)) (node (node (lf 101716168319113) (lf 7248412742) (lf 101716168319113) (lf 101716168319113)) (lf 14967070875) (lf 3162479) (lf 103362079539260))) (node (node (node (lf 92919001325703) (lf 9395634188) (lf 92919001325703) (lf 92919001325703)) (lf 12416622761) (lf 2056437) (lf 85772107743256)) (node (node (lf 1269787) (lf 122056126218266) (lf 1269787) (lf 1269787)) (lf 11806208975238779568160) (lf 3162371) (lf 7084333443002902364200)) (node (node (lf 10625756950164884652056) (lf 107764756545596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5436465167) (lf 3227973) (lf 882803943590625306)) (node (lf 103365704188044) (lf 69825364418591) (lf 3187075) (lf 12013387846))) (node (node (node (lf 147337511018506) (lf 882782500026875916) (lf 147337511018506) (lf 147337511018506)) (lf 35738222026781) (lf 8389566517) (lf 10469965852)) (node (node (lf 1946378253) (lf 738678305187987488) (lf 1946378253) (lf 1946378253)) (lf 1614019) (lf 3260687) (lf 9298167911833444024360)) (node (node (lf 55528357437477) (lf 884816) (lf 55528357437477) (lf 55528357437477)) (lf 1744981) (lf 3211601) (lf 846775147242684452)) (node (lf 104465350049934) (lf 15101321377) (lf 13087637548) (lf 639585921125171208))))) (node (node (node (node (node (lf 286727) (lf 738665108900970504) (lf 286727) (lf 286727)) (lf 1369129474381430828) (lf 15369789603) (lf 13423370312)) (node (node (lf 918828891447050372) (lf 999876089399083020) (lf 918828891447050372) (lf 918828891447050372)) (lf 35738221977629) (lf 16443547861) (lf 123156577386536)) (node (node (lf 4093911069) (lf 10738073632) (lf 4093911069) (lf 4093911069)) (lf 1459212463588810818) (lf 3227925) (lf 7379481350381815316524)) (node (node (lf 10773348927599370608674) (lf 107757508788272) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 958549) (lf 3162451) (lf 98417297195044))) (node (node (node (lf 1597603) (lf 74774173319176) (lf 1597603) (lf 1597603)) (lf 9002857885867424759972) (lf 13208400238163494748198) (lf 1135014319085289502)) (node (node (lf 945853788618670227) (lf 107761669537806) (lf 945853788618670227) (lf 945853788618670227)) (lf 139100905971869) (lf 8523833403) (lf 138550545711156)) (node (node (lf 52229017165839) (lf 122056797306916) (lf 52229017165839) (lf 52229017165839)) (lf 44535120437257) (lf 3309861) (lf 693631316415168524)) (node (node (lf 11745419427) (lf 103361341341756) (lf 11745419427) (lf 11745419427)) (lf 117661972889752) (lf 3408231) (lf 974956))) (node (node (node (lf 11208302727) (lf 693631313126834188) (lf 11208302727) (lf 11208302727)) (lf 2023591) (lf 1639370194860933164) (lf 1135014320159031342)) (node (node (lf 1677910025) (lf 78072708120590) (lf 1677910025) (lf 1677910025)) (lf 12819325103) (lf 14093884496544902398014) (lf 7084306414808068325404)) (node (node (lf 122606218076303) (lf 90167201890340) (lf 122606218076303) (lf 122606218076303)) (lf 1679499) (lf 3359035) (lf 846775145766289422)) (node (node (lf 33538393350181) (lf 122053039210576) (lf 33538393350181) (lf 33538393350181)) (lf 8389402653) (lf 3359091) (lf 107764152893508))) (node (node (node (lf 7379454317793297612932) (lf 9396125708) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 864792845361676440) (lf 2056371) (lf 123155503644696)) (node (node (lf 6862900449933387776138) (lf 999883785980215322) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953575585) (lf 3211529) (lf 810740299956912168)) (node (node (lf 1008894837821505688) (lf 12617367612) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6375989263) (lf 3211591) (lf 98416626106394)) (node (lf 1433647) (lf 9371954918371161129118) (lf 3359103) (lf 16576774224)))) (node (node (node (node (lf 9518817198302440800262) (lf 107761266884616) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 483379) (lf 55531981545509) (lf 14362894422)) (node (node (lf 9961593105863866925062) (lf 999876090472939532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 68723570810925) (lf 974951) (lf 95669054717996)) (node (node (lf 88521223397517) (lf 87966299324448) (lf 88521223397517) (lf 88521223397517)) (lf 8412670172896167502018) (lf 3162395) (lf 806221308240166920)) (node (node (lf 125906229469349) (lf 122052099489840) (lf 125906229469349) (lf 125906229469349)) (lf 1761367) (lf 3473751) (lf 12617932860))) (node (node (node (lf 13221568645) (lf 639588116121894924) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123072213014) (lf 1892521) (lf 864783491928686632)) (node (node (lf 1243039680132513810) (lf 9530359822) (lf 1243039680132513810) (lf 1243039680132513810)) (lf 4362592315) (lf 17114816699) (lf 123158724870216)) (node (node (lf 86441664369572614550798358) (lf 90164651491364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13490495625) (lf 3211569) (lf 98415686320140)) (node (node (lf 26940786663433) (lf 107759522070596) (lf 26940786663433) (lf 26940786663433)) (lf 778331) (lf 3539303) (lf 135802839924784))) (node (node (node (lf 1122313) (lf 87970325725196) (lf 1122313) (lf 1122313)) (lf 8120639541) (lf 69826438291503) (lf 1026930679290298440)) (node (node (lf 10805780631) (lf 738675004505620506) (lf 10805780631) (lf 10805780631)) (lf 17114325167) (lf 2089213) (lf 1008892086491807772)) (node (node (lf 1318945) (lf 12616958000) (lf 1318945) (lf 1318945)) (lf 1794243) (lf 3350935) (lf 78073312100366)) (node (lf 59927477755949) (lf 1567320846086340636) (lf 3252619) (lf 135802840268868))) (node (node (node (lf 122891) (lf 76971183046668) (lf 122891) (lf 122891)) (lf 105016045559963) (lf 9224480056518695862450) (lf 94568469331996)) (node (node (lf 8043618172539877081226) (lf 84667764621338) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12953526433) (lf 3195149) (lf 837761897721184296)) (node (node (lf 1008911880453062808) (lf 13154222148) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1513262256791076936) (lf 3162443) (lf 16577200160)) (node (lf 61027123601455) (lf 6510338129) (lf 1597451) (lf 7231754255613330292744)))) (node (node (node (node (lf 1335429) (lf 9127690248) (lf 1335429) (lf 1335429)) (lf 1532083) (lf 13134604253569890156580) (lf 15302418532)) (node (node (lf 927837190347636870) (lf 693632413309550606) (lf 927837190347636870) (lf 927837190347636870)) (lf 106115557187741) (lf 2023639) (lf 123156845821996)) (node (node (lf 87971467575436) (lf 87968178552864) (lf 87971467575436) (lf 87971467575436)) (lf 56630687899719) (lf 3359007) (lf 846775145363636232)) (node (node (lf 8412526037914533249156) (lf 7248412720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108007568553951382) (lf 3342685) (lf 2023494))) (node (node (node (lf 1105927) (lf 639588120148426764) (lf 1105927) (lf 1105927)) (lf 1515671) (lf 126459139653800) (lf 878297596391964716)) (node (node (lf 5838725143) (lf 78072573722638) (lf 5838725143) (lf 5838725143)) (lf 4228341791) (lf 8389566573) (lf 139651399532616)) (node (node (lf 105014166282395) (lf 90167335845924) (lf 105014166282395) (lf 105014166282395)) (lf 876623) (lf 3391797) (lf 76970511982604)) (node (node (lf 10920724715757726105608) (lf 999906876664299588) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6376087579) (lf 3260781) (lf 882808893070671932))) (node (node (node (lf 1188989885655097350) (lf 90169349013516) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 8120639529) (lf 811091) (lf 1135032463510175844)) (node (node (lf 12416458905) (lf 107762474844186) (lf 12416458905) (lf 12416458905)) (lf 35738221944865) (lf 2072769) (lf 9371720700947792756776)) (node (node (lf 53330676293661) (lf 14898937904) (lf 53330676293661) (lf 53330676293661)) (lf 5436465223) (lf 3547567) (lf 12013748250)) (node (lf 59926403915789) (lf 53332690001951) (lf 3449251) (lf 122053777408070))) (node (node (node (lf 1269899) (lf 846753700457709580) (lf 1269899) (lf 1269899)) (lf 9224227824150620029082) (lf 8121131093) (lf 109961632350236)) (node (node (lf 2214830107) (lf 84669643751450) (lf 2214830107) (lf 2214830107)) (lf 581699) (lf 3326221) (lf 9298023796645367906344)) (node (node (lf 1017911383462019235) (lf 884806) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 5839167571) (lf 3293515) (lf 98417028988960)) (node (lf 12752117926) (lf 1585320401457250336) (lf 11274616843) (lf 630578722004631560)))) (node (node (node (node (lf 1335431) (lf 74774173057032) (lf 1335431) (lf 1335431)) (lf 4094074917) (lf 1099004218327990436) (lf 16913031292)) (node (node (lf 221203) (lf 738668408912248846) (lf 221203) (lf 221203)) (lf 139100906021037) (lf 2056315) (lf 102266661453876)) (node (node (lf 1302559) (lf 11006246948) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 3326241) (lf 98415418376200)) (node (node (lf 6912548903) (lf 7382859824) (lf 6912548903) (lf 6912548903)) (lf 15101255833) (lf 3539297) (lf 2023504))) (node (node (node (lf 2617368583) (lf 84671790792716) (lf 2617368583) (lf 2617368583)) (lf 1466519) (lf 8255299691) (lf 1008913530458210348)) (node (node (lf 14429642899) (lf 882783599538503694) (lf 14429642899) (lf 14429642899)) (lf 8523341855) (lf 16980549821) (lf 16912449656)) (node (node (lf 122606352326799) (lf 999889283538534436) (lf 122606352326799) (lf 122606352326799)) (lf 1695949) (lf 3408183) (lf 806229005224329230)) (node (node (lf 11342749833) (lf 7382630470) (lf 11342749833) (lf 11342749833)) (lf 8389402715) (lf 3211631) (lf 103366106398780))) (node (node (node (lf 92919001325701) (lf 107761535320076) (lf 92919001325701) (lf 92919001325701)) (lf 12416622745) (lf 2007267) (lf 92369177608216)) (node (node (lf 85232590831888008332066826) (lf 10335649818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 11806208975238779502624) (lf 3195139) (lf 9297942731852075089960)) (node (node (lf 10625756967207516209176) (lf 12617039932) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 6375989319) (lf 3260741) (lf 1112496870435356698)) (node (lf 12617883812) (lf 105785658228184424664121374) (lf 3219847) (lf 16576790598))) (node (node (node (lf 1206988891270258698) (lf 76971183226892) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 68723839311931) (lf 7852564565) (lf 94569274638376)) (node (node (lf 2214830093) (lf 8191093047033168429088) (lf 2214830093) (lf 2214830093)) (lf 1728707) (lf 3293455) (lf 1134999473396580392)) (node (node (lf 55528894308389) (lf 901200) (lf 55528894308389) (lf 55528894308389)) (lf 5704933445) (lf 3244369) (lf 882803944261713956)) (node (lf 35737416622121) (lf 1843361) (lf 13087653934) (lf 84671522357256))))) (node (node (node (node (node (lf 548871) (lf 738665111048454152) (lf 548871) (lf 548871)) (lf 1369129474381414440) (lf 8634112179769926238370) (lf 14227767307)) (node (node (lf 7527046286980775231620) (lf 76973062357004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 68723839311925) (lf 16443416757) (lf 125355600674856)) (node (node (lf 237581) (lf 10738303008) (lf 237581) (lf 237581)) (lf 1459221259681833026) (lf 3277077) (lf 7822203208151649861676)) (node (node (lf 95119098552483) (lf 107759387836464) (lf 95119098552483) (lf 95119098552483)) (lf 14295916741) (lf 3359063) (lf 135800692539428))) (node (node (node (lf 7158066364012550996100) (lf 74774173548552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098981675520925874) (lf 135255434215590) (lf 878296496611885096)) (node (node (lf 3557007385) (lf 9530032142) (lf 3557007385) (lf 3557007385)) (lf 139100905906333) (lf 17114833147) (lf 105565599039546)) (node (node (lf 17044242358287) (lf 11006738468) (lf 17044242358287) (lf 17044242358287)) (lf 1477224663142154308) (lf 3375401) (lf 806234502648332300)) (node (node (lf 15503581351) (lf 103361475559484) (lf 15503581351) (lf 15503581351)) (lf 123159665246360) (lf 3424615) (lf 2023532))) (node (node (node (lf 10134610055) (lf 693631313797922828) (lf 10134610055) (lf 10134610055)) (lf 9076653869361316282518) (lf 1639378441399517228) (lf 1026927929504596020)) (node (node (lf 2214797321) (lf 78072573984782) (lf 2214797321) (lf 2214797321)) (lf 12819325087) (lf 17114816735) (lf 756690507358601244)) (node (node (lf 122606218043535) (lf 90167336108068) (lf 122606218043535) (lf 122606218043535)) (lf 1695939) (lf 3391803) (lf 882803942785318926)) (node (node (lf 26941055082509) (lf 122053173428304) (lf 26941055082509) (lf 26941055082509)) (lf 8389304349) (lf 3391859) (lf 135802840252484))) (node (node (node (lf 900812294652502150) (lf 9396142092) (lf 900812294652502150) (lf 900812294652502150)) (lf 1531963) (lf 1859795) (lf 10201530392)) (node (node (lf 8043492070650799079562) (lf 846761397039104026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557171361) (lf 3227913) (lf 9297969753449839362088)) (node (node (lf 8265006124671624773784) (lf 13153910852) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449731087) (lf 3227975) (lf 84670381948954)) (node (lf 26941189316623) (lf 9371954918370892693662) (lf 3383707) (lf 12013387856)))) (node (node (node (node (lf 1106053) (lf 9127378952) (lf 1106053) (lf 1106053)) (lf 417827) (lf 64328745918501) (lf 15033171979)) (node (node (lf 9961593105864873598986) (lf 76973196804108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 68723570810909) (lf 974935) (lf 98967589650476)) (node (node (lf 103914654638235) (lf 87968178372640) (lf 103914654638235) (lf 103914654638235)) (lf 7822338331541218279556) (lf 3195163) (lf 806232303356608520)) (node (node (lf 6641602578041397330052) (lf 7248330800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 52232641470535) (lf 3490135) (lf 13154803780))) (node (node (node (lf 11074117765) (lf 7231763265011608305676) (lf 11074117765) (lf 11074117765)) (lf 1515699) (lf 1876169) (lf 1026927928699289640)) (node (node (lf 1243039680132513816) (lf 882783596853985294) (lf 1243039680132513816) (lf 1243039680132513816)) (lf 4362592303) (lf 9372081034554964132026) (lf 125357748158536)) (node (node (lf 86441664369572614550765582) (lf 90165322580004) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13490495625) (lf 3309873) (lf 846775145632071692)) (node (node (lf 26940786647049) (lf 999906875724660804) (lf 26940786647049) (lf 26940786647049)) (lf 745555) (lf 3178861) (lf 4698038320))) (node (node (node (lf 40134925950983) (lf 720652909414711308) (lf 40134925950983) (lf 40134925950983)) (lf 4362543145) (lf 13503584176538450182222) (lf 1135024766928781398)) (node (node (lf 10268893321) (lf 738675005982015514) (lf 10268893321) (lf 10268893321)) (lf 17114325151) (lf 2089185) (lf 9297915704756752678942)) (node (node (lf 53328528793625) (lf 13153894448) (lf 53328528793625) (lf 53328528793625)) (lf 8634058124478226382986) (lf 3375425) (lf 98415821029390)) (node (lf 59926672416781) (lf 1567320846488993820) (lf 3375481) (lf 12013142086))) (node (node (node (lf 221195) (lf 999876089398820876) (lf 221195) (lf 221195)) (lf 138001394393243) (lf 2007157) (lf 95667980976156)) (node (node (lf 1286173) (lf 84669643669530) (lf 1286173) (lf 1286173)) (lf 869299194305118368) (lf 3244301) (lf 9297996775047603634216)) (node (node (lf 10699552943005363372067) (lf 13154238532) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 184723389923400) (lf 3195211) (lf 98417028677664)) (node (lf 61026184060943) (lf 6510338081) (lf 13087473688) (lf 630578719320277000)))) (node (node (node (node (lf 1597573) (lf 9127706632) (lf 1597573) (lf 1597573)) (lf 1466531) (lf 15369789637) (lf 15436636262)) (node (node (lf 927837191354310794) (lf 87970459942926) (lf 927837191354310794) (lf 927837191354310794)) (lf 103916399665325) (lf 206716307161204) (lf 125355869110316)) (node (node (lf 103364831715482) (lf 87968312770592) (lf 103364831715482) (lf 103364831715482)) (lf 98530627489893313900199942) (lf 3440927) (lf 882803942382665736)) (node (node (lf 8412526040113556504708) (lf 7382630448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101255893) (lf 3162463) (lf 655411))) (node (node (node (lf 1006706695) (lf 639588120282644492) (lf 1006706695) (lf 1006706695)) (lf 2023609) (lf 7449976939) (lf 878300894926897196)) (node (node (lf 10671562903) (lf 78072707940366) (lf 10671562903) (lf 10671562903)) (lf 8523341883) (lf 8389500989) (lf 123159664394326)) (node (node (lf 122606352326811) (lf 7231970443788607258660) (lf 122606352326811) (lf 122606352326811)) (lf 647179) (lf 3424565) (lf 98415686500364)) (node (node (lf 92919941079177) (lf 107759522381892) (lf 92919941079177) (lf 92919941079177)) (lf 14967070931) (lf 3309933) (lf 103358791122995))) (node (node (node (lf 1188989886728839174) (lf 738667309400621068) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 8120639513) (lf 111830139851395718072385586) (lf 1135033563021803622)) (node (node (lf 12416393353) (lf 10335338522) (lf 12416393353) (lf 12416393353)) (lf 35737953509409) (lf 1843393) (lf 6641611585233067819048)) (node (node (lf 53330676293657) (lf 884784) (lf 53330676293657) (lf 53330676293657)) (lf 6376005711) (lf 3178821) (lf 98416625844250)) (node (lf 59927477723149) (lf 69825498701855) (lf 3473785) (lf 12013371462))) (node (node (node (lf 1155085) (lf 882782498147827724) (lf 1155085) (lf 1155085)) (lf 1548349) (lf 8121131061) (lf 123155772080156)) (node (node (lf 1946378253) (lf 84669777969178) (lf 1946378253) (lf 1946378253)) (lf 680003) (lf 3162383) (lf 9371810772940340330536)) (node (node (lf 1351717) (lf 901190) (lf 1351717) (lf 1351717)) (lf 102157552558725185994768402) (lf 3342667) (lf 12013830180)) (node (lf 11745411214) (lf 1843423) (lf 11274838056) (lf 78074452492296)))) (node (node (node (node (lf 1597575) (lf 7231970428395444469768) (lf 1597575) (lf 1597575)) (lf 93091568025198314593337380) (lf 1892455) (lf 17046683659)) (node (node (lf 1812127763) (lf 738668409583337486) (lf 1812127763) (lf 1812127763)) (lf 139100906021021) (lf 8523849851) (lf 105565196386356)) (node (node (lf 18144022454287) (lf 107763145932836) (lf 18144022454287) (lf 18144022454287)) (lf 44535120453701) (lf 3522851) (lf 98415418392584)) (node (node (lf 6912598055) (lf 882808888305942588) (lf 6912598055) (lf 6912598055)) (lf 14430052505) (lf 3391845) (lf 14899634270))) (node (node (node (lf 4764852231) (lf 693631311650439180) (lf 4764852231) (lf 4764852231)) (lf 1564839) (lf 68726792478821) (lf 1026927928967725100)) (node (node (lf 14429708439) (lf 882783599672721422) (lf 14429708439) (lf 14429708439)) (lf 12953575611) (lf 139105000128700) (lf 6346436651858344083484)) (node (node (lf 122608365609119) (lf 90167201808420) (lf 122608365609119) (lf 122608365609119)) (lf 1679555) (lf 3424567) (lf 806232303759261710)) (node (node (lf 12416524425) (lf 122053039210566) (lf 12416524425) (lf 12416524425)) (lf 6107602973) (lf 3285391) (lf 107764152582212))) (node (node (node (lf 756688309476966532) (lf 9395814412) (lf 756688309476966532) (lf 756688309476966532)) (lf 12953526441) (lf 2007219) (lf 94568200896536)) (node (node (lf 85232590957989897477251082) (lf 10335666202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 11806208975238511067168) (lf 3547567) (lf 6862999535715749363752)) (node (node (lf 88521357631641) (lf 12617121852) (lf 88521357631641) (lf 88521357631641)) (lf 7449731143) (lf 3293509) (lf 84667093377050)) (node (lf 11611177100) (lf 140202699579551) (lf 3391869) (lf 122057803939920))) (node (node (node (lf 1206988891270258698) (lf 999876089399001100) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 33539064504349) (lf 16980549861) (lf 95668786282536)) (node (node (lf 4093911069) (lf 10737811488) (lf 4093911069) (lf 4093911069)) (lf 1859779) (lf 3326223) (lf 1144006672785539112)) (node (node (lf 55528894341157) (lf 14899052638) (lf 55528894341157) (lf 55528894341157)) (lf 696403) (lf 3260753) (lf 90164651515940)) (node (lf 35737416605737) (lf 6913040483) (lf 13087703092) (lf 7231817306008113594376))))))
set_option maxRecDepth 524288 in
private def p15833 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe421bac48f06e912662448498898b122c26244c38916130a18dc2f50635038603780e081bf01bc06f431985ea0c6206ec06f01b9023e036808e843f082c10f408b80da022a18bc2f5062d01e6035807880ff01ac03f4555842a28c22a6c9b906aa28e20b7c55502dd152e2aa854a8a33155428c44578baa115a26ec5d509b914262a6850889ff153427f45418bba1502006c5dd001914862ee85208b1f166c2c7459f8b8616822cbc5e10b8d16162f085de8aeb17842cf45478bc2151a28ac5e70a29159e2e6856686ef176c1bb451f8bb6147a26dc5db09b515ce2ed85ba8ae3176c2cb44578b92115a2b7c5cb08ad0dde2c28376867715cc19d456d8ae20cea2a0c56f067514fe2ba833a8a3f15b419d422d8a8208b226ec53f045905be28f816e801b137400644db89b6003250cc10d01060d0407349db86c201b44ed4a17805a0c424e8c2fb142d0f9e0388a1881d30bec1f3407580ea03a2072c07501c903ae03a80ea81db01d4076409180e6024204cc0730131132e24884ca81cf01d4073408780e2021a040c07101010c3e17d830e814b086405249cf8926273a213c493084d101e17f8406861b0bec186431385f60c4a188c2fb062105d610b8174812701cc049408580e20212041c07101050e5624a83948b830bec4e845998ab2139220cc5990b81105e20b841908d929760218a5c93bb01ac4ee4a5d808a091a52dc43708a52966204844894af27bc222453d863e14f41b744e98a9a13a24eec0690a7b15ec276807880d30c8c1b7406780ce003c0344199845a115c4ee853c8323066400a8190937326e41ae835f138d2956198806094a706fc1234543845a15542a1450f8bba143a528c4e509db177427645bf839e258a2c9c5930b7e157213ac215058e09d231cc6270c7207f431a4a4f842a09d2526c2d50409292e20d8194949312dc22345a78baa169a298c54d0a61171e2e38456866f0cdc1af835512f9291e00e8192866f0cdc4ae4a3f879216442bd45b18b6217742bd4337947e0cda281c5dd0a0515ae2ea856a8a0b17342824a4589a205aa286c50d0bb6155a2c5c5d50b15290e0d081f484e708541394a418082025251fc4b712e928f6020802900c514762a6851c812f01cc04b4a3b85f600b41968310937328e44de8363137128e61ac83571381117622e8463097d28c62548272934b0bfc23649a38dde09e4373426184c20bba488ca2b02d50cde19b897091cf073c51847dd839a072c44044f58a9a13d219bc33706b6229a2dac0c300a90cde19b83570b6a04f44b945b5866e28e41ab83351476268c4d28911028a111c47385b50b7e164c07a833307e60f2a28dc5bf0a3516462ee8590866f0d6c1ac88c506b2269c1ab833712e516ce2d385d50bd10cde1ac8a39147601cc1a983fb147a024c04b8049008e079419b833506661f744e187db1456111c0b581690b5e16c42d980c301de04342ed85dd0b9a23c4286852d0a0a0274054820504f2038251ec9751462217a51dc90314720d6419a83331386111c1f981050b6a27941e54a3992ba07344ba4a3380e228ca51bc2fb06a200c420d8310946b01cc519c041012528c619a8a2c941703cc510809d1415144e2df8512945f00b403244bb897612f42364a2d944a01ea03ec4b703ae042c223852300f928ae17282ed048d28a619f8345144f086410b8026944b148c2234181835e0602297c5990a5d288e2c1859506da0ccc1e44a2180d603f403c4a1f827204ec1234a1d833a062a50dc3f306e516de2cc85b694330d4404343e780660c4a1f1c3e706920f8a50bc02d065a0c4a113c21304ba089a138c21504e115de2bb833a942b15642bd4a0589ea15342c14271858e09c2273c5cd09cd179650285e4942717742d8426b841a09aa508c5e70bc9283e1da812b01b92836504807a8ab317742ac4a0b81ba27542754a0989ea15342b045378baa14da2a2c5e70a89126e244849a940f034c0304587841611dc2c347ef81a6059a2c3c489049a1fba29cc48908ea0dd424c8a050b0d137e26f8538940b179c2e74a038aa2174e2ea85d28a5314a42e185d69403084c12c822690730954244820b08ee05e43f7c499043e14d42e845c581f220e22a9c4df0aa5142e2ea850a8b5316342d1c5c30b51138627085c508ad14d62f085348a77138429d822c8033179c2d14011803200443f749ff863e1c624fec32513f127ee10a8491095a11b24fcc32112e1089610982248453084c11449f7923a255c0ea885a93eb075c4a649f3894209a610682688fe30cc403147ef866201923f6c5e70b0d07e63f887ed063e1fba0fbc1f7047e07e2283c5bf0a0d088e10982228d8b1b14370827f0dd127c624084be93df16cc2adc5cd0ab5274601889d093db01c4018835101090256039809493d7071c03d89e9840613b42ee852c93cf13c44f2c5bf0b25278e1798411060d14962cc852493c307bc0464183830601ee035807a93bf00e402b408d80da02322c4c39108ae16244eec5e10b8d158e2ed856293b700fc04649d9837a018a4ebc4eb09ef176c27b40cb8196091a4eac5db0a19274e28785dd09f1148e2db859909e5060e0c184ef0b9a148a1bac375072127461a8831085bf0ac40a882de939f069c21349cd872a02ec1d4418b87fe108a0c3c1870316009a24bc489092d1c2e244848d0e15) (q (ReplayFast.packedGroup 6 0xcf45804add8a2603c2511c1dd13d926962e98548894b039c1a4809287bb12941ee46b986ae2b7235bc35716f1142617e89a481e303c435b44e987e60c941c180c70202288c27485090d712e061958a36953703c454d4b3f967e01a25bfc1af159d15be2b7859f08292df62c88a1307920ce42224b7b85ea0eb41ae851e96f30fc41b64a8586b62b42054c3ad0151152e14e8a84894b0adc25282690a96130a5bbc3d5166d11ce23982550931095e12b8b2496eb15442e9849a96d712941344a03856e2daa299c5450a6511de23b8a0296e711dc10f4b71890608925b7c4a104d52ac624f84c49407280c5584ae588e22b925b6c4a509892dae25283d7098900f601d803d09b928062438a008a4f28442934b6989ce014a2b6c55b0ad918463098611004d2d9e099810d1432020c00d833d01252d96264813f07c92d8e081807e849f080c1278204933f267c0e5887a96c3072c085807e81bb06bc0e38206813f027c05880dc958b2b141014087805e021a5afc3f306e12d7601781d90109021e0ec808696b709741114ad395a60daa091c03b0246022a523c00f148d2b3e1918069159e277a5acca1f01212d5e27c84ed15ed04c6050813101cd2d5612d822296a7044c0404b5186d2024a5a7cafb15ed2d361f68b4b86ae0dc25a4c02d0625289625b843714492d1e10682b50a852d160ce842587fe10925a1c35906e12bfe1b08afe94e310dc21e8a708bd317a42624b41876603d406e4a6180520d445304b3f8b62111259ec32506092cee0208b1594822c0655c8b0095ff158c27b803f15fe022c1c68b14967300e418c4a2b812605ac023804914552c3e587807e966f02d41ba430f86a20c3a59ac079166728145474b318bb21262597c1b30a521262596c5750ba12cae0078a9c96530d641b74b2786c22bfa592c475093105a6175816880ab0c9402a45cd86b602322bfc9d509ee0d942e645138a2615fa591c4ed0af60dba05ec0bd004d08a62438228964328541b745e388ee2ac226fc4df0bc52c7e19883a6963b28341824a8f86aa0dba2cdca8f13a6166a58dca5d00c92c6621b83590a3d2c5e0e78446962b04741f04a9f81862a7a589c02900c12c460838af7161f279c1e44b0d95f20c7c585c57b1613156453a4b07875a0d5c2a04b05807e0c62581c0f3039e01fa580c06100c6068406b4a25944a01fa57fc03f062d2bf625b83cc94cb0ecc5324afb940a0dc257cc31f15a12bde083807895eb00e418b4af381f601e252fc02914be2902578c473092d2bbe1dd8074819302c40a780c895db0aec2614aeb863e0db2574c4a504d52b9e15982da844f0a94113427581c609d2572c25309322b8e50182da866b0cd42be836e95c30d6c1b78ad501192b7e0ea807a95bb0fb41b54adb8ace01a22d3c51f0b5e111a22ac5a70b16108c22a8390819b0354066824695b303ec1d983c895af0da409e809295ab13fc2c14ad38a3e15e2568c3f306d92b3e274858294a300e452845678ace15f2566c36907c12b2e291807a9593281403d4ac787661502536c13d14d92b1627b852a9587006c032414b8776052a527c4a9149d2b060e484370a7e2aaa0a3c147012514fe2db853e957f10441844abd807e0d840454abb8662019a55cca330596290255bc369029228ca55ac1ef011d1556075855501cd27861b389e095670e0c53a859301a12ac612684989547090c0fa45618aba158428384e90d7302ac00180548d6f027455145998b3229d2356c6ad0d6e0c5435c4aaf86d205145194aad89fe1652555c411155310dc2224a538372294a06bc0d7019e091a054c3630a3d026e010809b032a086c0544aa786f603461f780d0954b106c0744aa382420ed406e4a5181fa294454a4aa1808e012412344fb8766047c27d80dc953f026c0554a9d803a0652092c36502492a6e04e80aa824b04940454a998116275e4eb80788aab0b1c2aa4a97818e196a54ac0c700a92a4e0148082941328244dc4a91838e01ea540ca8113b529a60158a68951f0d94095808e951b04f41b48a3495032a0427c4a8b89ea15da544c1ab00ad29fe1b28a7e9507071c0d78a8313bd2a1e1ff819d084611f42d2857508252a16162855494a3294403c4a8394a201ea540c4ed00f529fe095808a94fb05f40564a7b870602aa53cc32d00c129de020832f140d29d61c1830494e70cac2e044cb85a205aa164c2c9095a132a538c4130b3e15ba116c5a3045929be1958310941f0d9c507433b8a260cea536c36907c929ae1c3838908d903861d980e081a30eb41e440cb81a2032a534c1bd00bd299e1fe83a894cb027407c80dc89f7144c27d808a890b12141c5443f887e0f32531c01b00c12986196830e94bf0cf40414a39888a27bc4dc466f83ee19ba518c41b142d28761a880310105283e01b89e094170ff41d349dd87f20f822f5c38d0635152e2a585ea939b111c19c83ca93730e0c18443c1942615041e08446801727541d980dd0016147a2f3c3b3013a03822f0c32f00cd177e260844e8bbb073c03d45db895a0b2413945d583de276a2e6c12b0b36172e001808a8b9310dc0f784528b8f078433645c380de282a2ddc495139916861aa89dc80d30d54034459b80de283a247c48d1439062e246818a884b12342124423891a108a182c2f306090c261798308860f0bcc1834391891e) (ReplayFast.packedGroup 6 0x23f4401456586aa0bcc5b3856510261ae42bc88170f3a1ff22b2c13d07f22b5c5cd8035009207d416683e3071a0c5c58485648adb2c2c35c4561892a12441f1455d839a12dc2244519902a123e0148331140d10060788401063e2204247886a89d3294c0658066891f0c9418f830103f2220c02080d3086e29a442b8411039228e223ec56d13c51006357835906aa220a059c3fd0c95015602b8af506320154059848e871f0d5c179836f159e15ec2bc81af0ab215042b185a9167a0c1c2008af508fa0e3c53843f584420782190c1b906622e5c1d340f1864203c427483f48a0f10dc05443f58ac2241204fca750aba2794283855713aa0e0c07c809d076614342f380ab0792027c15a812f07ea14642ce45618ac220422c4c43706be147a1c0c43706be15021bec38106fa16222b0c0c714ea0e0c080856089d303c419084e8938b0d641aa8990922f2c844f146af96160dba2d4c03906aa15ec2bc857d0ab2158c2738b3d060e2ce4543805689d313a43578b0b00d22ca448b448f86ea16a4247491b835e161a3f1c173080d13a627486af8d5e20023cec06f12351e560e684b70d6f10dc22346af9616286a167c1cd096e04144e640f181e21e7407883210eda2e2c1aa879481e30b3c4a982cf064203c43578ab30d6b25f421b86b512451abe16788608c9b0a8c0ca40f1859e221c4dd80290fc6010455989c906be0cc451e8061162a2c0435b833d01e10b3e19089c50d5e0b3c32688fe92370ecc58c48fd886e1ad23b4c24115451936167864d15662eac3b48331147a06840f2802903ea08e455c8b01067a02145de8a4d161215ec2de836b123610dc22986b507ae23f23b4c0290082297c5208091067a04740428bbd149919360148041060201cc1b48ab306622c5422f8469144e19343b44ab3866206f451e4a4d8a1a232a48acba711a5233614385868d6f0da455b814714a51ad620881c914ad1ace109821703290b3e014804100e60cc451e8061037a033c16786b314a62cec5808ab706a60cf404281c3177a0bcc35a89e30822156c52b857d086e1adc4cd46b5926224d446686b7086e2f02359c30108be11a451387790c9b1074208864c859f28f4014804100e629343028353067a289c04282cf14a51ac621b89588d5f271419086b1122a0d544878775005201041988a3d00c22c540dc80d7067a1aba358c321138a2b743588ab313311ac619089c5005201040398331147a0184526860503720d4c19e8a2701ae1abe04282cf838606ac1b78581086210b429786af0d661ac41018af107fe07940cf85cf012200641678423089a1ad25cfc33116292b761b48331149929ee1ac835513852936014804100e62c543028a269493107c21a41bb837606dc12349c5909a217c1908355171524660e68a4c921b130452d433593c610440e4855b066a295a288c2c503e90fc61ef84d886430c843ce831f0f290c861f885110642243247dc1cd149120961b48145173e03b2403caab12f91f3e4038aab104914461f887990a210fc61f88adc8e370ecc47d43f192320fc2190c71b06421f3a48cc31d064a0c7c38c846908be0c0403980410e6e1f5c0148a3d144e06f43c0841d08221852486cbbb0a22144a2d3c4370b4d002600480ac91f703d41e4451392e20c84408451197760c740208bbf005228f45808b1500c206f41a9833d06d203c604280c301de2ef42898919138a23d404e80f10a22141453d451385e623ec5e2890d1326265c28988e2978b25e446c897d00de2f0e1da8ac091f7251c4a188d10a2623ea560c2f315812efe4308bbb864a0c7c1f8880e977301bc1d98b5f163215e256ec31f12170c9440740a1814203b21f8c31f063a0fc41b48b1510bd0fc618f8325101e2eec014831d162a0cf40428353160228f40de831f05e62ef41f8898f1322242c4c688e10a2710dc5dc43f1863e2b7448a89bf11de0fc428980f095bb0c7c5df8adc97832e9c2bc4bbf863e2efc21b82f3155616bc4b98ba711ad2efe18f892095bb245c4e088f115ba2d2a5dec11103b92eee18f885e977301bc1da833b01e12ede080838301a12e9e0378ba6976b10440e48444962b01040148b14976701cc020802b144d2ec61098217032d051e02381468a1b29d42868a64975f283453a4bad95920dba5d5c35906aa245a48dc3ed12352ea61ab8ba7876a147a479c3b3075a23ca06fc3b50242037a075c219042a03aa5d2c31f06dd2e8e1b4814501252e861bd8b0e973f006c0494b4b87e22d2a50ac305142a0dca5cec57b16992e6e1b4813d012d2e661b48098972f125405f8246940b28845028b5e944b075c51244fb81ea13ea005c06f00152be61aa8af880fb01ac03e4b6587f62d924fac1cf13e905be107816e86ef0bdc1bb4b73849a2dca5cac2b315612c161b08b0496db0adc5b64ae9856e2ba22f3c0f90bcd295e52b830694030da40a482cd01310a861508a00861f00c41874b9384ba08a2113c483044d144e289837097232854183420d837a019a070c211041a03825c7ca0915ed0f9e01883e6971b0d4451d4181841e082c0c04055807201525c5cb0b15a12e261aa832316712aae0e48aaa956704045594135821e09b409a80e4970f04dc1dd810f01cd2e161d68b10970707bc4f54b79839e2d8e5af8a0516c5281e0208a0696030104014808314be))) (q (q (ReplayFast.packedGroup 6 0x119422f82d5097e0854109869f0d4e0a04355472b8116047c3aa471f8e3e06bc3c446b58e3206bc3c046b186720f32325c35516bd188e03882fb0062289a2e5c11d01da0eec3cf414b847208bc11e823b078103ae11c823d042a0864072814b01d516d610b8213149516c62d8871706461efa2d8c32513fd169e1dd882488930104224459d813a13ea2c9cadf0a47148c55440018002001c58c457f88120dec18945658f3a15e22afc437167d14b60ab80528a4f165c2e884968a371024539447d807211f40344519863e0c8c406451386f60c3a1cbc3e5072e0fa2286c14501310dce1b984ee894b0eec0a28acc89170c8c01c8b2908fb15f42738a9488cf0c8c528420183aa080219dc33b14c906ce12a81b288c300b453b44598b5e2aa2229c1111341112617d802d144d11060998093069203b2210c63702fa18fa0c2c21d030910062d88aa8828f0da40a3409b8136278a1e0c72b0e52091a1b9c55b06110d9657d807a86bf03b408c4307823e172c5a042a986aa2baa07dc0fb0afd099e25882a8843709545974201941201ea0dac437151505ce565844882d3104451c416386ca147a0acc21d0d1d05261ad8bac82770f3413380ad0962086c154413982162892078c48b091a113a04dc359164101560b4805512a50246175810f02cd01560b4809113f2015418381cf175d02460b488110136034c546804102d201540358301060e0cc40788a0700ce004c0d581b9037e1534048813b027204cc200814906be1f9c5e187648123073c0698a8d008201ac1798a35012207940ac843702c601fc27984eb0b6e147c1d6844082c710dc17980ef02c60b4410083c10a5905661a4894708220564504807e82b303bc07b80e711ed05260df81b90662034c1b9409b813605a4482409b8136015418385dd09e227945db409b80aa0c1c2ee84f30b6e01340b4809b02b211041b4809703ca201c0a4415980aa05a4183809b02b2177427985b712f2073c03b8369012e05cc2048aa912f905ce0de802b019e0cc40208073086a124c0d389cf08ce11a417f817301ae009c0c98195058a02940f082a315dd056619885dd09de156c27985b700820134534844106d2025c0f28149157e0dec1fb83a88293251c0da893a8137015418385dd09e2146c0b4811d0842030c07e815905aa25e40b4895f00aa010403981490bba13bc2828b8f01361044491409b881200ac0de86b3037a00ac0618331081210d404d849301ae05c40ca8193004e086c1518623060602ba210c421060d11064e38aab1285108602a804114d205a449183bf88222e3a1afc7850f0e294a0dac5dd09e6106429785b7039e10dc1af8aab08a62c5c127820508a2080c5ca84210a4e06d21d2c221048d0c1e4bd816982d20c7c183895086430de41ca430780aa05a418e831f060e242c19b80d30642019a1a9c9e90bb90c860d580d300820e940e785dd09e613b42db852f0af6080c0f2809501220d4c09d837107d606fc19087db15561e021d2c1ab008224fc3eb87d913d606e40df81e516b10dae1ac836a860f05a418f890302d20c7c183835912ed0c1e02a8b7902d20c7c4ba430586b22eb20b4c05502d2255c03582f3138a0dbc5d6857b09da156403c8305060e11041df854082d301540b483a4876b071c49f43a594f61aba1b9ca53172e1164230838b07490b36599807a82d3073c2ee8b1d09da15ec1b783730786239a078c02b13b101660e3892680ab015402c80f1063a0b340b48512866f00ac503409f894a2d9a02cc05501e20b341da8059013e00bc25288d111c6278c20881c911ee157c2db8aa8813f016407882cd16ce015446c405981e20b3428c83b500aa05341798089066e003c014802f15ae024c1a98059013e14342c98a7507aa157c2ab85b70ac62e9c3e7843715ea26f219bc06f076a015419b83b30d6a0bcc49789971316278c2c48556866f03c416683b500aa0bcc2b2895f076612dc4a9895f00de0cdc0e6847c8a3303c402a864b0266236202cc2f3132624bc4cb836300b111f62d3897c880304f43f087df143d0ed602a897a871f0da409e8098859b218402ac0f108020b3402a436b886e1142166c325063e0c741668029101d0b36503880e82d300a4503405581e2100402a851880b301bc1da843708f901561c7805500b2003c01784a515ae15b41798931133623944f1879d0aad016602a838f00b20d5c5b382f30d62167202cc055071e25641ac8b0b06d60fac4aa86b106d204f456b8b9b006a01240f281f5059a0b041f183e502d60d04061839f010a070c52b8409161213942de805908a206ac52440558ada0e3c19a8055001e00bc56b892480ab0e3c1798b6702d2015459485790f3a236a02ac05513810e3e1c789568b2729d42c98812871f16d4252802f001e2b5c1c787a0894b003c0098133021a12923d0c949035e2b3c4df45b596ce16d41c7c3ad11ba1e843d2897500de0e3a2dac97f027a0fe456b8b9b14f600d402481f506de0b042be816b09ce16d202ac03900a905a609e83f916160dbc19b811302d101561aa80690af615e42be85590ac6139c59e8055060d204e1d9838301f20f223fec3fd1221192e08e850c8b53032c529805e8a3303c42008519101603c424784008b3b1ae448a85788a331464247880e8acb07645a945198a32123c2b2802f102e) (ReplayFast.packedGroup 6 0x99c13d81ef0e861ddc02a85b50f1d09ee3c485b50f92015402d426780ba1e34175827b02ee017408987a3042a084c39481df04ce28b2141c23b04720a0c142877b0b6a1ed402a81fb0cfd0a16141805d029a08ec11c82eb03ea085410986db0da21b6436b8249054e0b6c36e855108f614dc10f428380ba08ec11c81770506044c0fa81df0da10a0e4f587a300ba1ef43978359021a1d641d9806f15821ed431180350e561d14045865c84f70a043d1426b8f4609ec1358281886e1ea213dc215042609ec362827f050a0a0414186c0850b085410986df051e1b0a135c21504d60a1437486c309aa135c37783c50dd50a1613587a3050a174c23b84b109aa1334223862d0c561bdc37985af15d2178c5d485e488ef09ac02e82850ba6085410984a1049a178c2e885350c621b4c37a82ab08ed18c617584d10ee21c0423b86d48ba715242e985e309431bcc26a86f30d8e1bf426b83c50df10a1610986e10d82135426b86e7078a1b8a135c05d029a0854109826b0dbe0ab4372825316ea0b6a135c2d100ba05343d18249050a0ab416d85510a9e14dc2e985451422178c13584b1099a111c31886330dfe16bc5748ba916d909ae10a821305561bf4250847704d603e435f447788f6087c0bb81dc850b01740a682150d860a14377821500ba0f141fe86ea850b092426686f10dda11dc573427b842a084c367827b05091b3e10a82130d8209e436146c9807e0d840f7872a84ff09dc11c822f042a084c26884d509ae0bbc38086ef0dce1bf437d827f0bc61b242e781611422280c3674873842a084c4d18215042609f414386de9083015404587aa904b044c50e4813805e1aca3f3ca1d13da2e043f348078e8e16d43a047c18e2e1ccc3e087bf06460b323f3c11303b91f7e02a808b0e651f6615c80b10a750c2650683088faf0bf417d838a8b8b041c2e247d386d21f120b8c02b02e1171608085c48f9f03e441f470993ee072442a47078e120c0c38341b780b227da0b8c1b702e11f1602480928f730f5c15e8ab08f4b2bc42f2c5e516d91c3e084895e8a730cf41a083e482e305c40c94529820e0424387421b8336086a249c4930869125e213843488eb02d41ed8538836706cc2388496843711d410d44978a52125a3d0c99f039a073c4394513863a144a2f0c0d30bc1164e0698aba88b31e7422c43d58662294c033436d86b6155c2ad84f70ac615f455e8b2707aa0db21b9c41106e5118e0d081fa880b10442c94175880a05d211fc45b08c61072118c23f046207023cfc35b060e2a12200c40116850dce0ea837280cf019c031804501ad17ae01f85ea85c305f446642dd84b62dc2165c1a105950ad615a89f284570b8411582dc895f0d241a584ae8db30abc15686d8824b049456a8b4a8f270d445494787835e277a05cc1c7017117261b385c88b6b00cc2da4771856e2daa2cdc05d0ee1060e04e80f90b3500160d78a91030613bc0028b688b4f0d542d385d48f0b106c4e8478186820f822c4c2f50b111dd618f82cc8edf030c534420d81a60cc4106476b865e28da183c57b060e15e23b2c57b077a2d0a29fc4370a7e2aa23b0c437162d1d561bd86b08e9f0d9c55a474b805a29e21dac1cf07691cfe0098a6280b3073c02c464d8c9a064a39ec6ab03e90b2e1658b9686e70dcc03f472b958a0232095c12b14ca274c55e45a789ee15e45af43078a1e13dc18340f385e601ac1d9851f01e514465d181450b4e012428880968e3b05141f242cf87e62d7c2bd859114260b3a043c111010d1c660208b988e2b047c55e41d181622d1c59840b983a2253205bc0b70172024a387c0f910811aae04a82cb01251a160158a9d00c9192e56d8b8883b30eec10a821903b1172e1c18b3c8a5b06bc4f54467872a282a224c0d30662299a072c21504320434072444186a2081e0868a9283b304dc07640f7842a086422040f381ee13ac03c40eb87da2e1202ec0eb00ba01543e2808b0e3a1dd42e584670fad03ae02e805503b21e2c2e581cf159203ac5478a1b0edd03ae18e878b01d6172c0e7805d042a192c103876f0f022d2c3e985a708361d8407480f307e60ecc5d040eb8f16172c54884ed0af61124075820786aa01a41b883f30e1d03ae075805d0f1611241178177047607042e58a9109da15ec27784e709e614bc0e7876f0d6a1c645a582070fa60da41fb80950d0a00d4296464b80ba01542d88a8f0f7d112602e805503b103ae02e805501d60766045878e81d71e2c2e581e513d606bc389408b80e6112202ec1d9047608e4117823d07821e2c02e873f0e9e073c045857b09da01fc58180ef01d61cf2045c05d0e7e192c3a5405d86b61dac02e84eb09ee022c01f879280bb1e2c2ee87a280b71ea40f78742804f017402d80268b9707640a5408b842a086404541d983b21e3c02a87430b961daa19ac31f0669172e3c9835b042a086401f8ba50af213dc045c1250116172c395469f86aa2c32142c2850dbd197638a8acf0f7113ee02a878e83b3085c10980310d3e13ec0ec841b032d13ee32e8623008200d435580eb09f51aae31180410d3e00d408884fa8cbb1e2c3bb865d0e1e06bc567876e8cbb1ddc117823b03821c4c3c5823d045e03640d780c70cb911f6191847c89f71d543a1835b013a13ec3b546a786462a5234fc78d0f161dac11c822f05de)) (q (ReplayFast.packedGroup 6 0x16cc576401981ae097c218842d005e135c268862104b6195c32c86550c92194457885cf0032284411e8b6d140619141e986250596193a12dc43101ae097c26b84d10c42127c216802f004a005c00f80230c2e186c30a86010c220adc57885cf0032284411e84c50f7217f41e985f3059618320c4c01f068e0622118c1b70bf5062e39e81f681af007c1a380d7031302543558a4281af180c0c48431086610b40128017003e008c06b861d0c2e181430d861508d6094c24c85cf003207dc2fe819f055e08f40c584250c4207bc18a84cf0c1a184412d85f302a22b9444b8277050e0f840b540d78866035c3024229930a10444ca40d7845210c406b82cd0c29035e301842d0c2e062421883150c3a186c30a860d08d6094c06b825b093208c42f985cf0bb2118c00c85530bfa08f416f8621099e184a166c2fb130610444c7425b85fa02fc1ca83f707e1035e24a802f002e0bf400f8a550372035c05d42298452180a06bc0d7073a132426c42298c3a062430d846b086210cc2168253119a12642eb859f0c2e18542ff83ff04b6105411482cc8313104c0c486030c3a17fc0bb88cd0c35104e0bb8431085a187430b861b0c2a180c2fd847104a6110c1ff8499165a104a0cdc2ff033606742fe89cf0c2d11ae17f82fb08de11e4238841d0ca511a600b801f0fe11196156827d05b10e0617a838082f705ec317862902fe189a166c6150c0a0c0c30440b184a202c4166819b0c2e10b42fc445f8536176a1c5c4870715108604181e086bf0bfc4e7417b884205e40bd864685072294141894e84931244253850881970924065421f8a66087a0afc34d0046057c1af4405876616221f0cb5b0bfd0f661f982aa8783180c30e82870bfd0d961b0806b0a790996066826486a7034c1988b1280bf06ac061805e868b03e442342ef839e07bc1a94067805a0cb403342c7820e1f3a0b0c2c302c20bba160c0010d6d0ac625484be81c70eec1b4871c812f0b0c1608096816302c4158853a814f038c16380a681830a6c0604325865a28ba183cb2300fd02665508098859b12340cf87d885570d6c1838370850707bc4b741b7850606dc4324283836e1c22140c495074d09ee1ad836484e32bec2ee426b89ee10dc28f800713c100160e38004849b098c1d3423d833e11340c540bb81760e5211dc3ed075a2b4a117c1cf009508661f68b4e842f07244a6421586462a0a109c35b064a2c82104c41b065603a20fdca3f06e107661dc84c7095e0f920e8c31f0aae156c57f857d07d60aa20cbc1cf120d061e198843482d30ef43b0416380da058a0a5c15315c903de129815515c62c92065c47b050e087a060c0e304e102f606080bc814f0a7c527406380c6011402184e880c7018403181b90195022e1ad8359106d01c621b83670aed00f61bd89d0805f1e2c017803d0f4607243bb402f807a01c401e81c3047608e41178217047a084c0458431005e065a045c03d038608ec11c822f042e08f4109818f005f00bc1e04071839e1e8a02dc3bd0b11013e0fa8b9a8097148c03d403d8f3200f421684310866013c02d823b045e07040d5823d011600bc5d885b100e213ec025407180e208643028186811716c43e080a70eea0c143ed405b847600f4117842d086210cc02781c1146e03a40198bb106220cf41a08a290116016a053c70d159e1cda045c05d07fa022c09e83e107ca0e6c522408b80ba08ec11c846b047a0e5450581f50f46017404b81e102be09ac2588281145a052a02dc23b047a012a027c7a300ba08ec11c821708d608f410a8213043206f43d48359086e013c17d808b171a28ec0fd8345004e0ff41d381df02960e5434886970d1a1a64347869b0e16197c03d8a2d03b211e402d819f014e0934275875703a2002a027c7a3035606f43d4843706b201740b480f7009e1de439684050f55013e3d182090506013c13d8720809f1e8c21b820900f628b427984eb0b6e14bc20c804e85071d1c3be8b830e6503de420805500822a343ef85dd0f7e03dc3e184eb05ea2e9c3ad41698f4610dc0de805d02d2123c14141698ef205a43d5428388be11ac02e838b037a0a0c089823b047207ec109805b03ba1c143818707123e08743da428388be11ac02e838b005201c410b821901060cfc0138a6684f71c9c047c0011555013e1428282807b1e6413d804e80030d6421b85af0ae603c42dc853109ee07bc2e489e1011e081412782b300020f6401e84a30bd10a161ac843701e213dc0f785c913c2023c102824f093e0acc00083d9007a17a2141c74115561d1a13dc59300b9099e01586b2809f1e643c5826704f61c4c3d181af050a10dc0278069167e0c8c1668579081213dc5078282850b1e243a985b5006e1f24192805b15c1013e0d787a3009e0c14594857b0af2284c27b8aa9141e1024141c72110261d02027c1af0f460c94027880713c207bc27c84fd1426106455486b706d611e45a2827f87fe16942ba841484f71e643c5826700aa09ec38f827f050606bc393830506461ad2141c7a30e221c341828a9109e616dc5548409063a11a411d849684ff017413f87e70e2d09fe02e81af0fce1df213dc7a300aa16d438b87c904f6204c204855f0f7d09ee02a87c084d7085410982eb0555099e3c5846508be1e643d1826b04ce09dc25f84b710e609fc37a42678506) (ReplayFast.packedGroup 6 0x2207fc031032611f407f880d102e200c405803107e62d0c2bd8a130392073628d8aa881ff00c423e8814801303fc00441b3887a108a009c013158506c618f8b9115f1066e1d0839b0d59064e34f8030831f01bc56340318062240a0b0c26f095d02f621b803f00da0d5417a8b2902f62b8411d857b0af207cc1c084f70ac60ebc55e8161062d005e00b80bc804f005c013418d802e2eca0c5c017069d00c601888fe830b10dc03581d515be28b427584ed0eca1622018c031120e24240cb805b886e01ac1aa82710bba28b402d84ea806300c4426417b8aca2ca20bcc1ef15c1057e20f8186800702b400189e0806305e4483815f120628744f68909006204443b581dc80630bd40e1803106a2232c22c8409065a0c420afc15f100105e65d5890312020c7c357416b80720bd42bc814b0af205ac2b1848d171105ae036803906aa0c8c17a857b0af215f427b856309ce276c55e8b8915ea015c0cf82b9016a06c426e85430a2e16b421184030a822c1c1d9812c82c302d409685170b160e420afc90302be05844278169820e16820b0c90700d215ec27685dd1099057e481815f16fe23fa0afc90302be2e0447c415f864601a42bd855914ea24020a8c11d028a2994465414b841e084426d41198766170a004c21d0012061207bcb4f06662c4206bc54516dd032e1918786818301ac0b48b1880470a1c01140bb839a24da058c1d3042d02a61e3815a814f10dc0008444810b26945b7402586aa0aa42b38318804711ec06584df0971007e0f78a8080332afc4f78bb4802f005c2698018802f006400b833f0176021404182a701520d3401282fd003e0d1c01186030c22186c2668489018217fc0a5820b0bc612a4053854b0b9e27c42f983e50bfa1fb43048b77016218342f7839f0b75030605d8019067e005c0418085099a18840548603054e186c0128023003e184424182270fae12fc2f78609093a054412b40bb81ae03dc00c84cd02f2046406080a900320d3417e83470296029c0b583e502c202ec30d86210be618240fb860c8297009400b801f0046052c30840c181520064152822705ba05ac0c680a7004a005c00f80230c22186c310860101821e9430a4119831605e400c80d701ee009400b811909060a9411387d702be064c2178a6682bf006424184cd005e0bfc17e8225033608dc23681b7093a190431386430c7a18fc0a884728233062c00c82ff05f6009400b818f023205ec23f841c823303dc06b818b0366009400b818f0032133405481e10232075c11e845b03c6057a0fbc25308e9078e13981b7058a1904313863b0c72086c31a41e1804a005c0c78277036e0ada0ebc0f701ae06cc00c84cd023208f4158815f81ee046406b834d0046057c076825b074506ce0b0801883370bfc17d841c8317006407b82a703c1054615985cf1422030426240d78c36006406b802f02a20bfc17e876d0975054606b815103c217ea0a8c151109e25340eb890e82a3065c42881cd120d035e00c80f70152035c0b082270c26180c00c825302a218242ff8b250be6174405385350c0209e45b9817702360a9c11841798152180a07bc179005e00940118017003e18440c580a90c0617c413b80190492188430d82b301ee1f5c304418b897a00620bcc019069a008c2aa85290be1052e31085ff018218042f2814a82c312043eb414b8bc6186a060c1e3057d02a626a8019803211a430e8025002e007c011861b02c2180c05485f101820f1430840c18516133c31082b3078e052c30483a10bdd02a600c85f902f218740d985fd02c2180c0ff85fb0c36007c1a3818b015209f430080c1012607da054c613099e18840d985fd06be185c23882550932173c508849f0566130c2258b9503fe17ec2ec85530ba216142f682f115ce12e405485af0af22aa45a582e10bfe0a8c4af418b803217e40bc861d036617f40b0860303fe17ec1f584d90336117c1f586030c3618041568ae503161da40a680d7046603620cdc27704fa176c30041618c36187423880190bf2095424c85cf1422009400b801f0046134426b86210c221ee42f981e316da18040cd85fb03fa0a4413b828d0be2058412c85fe83fb20e41e183c50bfe182415085f083370cfc00b819a8367009400b801f004607f430184d109ae1884308861b0576095423884990b9e28443dc8ab103c617ca0cdc293018210820c4c3bd0a8105e630e80190bf2009400b801f0046186c12a849b0b9e17645088553033606cc16c861102f2134431087b90be606243008b6d03c70f441e9825b0c19062630e81e3129a0f140c441e382ee006417d827703c60b2c147823f04e9078e12c822282f300940118017003e18440bb80190bf2186c12a861d0c06136416f85f308ca18040bc83c10512078c2fd417982ee253411581550be20a5414c85fb02f217fa0f1c33f002e12b414b82750106078a16cc1770c3a135c26786030c420acc16c8277051207742fd42cd80aa22da147c61d0bfe0a3c2f842cb8bf217fc0be8614857f0f5c2f942b78c6e161c320418b803e0d1c0c54295867e005c14d808303bd045e5ae811684b70bf405f8394847b0d341a3813707c9062614a85f081af009400b801f0046180c30881570bdd006606b801909a2188200cc0d70c3a006415f8431085a127c0c484630c2e18542fe823d089a)))) (q (q (ReplayFast.packedGroup 6 0x156c2be80d3015e0aa204dc00d00ee008c04f809b03a622ba04dc00d00ee008c04f833511490206037800d00ee008c04f806900c2020445e85990151020604088af01360b32040c33501c501be00680770046027c034806106aa1abc44d4069801a01dc040802280c301dc0118069029a003406d8061014602f44c48a750ada01bc2ab40a3801a02060868a1c80c3018401f8b7f02f224a2030c00d01020184220880a80c301a405180610136253a030c00d103a26241038a75067a0d0403040a3801a24ac4028a750ada081c498833d06820742040c00d007e05e40408441102d0206034835506de15e42b18b05083e13dc55e811d0af6156401f8ae103ca00340408a75123d0206072810d066a20343c88029040e02041a08a1903ba04c403a801b004209b452981a90b5101a60348957029a003406d803f00da05e44a580cb02d6138c35c806f89ee158c05a4069801a01a4220880b007e05e44134069801a01bc40d8207067a0d04034406f807e00340bc8827136e081c53a833d06820db40e889ca80d3261c53a836d03a22662006c0a3010601dc011800d1702253a006c00d17022352006c20d170205dc04e806f06aa0bd4406896d007201a40bd857b159e192c0c7800d035a100c0b785ad0845037e1f980308147020c03b8023014603444a740a381be01dc011808301a2038448f835506de15f427380cb0145038e5bf87f881c3123c45240df80ee008c04180df01a2235206fc03f02f2260407c812b076600fc0bc835505ea0dbc570857b0af2079c0f585910a1e063c2b18a650bce10ec21c8b05164e108c2d285ab0a8e163c1348b3715f903464128a22816b2af44ed8b05164e0ae40cf80b5025a115428b40af8ea21e8c1f5816d02ca0b0c1988062815322d43fd80cb1141028e3fb80551019020e1aa86ae80c30db40e8899a80bb053405e402586d21432011c0090062008c012882b10ce169c42d402580622e0401283f300ba2d0c2bc84f713b61a7c141405d8d3e25ba012c69f1149008e00483550062008c01283f300c211f402e8b430af61644431841b0fd60cbc068405d87e622343fa841b075a0cbc5a4837b020207ea012c031170211f402a8ab31019008e01883f30046002402e835505ea01844338bb91686160420c848b083600cc1b48025065e28ec02081bd169201941a0839b107a051438c83e903ca2432012c3690145008e004805d01060094019803107e605dc20d888f0fe60cbc02081bd169201945a1837b018615ec2c181010b22140c28e815d07920f3c05783b10045028e28887e88107002402e819310b90176018808301460d44012835500aa0da417a80a917720174557880c80bb01743ff875d173d02a61b4805d10461f345cf40a3810600c45c0805508fa028c5498aaf022d028e1aa82f5104620645dc82cf0ffe021c40f4083832600941b48b8100ba1f1c5cf8820804b00e4191835500620094568405f87ee1292012c57d09ce1a9a004c0310012017c0418024807b102401e408387e600fc0ef87090d2a04941fb886280bf0024415800910b6017c0418025001200c4051835507e60dc42bd8581083202a42c88709065e0fcc433886308021024068cb4902022a9a054c1450e3207944338a5b07ee130407140a38062009402f808300120fcc1aa83710af6284c2c882f501462ee443340a3865e212c392883b0e4610dc0e48447088a12cc25a840908162d241bd85c5022a03441e48849075e0fdc2cb86cd0ba22bc2041c025001200c40418829015220ba041c00900c3015442e405f8062002423e87ea804b2194004c03101fe0024012805f00c2028c1a88a3b065e0c3c041840907e6288c08883e7038610044ac408386f610241f983550105028e05188d30146169c46f4061923a169c494405f804a002407f805f06a200c41f98355065e28ec030830f11460dec20483f301070dc40e4857b02022df202fc03107e6018444c4025801200c407f805f01be020c012894e81bf00c42d38083004a25ba041c69f123d017e02f8083129e02a620881b081071a7c495405f81ce072419a80df01c222941f9835506e2160c28e85810a5e15ec5098579059e00a402080a90202017c19e8453010502a61d683f30d6e16243078a55099e0e7406183a10c3e182c30383db015103864b58aaf1149037e073833501c2037c46a40e1866a07241f9835506e2160c28e85810a5e15ec28785910af20b3c17a810102421e741d98a65031e1c6c2f380e1079610e421d837f070a0ad42a487cb08ad0486475889106d2017e0148041148228cc0f2811d0406017c0ad40e79132015448f40df85ea0d541f983710af60eb42bc85710a1e0b3c07a879d02420f7406f400981fe00c40cd81230296255c02e800881470fcc3cf85130e2a2ab438d400987e60d545af82ab0af615e42c885030a4213dc55e811d06a20cbc51d830f08120dec46e810100120f244b183ab0222039c03a87a7014609bc20b414b833600c449985a71295048e018819b03ae25b4012c35516be15e427b812313b6158c01f812500da0fcc17a831f0362009450a8b27081a052c246819f06ea0df42c683b10b4606cc56941d78d3e24e20cdc0ff03ae00c41f988ab00c30cbc1878351147600a40208a3d00c210ac0cd41d792da015445541d386aa0c7c48b4009838a) (q (ReplayFast.packedGroup 6 0x2a64471811d01210396072895282970024435403b8a5e106427b803a8277002402a88a6802f06f401580d314d20cc4008801d07520e9c1bc801681ff03fc2ea412180aa0bcc08b807b09d613c44f283ad0242058c09ac107171e0e0c21f41338012217a098c3ad02060fbc587412d846a035423340af815e13e2092c387002e282a090c06b113e23240908a90824713ac03d412186c606d208bc1c9039e216201ec10b0079044e004887f0fa21f5446081cf00f613cc275852f083213dc01d89c08147028c1ea410d8b0204342bc410f821225e2047c1c9011d0436160852f08320a12084c00912e500ee0e7843703de0d9c11782ef13c217242ea874f049e11440ce8b4500760af411640ff89fe01c207cc10701f2212a075c009101d039e004896681cb00244c1409f813e2212011c02312a1038e1c980bc80c70ee403140e1827a054205ec369017901a61aa8068819701b4135407180da01c2054c107015102f609e89dc817700c448940b385ca0bb40698b1a815303e4422406f931601bc4354017802e0e5204fc847030620ca04dc3790909020e338867902fa19aa040c1c704f501be075898c80d30d5c1ad88c080b7234453f8942804700244a9400d95e6288446540098046002402d800d102e02f4405406193ce02d202dc0091029008e03085a10019002600681070011004e0de80d300ba004c09a40098102008c004841b065e06f4006835501a629a452381c300fe13ac2b181bd01a629a4505803500b500f60e7807f09e2279427985b7007a02d202dc38d00d1008e030800d004602241b2807909d613dc14189da8047008c006800900de0c7418f8081066e22bc0e7805b117d0206006835501c101be59a800c80cf073c1834023801a008c083806680470024011841b037a0cbc026800d06aa2bdc2758563030e107c502803101a602042f58a0a80cf2604006806713ae1752033c3550012003401188ab140a02a40184061820e003202ec1bd00560cc40698a6916360114173822104c9008e037896c801b00340a68022807b00f42ae400d801a219c0188083001200341aa82f500ba0c74191831f00ce10dc03081f9105e21a40de806d0baa034c04d809f09f2004c3d08879031e2e1c421406180ba0c8c18e80610012106c0de849304ce00cc189831106820cf400680d3070e29a43428043148e282c1ca8b6507ea2972033c00d00121e8c39d8871106a21ec3f985d5083606f451d84f7067a0d042bc8b4d11162d94033405d801a020c05980bb00ba20b205dcb290af213dc00685d5105502ce0068835007e21c40bc8834810700240068083063a0c8c19b87ea8107003402a885d001202a4004841b006602ec59485790ac610dc006835505ea1fac57a838d019605ec41f813306560c44059833d010621ba065cb290af2158c1aa800d00121fac57a838d083600cc0658369027a020a065c00d00121fac01c8b290afa139c0658a890b69032e00680bb05ea00243f5864b083e106c019832b04120c441a083430fc62ca42bd8a13086e05ec3ca80b30e7221244b08a6b0266043c137807481670fb4059809e81530cbc19b408386560fe43c08310810322d4230881a80130024037c31f01050026004808100dd027e5838b9c810302a400480cb010205a440e4081926a26740ea8355013e24d44ce8adf09d613c427785050102266c1fc80e48197002448e8009030a255a054c94f001302a400480cb01ce038c54884ed0af62d0c0e3835509d613dc2ea8185013e0fb445e8a8d136902a600480cb01c602a2073c96f01c7002406580e31522071c1aa8bad063a13ac27b85d501ce06145b18031005a281c45540e7830a085440a40e38012032c07180e70062071c1aa8b6281cf26041aa827107d62a4427884ef0a0a13ac072c32f005a281c4f288ad065e034c4ea84f7001a2af408e80e5020e077c53382eb01220dec46f83b3013a04ec2f340e581a60cbc083896514ce12dc3aa807c81c7085440b40cb923e002449480bd06aa032c070ca050061032e065846102d22022065c8a116ae175205ec1cf00b502d625b86b100f9026e21b800d0e620d5441785d5014e07bc36484fd081206ac20c815f08a10026004800d10b9002605a809b16fe002400684610fd502d604d80b50177003443240b5801a20ac1aa81c905ea01b401f80b5086e278427c84f7142615e42238189168502d600688668163076453540af9426164425b88fb02121ac2054c2151019027e5b180308137003442a408187da0d545a7406f801a216a034ca490635018e1a083b7082e28ea030c7eb001b01dc0118061041a01dc011800d00c61462006c063001a027c034835506de15ec2ac8a75114901a604f8355007e2b84357828280c7018451b831d00d10186031806f00ee0184011831f063a14640148a071149018e037806100c60c7c4b6406380de01dc0308023063e0c74040802901361e2c3d683530b26018c06981a30086028e53387fd141604fc190409b80ee0184011808100de0c7c18e809b0226034c1a985930e7e068c02181bf0f1e1e44123813505c623540b6812b07f225aa04dc061063e01dc011806f0102026c2c98b55123e07740ac895a813702c405d408180de1464030406f80ee0344011406180d2018400680770046027c086806f010200a404d88bd14ea) (ReplayFast.packedGroup 6 0xf401681510bba13b42bd84f3083216dc0e7803b06b210dc182804b0ec22d0c18e840909620fac02181e501be04f42b0838f001e00741888313068614e41c383890982113c20f840713f600bc05840438a5a010a022c0510cb5010e0e7804b0bba13cc2db876108f21064297800906d6080c0d6803f84fe109201ec00912e900ee073802d81d604ec10985ca80530024490401f85f20bdc2b740138656105c186400b801225da001c79503de16e429889188003000c009882500160004008c14b10d90006001801f0006004c412802900160044546815d0116002441888570152220c4408009108a02741d981ef0e6a07240868001014e0dc409b80cb0a56140453e82028053002c0018013104a2182005c0030016007e20d8a3b067a00bc008832f037a124c03180290025002e016801f00222a340018013104a0fec0ae80091162263c3d887af1322238416380d308922c7c1bd800a805b007c0088a8d002624bc4c589951166075417a810700fe13d40ae899711c60ecc038401f8022000c1978013005e007c0de841b092628ec031833d00532d9402e401f803e00240018013104a00445468277076a0574054807f09d613bc27884ed0076275428289e50af62a340168009009a034c224837b0052231444980ab168500a6004804d00b6020405588f0803f25c40088003065e004c016802f01a60fe4140801f037a29a420d805d003a0b8c09f864d0fdd007e001806b00222a340098825003e00a4463815d00f6232444a840509d500a657b84eb09ee17544be401180060cbc01680d3005206f45348aa5002200740924029800611840098825007a01a4224837b001201bc014887f106222040338882807b000c23080d30026209422483fd163e0e1c1ca80bf012200f44368833111207bc04f403d80060cbc2248387025a00b401780d307fa0a0458f839504822c6c00982eb017e1fbc07781ab01220dec2308277009a01e427584ef09e213dc4ea80fb0a0a279401f803d131604ac4c9403d970623cc44a80ab079100a6004802d01a60cb45a783ed138224f403288c08027004c2308002802700bc0148013129a00f44a68009131e044c435403d805e265c01e802910d900f609c8994802f042c0e5807f09e613c42db89e5021615742bf80b48027000c00b801308920dec01e800910ea1cd44408883014620c40008794807b257c444887d1066221c05785d4802f0cb42e084310bc1004e001802f0026002400b88b90f76269c3db806112c5005e19680d307fa0a0458f8009013600b402181bd14d2106c00b80b3006a01140c3842708ba13641ef816701de01fc27584f7007a270c4f088c280870024016803d138624fc02d88c28027257c224870f06f62bdc27889e5016a056c4e4400380260154001894e8027000c07280430026000c0a5808d0026000c004892d00120efc4c740138662000c4ca886d11661ecc07c802f022e24bc083801300f2262c47184f106c203cc4f280ac822f000c4ca8229040103e608b80f90006052c004898f116227d40a4411781f2000c18f886b063e25344c781138272264207cc00312a5026e0e585be811f039c4b4403b8f061dfc44e893f0076250200fc117003e221a00cc009114d000e021808f00062a3400c885d001226ac1ab8218811f0154001406786b62d341d680cb0af1000e00180e70031000e001801900ce034c19884491416026c07c40038006006400488c3020e2e3c1c18373081203e444e4003800602365c7840901f101860e7803b00f5000e00c8009009a0ed403d827b09e613ac27784f107d60fb42db852f0832275428289e5020e0e0c0478003022601840468127153e2e1a030c383020e02aa001c383020e00241da807b09de141427584f700c224fc00189c2822704a44b1408f8012044c4df4003843a000a033c00911021cd44188883011e215a030c10b096e2d84033806081471f744b181cf10e9019e0b988e70606019a00cc019008700bc014c3530086164c0dc833101a600a41fe8281014500ee279803b09d5007e08b81c71289006600c89b1136621dc0e7843700d6007c54689af13522dec091401f886e21dc45d81ef06ce08bc17784090356061c20f84510b7a13b42ee401988920ff40698b1f06f20dec00f8887111210dc00c813510b1007e02a844907fa034c58f837906f6048400f8135890a03e61fe80d3163e06f4534844906f20e2c595401f826a045c0ac8127003e00641b9843701f1007e49d889f003e251a0acc11712be1c3c1b9807f02b6251a090c05508920ff41bd8017024204d646389bb128a05644e44121822e04841848411128500fe01f889e819307bc4bb405b838e052418e8064807f016c01f893a815b0ce409a406583de2a444f584eb035613dc032803513c102ae1d9809d14ca179c1e680ab015a0ad412585490a16032209bc37b078629644e84129839e00244d387b7050a1d82093c1370121023600488930ebe23a447788cf011e23c2005c38d013a0ecc1b3843700d62bdc27584ef09e213dc005851f06ee14144f28129024e0be400380ad01560f34046824b08f612cc0f8819882bb0fec09b80d3012103fe17a80fe82b713ac27b84f30b6e1e5446385d5137503ee46488f701f6271a0acc1c7003d0546004895082570d741fe80d308c222cc01f81070256))) (q (q (ReplayFast.packedGroup 6 0x15e0cb808c800303840004055812e0002028c7d30001013e05b800080972d440004049828e0002020c041000100ce33b80330cb5011e32d866502aa198a022c00102820282021c675008a19aa019c1570ce500b600080470282024a015c0bf0001004e2ee84f30a5e03740d784ef09ce014c1288057039e080c0f684370b6e11142058525155628b425984b509d601f403582db002615441d7856b0b12019a013c1e9035a080a009c18101ba06bc27080530406153c12881ed05b5000e0008003047204f41b487c5009d000e015813d07f615841b48027015602c409e83fb0ac20da4039832b075200b400983b9000629b2016c0d5065602c409e83fb0ac20da41a0853916ca131c0668099082e06840d38434805704f41fd856106d228ac09e83fb07c613242b080cd00922b5a013c39b1455009608380a88043027c0304011883600cc537400d86d20002004c011013600ec000802d008201cc00480ad00aa0444047832d070e2e045c6874b147a06e40ba80cf014a009a004c03b000201040168009001a05141dd8025004200ac02181f51486069c02583f7094a12141cc843480970de402f4043877605141b4804114020e5a015c36900820c941cb8a01148500861d0839b094900360058021004600ec016837b00b202ca004c00b011600ec016837b005600240068043079100360a6859509ea0032021c3ef021d00ae015803d8112023a015c03b004601ac0458021029a0c04196811500f213cc27584ef09e216dc28289e50056028c01e804b014e010c0e380510b122aa43b083af07620ef4205840f09c215a41fb80650d9500ae01d802d06f601ba010c00b0042040401d800100821dbc02d402180760004016800b06f6008404e8063039e04c404383f7028a1582010c00b0076000402a808f005a0cb41bd80110136027c01081310836285c1a0810f005606340208145004a1da40fa8a4300da06943268195052e01d2010c03b00020154047832d146200ec00081430022026c1368055011e00b40158341061603b403a8021037a1932037ca9b15b2053c08c405b805a0dec04f807f09de141454d805a802300ec0088019015e09dc0a6806f020a046c13b85c681732e0404740af838602bc04489ed011d02be057800a816704c4087401184ee053400881770112288c04740ad80021e4c055c055011d0046008810502ee09dc08d81db0cd9004613b80b9038a0042044c055000100b60008055005a023a037cab3000101b60dd8171074a0642030c01101660242016c78514c227440db8409001601ec27980690b6e2aa40144001800200b2001c3b90956062a000c06100da026c0008023011216bc27b806f09ee00a40f7800301550226014879500d10006034806d0136008c00080290f2a16bc27b80ac80db01a40608029004607bc044806d0062040402d81110cdd01b601183b3005203fc014843706ce02ec03680070b3903060118001018200ec0148a0f09f215644fe8a748183023c3f3806180c2002a057c1cb0045027e057802280c30184034406f813e07bc4ed806e80c300a401180370036018205fc3690a2102f633885870cf501b603683b3023e0cea05ac001007502ce0e7800a811703d4081808a81630edc07140af839e01a2056ca0f007502ae4ed80ba8013002447940a980120d12053c0090ecd028e0048762813f00244e4409d80121f9204dc00912bd0256004888881230024443408d8012214a045c009108d021e00487e0810300243b9407180122512037c009137501a6004897a80cf0024193406580120ca2031c0090f650176004888480b7002446c4051801223d2025c00911ed010e00488d0807b0024476403b8012204201bc0090f2d00d6004897080630024482402d801222a2014c00912f9006e004879a80330024491401780122162007c009128d002e4308009801225d4005805500520062005c00f0016005c0168009135a073c1ac8b62801f003c005801a805b002400589828053005c0a8835b04e2003c00080de803700044804017801e000400b803102122d2c2bd8591176e006a00bc01b00aa04cc0a880090052229c0048977001e0004018835b16be15e427b858108320b3c1ec80090b921d3c260811d002e0fdc29c402980aa00640078001006200241ad8b5f0af6156449084111371007621486a08037039c005c00b00620004007401792ba021c46b400b8016005c1ac83f306e215ec5098009001e27b40e18351147610245548974802f0d641f98b4f0265003e075800f0012217c016800912ce0cac5c085c10812034406f8151001200f401481c9080225da007c151001e00f40e7807b09da15ec27584f709e616dc0048017006e03242e6401782a200f40e78009118a1d343a48aa90ec22d0c060847909660be417b85270c31003e0078151007a073c03d84ed0af600245a68972801f00ec195800f0066106c074831106820dec0a8803d039e01ec279852f002e2e6c09e83f9017a07941cd84cb0409005e00480bb07e603da007c03b06d2054401e81cf00f613bc2738009003a003c05d89410a5a06bc0f28095006a031c029400f8112177427784e709e614bc0048941035e14b406e81e5055e0e3c00d800f006a014c128814d06560f442ee84eb13aa002400b89a705b62e1c2a788f10a2a03140978a64803b) (ReplayFast.packedGroup 5 0x1e005803500520014011802100f613cc29780dd09d601ac044810f00d200dc00d8437045e28b428384790966007a002c0070012005c006800f0862031c002400f800e00f401182d50136006400b833d001a00441958349006600241868387003a00540218025001e0a940094025802e001c01e8019067a0034008832b061a007400480150066010c269803e802b001c01182d50136053401e8019002e0034195833d00220c3400e8311002a0e1c1c4802f06960d240198009085a018420384bb08da004c267803102c20452009c007029a0b4400983a709b204541ca82c9008900760038009029a2e4c1cd83a1001e093402682430081003e0198007029a10d400e8025022a036c0074025800e008c16a867b0106161c338401d800e008c16a809b05a20b2426c829d053e19b40ff866a802f001c01182d50136053401e801900120094013811501b600b401c80c300b6013412e832b000a10d4007829b0042011a007c00700460b5404d8009001e06bc0ff8047054e005c00e85870d75005e0038009004606bc16982d505ae005c35e86a30d5211e410f8b6e802f001c0048023035e0b4c16a84730b0e173c34e80d70d49003e003802305aa026c34486870d02013c2c382a702fe19f2002c007004600f400c80090812106c2a6800f000a06bc02e8091012a17dc2fa83ad039214fa007c023001e005c1178070809f001c01182d305aa1a24340868b0d0602142f14047800e002401182d50d361a3c48d867c8073009c003802305aa026c1688047054e134c0108038808f009c0038009007f031c003814d00460b5404d8019022a036c16982d70cce19a423884990b9e15145b786610536014a013c033004e00c2019c101000d00c60038a970011009e003800900460b540a6805b009e19ac02681af04ba02f2012c0070012008c16a814d05a201241fb802b004a0454019804d00b609743358671123619ea009c00705a2011c0a98032800f001c005c0190015001e0188003021e01a401880b50046022416883fd0052177427984190a5e16dc27581cf075a01ac1b18507004e162421b876101e22aa400384b1096a004c26c803f0bbd018e00c808c80c308dc122804080b7013c131804c80a7008432f40398d2a197c0ab8692806b02d4004803080330224047801917020344018401980d20024063805b001200640308053007200d2030c0210112023c2728a13039a00a200cc009004606bc00c405f818e002202dc08901710086010808900d2008c0e480b900310166001800d0cb60164339404d809a0362020c04d038100ee020803a8027004c011405780ae008a02cc05504c1)) (q (ReplayFast.packedGroup 2 0x4003800300c50006003800300ee001401d800900ae041c03f84eb13aa00040254005800a01dc0038003001a012401e80110b3602040838af7005613ac08a89d50ce6002c000805501860144123832b04be010a008c0c701fa001c0018077001f00ac08a800b800a19cc00380490006016432d82e90099) (ReplayFast.packedGroup 0 0x380030002002400280190202003a002c05f0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15833 : (runProg 6 (evenMask 217) (s15833,get4 s15833 0) p15833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h38 h46 h52 h72 h74 h85 h99 h108 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s15833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6780 u21 21) u85 85),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1223 u56 56),(R u57 Z2493 57),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z294 u72 72),(R (R Z7006 u99 99) u118 118),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1507,(R u121 Z2978 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R (R Z7413 u21 21) u85 85),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,Z1712,Z3412,Z5417⟩,⟨⟨(R Z904 u2 2),(R (R (R (R Z7630 u21 21) u85 85) u118 118) u119 119),(R Z904 u2 2),(R Z904 u2 2)⟩,(R u46 Z2134 46),Z3694,(R Z6366 u99 99)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6845 u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1344,Z2613,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z7092 u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1538,(R u57 Z3112 57),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z728,(R (R (R Z7492 u21 21) u85 85) u99 99),Z728,Z728⟩,Z1822,Z3489,Z6030⟩,⟨⟨(R u91 Z967 91),(R Z7695 u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2262 108),Z3780,(R (R (R Z6437 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6921,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1388 91),Z2760,(R Z4360 u124 124)⟩,⟨⟨(R u91 Z558 91),(R Z7140 u99 99),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1584 91),Z3211,Z5075⟩,⟨⟨Z761,(R (R Z7537 u99 99) u119 119),Z761,Z761⟩,(R u101 Z1891 101),Z3577,Z6114⟩,⟨⟨(R Z1036 u88 88),(R (R Z7789 u99 99) u119 119),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u46 Z2339 46),Z3824,(R Z6538 u104 104)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1426 91),(R u121 Z2937 121),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z643,(R (R Z7334 u88 88) u99 99),Z643,Z643⟩,(R Z1632 u64 64),Z3341,Z5341⟩,⟨⟨Z806,(R (R Z7583 u21 21) u85 85),Z806,Z806⟩,(R u37 Z1971 37),Z3641,(R Z6258 u99 99)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),Z2430,Z3875,(R Z6612 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6803 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1254,Z2541,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z300,(R (R Z7014 u104 104) u119 119),Z300,Z300⟩,Z1515,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4796 u8 8) u72 72) u124 124)⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R (R (R Z7421 u21 21) u85 85) u119 119),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,(R (R Z1737 u2 2) u38 38),Z3420,Z5425⟩,⟨⟨Z920,(R (R Z7650 u88 88) u119 119),Z920,Z920⟩,(R u108 Z2157 108),Z3718,(R Z6394 u119 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6887,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1357 u74 74),(R u120 (R u116 Z2674 116) 120),Z4264⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,Z1548,(R u121 Z3138 121),(R (R (R Z4846 u8 8) u72 72) u124 124)⟩,⟨⟨Z738,(R (R (R Z7499 u21 21) u85 85) u119 119),Z738,Z738⟩,(R (R Z1844 u44 44) u52 52),Z3512,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨Z985,(R (R Z7733 u99 99) u104 104),Z985,Z985⟩,(R (R u108 Z2275 108) u124 124),Z3789,(R (R (R Z6442 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6927,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1395 27),(R (R Z2779 u38 38) u56 56),Z4508⟩,⟨⟨(R Z590 u44 44),(R (R Z7150 u104 104) u119 119),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1592 91),(R u128 Z3247 128),Z5086⟩,⟨⟨Z770,(R Z7558 u118 118),Z770,Z770⟩,(R u101 Z1895 101),Z3593,(R Z6133 u99 99)⟩,⟨⟨Z1108,(R (R (R Z7815 u104 104) u118 118) u119 119),Z1108,Z1108⟩,(R u46 (R Z2351 u38 38) 46),Z3837,(R Z6562 u119 119)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6972 u88 88),(R Z193 u72 72),(R Z193 u72 72)⟩,(R Z1469 u21 21),(R u121 Z2943 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z668,(R Z7353 u99 99),Z668,Z668⟩,(R u128 Z1645 128),Z3359,Z5352⟩,⟨⟨(R Z827 u72 72),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1999 101),Z3652,Z6294⟩,⟨Z1155,Z2434,Z3883,Z6715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u57 (R u27 Z1270 27) 57),Z2560,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R Z347 u72 72),Z7058,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1520,(R u121 (R u91 Z3038 91) 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z705,(R Z7435 u99 99),Z705,Z705⟩,Z1761,Z3445,Z5974⟩,⟨⟨Z931,(R (R (R Z7658 u88 88) u99 99) u119 119),Z931,Z931⟩,(R Z2193 u44 44),Z3743,(R (R Z6412 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6892 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1379 91),(R u120 (R u116 Z2686 116) 120),(R Z4301 u124 124)⟩,⟨⟨(R u27 Z518 27),(R (R Z7109 u88 88) u99 99),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1559 27),Z3158,(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z751,(R Z7507 u88 88),Z751,Z751⟩,(R u116 (R u108 Z1864 108) 116),Z3551,Z6061⟩,⟨⟨Z1003,(R (R Z7745 u104 104) u118 118),Z1003,Z1003⟩,(R u46 (R u37 Z2284 37) 46),Z3811,(R (R Z6459 u88 88) u99 99)⟩⟩,⟨⟨⟨Z161,Z6935,Z161,Z161⟩,(R u27 Z1400 27),(R Z2829 u56 56),Z4668⟩,⟨⟨Z608,(R Z7312 u104 104),Z608,Z608⟩,Z1606,(R u128 (R u120 Z3299 120) 128),Z5313⟩,⟨⟨Z787,(R (R (R (R Z7569 u21 21) u85 85) u88 88) u99 99),Z787,Z787⟩,(R u101 Z1938 101),Z3616,(R Z6160 u118 118)⟩,⟨Z1112,Z2382,Z3859,(R Z6581 u99 99)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6979 u88 88) u118 118),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1494 u85 85),(R u57 Z2947 57),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),(R (R Z7368 u99 99) u119 119),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1659,Z3376,Z5362⟩,⟨⟨(R u65 Z859 65),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3665,(R Z6318 u104 104)⟩,⟨Z1167,Z2444,(R (R Z3980 u8 8) u72 72),(R Z6723 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6819 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u116 Z2581 116),(R (R (R Z4039 u8 8) u72 72) u124 124)⟩,⟨⟨Z352,(R (R Z7082 u21 21) u85 85),Z352,Z352⟩,Z1532,(R (R Z3076 u44 44) u52 52),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R Z7465 u104 104) u118 118),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1788,Z3467,(R Z5994 u99 99)⟩,⟨⟨Z935,(R (R Z7679 u88 88) u118 118),Z935,Z935⟩,(R u108 Z2251 108),Z3756,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6917,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1383 91),(R u37 Z2706 37),Z4328⟩,⟨⟨(R u91 Z546 91),(R Z7119 u99 99),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1570 27),(R Z3180 u64 64),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z755,(R Z7528 u118 118),Z755,Z755⟩,(R u37 Z1885 37),Z3570,Z6084⟩,⟨⟨(R u116 Z1025 116),(R (R Z7771 u99 99) u104 104),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z2316 101),Z3817,(R Z6498 u99 99)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z6951 u104 104),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u91 Z1421 91),(R u121 Z2930 121),(R Z4724 u124 124)⟩,⟨⟨(R Z612 u74 74),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z612 u74 74),(R Z612 u74 74)⟩,(R Z1628 u64 64),(R u128 (R Z3313 u124 124) 128),Z5328⟩,⟨⟨(R Z798 u8 8),(R (R (R (R Z7576 u21 21) u85 85) u88 88) u119 119),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1961 37),Z3633,Z6250⟩,⟨Z1138,Z2398,Z3864,(R (R Z6592 u99 99) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z6996,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,Z1501,(R u57 Z2951 57),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R (R Z7398 u21 21) u85 85),(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,(R u37 (R u1 Z1678 1) 37),Z3384,(R Z5400 u124 124)⟩,⟨⟨Z894,(R (R (R Z7607 u21 21) u85 85) u104 104),Z894,Z894⟩,(R u121 Z2093 121),Z3689,(R Z6354 u88 88)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R u108 Z2468 108),(R (R Z3988 u8 8) u72 72),Z6738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6793 u21 21) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1224 u8 8) u56 56),(R u57 Z2499 57),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z295 u72 72),(R (R Z7007 u99 99) u119 119),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1510,(R u121 Z2979 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u46 Z686 46),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u46 Z686 46),(R u46 Z686 46)⟩,Z1726,Z3413,Z5418⟩,⟨⟨(R Z906 u2 2),(R (R Z7643 u88 88) u99 99),(R Z906 u2 2),(R Z906 u2 2)⟩,(R u46 (R u10 Z2135 10) 46),Z3696,(R Z6367 u99 99)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6846 u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1354 u74 74),(R Z2616 u52 52),Z4152⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7095 u21 21) u85 85) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1543,(R u57 Z3117 57),(R (R (R Z4835 u8 8) u72 72) u124 124)⟩,⟨⟨Z729,(R (R (R Z7493 u21 21) u85 85) u104 104),Z729,Z729⟩,Z1825,Z3491,Z6037⟩,⟨⟨(R u91 Z970 91),(R Z7700 u99 99),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R u108 Z2272 108) u124 124),Z3784,(R (R (R Z6438 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6922,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1390 91),Z2771,Z4368⟩,⟨⟨Z565,(R (R Z7142 u99 99) u118 118),Z565,Z565⟩,(R u91 Z1585 91),(R Z3233 u64 64),Z5076⟩,⟨⟨Z764,(R Z7541 u104 104),Z764,Z764⟩,(R u101 Z1892 101),Z3579,(R (R Z6118 u21 21) u85 85)⟩,⟨⟨Z1095,(R (R (R Z7794 u99 99) u118 118) u119 119),Z1095,Z1095⟩,(R u46 Z2341 46),Z3830,Z6550⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6966 u21 21) u85 85),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1428 91),(R u121 Z2939 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z647,(R (R Z7335 u88 88) u104 104),Z647,Z647⟩,Z1635,Z3351,Z5345⟩,⟨⟨(R Z824 u72 72),(R (R (R Z7585 u21 21) u85 85) u118 118),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z1972 37),Z3642,(R Z6261 u104 104)⟩,⟨(R (R Z1147 u88 88) u118 118),Z2431,Z3879,(R (R Z6618 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 (R u27 Z1258 27) 57),Z2548,(R (R Z4017 u8 8) u72 72)⟩,⟨⟨(R Z322 u8 8),(R Z7028 u118 118),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1516,(R u57 (R u27 Z3012 27) 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u46 Z691 46),(R (R Z7425 u88 88) u99 99),(R u46 Z691 46),(R u46 Z691 46)⟩,Z1755,Z3434,(R Z5500 u124 124)⟩,⟨⟨Z921,(R (R (R Z7652 u88 88) u99 99) u104 104),Z921,Z921⟩,(R (R Z2168 u74 74) u110 110),Z3719,(R (R (R Z6402 u21 21) u85 85) u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6888 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1363 27),(R u116 Z2677 116),Z4269⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R (R (R Z7104 u21 21) u85 85) u118 118),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,Z1549,(R u121 Z3142 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z739,(R Z7502 u88 88),Z739,Z739⟩,(R u116 (R u108 Z1858 108) 116),Z3545,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z989,(R Z7736 u99 99),Z989,Z989⟩,Z2276,Z3791,(R Z6454 u88 88)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z6930 u119 119),(R Z139 u99 99),(R Z139 u99 99)⟩,(R u27 Z1397 27),Z2817,Z4561⟩,⟨⟨Z596,(R (R Z7294 u21 21) u85 85),Z596,Z596⟩,(R u91 Z1596 91),(R Z3263 u119 119),Z5150⟩,⟨⟨Z775,(R (R Z7564 u118 118) u119 119),Z775,Z775⟩,(R u101 Z1896 101),Z3596,(R Z6134 u99 99)⟩,⟨⟨Z1109,(R (R Z7846 u118 118) u119 119),Z1109,Z1109⟩,(R u46 (R Z2353 u38 38) 46),Z3839,(R Z6563 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6973 u88 88) u99 99),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1470,(R u121 Z2944 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z669,Z7357,Z669,Z669⟩,(R u128 Z1648 128),Z3372,Z5356⟩,⟨⟨(R Z828 u72 72),(R (R Z7592 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z2032 u38 38) u56 56),Z3654,(R (R Z6298 u21 21) u85 85)⟩,⟨Z1156,Z2435,Z3886,(R (R Z6718 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6813 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 (R u91 Z1284 91) 121),(R Z2563 u52 52),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R Z348 u72 72),(R Z7059 u99 99),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1528,(R u121 (R u91 Z3040 91) 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z7453 u99 99) u104 104),Z711,Z711⟩,Z1762,Z3446,(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z932,(R (R Z7662 u88 88) u104 104),Z932,Z932⟩,(R u108 Z2197 108),Z3746,(R (R (R Z6414 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6893 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1380 91),(R u120 (R u116 Z2692 116) 120),(R Z4303 u124 124)⟩,⟨⟨(R u27 Z522 27),(R (R Z7110 u88 88) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1560 27),(R u46 Z3166 46),(R (R (R Z4865 u8 8) u72 72) u124 124)⟩,⟨⟨Z752,(R (R Z7509 u88 88) u118 118),Z752,Z752⟩,(R u37 Z1879 37),Z3563,Z6062⟩,⟨⟨(R Z1011 u52 52),(R (R Z7746 u104 104) u119 119),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u46 (R u37 Z2285 37) 46),Z3813,(R (R Z6464 u88 88) u104 104)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z6938 u104 104),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,(R u27 Z1401 27),(R Z2830 u56 56),(R Z4684 u124 124)⟩,⟨⟨(R u108 Z609 108),(R (R (R Z7320 u21 21) u85 85) u88 88),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1614,(R u128 (R u120 Z3304 120) 128),Z5316⟩,⟨⟨Z789,(R (R (R (R Z7570 u21 21) u85 85) u88 88) u104 104),Z789,Z789⟩,Z1958,Z3619,(R Z6162 u119 119)⟩,⟨Z1113,Z2388,Z3860,(R Z6582 u99 99)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6982,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1495 u85 85),(R u57 Z2948 57),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z673,(R Z7372 u104 104),Z673,Z673⟩,(R u37 (R u1 Z1666 1) 37),Z3378,(R Z5370 u124 124)⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3666,(R Z6320 u104 104)⟩,⟨Z1168,(R u46 Z2450 46),(R (R Z3984 u8 8) u72 72),(R Z6728 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6826 u88 88) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1307,(R u116 Z2583 116),(R (R (R Z4040 u8 8) u72 72) u124 124)⟩,⟨⟨Z406,Z7085,Z406,Z406⟩,Z1534,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z4810 u8 8) u72 72) u124 124)⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z7481 u119 119),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1791,Z3472,(R Z5998 u104 104)⟩,⟨⟨(R u27 Z941 27),(R (R Z7680 u88 88) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2253 108),Z3763,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1384 91),(R u37 Z2708 37),Z4336⟩,⟨⟨(R u91 Z548 91),(R Z7129 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1571 27),(R u128 Z3188 128),(R (R (R Z4891 u8 8) u72 72) u124 124)⟩,⟨⟨Z758,(R (R Z7531 u99 99) u104 104),Z758,Z758⟩,(R (R u37 Z1888 37) u38 38),Z3572,(R Z6092 u118 118)⟩,⟨⟨Z1029,(R (R (R Z7773 u99 99) u104 104) u118 118),Z1029,Z1029⟩,(R u101 Z2317 101),Z3818,(R Z6499 u99 99)⟩⟩,⟨⟨⟨Z175,(R (R (R Z6959 u21 21) u85 85) u88 88),Z175,Z175⟩,(R u91 Z1422 91),(R u121 Z2931 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z618,(R (R Z7327 u21 21) u85 85),Z618,Z618⟩,(R Z1629 u64 64),Z3317,Z5329⟩,⟨⟨(R Z799 u8 8),(R (R Z7578 u21 21) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1962 37),Z3635,Z6254⟩,⟨(R (R Z1142 u85 85) u88 88),Z2401,Z3866,(R (R Z6594 u99 99) u119 119)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z6998 u118 118),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,Z1503,(R u57 Z2953 57),(R (R (R Z4765 u8 8) u72 72) u124 124)⟩,⟨⟨(R u46 Z680 46),(R Z7403 u104 104),(R u46 Z680 46),(R u46 Z680 46)⟩,(R u101 (R u65 Z1692 65) 101),Z3386,Z5401⟩,⟨⟨Z896,(R (R (R (R Z7609 u21 21) u85 85) u104 104) u118 118),Z896,Z896⟩,Z2117,Z3690,Z6358⟩,⟨(R (R Z1199 u88 88) u119 119),(R u128 Z2471 128),(R (R Z3992 u8 8) u72 72),(R Z6745 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6794 u88 88),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1225 u8 8) u56 56),(R u121 Z2523 121),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R Z296 u72 72),(R Z7011 u104 104),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1512,(R u121 Z2980 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u46 Z687 46),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u46 Z687 46),(R u46 Z687 46)⟩,(R (R Z1734 u2 2) u38 38),Z3415,Z5421⟩,⟨⟨(R Z908 u2 2),(R (R Z7644 u88 88) u104 104),(R Z908 u2 2),(R Z908 u2 2)⟩,(R u46 (R u10 Z2136 10) 46),Z3697,(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6861 u104 104) u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1355,(R Z2618 u52 52),Z4248⟩,⟨⟨(R Z455 u74 74),(R (R Z7097 u21 21) u85 85),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1545,(R u57 Z3118 57),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z733,(R (R Z7496 u21 21) u85 85),Z733,Z733⟩,Z1831,Z3495,Z6039⟩,⟨⟨(R u91 Z973 91),(R (R Z7702 u99 99) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R u108 Z2273 108) u124 124),Z3786,(R (R (R Z6439 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6923 u99 99),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1391 91),(R (R Z2776 u38 38) u56 56),Z4416⟩,⟨⟨(R u10 Z567 10),(R (R Z7143 u99 99) u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,(R u91 Z1590 91),(R Z3234 u64 64),Z5077⟩,⟨⟨Z765,(R (R Z7543 u104 104) u118 118),Z765,Z765⟩,(R u101 Z1893 101),Z3589,Z6126⟩,⟨⟨Z1106,(R (R Z7809 u104 104) u118 118),Z1106,Z1106⟩,(R u46 Z2345 46),Z3833,(R Z6558 u118 118)⟩⟩,⟨⟨⟨Z191,(R (R (R Z6968 u21 21) u85 85) u118 118),Z191,Z191⟩,(R Z1446 u124 124),(R u121 Z2941 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z665,(R Z7338 u88 88),Z665,Z665⟩,(R u128 Z1642 128),Z3352,(R Z5349 u124 124)⟩,⟨⟨(R Z825 u72 72),(R (R (R Z7586 u21 21) u85 85) u119 119),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1973 37),Z3644,(R Z6262 u104 104)⟩,⟨Z1148,Z2432,Z3880,(R (R Z6620 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6808 u21 21) u85 85),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u57 (R u27 Z1267 27) 57),Z2551,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R Z323 u8 8),(R Z7029 u119 119),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1518,(R u57 (R u27 Z3014 27) 57),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z699,(R (R Z7426 u88 88) u104 104),Z699,Z699⟩,Z1759,Z3441,Z5954⟩,⟨⟨Z924,(R (R Z7655 u88 88) u99 99),Z924,Z924⟩,Z2170,Z3721,(R (R Z6406 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6889 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1377 27),(R u120 (R u116 Z2680 116) 120),Z4271⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R (R (R Z7105 u21 21) u85 85) u119 119),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,(R u27 Z1554 27),(R u121 Z3144 121),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z747,(R (R Z7503 u88 88) u99 99),Z747,Z747⟩,(R u108 Z1859 108),Z3546,(R Z6054 u88 88)⟩,⟨⟨Z995,(R (R Z7739 u99 99) u119 119),Z995,Z995⟩,(R u46 (R u37 Z2278 37) 46),Z3792,(R Z6456 u88 88)⟩⟩,⟨⟨⟨Z141,(R (R Z6933 u21 21) u85 85),Z141,Z141⟩,(R u27 Z1398 27),Z2824,Z4568⟩,⟨⟨(R u108 Z598 108),(R Z7308 u88 88),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u91 Z1597 91),(R u128 (R u120 Z3292 120) 128),(R Z5175 u124 124)⟩,⟨⟨Z777,(R (R (R Z7567 u21 21) u85 85) u88 88),Z777,Z777⟩,(R u101 Z1898 101),Z3613,(R Z6135 u99 99)⟩,⟨Z1110,(R u46 (R Z2354 u38 38) 46),Z3854,(R Z6564 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6974 u88 88) u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1476,(R u121 Z2945 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z670,(R (R Z7362 u99 99) u104 104),Z670,Z670⟩,(R u128 Z1651 128),Z3373,(R Z5360 u124 124)⟩,⟨⟨(R Z829 u72 72),(R (R (R Z7594 u21 21) u85 85) u118 118),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z2033 u8 8) u38 38),Z3661,(R (R Z6300 u21 21) u85 85)⟩,⟨Z1157,(R u46 Z2437 46),(R (R Z3894 u8 8) u72 72),Z6721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6815 u21 21) u85 85) u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u91 Z1293 91) 121),(R Z2565 u52 52),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z349 u72 72),(R Z7060 u104 104),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1529,(R u121 (R u91 Z3041 91) 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z7458 u99 99) u118 118),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1773,Z3460,Z5986⟩,⟨⟨Z933,(R (R (R Z7664 u88 88) u104 104) u118 118),Z933,Z933⟩,(R Z2222 u99 99),Z3749,(R (R (R Z6416 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨Z88,(R Z6898 u118 118),Z88,Z88⟩,(R u91 Z1381 91),(R (R u116 Z2697 116) u124 124),Z4316⟩,⟨⟨(R u27 Z531 27),(R (R Z7115 u88 88) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1565 27),(R u46 Z3175 46),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z753,(R (R Z7510 u88 88) u119 119),Z753,Z753⟩,(R u37 Z1880 37),Z3564,(R Z6065 u99 99)⟩,⟨⟨(R Z1013 u52 52),(R Z7760 u118 118),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z2291 37),Z3814,Z6494⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z6946 u21 21) u85 85),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R u27 Z1403 27),(R u57 Z2926 57),Z4688⟩,⟨⟨(R u108 Z610 108),(R (R Z7322 u21 21) u85 85),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1620,(R u128 (R u120 Z3305 120) 128),Z5326⟩,⟨⟨Z793,(R (R (R Z7573 u21 21) u85 85) u88 88),Z793,Z793⟩,(R u37 Z1959 37),Z3620,(R (R Z6242 u21 21) u85 85)⟩,⟨Z1114,Z2389,Z3861,(R Z6583 u99 99)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6983 u99 99),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1496,(R u57 Z2949 57),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u46 Z675 46),(R (R Z7374 u104 104) u118 118),(R u46 Z675 46),(R u46 Z675 46)⟩,(R u37 (R u1 Z1672 1) 37),Z3380,Z5371⟩,⟨⟨(R Z878 u85 85),(R (R (R (R Z7602 u21 21) u85 85) u99 99) u118 118),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u57 Z2067 57),Z3668,(R Z6338 u118 118)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R Z2460 u44 44) u64 64),(R (R Z3985 u8 8) u72 72),(R Z6729 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6827 u88 88) u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u10 Z1324 10),(R Z2592 u118 118),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z7086 u99 99),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1535,Z3105,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z724,(R (R (R Z7489 u21 21) u85 85) u88 88),Z724,Z724⟩,Z1818,Z3475,(R Z6018 u118 118)⟩,⟨⟨(R u27 Z945 27),(R (R (R Z7685 u88 88) u118 118) u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2256 108),Z3764,(R (R (R Z6420 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6919 u21 21) u85 85),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1385 91),(R u37 Z2714 37),Z4344⟩,⟨⟨(R u91 Z554 91),(R Z7134 u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1572 27),(R u128 Z3197 128),(R (R (R Z4901 u8 8) u72 72) u124 124)⟩,⟨⟨Z759,(R Z7534 u99 99),Z759,Z759⟩,(R u101 Z1889 101),Z3574,Z6106⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7774 u99 99) u104 104) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u46 Z2332 46),Z3820,(R Z6526 u119 119)⟩⟩,⟨⟨⟨Z181,(R (R Z6961 u21 21) u85 85),Z181,Z181⟩,(R u91 Z1423 91),(R u121 Z2932 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z640,(R (R (R Z7329 u21 21) u85 85) u118 118),Z640,Z640⟩,(R Z1630 u64 64),Z3319,Z5338⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1969 37),Z3637,Z6256⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),Z2406,Z3868,(R (R Z6596 u99 99) u119 119)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7001 u99 99) u104 104),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1504,(R u57 Z2954 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u10 Z682 10),Z7406,(R u10 Z682 10),(R u10 Z682 10)⟩,(R u101 (R u65 Z1703 65) 101),Z3388,(R Z5415 u124 124)⟩,⟨⟨Z898,(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),Z898,Z898⟩,(R u46 Z2122 46),Z3691,Z6362⟩,⟨Z1206,(R u128 (R u108 Z2480 108) 128),(R (R Z3996 u8 8) u72 72),(R (R Z6766 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6798 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1227 u8 8) u56 56),Z2537,(R (R Z4013 u8 8) u72 72)⟩,⟨⟨Z298,(R (R Z7013 u104 104) u118 118),Z298,Z298⟩,Z1513,(R u121 Z2982 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R (R (R Z7420 u21 21) u85 85) u118 118),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,(R (R Z1735 u2 2) u38 38),Z3417,Z5422⟩,⟨⟨Z910,(R (R Z7649 u88 88) u118 118),Z910,Z910⟩,(R u108 Z2145 108),Z3716,(R Z6372 u104 104)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6881 u118 118) u119 119),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1356 u74 74),(R (R Z2646 u99 99) u119 119),Z4256⟩,⟨⟨(R u10 Z471 10),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1546,(R u121 Z3132 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z735,(R (R (R Z7498 u21 21) u85 85) u118 118),Z735,Z735⟩,(R (R Z1839 u44 44) u52 52),Z3508,Z6046⟩,⟨⟨(R u91 Z980 91),(R (R Z7703 u99 99) u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u108 Z2274 108) u124 124),Z3787,(R (R (R Z6440 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6924 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1393 91),(R (R Z2777 u38 38) u56 56),Z4448⟩,⟨⟨(R u10 Z576 10),(R (R Z7149 u104 104) u118 118),(R u10 Z576 10),(R u10 Z576 10)⟩,(R u91 Z1591 91),(R u128 Z3240 128),(R Z5085 u124 124)⟩,⟨⟨Z768,(R (R Z7544 u104 104) u119 119),Z768,Z768⟩,(R u101 Z1894 101),Z3591,Z6130⟩,⟨⟨Z1107,(R (R Z7810 u104 104) u119 119),Z1107,Z1107⟩,(R u46 Z2348 46),Z3835,(R Z6560 u118 118)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z6969 u21 21) u85 85) u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1447,(R u121 Z2942 121),(R (R (R Z4748 u8 8) u72 72) u124 124)⟩,⟨⟨Z666,(R Z7344 u99 99),Z666,Z666⟩,Z1644,Z3353,Z5350⟩,⟨⟨Z826,(R (R (R Z7588 u21 21) u85 85) u99 99),Z826,Z826⟩,(R u37 Z1974 37),Z3645,(R Z6263 u104 104)⟩,⟨Z1154,Z2433,Z3881,(R (R Z6622 u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 (R u27 Z1269 27) 57),Z2559,(R (R Z4021 u8 8) u72 72)⟩,⟨⟨(R Z324 u8 8),(R (R Z7034 u118 118) u119 119),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1519,(R u57 (R u27 Z3015 27) 57),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z700,(R (R Z7431 u88 88) u118 118),Z700,Z700⟩,Z1760,Z3443,Z5970⟩,⟨⟨Z930,(R (R (R Z7657 u88 88) u99 99) u118 118),Z930,Z930⟩,Z2181,Z3722,(R (R Z6410 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6891,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1378 91),(R u120 (R u116 Z2685 116) 120),Z4292⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z7108 u88 88),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,(R u27 Z1558 27),Z3155,(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z749,(R (R Z7504 u88 88) u104 104),Z749,Z749⟩,(R u116 Z1860 116),Z3550,Z6058⟩,⟨⟨Z1001,(R Z7743 u104 104),Z1001,Z1001⟩,(R u46 (R u37 Z2281 37) 46),Z3810,(R (R Z6457 u88 88) u99 99)⟩⟩,⟨⟨⟨Z151,(R Z6934 u88 88),Z151,Z151⟩,(R u27 Z1399 27),(R Z2827 u56 56),Z4644⟩,⟨⟨(R u108 Z600 108),(R Z7311 u99 99),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1598 91),(R u128 (R u120 Z3298 120) 128),Z5206⟩,⟨⟨Z784,(R (R (R Z7568 u21 21) u85 85) u88 88),Z784,Z784⟩,(R u101 Z1904 101),Z3614,(R Z6158 u118 118)⟩,⟨Z1111,(R u46 (R Z2355 u38 38) 46),Z3858,(R (R Z6570 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6977 u88 88),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1483,Z2946,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z7367 u99 99) u118 118),Z671,Z671⟩,(R Z1653 u88 88),Z3375,Z5361⟩,⟨⟨(R Z852 u21 21),(R (R (R Z7595 u21 21) u85 85) u119 119),(R Z852 u21 21),(R Z852 u21 21)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3663,(R Z6314 u99 99)⟩,⟨Z1158,(R u46 Z2439 46),(R (R Z3976 u8 8) u72 72),(R Z6722 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6816 u21 21) u85 85) u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 Z2570 116),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z350 u72 72),(R (R Z7069 u21 21) u85 85),(R Z350 u72 72),(R Z350 u72 72)⟩,Z1531,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z7459 u99 99) u119 119),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1787,Z3463,Z5990⟩,⟨⟨Z934,(R (R (R Z7665 u88 88) u104 104) u119 119),Z934,Z934⟩,(R u108 Z2250 108),Z3750,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6899 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1382 91),(R u37 Z2703 37),Z4320⟩,⟨⟨(R u91 Z544 91),(R (R Z7116 u88 88) u119 119),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1566 27),(R u46 Z3178 46),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z754,Z7512,Z754,Z754⟩,(R u37 Z1881 37),Z3566,(R Z6066 u99 99)⟩,⟨⟨Z1018,(R (R Z7766 u118 118) u119 119),Z1018,Z1018⟩,(R u101 Z2313 101),Z3816,(R Z6497 u99 99)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z6950 u99 99),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u27 Z1404 27),(R u57 Z2929 57),Z4704⟩,⟨⟨(R u108 Z611 108),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1623,(R u128 (R u120 Z3310 120) 128),Z5327⟩,⟨⟨Z796,(R (R (R (R Z7575 u21 21) u85 85) u88 88) u118 118),Z796,Z796⟩,(R u37 Z1960 37),Z3632,(R Z6246 u88 88)⟩,⟨Z1115,Z2392,Z3862,(R (R Z6590 u99 99) u118 118)⟩⟩,⟨⟨⟨Z247,(R Z6993 u104 104),Z247,Z247⟩,Z1500,(R u57 Z2950 57),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u10 Z676 10),(R (R Z7375 u104 104) u119 119),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u37 (R u1 Z1677 1) 37),Z3382,Z5372⟩,⟨⟨Z883,(R (R (R (R Z7603 u21 21) u85 85) u99 99) u119 119),Z883,Z883⟩,Z2086,Z3670,(R (R Z6350 u21 21) u85 85)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R u128 (R u108 Z2467 108) 128),(R (R Z3987 u8 8) u72 72),(R (R Z6735 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6829,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1329,Z2594,(R (R Z4045 u8 8) u72 72)⟩,⟨⟨(R u1 Z417 1),(R Z7087 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1536,(R u57 Z3106 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z726,(R (R Z7491 u21 21) u85 85),Z726,Z726⟩,Z1819,Z3486,(R Z6022 u119 119)⟩,⟨⟨(R u27 Z954 27),(R Z7694 u118 118),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2258 108),Z3776,(R (R Z6430 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6920 u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1387 91),Z2758,Z4348⟩,⟨⟨(R u91 Z557 91),(R Z7135 u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1580 91),(R (R Z3209 u110 110) u118 118),Z5073⟩,⟨⟨Z760,(R (R Z7536 u99 99) u118 118),Z760,Z760⟩,(R u101 Z1890 101),Z3575,Z6110⟩,⟨⟨(R u116 Z1035 116),(R (R Z7788 u99 99) u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u46 Z2336 46),Z3823,(R Z6534 u99 99)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z6962 u21 21) u85 85) u99 99),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1425 91),(R u121 Z2934 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z642,(R (R (R Z7330 u21 21) u85 85) u119 119),Z642,Z642⟩,(R Z1631 u64 64),Z3339,Z5340⟩,⟨⟨Z804,(R (R (R Z7580 u21 21) u85 85) u104 104),Z804,Z804⟩,(R u37 Z1970 37),Z3639,(R Z6257 u99 99)⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),Z2427,Z3874,(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z7004 u99 99),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1506,(R u121 Z2977 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),(R (R (R Z7411 u21 21) u85 85) u88 88),(R u10 Z683 10),(R u10 Z683 10)⟩,(R u101 (R u65 Z1704 65) 101),Z3390,(R Z5416 u124 124)⟩,⟨⟨Z901,(R (R (R Z7624 u21 21) u85 85) u118 118),Z901,Z901⟩,(R u46 (R u10 Z2124 10) 46),Z3692,(R Z6365 u99 99)⟩,⟨Z1212,(R u57 Z2490 57),(R (R Z4000 u8 8) u72 72),Z6769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15833 ok15833)
