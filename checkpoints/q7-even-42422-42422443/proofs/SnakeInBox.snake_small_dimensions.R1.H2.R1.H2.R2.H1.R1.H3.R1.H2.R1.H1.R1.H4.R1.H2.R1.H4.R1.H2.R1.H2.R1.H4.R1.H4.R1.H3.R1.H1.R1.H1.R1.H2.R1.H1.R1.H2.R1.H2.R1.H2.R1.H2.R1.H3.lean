import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s12507 : Store4 := (node (node (node (node (node (lf 57349) (lf 8120705081) (lf 3318163) (lf 107761266884616)) (node (lf 188435) (lf 1646665) (lf 3227975) (lf 1062957271447273486)) (node (lf 104464343359638) (lf 129757741859012) (lf 131951999451166) (lf 1062937480372518944)) (node (lf 33538124849165) (lf 16712114357) (lf 9298122875837170237480) (lf 33538124849165))) (node (node (lf 2483101701) (lf 68723570860085) (lf 3293455) (lf 792710503452672012)) (node (lf 84023517438318590189256710) (lf 5704933445) (lf 3211615) (lf 6493974571253223391252)) (node (lf 303139) (lf 13429734148749317144620) (lf 126455514972206) (lf 882802291370393648)) (node (lf 1450033) (lf 1153058410315284664) (lf 9298276011418640646208) (lf 1450033))) (node (node (lf 1543577607) (lf 17114325167) (lf 3227941) (lf 81366276538382)) (node (lf 155035032059922) (lf 16711950537) (lf 3375473) (lf 9933013012)) (node (lf 15503515811) (lf 13503584177088541573166) (lf 138550948364346) (lf 13153910852)) (node (lf 434227) (lf 2089087) (lf 1466404) (lf 434227))) (node (node (lf 1155085) (lf 9445602263833815416992) (lf 3506487) (lf 96760244764686)) (node (lf 1946329101) (lf 8657838175) (lf 3416479) (lf 882793494203629600)) (node (lf 1342130966965354530) (lf 2007267) (lf 138553498501216) (lf 129749754937438)) (node (lf 1564857) (lf 70926889525313) (lf 666607512983814152) (lf 1564857)))) (node (node (node (lf 286727) (lf 12953526453) (lf 3211529) (lf 9127575560)) (node (lf 83418980840616371454885892) (lf 13490495625) (lf 3260747) (lf 129749620408334)) (node (lf 1318945) (lf 16510673122) (lf 95668786282536) (lf 13153894436)) (node (lf 130304812916909) (lf 991351) (lf 8412580083304722071596) (lf 130304812916909))) (node (node (lf 4630618117) (lf 106115557073053) (lf 3375385) (lf 96766418878476)) (node (lf 1253401) (lf 12544308434414017740820) (lf 3359079) (lf 9932406804)) (node (lf 55528894308389) (lf 132507057823917) (lf 102266661453876) (lf 96764405989424)) (node (lf 97318524526761) (lf 16980598971) (lf 9298276037806919712880) (lf 97318524526761))) (node (node (lf 4764917767) (lf 70922862469153) (lf 3457321) (lf 9932275726)) (node (lf 4093911069) (lf 8389402653) (lf 3359091) (lf 87965628137504)) (node (lf 22542605918217) (lf 70926084202545) (lf 126456722931776) (lf 129755526299716)) (node (lf 1532083) (lf 1153061709118619838) (lf 1466438) (lf 1532083))) (node (node (lf 1206988891270258692) (lf 1613893) (lf 3375425) (lf 129749620129806)) (node (lf 103914654638229) (lf 2105569) (lf 3473791) (lf 87967239028768)) (node (lf 3288702989) (lf 2056419) (lf 139653412798566) (lf 3288702989)) (node (lf 1466519) (lf 141304359002337) (lf 1062924286097997832) (lf 1466519)))) (node (node (node (lf 548899) (lf 12953526441) (lf 3244301) (lf 1062924286232985608)) (node (lf 99516339658901) (lf 22146793538) (lf 3408215) (lf 7382745102)) (node (lf 87046201075363972919820312) (lf 135255434215590) (lf 138549740404776) (lf 129749620604964)) (node (lf 1433647) (lf 2040055) (lf 8412580084404233699374) (lf 1433647))) (node (node (lf 9463472261) (lf 8523358271) (lf 3244315) (lf 9395814412)) (node (lf 10330428900450345598996) (lf 52232641372183) (lf 3195245) (lf 846758101188575252)) (node (lf 1368103) (lf 138554573168812) (lf 136351522422836) (lf 1062946276465541168)) (node (lf 132504104607919) (lf 70926889492541) (lf 12013600776) (lf 132504104607919))) (node (node (lf 1122313) (lf 106115557105825) (lf 3309867) (lf 87963346403342)) (node (lf 4093878285) (lf 191323345518620) (lf 3375481) (lf 7231916398394055458848)) (node (lf 97318121824393) (lf 17248952557) (lf 139650862661696) (lf 770118)) (node (lf 93089501971846011145191444) (lf 70927023841401) (lf 15838666860) (lf 93089501971846011145191444))) (node (node (lf 11544002701) (lf 125358554284229) (lf 3178821) (lf 96763331870734)) (node (lf 103364630315148) (lf 6913040483) (lf 1008905279020490804) (lf 1153009474127577120)) (node (lf 7315234853) (lf 2007157) (lf 138555109113976) (lf 7315234853)) (node (lf 1368215) (lf 141304224555201) (lf 666607519023661064) (lf 1368215)))) (node (node (node (lf 1204359) (lf 8254906427) (lf 3162383) (lf 81373255860236)) (node (lf 1677910035) (lf 5839167571) (lf 3244381) (lf 17180917774)) (node (lf 1008894837821505688) (lf 1007723) (lf 98967723868206) (lf 129749754937380)) (node (lf 7449468943) (lf 2039929) (lf 9298023803242437673012) (lf 7449468943))) (node (node (lf 13221601413) (lf 12953575611) (lf 3178785) (lf 9396142092)) (node (lf 10268876937) (lf 16711950549) (lf 3342701) (lf 9932685332)) (node (lf 11342766243) (lf 62129856897071) (lf 125356808634426) (lf 12617236540)) (node (lf 132504104607913) (lf 1153060609606975676) (lf 107760126033934) (lf 132504104607913))) (node (node (lf 9740205152082650513412) (lf 7121298999747529801888) (lf 3391797) (lf 87965628104718)) (node (lf 33537319477269) (lf 69825498701855) (lf 3473785) (lf 846764695573987360)) (node (lf 101166412513416) (lf 140753663525040) (lf 139652339056726) (lf 140746079191110)) (node (lf 1098981675520925874) (lf 70927023808577) (lf 6493884492663606050824) (lf 1098981675520925874))) (node (node (lf 148437157003279) (lf 56630687899719) (lf 3293509) (lf 12616957966)) (node (lf 52229017165847) (lf 1876069) (lf 138548666662936) (lf 1153009474127773728)) (node (lf 26941055082509) (lf 7852564565) (lf 9298023791147809767454) (lf 26941055082509)) (node (lf 3825639465) (lf 3162371) (lf 9127100424) (lf 3825639465))))) (node (node (node (node (lf 155653) (lf 3825541145) (lf 3326211) (lf 8707745983091911983112)) (node (lf 1220629) (lf 40136939708425) (lf 3457353) (lf 107759522054158)) (node (lf 10738720918) (lf 134155788370116) (lf 136350046027806) (lf 11811553316)) (node (lf 59927477723173) (lf 16980549861) (lf 9298194933431208296488) (lf 59927477723173))) (node (node (lf 4630585349) (lf 95509714830349899516968988) (lf 3326223) (lf 882782497342259212)) (node (lf 14429642899) (lf 5704933397) (lf 3318163) (lf 720657310548230164)) (node (lf 124256760676515) (lf 13429788193594314407980) (lf 136351119769646) (lf 11811733552)) (node (lf 35737416622121) (lf 2056315) (lf 9372062987713613070400) (lf 35737416622121))) (node (node (lf 2617319431) (lf 1581121) (lf 3326245) (lf 792714901499052046)) (node (lf 1286173) (lf 1008923978503880856) (lf 3441009) (lf 1062930883302752276)) (node (lf 15503581351) (lf 1974385) (lf 139650460008506) (lf 107759522070596)) (node (lf 483379) (lf 70927023726687) (lf 12013928496) (lf 483379))) (node (node (lf 147336437276676) (lf 565315) (lf 3522871) (lf 107756703219726)) (node (lf 4093878293) (lf 6510338081) (lf 3359103) (lf 107762877497376)) (node (lf 1417261) (lf 2007251) (lf 136354743648356) (lf 15838593132)) (node (lf 1515687) (lf 70926621089889) (lf 792708304429236232) (lf 1515687)))) (node (node (node (lf 548871) (lf 12416622761) (lf 3227913) (lf 129751499767816)) (node (lf 86321931657363) (lf 13490495625) (lf 3293515) (lf 7382548494)) (node (lf 35736342749209) (lf 135255434215590) (lf 102265856147496) (lf 573476)) (node (lf 130304007577741) (lf 1040503) (lf 8486529189186280128556) (lf 130304007577741))) (node (node (lf 2483200005) (lf 139101174472861) (lf 3408153) (lf 8707655913298387664908)) (node (lf 18143619768341) (lf 14295916741) (lf 3408231) (lf 7231916391796985692180)) (node (lf 88253503491431971867082756) (lf 139104127590573) (lf 105565196386356) (lf 129754184122416)) (node (lf 106114751783085) (lf 2072701) (lf 9372063014101892137072) (lf 106114751783085))) (node (node (lf 10134560903) (lf 96718788228421268288241712) (lf 3162411) (lf 1062930883167813646)) (node (lf 270365) (lf 8389304349) (lf 3391859) (lf 87967238750240)) (node (lf 26940786647049) (lf 70926084186161) (lf 131954281152576) (lf 13154238532)) (node (lf 1466531) (lf 140754603131070) (lf 770099) (lf 1466531))) (node (node (lf 94568470126724) (lf 11953868501719538221060) (lf 3408193) (lf 7382269966)) (node (lf 103914654638221) (lf 1843361) (lf 15033172035) (lf 10737991712)) (node (lf 7315267629) (lf 2056371) (lf 136355548954736) (lf 7315267629)) (node (lf 1564839) (lf 141304359002305) (lf 7231790284410349322248) (lf 1564839)))) (node (node (node (lf 9518817198302440767492) (lf 12416524441) (lf 3260685) (lf 1152996279988371464)) (node (lf 117108525703317) (lf 1974473) (lf 3490135) (lf 140746079059982)) (node (lf 10625756967207516225564) (lf 7449976939) (lf 139649252048936) (lf 15838576676)) (node (lf 3288719375) (lf 2089207) (lf 9150611976940543574062) (lf 3288719375))) (node (node (lf 10000343173) (lf 4228341807) (lf 3277083) (lf 1152998479011299340)) (node (lf 10330428896601853558792) (lf 12618104422856248672278) (lf 3244397) (lf 8707745989688981749780)) (node (lf 3154452519) (lf 138554371768492) (lf 138550545711156) (lf 107764756545596)) (node (lf 106114751766697) (lf 8658067517) (lf 16577003528) (lf 106114751766697))) (node (node (lf 40134926082057) (lf 141300197728417) (lf 3326251) (lf 792721498568917006)) (node (lf 237581) (lf 191323345420316) (lf 3408249) (lf 792721500045443104)) (node (lf 101716705222793) (lf 141303419347121) (lf 138551887888456) (lf 15838576710)) (node (lf 93091568025198314593337364) (lf 70927023841393) (lf 901171) (lf 93091568025198314593337364))) (node (node (lf 1215997190170861574) (lf 116561655931012) (lf 3195205) (lf 11811553294)) (node (lf 1302559) (lf 15504023779) (lf 1008916274136809539) (lf 10738188320)) (node (lf 4094009357) (lf 8121131093) (lf 139654620758136) (lf 4094009357)) (node (lf 9076653869361316282518) (lf 9482770506746634698944) (lf 9445399573259522048008) (lf 9076653869361316282518)))) (node (node (node (lf 89070240841860) (lf 104466222637234) (lf 3211535) (lf 6493974566855176880140)) (node (lf 2080579607) (lf 5704933395) (lf 3277149) (lf 129749754937358)) (node (lf 1008911880453079196) (lf 1941613) (lf 102266258800686) (lf 140746079191076)) (node (lf 11812593830) (lf 13872528070710259515448) (lf 9150666030031676768320) (lf 11812593830))) (node (node (lf 13221666949) (lf 17114341567) (lf 3211553) (lf 140746884644876)) (node (lf 10805780617) (lf 15101239449) (lf 3162479) (lf 9932881940)) (node (lf 11745435815) (lf 69826572574767) (lf 126456320278586) (lf 129754989428796)) (node (lf 1080969475564880044) (lf 1153060609606910140) (lf 1466382) (lf 1080969475564880044))) (node (node (lf 900803497552822404) (lf 9445602264933595545776) (lf 3424565) (lf 10737680398)) (node (lf 2214830101) (lf 1576312652513853470) (lf 3539321) (lf 846764697184600096)) (node (lf 101166882300040) (lf 958563) (lf 126458870415456) (lf 15838576734)) (node (lf 1098979476296319124) (lf 70927023743041) (lf 630578719320277000) (lf 1098979476296319124))) (node (node (lf 1215997190170861574) (lf 12027664485213765386246) (lf 3342661) (lf 103361475477518)) (node (lf 52229017165839) (lf 55531981545509) (lf 139648178307096) (lf 129753110380576)) (node (lf 59926672416805) (lf 7852564533) (lf 8412724190796216795166) (lf 59926672416805)) (node (lf 8120639541) (lf 3227907) (lf 96766150443016) (lf 8120639541))))) (node (node (node (node (lf 286725) (lf 8120639529) (lf 3383707) (lf 882780301137838088)) (node (lf 46732801155093) (lf 1477220814650114056) (lf 3162443) (lf 1153029265336860686)) (node (lf 12751995039) (lf 134156258156740) (lf 138549069316126) (lf 1062946276330831908)) (node (lf 59926403915789) (lf 16980549813) (lf 7379481350381815316524) (lf 59926403915789))) (node (node (lf 1409392645) (lf 106115557138589) (lf 3277077) (lf 9395535884)) (node (lf 14429708439) (lf 7852433477) (lf 3342687) (lf 87970862596116)) (node (lf 55528088969251) (lf 13429788191944845590572) (lf 138550143057966) (lf 96764405792816)) (node (lf 11216124826914795126824) (lf 8523833403) (lf 9372081002112122585152) (lf 11216124826914795126824))) (node (node (lf 4764803079) (lf 35738221944865) (lf 3375401) (lf 882786895388639246)) (node (lf 2214830101) (lf 1117015867253129368) (lf 3457393) (lf 9445795896623801139220)) (node (lf 15503515783) (lf 70926084202605) (lf 109964048269376) (lf 13154107460)) (node (lf 417811) (lf 115457138711704186634747966) (lf 96765010100272) (lf 417811))) (node (node (lf 147337511018500) (lf 581699) (lf 3326269) (lf 6308528142)) (node (lf 4093878285) (lf 70925010329633) (lf 3383707) (lf 882793495277371424)) (node (lf 3288703013) (lf 2007219) (lf 138553766936676) (lf 17180917870)) (node (lf 1564851) (lf 70926621089857) (lf 74771488423944) (lf 1564851)))) (node (node (node (lf 286739) (lf 12416622745) (lf 3178765) (lf 9127706632)) (node (lf 99516339626131) (lf 1646729) (lf 3342667) (lf 770062)) (node (lf 53328528793625) (lf 135255434215590) (lf 105564391079976) (lf 129749620408356)) (node (lf 130304812884109) (lf 974951) (lf 9150611975841031946284) (lf 130304812884109))) (node (node (lf 4630683653) (lf 4362592315) (lf 3162395) (lf 792710507613519884)) (node (lf 18143619768329) (lf 14295802005) (lf 3424615) (lf 792714904586289172)) (node (lf 88255274378863047984037892) (lf 138554573168868) (lf 126455917625396) (lf 11812061232)) (node (lf 132503030849709) (lf 8389615725) (lf 9372081028500401651824) (lf 132503030849709))) (node (node (lf 11208302727) (lf 106115691421873) (lf 3195179) (lf 81371242594318)) (node (lf 4093878293) (lf 191323345518676) (lf 3473779) (lf 10737713184)) (node (lf 10920724719606218145828) (lf 1657386792662171696) (lf 136352327729216) (lf 140750642741316)) (node (lf 1466515) (lf 140204511772862) (lf 15838576691) (lf 1466515))) (node (node (lf 10470137988) (lf 11953940559313576148996) (lf 3440961) (lf 882802288551657486)) (node (lf 103914386137229) (lf 17248821409) (lf 16912449603) (lf 1062937480237989920)) (node (lf 4094009381) (lf 1859795) (lf 138554572243056) (lf 4094009381)) (node (lf 1564823) (lf 141304224751841) (lf 81372987424776) (lf 1564823)))) (node (node (node (lf 1106053) (lf 16711622825) (lf 3293453) (lf 9395355660)) (node (lf 117110136348821) (lf 16175079625) (lf 3178845) (lf 15838576654)) (node (lf 123708011454621) (lf 893035) (lf 109962706092076) (lf 901156)) (node (lf 7449485359) (lf 2023655) (lf 9371972905825460846638) (lf 7449485359))) (node (node (lf 13221568645) (lf 8523341883) (lf 3293467) (lf 9396011020)) (node (lf 88520954912905) (lf 135254360342678) (lf 3260781) (lf 882786898207604756)) (node (lf 6912548903) (lf 62129856929839) (lf 139650057355316) (lf 12617039932)) (node (lf 132503030833321) (lf 8389566573) (lf 12013633548) (lf 132503030833321))) (node (node (lf 9740061028098481635332) (lf 141300197695649) (lf 3211569) (lf 846764694902669326)) (node (lf 499741) (lf 1567320846488993820) (lf 3424633) (lf 96767761055776)) (node (lf 101166882300070) (lf 16175177905) (lf 131955623329876) (lf 901190)) (node (lf 93091568007182266614972436) (lf 70927023841345) (lf 1466478) (lf 93091568007182266614972436))) (node (node (lf 148436083138566) (lf 125357748953220) (lf 3227973) (lf 1062946276330831886)) (node (lf 2214846479) (lf 15369789603) (lf 109961363914776) (lf 1062937480238186528)) (node (lf 7315365933) (lf 8121131061) (lf 139654889193596) (lf 7315365933)) (node (lf 1515577) (lf 9482770504547611443392) (lf 720650709586149384) (lf 1515577)))) (node (node (node (lf 872488965) (lf 137451571470514) (lf 3244303) (lf 720652910891106316)) (node (lf 5838675991) (lf 14430150867) (lf 3293533) (lf 140746079191054)) (node (lf 1008911880453079192) (lf 68726792429613) (lf 105564793733166) (lf 103365904662576)) (node (lf 12752126127) (lf 1693419988264583224) (lf 9298239982621621616704) (lf 12752126127))) (node (node (lf 1105927) (lf 12819325103) (lf 3277089) (lf 1062926485256241164)) (node (lf 155033153011730) (lf 16711852233) (lf 3211631) (lf 81371243200532)) (node (lf 11342766215) (lf 61030076833839) (lf 131953878499386) (lf 12617367612)) (node (lf 1080969475564880040) (lf 1139548161054703804) (lf 2023438) (lf 1080969475564880040))) (node (node (lf 900812294652502150) (lf 9445602264933595545760) (lf 3359031) (lf 1062937480237678606)) (node (lf 2214830093) (lf 1576329145255452702) (lf 3187075) (lf 846764698258341920)) (node (lf 1342130966160048162) (lf 111830139851395718072385586) (lf 131956428636256) (lf 901214)) (node (lf 93696104730989123072213014) (lf 70926889590897) (lf 76974940848136) (lf 93696104730989123072213014))) (node (node (lf 1543675923) (lf 12027736542807803314182) (lf 3162439) (lf 107756837699598)) (node (lf 4228112399) (lf 59930162274341) (lf 95668115193886) (lf 10738319392)) (node (lf 59927477755949) (lf 16980582645) (lf 6420241649148895789096) (lf 59927477755949)) (node (lf 4362543145) (lf 3252619) (lf 792708308590264328) (lf 4362543145))))) (node (node (node (node (lf 155655) (lf 8120639513) (lf 3178761) (lf 9127378952)) (node (lf 83418980732527781374738436) (lf 1646789) (lf 3195211) (lf 573454)) (node (lf 12751986838) (lf 13208400242012121219110) (lf 139648580960286) (lf 12616957988)) (node (lf 103915728511117) (lf 16443547861) (lf 8412499018511429255212) (lf 103915728511117))) (node (node (lf 2483134469) (lf 139101174472885) (lf 3227927) (lf 792710504929165324)) (node (lf 14429642887) (lf 5704818709) (lf 3514795) (lf 882786895388770324)) (node (lf 55528357437477) (lf 13429788193594314358828) (lf 139649654702126) (lf 11811930160)) (node (lf 11216124835161333678124) (lf 17114833147) (lf 8412724220483030745172) (lf 11216124835161333678124))) (node (node (lf 4764852231) (lf 70922862567457) (lf 3424553) (lf 81368558239758)) (node (lf 2214830093) (lf 1117015867118911640) (lf 3482023) (lf 1153002877058138132)) (node (lf 1384489) (lf 62129856946225) (lf 123158187999296) (lf 107759522267204)) (node (lf 1482931) (lf 115457138711704186634616894) (lf 13154803780) (lf 1482931))) (node (node (lf 147337511141389) (lf 811075) (lf 3350935) (lf 294926)) (node (lf 88521223348365) (lf 8657838113) (lf 3441023) (lf 9445615759235775758368)) (node (lf 4094042157) (lf 2023603) (lf 138553901154406) (lf 1153051255569760364)) (node (lf 1466535) (lf 141304359002361) (lf 9126920200) (lf 1466535)))) (node (node (node (lf 548883) (lf 16711622837) (lf 3195149) (lf 140746616209416)) (node (lf 86321931657349) (lf 876611) (lf 3391829) (lf 129749620604942)) (node (lf 10625756950164884652056) (lf 16510673062) (lf 131952670539816) (lf 770084)) (node (lf 129754184654988) (lf 974935) (lf 9371972904725949218860) (lf 129754184654988))) (node (node (lf 4630814725) (lf 4362592303) (lf 3195163) (lf 107761535320076)) (node (lf 18143619751945) (lf 1761367) (lf 3178861) (lf 792714905660030996)) (node (lf 88255274414894044026257412) (lf 131957302001836) (lf 131953475846196) (lf 140749300564016)) (node (lf 132503030849705) (lf 8658067565) (lf 9372081032898448162936) (lf 132503030849705))) (node (node (lf 91269532549255) (lf 141300197744801) (lf 3244331) (lf 1153002877057400846)) (node (lf 237589) (lf 191321466372124) (lf 3252619) (lf 1062937480237711392)) (node (lf 10920724719606218145800) (lf 1657395039200722992) (lf 138551351017536) (lf 1062957271581818948)) (node (lf 33538661720085) (lf 2105473) (lf 15839158380) (lf 33538661720085))) (node (node (lf 11543879812) (lf 11953940565910645915652) (lf 3547567) (lf 96761721257998)) (node (lf 103364831715476) (lf 17248821409) (lf 783718698635870248) (lf 87968312770592)) (node (lf 3020201997) (lf 1859763) (lf 139654083887216) (lf 3020201997)) (node (lf 2023615) (lf 141304224751809) (lf 8707529810309797806088) (lf 2023615)))) (node (node (node (lf 1204357) (lf 499771) (lf 3326221) (lf 666609713080860684)) (node (lf 7822230218758660702340) (lf 16107962568) (lf 3195229) (lf 901134)) (node (lf 864779649745649816) (lf 909419) (lf 125355869110316) (lf 17180917796)) (node (lf 61026184060943) (lf 2023639) (lf 8265006135112823734324) (lf 61026184060943))) (node (node (lf 10000375941) (lf 4228243487) (lf 3326235) (lf 129751768203276)) (node (lf 10805780629) (lf 14430052505) (lf 3309933) (lf 9445615752638705991700)) (node (lf 6912598055) (lf 69826572574823) (lf 105565599039546) (lf 103361475559484)) (node (lf 132504104607917) (lf 8389500989) (lf 107756703342606) (lf 132504104607917))) (node (node (lf 9740205143286557491204) (lf 141300197630113) (lf 3309873) (lf 882793492458504206)) (node (lf 18143888187405) (lf 53332690001951) (lf 3449251) (lf 792721502729797664)) (node (lf 96768366002312) (lf 17248952497) (lf 138552693194836) (lf 129749754937414)) (node (lf 846777897163571348) (lf 70927023808625) (lf 17181335680) (lf 846777897163571348))) (node (node (lf 148437156880390) (lf 125358554259588) (lf 3260741) (lf 882808885621522446)) (node (lf 6375612447) (lf 15504007331) (lf 131951596797976) (lf 87968312967200)) (node (lf 7315234829) (lf 8389566549) (lf 8412471988117571960860) (lf 7315234829)) (node (lf 4362543157) (lf 9482761497348356702400) (lf 87970057289736) (lf 4362543157)))) (node (node (node (lf 1409359877) (lf 35738222026805) (lf 3260687) (lf 87970325725196)) (node (lf 5838725143) (lf 1744981) (lf 3342685) (lf 720657306655916052)) (node (lf 1008911880453062808) (lf 13429788193594314408036) (lf 123156980039726) (lf 107763951239216)) (node (lf 12752117926) (lf 17249018041) (lf 9372026958916594040896) (lf 12752117926))) (node (node (lf 1006706695) (lf 12819226783) (lf 3326241) (lf 720657306387382286)) (node (lf 155035032076316) (lf 16711852185) (lf 3285391) (lf 129752305074196)) (node (lf 15503532199) (lf 69826438291503) (lf 136351925076026) (lf 140750105870396)) (node (lf 1080969475564863656) (lf 1153060609204256956) (lf 12013699092) (lf 1080969475564863656))) (node (node (lf 900812294652502148) (lf 9445602264933595480224) (lf 3424567) (lf 87968312459278)) (node (lf 4093911069) (lf 1843297) (lf 3219847) (lf 882793492593016864)) (node (lf 1342130966965370924) (lf 2056437) (lf 136354475212896) (lf 17180917854)) (node (lf 1515699) (lf 70926889590849) (lf 9445363544462503018504) (lf 1515699))) (node (node (lf 172051) (lf 12027736550504384708614) (lf 3211591) (lf 13153894414)) (node (lf 6375596047) (lf 134156258156770) (lf 105563719991326) (lf 140748226822176)) (node (lf 59926672416781) (lf 16712114389) (lf 9298059825442386935848) (lf 59926672416781)) (node (lf 4362543129) (lf 3293443) (lf 103363220307976) (lf 4362543129))))))
set_option maxRecDepth 524288 in
private def p12507 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e240cc775101d205e20c82da902b0c540b584db864212dc1ff446388c6136a409c02f05fa09ba408c31507f5203e0238074901b129421187ee9017065c03c4809862a05ac0ae4807862a0572402c3af05ce0b52401c1fb073520060cc87788fcf01fc3fa47ab807e00b43f387ab0fa700b43e947ff831601ba3f8c0fb05c61fc23fec7830fed132e3fb87ef0846127a17bc4cd09961de20a0c0f50915048e0a082f702451fee17e878186261e023fcc7f505c61dcc3b447f785c60b3a204c409081e124a3fac0f701791fce18b815c8f7b03d43de80bc888b1174222814e8fe31fbc087843d083d1fbe07d80748fdb011c07a80c70fd701d43bb80628fd300fc02b47df8fbe018a3f3c0af00ad0b3617082cc8fcb00c403643cd88020f323f1c18b00e11f8603287df89aa09b23eec16f099b0c5c09084cc8fb705a418b8795082e12323ecc3170805106620184a080ab133c20c80548faf034c05f44e181c20a9c270428b8516016a1fec415081a10043ba83fc8fab009c09080690ef71dec24847d3854e09aa3e6c7cd0836103c03347d183161e223e7c3f707ea0e4e1d383928f9b064c3bc47cb8332121a3e4c43305211f1e17c832e8027098c0228283002611ec13547c5882e018a3e1c27b04d611f4238447f806a0ab43d9405d80ba11fa216c42d0f81137e01684de8f8301fc06780bc8f7f1dd403a47bd8866107c03a47bb80f6132c0ae442d885a12ea3dcc01900b51ede090815c8f6b0fec2384387870e0bfa3d9c28b04e51ec60c987af083601da3d7c44d062a064c20187ad802205723b5c3150242004c24644dd89ba05723b4c495059d137e19084b309751376229848c89af00e403644cf807e1dba266c19902b9131e070802500d112ee153826e894f1dcc060800f07f5124e00e8062891700fc03a448982fe1e52243c03f00ed12160cb877889070574004807a87fb01dc004815c878f00a41fe43c5871a1da2183c38d060d09ae131826a84df098c137426d84c609b2047c38f011d0e6e1c4839a87170e2c1e3427f87160f1213ec26504fd0746132827c838307040e841d58382075213dc26504f5119e116876a87f3135c1fc401388ce004a232c46708c9114e23384528887119c221443788ce10da211c4670845100e26f84028903129c2494461898e120a050c4cf01410f2e26783ca88bf133c24043fb89ba0fea1e4c4dd0791109e26e84ba86bb13341ae429189120a42201c48705210ffe245829087f7121414841dd88c207721fcc45f03b9028621380a08027100c00943cd87fe004a1e5c3fb00250f261fc8012872b00d413a41d9872a07620adc39502b50e4e1c983cc86cf0e4c1e4431187260f2a187c39506210c261ca830883970e5418741238396048a15ac39705690c2e1b3830a8f5711cc20447a987860d02026c04b009a07ca02fc4b3064101762078062802b017400a805e8f4f0edc16847a584aa0c92237c4010869118e0ee846f08c51e7e1f9879f07e910be26f842e8f471024207c4df081d12fe124873e8937126c25f847688ab0edc19141a788aa069a3d0c2e705a112b626b84ac886310c4247c07f018110b621684dd08e110fe233843e885710ac247479f86fa0ef23cec2e105a1093e127811c8f37112c2574799816a016a20bc467082d10f625f843c892f137c24b479781be0b423cac01d00c90c2e0f3836f06151e4600e80588b53031c3c8807f0b5110ce25f84328f27085c05f44a38946019224ec32304ab12dc24e424f849e09540f941cd839a072c00d44a38eda0c8a22bc4a308ad138601484e08f23009406b8062896f128c25b44198832137420344e3816e047a246c48d0521102e267840a8893112427144b18836137c258478f88d6074a3bec1990e590dfe1bf83a08c5703fc05e4621822a097a2d5c4d500c911ce26f84728b5302f4272c77308191386031826b09ab105c233847a88b702e402d430d89ae116a0ecc13f0619071e0e3820b070a0762264c1eb02a90e861c88215074113161c883a083a707040e9444989ca1342082c205071204121cec4d709a904160a7839d0892131c26c4103820607b4082442b89c210aa202c40509920d72235c46b08b3138422c445d880a11740ee444789ae111a254c4e50951109605881dd0efa10a21dfc4c709890eee0e381d883b7071c0ed43a982de05c4315419d8e0a05dc310419b833607ac0ce4087810e11dc182c4bf0849075e0e381d6843b0efc1af83ba839307241d4821c86030e0c1de836905fd086e0e4821a84c30c041b0830484bf09840f0825e8b3707840f5815887ab166c2d483d50b55039e073878c8127024c3c6c03700d912ce2598475899e11d23c5c03904e91e2601c806e8f0f0844109811c82b704fc187415782ae078c0ad4179804e05e403281a508ab103c26f84548897137422543fd80ca10441fe847504d91e162098783897e126a228c26305fa00bc136440188021142226c4df08991dbe0cb807689971dbc2264491862e06540ae42b385660d7424884e1099511f626e847c8f030d1c190477f862a0c823bec4e508b91dee22584dd08191de602380768eef10343bac4dd08311dce26e842c8ee310bc3b7c4df08351db625b84a3082911062678440811f0a64159408b8116023c00d431182860c423b5c1f7043e092a3b4c2f1060d) (ReplayFast.packedGroup 6 0xc5c24040b180b21a5204cc0b50106016401482630b9a174434a87130c16046c3ca803f081a10442d587750ee6102c23a883b04da080c0a4812506f20bec1e4809901fa050405840fd853610a422e840501fa08643eb40e9813608dc21240b582e6058c05a84e306aa03743e387de816b1c1c093811f02a221e40748163016a094408b84e306aa06ec11f819e823f058c43c80e9016a09444398015052a047a093c3c7018603a42fb865b08121f7c09386cc878f16c41e380290b66051c1fb85f71076101c3ba87cb0df916ce1aa816310e621e22d8c0590df60fde12883f68b4f03d43d944e380b205bc38943c782de199a06bc0d700d101660bb8059078e0c542718481805221a2165c357109d0afe146885c84470ec4123822284af095c1ab81ba80e70bf4240405780e6015c3b282cb05020bac14b834302ee015c03985a705fa1c5a039c2cb05020bac14b834302ee0ebc15f831309c601cc19342bf875e0afa2d3c31300e60c82271c2fd0e290a4614884b78f060b4a23dc7b50fa511462d985b103e50fde17584e2863f0c4c1a2831e85df0a3416142cb80ae05dc1e3817700520bf438b8065082a12dc38a82c9868a0c4c1d78322857f00a4251411b8f2a1e8c3f440b785f21f8202bc057051a1e4a02cc17700520c6c13483f90fc1015e05b884104ae0d5c177805702ee0d5c177831b04d2098412b80290bf20bf4228847b082e01a4061811f057e0c54240405780ae058c0df81bb028e064402c407380521db202cc03f08121e44061840702361dd4039405780521e5401f840d08221dd4205805700b202a40a38824857f0eac16582c907ee0afc2d340b7908205dc05b484185021e4e1ab8840816f095c17784c70c92220c3b980b7023e047406180e901e61e4c33c48838052103403480c309c521a60cc83fd87fa0192420c2ef052d209608e81bd01e60644420407381e601ca404c0dd0f430ebc3d042d185c60b423fac2b308191e5e14084e0818f031c3fa42ed84aa0c9a127c2ed049d12e60ca84b3862e048426e439187220b12240c26d09660c921ffc26307f50ace18983fa854b0c4c201408f8902023a150c2a505420aca0bec17d05630edc25c40c98192085c43440ab876e1e5a02fc313068e017a050c44b101101f617e86cc80bf00bc17e817b00bd01ae076806a809301f402480ab0562028206ac0d507fd11560be84548eff05ac3bf481788860c9225cc313068e2092232c46509711f2624a81d08ed30b8c06d82a70ed11e6e0ca816b0f35057e0b380c9042e057c237886885b703dc16d40c58f92031224ec1d1076e12723fdc0db054e1fda3f9c2e3102d1e6e3f9879b0ff522061738247022521fe06982d090570a9c41587d2898f131c3e9487d81c21a923f9c1210fe521ee06e87f690f305bc3664877862e0fea434c0f7017d0d7e1af83690605215e29683370a69129e06a84a68027008c00947bd81961ef2216c02d08591ebe0b587ae8877059c21d47f981961fe23eac1690fa908260088856822b082408a44e184c6138225dc02d097507561ba81d480bf017c1364227844e21a243ac03904e5058618b816090e709440df44e5895e0c9203bc19900ed09ee0b784dc838b0b8413d40c181a6089427281c503860302438c2a710250e5614483948ff705ec3fd486f831a01ba3ccc2e3106d13560198798898f135426347e7807e1fba062c0c50fcd21b613283fa90d70be413842218506088242dc0fb05c6216a36dc2eb052d0dee07f86da83a70dec0e943c5826e0ce41e2438b846a0e2a231c09b08c521a610483bb870a0eea3b5c02b0ed502f606580bc8813007401f840900b10e2e1d282d90715219e1078381077504ae090812a90cb002c03b47cd82d21f3222dc03308b5216e42d82da90c7108c252462b81fe18ac3b8883e8877085c21d846f02bd2186114825e90bf0374033420d82c61332021c12109210106020804282bf0c5c0af41d7841a075a253c217062e129a42ec0b900290c26179830890b71294211807490b300c40374857801e0a3c21d821710ab10d420081608877085c06a80c0817b03d4089843b087210bc3ba8073000e02f2105c20b03ad214e0c9807683ab07ec0ea482982d201921ffc31502ea085c14883ff08661004060800d105121460c680708f67032c05e47a780621eca0e8c0df05c61e9a022c04503a111e623c84b7063d213e17482968f8b0b443e2849e906b20d4034484d906a019a047c09f011d09de01c82769097011414180568087010c22e4181830201a2424c37307350fe6333867f05fa1a52103c389040e026c1fc47bf807e1efc02c484784a6046a422c03f008e176a3efc0290fbd028e051801a9087189417e8636908300fc039483f808e01ea401c375100520f61ce84c28b5700a42d5826a907700fc02c43c784c60f1a41cc03100b520de0708827106b1e141674833808e0742418c029104120be01887fe84f70f0c16e4221808e09ea044c48f01120884169482d89360b4a415c49b059d20a618a8160904f00940708062844b034c082c02900c5014e029810482bf06540af4115822a089412e482587f612bc1914823803a208606e80628f7f1efc20347778eee1f2a40fc257037d1dae03f876a903b03d403a4443888612e2383c16f0e0d04b6090812c8edb1db4032481b81f6)) (q (ReplayFast.packedGroup 6 0xf9c04f855080a701ac01b87ff043a0d5c0e4806f0102014c0fa820503f20eec29883ef0a55020610e83cf03421434287850b07d606ac2898509046a027a029c06b006e1ffc10e83570392068407380530a6e06f4040808d07d209043e7408d85d20fd2040c54b043a0f3c1f383ed0aa2151c3cf836902060c3c27f854907160cdc046405380d600dc3ff821d06ae0f3c0e4806f01ce0fac0d583f1044e0fbc08180530ad6140c2b985230abe0cec16c869101ea1bda029c0e70206014c28d84fd0a3e1464293838b0892200a029c1a100a6150c29e85290676020440140538266039c08182970342070c11980530aba14042b7838b09ce0e74103884909ee024c2aa40538466070c0998053013f0e9404dc33b012b09fc046c34f077e13a2029c3890a0e14d440184d108ba026c04f84fb056e1562020c13f0ae200dc03781a100a60a4c2b680410a2206a40d985250a9e08041f2856d0116056c2b3408b826e0ce4046404180a60a4c2b6813f0ae200dc036806f00d61ffc0d080e7040a08940458567026a01040d58525067202341e783d707c615d42b0823b022a0e34299408d869e130c256839d060e0d6c1cd404180d600dc0298293028e02342a080e70ffe01bc036813f0ae2022c2b3856d040a13b40b181a10a9e06f41f28191045a070c10b873b04960c542368469088e0102046c21b047a045a045c095024608140a38389039607c40f181eb028a050c10d808b003614940de854109f20234119825d0202070c29983cf0a0a118c40140958262072a029c13f0ae200dc03780950ada0a5c0da851100a604c409a81cb0acd014e01b806f00da04fc2b88553012a15b414b81b50a221ffc0d08052836b06a40d9815b0a4a153c2b383e506720ba43b2413f806e01bc03587ff10ce14cc09f83a90a2206d40d483730ada14942b2878b02b608942b383390ec60bf43a5413f80d6219c299803700de1ffc0d080e701060f1c28881b5035206cc15e856d0a4a153c0fb813f0ace0ce41b9856504ee0f1425584a908b213040e9834f069a091c03e86e2827f085409f828d02b10f1e4338533075308941c6c1290aca0dce01d8260812b00dc03781ad0a4a01b40da851102661ffc0d0855300a7089404a853306ea04a4029856509f209840498272812b0254048855709f20dcc029408f811e110c3bf405d803a0174419418584f61f22032c18500c9053e1538798829b011c3b54081907a0d3a020c38d026a05340a7845d00421edc090804101020f321c9c241072506761d4819c861303e41ea83090b3d0ec60a5822486f31ccc18fc2fd044903e61e0831e809303e4024404382ca010a0b5c16b0f610d760cc862a866b0a5c194878a855b0d5c140884e807700ec156428b806a0a2a00bc0170f710cb618483d5064f0c24193431f865a0f54184831e865b0f5c1ed83d30b410c9e1f085ae86130f941ec8308863f0f5c1e8859c86130f7c2d6427d853a0ad2032c02900ca01a2112c2250c4a0c2436680e70d521c2c13e866686131c3c333870b008e1fbc20d82650fb21c52156c28705590bee06d87f0852b03b4428427d8e1e03fc3e08771101d089614a8709044a0a5438482630cce10343ba847d07f60bec36687150e160acc0238779101e12141758713066a1c0c13e83550ab90bee3ba86670e1e03ec407870a852b0a1c14a86a900760ab61568272852b1c3c33382950bf200fc413840d0eea1fbc36682eb090e122c23e870b10da09f441b829f04e21c54184833d0ab509f638782d704fa0cf438a42958e1e199c144803504e60a7c16a86cd08fe1aa44138837081a0b843ba87170f261c5414a870a85ab21ec06e84cb093e000414dc4171041077603f87f8834f06540b481dd0492069a14ac4850e0509ee13282b284a303b43c6423f86260d1c22a423982fe217c2098783101108de1738249032602f2111c0d3092508660b284b88407080c43e861e8407036c06e861880c7034c03141dd82d2217a002c005092107360758850835f105420085c10fba17520cfc03110dd060601c81cc812f0484015809682e720642064149843e1e3c233412f80fe1ef2074c0df01d104b6230835c80d700dc0354127820a0ffc2064125830e1e2207ec2650fb10196032841081b303640e78183076203f208fc2650fe9046e06587a082170ebc18f40fd8446119419340e9876e0b5206bc02501ad034643b840c818303440138180816f0c5c090827a816b1e240c380ef09ad02c6066821702420c5c0b68855091d025e0e7812e80d7061c035408f82e204b2032c47504dd01660eb80148033006402c8065098e03f43604065803213840b786a880b3006427086488067078c0584019805202d402c8065016e0d5401985ab053e02e415f828d02a6116c28a801903120cb41dd809680eb0e84163406580ca02d4041808f018200a408d8795081a10442d5877508fa102c03a87cb0ea9023e07e860c80eb00a441d8203007e0884022880f0ef20e3c04e8135046e01d40ee87ef011d02c60f0819e80eb080c01f848700ea04cc0744065816a00a41318065081a21dc34b409981ba039432a405b87661e7202cc0b500b200a404c8033016202e414682bf00b600f408f86fb00ca13d428a840d03661dd42a2810b00e9047e1758297036a06bc3b181990b09045e11c81bc81fb) (ReplayFast.packedGroup 6 0x85c1e58430831f063c20d41b1862a05d4074c3b7007221d413a829f05f21e9407441af876e025a0d6c29f028106ae18c84028353091425f40598416016204bc31502da025a0d3c86d095d067615382ce82cf0c5c0ca81670876082400684dc81ab082406a418f889a010a04bc817012d060607f80d30fd5000e02387bd00061fb20bcc67901da192205dc211099202ea0b7c023109504de132813682b70f6c0ad4035851200d20b0c349034d056e1a18326829b0cd43c4414984ca0a920a2c0df1101046608c8199032a19b2044c0cd005a02220a1c629099e18e2099c2a701c620b425d411d85c21f1208cc72103261a0a00cc0190ce5041e43a878b053e0be417682d281e3098c246409d8532027421582a8817708440d98258814b061c42c409f90c60b7203ac22f026607f4222404f8dc6013607880bb05d60a340a68015014a1e1c14b804f00ea013441c811d03720464083809f0c6d046605d828d002a0bac0528787052e04740dc814d009e01d4026815503e20a2c08c835102b6096c15a822904560d8c1b683030665041e05d828d002a0bac0528787052e04740dc814d009e01d402680f1051620e408c80c30686051c1308749031e145c1fc8843020e051439541078e1a1f3438240f186360bac1468297017600540528075020e0a3405d82eb052e029408c80150f0e0534027804d09aa20e407841078176005408e81b902910296175828d01760054052814302b61e4c08381f102a90296052816106c60ad201ac03504e5058605d816f051a05841cf8793014a0054083c4c9020d058614682eb014a02ec0b0416f814a0bac14680bb002a0e840b0c27d058d01d617581eb03ca07bc0f6824f02b60ad41b1829d00e9056e161837f058905361cb83908293094c1ac4145832605e20a1c213042a0b120a0c3af0599022603f82a70fa611c423b8773060a1e0c04440918122075a09fc2a7059e126423a87c7097504f61a283af05da024a09cc19902e20bda059c29f10d500160b480051051029e1c0820f03b5028e05380a2813b027405940458506011209bc317091904d6189848c82630664013816f07f904a614f82d482470bac1438296820303e419685a4809f04042e1804f02ca0892080c225025205c4027c5d502460dbc1b5836503ca077c027835506ae0c2c1b384c502620bfc1ca85cf0bae04042c5858f0b1a0cfc1ec858703621622098c12306aa173c09885d5033216ea098c123036e06b402781e506d60d5c1b3835506de0d9417f83950262040608082248263077c1b284c50b22164c2ca83d90bad04a61aa85ce809f079c0ef81e5009e07a42dd84510b6a06bc3ca404f83ce07a4094804f030104a62e3812306aa08942ea8123068601042e785bf06260bf426f41238b8617542dd85c9044a010c20084210909045e257844b008504563bf84b110a5040617e85c681fb09940a640c981d6135a05fc3550661027e0b4819c8137032c069861e8033006433f401b827a006a04ac29b093d024e1d7879c8117108c3f3406d81f6202a00dc1390035019617e806480d7098c43b4041808201ac1db806c80df0a34427406d80d600dc3ff806d01860104073806f02c6022c0b18093001a048438c86690e1a0d743884093812a024c07a868e812b085c04987110ec21a3c05f846f0999024e10b80c9086a10cc3b9842f0802107c24a84a102c21a6c02d87f705c605043b3829f05b6184415780b905d20bba045c3b70d9e048437a87010cba1bb418b8047033203fc3dd406b80d6039c045805380a61b7432a86d9011b03f40238199083601ea045c06b006e01043ff873b0116039c1d7873f0e7203dc171803b05d20984081857a811700dc3ff806b0e7600ec1bc4081896e12d203ec07d0df501ce017807280a70dec32a4041806e01bc03587ff0342039c0418041043a07241e7835700a6020404683bd074e022c2b5856f07da157429e81030a020b644338739043e14ba045c1a1043a0f3c04683bd02c6024c0d4808a811b0e0c1be81230a7e158c0fb81168117087404583a707460da4046822d045e146a046c3cf012a023429385430672087c39e4095812a026c0ec8520812b07642b4408b874e0e8c0e3821d079e14640458535045e0252049c243043a0d5c1e781a1037a040409183bd012608b404f88670229027e04f853082470df41c28530820308741e781f702020ef41c1837d0a7e158c08bc467043e11ac0e9410183ee064410e83cf0126119c10f846d0e760c340e981c10242201c18a844b09c9024e1d383a306d20f3c2a18231061e14ec046c33701290206029824300d600dc3ff821d06ae0f3c0e481a1010602040de808d0126142c40184d308b2075409483010a71023604181c902020804121808d045a08c42948543070a0e9c1de408d843a0f3c0468115077a0dc41b0839b09b20efc1a78393061e215a08ac36907460e9c29a8095061e0cdc296408d873208741c283bd074e0232080c21d079e14f4049852f013f00cc1dd409384020dd40a4408b8a320cec29a408180d6014c12180370ffe08741ab839901020fd403580370ffe0ba410e40818732090c10e83e9052e1f3c146859a80a701ac01b87ff043a0d5c1e781c900de068402981a90366071c28e854b0a6e14ac040854d03f6022c0ad8548810308cc2a5821d079e))) (q (q (ReplayFast.packedGroup 6 0x58c1898321034e1baa005c0010fca030c42c816304c60a3c132800b0dbe0c8437486ef0da600d425784b5032e0a7c3ba84270f0601ec1a082d9059d000e00087e5018621640b186fd00060994374813d0de1000e18983fb095e0342000c01d000218dc01e8003072a0be402e81ff000218e43148009868e0022001c0630005017602e8063007a013400e80010c6e18e4317803b00c1018e0568263007a0074000805d01f6018c0ff86390c6e18ec18984190389018e02e801d0002018c31e80790c59018e00e80010c6e017400081bf0c51017605b803d800200f4036805d007e018c189862f01e2108c03b403d807a01b600e80010c6d00f6000803d0c7101860008631040618ec13d81ee807b00044228061007a05ac313403d80c200044228149083600f4000876f0bb100f60a4841b00790186056806d00c1021624a84af021602cc0a0406186260a1c000806110da021424a861f05f21e4c13881ad0c750216189800110da12bc30f810b0f2618ea036c0010c6a00ec000861903f2125421c80fb05c60c4c143803b0002036c0aa80930fee043c2ef829f0152021417482c70586029c15784f10fe500760008635003a02740268063000201b40cb8157019a066c27781d480db02740008628803b0274000862900c60234000861f000201b420d842f089a0354021803b01f6000400e40d58086188a063c2e90a3d023604e80c70002186c07d808d0c4d031e1318001018e0c5c078842310021872063c18100d902760008639013a02b6000863480cf11cc13280230506019c022822102de06ac13582f1015a056a04ec317013a031c0aa808b0002000c01d8618818f00fc18b8199000203fc03d842301e218bc1aa80010246187a04ec001013a03ec0f4805c816f0134000861e813b000404e81ff011a176a04ec199013a00040468632813b07140ed84a4801f0c4c08e4007800e002c00780078626076409a8007086e169a04dc10303ad019e141826c80c7000431c4061800218c202ec0010bb900f60008142803b1f0430b40038c5e000600e8001009a1d5400186fc8003018402e80010d7600040318745051a116c01e8831081a1dd403b4063809a1bca000c067000207fc0268063021a1baa033c265016e0892031c74d0dfe00a40774061809a017401d86a5007600d414f805d05aa1aea006c72901f61b5a000c04d0002018404d8105081a1dd400287790e46078c3aa400583821df2000c05d0002003401d80050d59003638f8005800a00043a3805d00761b02000c05100ba0134006812901f6035401d872101ba0b5417180ef03f2000421c849510b61fc404e8112801b01340068063009a00ec00286e4801b05a400e800d00ba0b5442f829f081a00d40fc86b4801b003401d816901ba03ec0338742801b065c036841b085e113418b816902ba003406341298d4200ec36840d580ba1aac094803480c70174352401d8262007403180d4821b0f0c07d82e501de0b74000880c81ab183400e803f01a903be0fd882081a3042c37f405d81de017437e810d04ca0344413410d80ba03bc413840d021a1bba0ffc28d059507ee20681f98eea066440d411d868a1ea202ec1f9104e10343ba8487032607ec3ae805d03fe07dc3c981fb004a1d9408e876283ff07ec39641fd85061f4a0fdc1f90eee209a02ec2870f2e0a040fc80250e8201743a541f9809a04c6098860c83ef0d5436d40ab847e095405541f584ca0862008c169003a1f6c41480110ef5027e07d809f0fcd047607083af0239028e01c88750f160aac1c3830105e60bd42bf8583014609e42c041f1862a136a045c08b01e1027616881ff06ee027204fc2e3013d07be24a87a083db204424a41eb809a1bea0f4c04d0c3d05de18a817683cf0c7c3a24079832603ec03c87af0835079612a8804823712d43c1811a83c71f5411241078686041a098c1310449077e17e810a83b7108c03c41d98806106c40e407181d6061c038401f8046007a031c77700c5034e0cc84b280bb0994069806300ba10343ba83fb067a121a05bc199016d075e0cd84fc80ab008401f814b00a9075610c822483a70d4c40f400f801e1ef20e1c2a701c6070a043c2a7010d072e17e81728013064c004877e8383064c0e041c980d61da20e3c471097506063ec841a803f008400f86a682ef05dc2514131862e04c20bac313033205c409084dd00161eea086c7750332219443b40ef81ea16a2065c0cb0e6903560c0875c806f062c3ff8071006e03ba065c17501a9021e03f802d0196039425d842d021a021a0e1c3b7105a204a0e0c1950d2d05ce23c84ba811f0bf40474005832e0c5c0b4800507fa106c0e0406782e6019a08ac6730e5a133411240a1892a21ea004c115095e002405041c180021dba0dcc2630372133a0dfc263037201b20dec0dd05c621320dcc4230269064615c82c110e90566034806b081904ee0c880b6818306fc0dd8033827600cc0ac405b81821e1402d41b382420c5c0cc816d09b9068e1d8860c817706cc05d415b871e0a8203ac1a300e90406131847a80fb01f437140a381460ad207cc0f902020c240ad83dd0b4506d606d80e482ab02bc01f82fa81cb12ec24d819c8037006c0aa40cd8bba0ec43144005881e1134002405b81ca016a023c6c3105e17c2015c02b04ca011c066807f0242) (ReplayFast.packedGroup 6 0x15600085e0809f000434b40498002179a023c0010cfd0116000866a807f0004334403d8002194201cc0010cc900de00085b6806700042dd4031822e1e02015c0dd0fa9008e0008698803f000430a400f80021a52006c0010cb5001e000868c800b00043394003868a0362000c2250002001c0208003021202d4002800f001a1d6a002c01f001e00040038041000a0c4c0f386bb0ebe1d141a283af02e5007e007800700060b2c0ff8281003e18243d58744803f0004003801d80821aea007c00d0002001c020800500060b8c00e81550fce108c00f86bf062604d400782e909d5007e0028003003a027c1e18155001a00040038041050e007c16586c4803b000c00080070082042405a801c803f000c07d81750009007600180fb001a00040038041000a007400f802302ea1aca011c00110b2058c002826301a5007e2f785eb06260bf4131802f08060fec2508471038a09b415685f2803b000c171800701b6007416581ff050220ac300401d803a000c00281c90e99007600180db01f600340028001038a128424b844d0ff61e84301820d10b1003600080070316003405f400f8002001c02080050006055404f808b07861ada006c001000e000c084800986aa1f8c0c5882f018208ac01b4007801e001c1a8806f0012182400485cb001a0014001801d090a107422f840b0836007c35d803b00ce1d1200fc003001a001405780550449003e00680050006065c004800e803b00243a8400f801e1d7a003c00700121d6a007c2e7049202f2006c0090e4d001e0028007000500260018009000a03ec0cb810901350026000800910b2058c0cd800301f60b8c00283170332147c174872f038a1284252844d0846120a004c5fb0336000c1718005013e0f0c0cc80c70e5d00160118001000600240028109008200f400f803f00820a340ff882f014a0164006821d051a2164084873b0e9e1c643ab8767039e091c1d980a301761662006c039001a0ebc11280970e79003638d81af0e7d0026004803300050026018801d00121abc015803b0e4100160018109000200340028023008202d40074005801a00240018001000a007c390803b0d5d007e02080470d6a1af4143812505c606c435840058106003400181090002001400f803f816a181200fc001001a051c42c828d03fe20bc0528015003e0d0c0db875d00021f94048885902c6000c1718045007e0a3c132849d0e6d01163a7873b0e321d9c3d38247039e0aec2cb403f83e200e617c83950e95007e1468015052e0aec01a874a800b00340a3800900021c842fe8039050e1e9c13a8859002a0aec17c8725000a058c14b82650e620d0c0f8400d828e00242e980030212000400f803d0b8a17f414687e5002a0afc392800d0e52030c05486af05c61fec24a8499093e1dd4024843f107e01d4088403d8002010436080030002007c06d860d0eba20bc1718763063e039200fc003003e00ac018803382aa1d72018c00100821b02015c0030012000439482e302aa027c3f3808b0d5e0f0420d841f092e10f4015871d01be07440a282d102261cc439783ab04860ba41a883f280570a5418a873080470024396401f81ea000a00ec00301f6002408480010d7a01040064009803a00ec3aa80090006007c3a58023050603d43df401f801201440d1401d801200fc001812f0d81003e00186b502aa1d1a004c00905d206840cd80030326147c171875c801306840cd800900021f940d080030212216443081930a3a06a4124819f04a21b1c38d875901fa1d9a004c003046e184a002c2870299000e0048003000a182400080e7001e0894303802b0bd9003e00780010c1607342ff400f803a0004175860d0c0e065c132814902fa106c25e85ff107e003c07580f3108e183a00ec5fb0002002c00e860a800b00240018005003e00c4019801d80020894073803d008a1b0400e86b8808b0004112803d03060edc03881c301c6032c022874b050e041c0914045807a0074112403d80020894038873d02721cd2019c7230e5a0994189848d08a608940b8811480631d4c3b1872b04ca0004038873b0366089200fc001039a089400587230e3a1cb400ec2650365002e0e687d103160d5419780bf07060d7c1dc81d30066095a002c003034208940a581570336001428440098062002c00e86fd0006000400f803904ea0be400486d48063002c00e86fd00060a1c00fc6e30bee06e436a401b80be0892005c6fd003a0c4c000804100160a0414386a502021b8a005c01d0dfa000c165800100820c4c005826300360fec0e386a48017000418d804100160c4c37586e30dfe21b4042401d8df61bac00e80310daa1bf400080410fa21f8c00f86a501861b8c01f8283054e1bcc3e987c308e220ac3ba847d10da0b5c022833d00f500c611286fd003a063c267401d800617da00dc26306260bf41fd85f50d921a7c23881fc802f01041d780b50dcd002e36586f50df21a8c18983af068a072c05a86e08007013437e800303d6000401887e5009a0a3442c818d105e002c027814d072a00d417481910c420ca419582bb002e005400d81e1062203e437f400b80060134134800b00021bec417822504321b52005c26304ca1b7a001c00100060a3417c878b0636013403e4003809a0a3400181ff109e0d0c005801d102a1b5a00ec00110b2)) (q (ReplayFast.packedGroup 6 0x54c025805b03e601f41268189027606ea009c00900460ebc000803b008e00a400980e30009004e0048023075e000401d80470052015c00c800c80130024007835100de0042005c0fd0001002600481ff00210026004801d003d00260088001009a00ec015802900220a3400080b9009a0034002882102fe105422b884f002a0d0c0a381c10349000600380270002023402380110016007c009835501c200b4153804d0012015409f40138016007c008804d01c20a9c131803d00ca033417180df0369002e00880030fca030c06f800901c900060088007004e006c0098091011602f40268001062602ec005801e80270044028804d051a0084063803700ee01d404980d305c6036c000801f002e05fc00980d705d206f41da83ad081a0a8c159827b04ce13cc0968284804300440268021003e1f9400480c3033a1254035826310220162010c2a701c20094010814f010500960a780cc8037000c00f8011000e009c0128091011602dc014804d0176037400d40258006007c012807700ea209c20a840d0802046418b887702d21eb2012c011009a000c00f8025054e014a013c0070062009c0598035003e000c00080d4806b01740548011006a0a7c3cc4031804e00440288038804f010c14f8027003e00443f280c3009a000c1328031010601640f687f6804f009c0268010807b011401f803d05660282013c29f004e02743cc803c804f0a7c013805381e602ec0048836808700d4008402b812601d404f802b00ed005e03c823901a50046024804f0086007c008822300a61032008c00f0092013c021801f00be004409b8005002e105c0fb8823001901560b18189013220d2021c04f0063000c000800e80430c4c131802901e20acc148841708e201a418e826e803705a40ac4019812a0b9c43f401390be1e14168400b81ba049a004c2df002600240058355052e0684001801a8017013c0268049000a000c008801e8013002400980190042007c005803080730134053400b8026013c02f800500160134024403180b20344026801101b10086007801d8002013a00cc019010a01643c9828700ee015c00f80e700e2022c02281c3015d006601181a10f260d5c14080190037005c00f401981ce000403880bd0e76022409180d2802f0a0414380188027001c171800c8017047c244400985c2001a001c04f000620bc00580030316002405f4003802e089400980050336000c42c814b02ca055c2be4017832a0012009c00310b20122001c18d0006039c00980a30e3a02c405b40138006039c0c6804d00fa0894021844f0882012404680210296073c07a4003801a00140c6800302ce1ce2001c005031a057c03e4001844a0004001817b063600c417c878b01bd000600280130002042402a80468027000411282fd002609a4020831b010e005c060811b03bd005e08482e9003a040c13080f880270b8c043801c8003006c01c806100260edc18d800101f6027c06f81328003006c000803900c2004c1db80e70626060c0318091002e01ca031c01b0072018400981c3008d018601c801b0626026c049804104c602ec01e87b510e1004e000807d01ce01c406580b7014601d403f82a70242004c03140398036018401c80c900f9018604d8055808202d201cc3b706261e240b1803906460d0c0914039894e12ba00dc01b001a000402480cf0342000418d805500fa0ec401c4055847e12bc029c27b00bd00e607580c901be055c130857680370234073800c802f039c02a82830151000e140801a80030004001806100720104144878b05f209a402682cb00a600f405d8017012d0186001800105121e2c17c8875053e1f94061885902c60c4c030871d076e0204192406180020a2442c816300a2013407f800c800700043f280eb014a00e402e809b03ea00f2000c00300c2019c0008251013a1e6c05b400180ce098c001804d10b2058c0368001013605f4029406d80da0ac439c400180060b8c00080ab030a018a000c06100021f92033c06100061f9404880ed00cd01860268313000e01ec030809304ca031203dc04d000e07240064003809a0a3442c831b030e010416580df011a003403e82250006008a033c06100f601d4132817c80730a243c582f910ea0a7c3f280c310b2058c189803b01de00e4080810501d20b7c171829700da0d5c03341058e3a0b2c39f4101814a02dc0ee806c80731f94061885902c61e0425784b508961e0c3fb8043007103fe3c582f910ea0a7c02487e50f02030c25a87fd000d006e143801a81f703ec01e40fd81da1f9207dc0e70139006e00d804681f303dc2bd40f582da04aa079c09510f503be0f282c881c70d2c0bb4001800205e200cc00100310266000809881bf00041fc40d9800217a206ac0010d11034e000868081a3000433a40cd80021972065c0010bc5031e00085b88183000432740bd8002192a05dc0010c7d02de00086428167000434540af800219ea056c0010b7902a60008646814f00042f240a38002198204fc0010cc5027600086408137000432940938002195a048c0010c890236000864881170004326408580021a72041c0010cbd01f6000867880f7000433b407980021a1203bc0010d0501d6000866c80db0004338406780021a4a031c0010cdd0186000867c80bf0004343405d8002196202cc0010d35) (q (ReplayFast.packedGroup 2 0xec00480470046004400f80030082039c0078005001a0ebc1a582490016087412f8007020603dc2bc400b800201040028003001e002c1128049005e052c0474011809e00240118011009a003400981610009004e008828d000202e4009800f0076011c1318009004602b40198355002a116c112800702a2) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12507 : (runProg 6 (evenMask 217) (s12507,get4 s12507 0) p12507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s12507 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1401 27),Z3326,(R (R Z6844 u52 52) u116 116)⟩,⟨(R u13 (R u1 Z417 1) 13),Z1818,Z3645,(R Z7134 u71 71)⟩,⟨(R (R Z771 u71 71) u77 77),(R (R Z2590 u82 82) u116 116),(R (R Z4780 u8 8) u72 72),(R Z7486 u119 119)⟩,⟨Z1112,(R u121 Z2976 121),Z5395,Z1112⟩⟩,⟨⟨(R u1 Z38 1),Z1507,Z3388,(R Z6947 u82 82)⟩,⟨Z534,(R u46 Z2122 46),Z3752,Z7190⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2776 u38 38),(R (R Z4821 u8 8) u72 72),(R Z7650 u119 119)⟩,⟨Z1201,(R Z3100 u116 116),Z5750,Z1201⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1597 91),Z3491,(R (R Z7039 u71 71) u82 82)⟩,⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R u108 Z2266 108),Z3826,(R (R (R Z7288 u52 52) u116 116) u119 119)⟩,⟨(R u91 Z977 91),(R Z2830 u39 39),(R (R Z4847 u8 8) u72 72),(R (R (R Z7737 u52 52) u99 99) u116 116)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3211,(R (R (R Z6386 u52 52) u82 82) u116 116),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨Z247,Z1658,Z3578,(R (R Z7083 u71 71) u82 82)⟩,⟨(R u46 Z689 46),(R u46 Z2438 46),Z3875,(R Z7448 u111 111)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u121 Z2932 121),(R (R Z4887 u8 8) u72 72),(R (R Z7846 u111 111) u119 119)⟩,⟨(R u91 Z1379 91),Z3279,(R Z6731 u71 71),(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u91 Z1421 91),Z3352,(R (R (R Z6874 u52 52) u111 111) u116 116)⟩,⟨Z484,(R u104 Z1857 104),Z3666,(R (R Z7142 u71 71) u99 99)⟩,⟨Z777,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R Z4785 u8 8) u72 72),(R (R (R Z7527 u52 52) u82 82) u116 116)⟩,⟨Z1136,(R u57 (R u27 Z3003 27) 57),Z5458,Z1136⟩⟩,⟨⟨(R u1 Z42 1),Z1540,Z3432,(R (R Z6978 u52 52) u116 116)⟩,⟨Z565,(R Z2141 u44 44),Z3784,(R (R (R Z7211 u52 52) u82 82) u116 116)⟩,⟨Z898,Z2792,(R (R Z4826 u8 8) u72 72),(R (R Z7680 u111 111) u119 119)⟩,⟨Z1228,(R u121 Z3138 121),Z5869,Z1228⟩⟩,⟨⟨(R u1 Z103 1),Z1626,Z3512,(R (R (R Z7049 u52 52) u71 71) u116 116)⟩,⟨(R u13 Z674 13),(R u46 Z2345 46),Z3833,(R (R Z7402 u82 82) u99 99)⟩,⟨Z992,Z2868,(R (R Z4854 u8 8) u72 72),(R (R Z7763 u52 52) u116 116)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z3259 u119 119),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1712,Z3614,(R (R Z7092 u71 71) u82 82)⟩,⟨Z709,(R u108 (R u104 Z2478 104) 108),Z3884,(R (R Z7456 u99 99) u111 111)⟩,⟨(R u21 Z1098 21),(R u121 Z2939 121),(R (R Z4897 u8 8) u72 72),(R u21 Z1098 21)⟩,⟨(R u91 Z1385 91),Z3293,(R Z6745 u71 71),(R u91 Z1385 91)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u91 Z1425 91),Z3375,(R Z6881 u119 119)⟩,⟨Z497,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),Z3718,(R (R (R Z7165 u71 71) u111 111) u119 119)⟩,⟨Z800,(R (R Z2646 u99 99) u119 119),(R (R Z4797 u8 8) u72 72),(R (R Z7558 u82 82) u111 111)⟩,⟨Z1148,(R u121 (R u91 Z3029 91) 121),Z5536,Z1148⟩⟩,⟨⟨(R u65 Z62 65),(R u27 Z1560 27),Z3445,(R (R (R Z7005 u52 52) u99 99) u116 116)⟩,⟨(R Z588 u44 44),Z2188,Z3811,(R Z7246 u119 119)⟩,⟨Z936,(R (R Z2803 u102 102) u117 117),(R (R Z4835 u8 8) u72 72),(R Z7685 u119 119)⟩,⟨Z1236,Z3173,(R (R Z6014 u52 52) u116 116),Z1236⟩⟩,⟨⟨Z141,Z1646,Z3524,(R (R Z7068 u71 71) u82 82)⟩,⟨(R u13 Z679 13),(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3858,Z7424⟩,⟨Z1021,(R u104 Z2899 104),(R (R Z4858 u8 8) u72 72),(R (R (R (R Z7787 u52 52) u99 99) u111 111) u116 116)⟩,⟨Z1328,Z3265,(R (R Z6691 u52 52) u116 116),Z1328⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z1759 u97 97) u102 102),Z3632,(R (R Z7113 u71 71) u111 111)⟩,⟨(R (R Z722 u77 77) u110 110),(R u57 Z2490 57),Z4443,(R Z7460 u99 99)⟩,⟨(R u21 Z1102 21),Z2946,(R (R Z4901 u8 8) u72 72),(R u21 Z1102 21)⟩,⟨(R u91 Z1390 91),Z3306,(R Z6762 u119 119),(R u91 Z1390 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u13 Z1463 13),Z3382,(R (R Z6913 u52 52) u116 116)⟩,⟨(R u27 Z515 27),(R u57 Z2067 57),Z3745,(R (R (R Z7169 u52 52) u71 71) u116 116)⟩,⟨(R Z825 u72 72),(R u37 (R u21 Z2720 21) 37),(R (R Z4813 u8 8) u72 72),(R (R Z7564 u82 82) u119 119)⟩,⟨(R u21 Z1164 21),Z3052,Z5606,(R u21 Z1164 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1580 91),Z3469,(R (R (R Z7032 u52 52) u116 116) u119 119)⟩,⟨(R u108 Z606 108),(R u108 Z2261 108),Z3817,(R (R (R Z7261 u52 52) u99 99) u116 116)⟩,⟨(R u91 Z964 91),Z2813,(R (R Z4843 u8 8) u72 72),(R (R (R Z7723 u52 52) u111 111) u116 116)⟩,⟨Z1245,(R Z3207 u110 110),(R Z6131 u71 71),Z1245⟩⟩,⟨⟨(R Z164 u8 8),Z1653,Z3564,(R (R Z7073 u71 71) u99 99)⟩,⟨Z683,Z2392,Z3862,(R Z7435 u99 99)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z2907 u116 116) u119 119),(R (R Z4882 u8 8) u72 72),(R (R Z7796 u99 99) u119 119)⟩,⟨(R Z1355 u82 82),Z3271,Z6719,(R Z1355 u82 82)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z1773,Z3639,(R (R (R Z7124 u52 52) u71 71) u116 116)⟩,⟨Z731,Z2541,(R (R Z4749 u8 8) u72 72),(R Z7482 u111 111)⟩,⟨Z1107,(R u57 Z2954 57),Z5266,Z1107⟩,⟨(R u27 Z1396 27),Z3317,(R (R (R Z6802 u52 52) u82 82) u116 116),(R u27 Z1396 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1402 27),Z3327,Z6845⟩,⟨Z459,Z1822,Z3656,(R (R Z7135 u71 71) u119 119)⟩,⟨(R (R (R Z772 u71 71) u77 77) u111 111),(R (R Z2591 u82 82) u116 116),(R (R Z4781 u8 8) u72 72),(R (R (R Z7508 u52 52) u82 82) u116 116)⟩,⟨Z1113,(R u121 Z2977 121),Z5410,Z1113⟩⟩,⟨⟨(R u1 Z39 1),Z1526,Z3390,(R Z6949 u82 82)⟩,⟨(R u91 Z554 91),(R u46 Z2124 46),Z3756,(R Z7197 u111 111)⟩,⟨(R (R Z878 u82 82) u85 85),(R Z2777 u38 38),(R (R Z4823 u8 8) u72 72),(R (R (R Z7656 u52 52) u99 99) u116 116)⟩,⟨Z1206,Z3105,Z5751,Z1206⟩⟩,⟨⟨(R u1 Z91 1),Z1606,Z3496,(R Z7041 u71 71)⟩,⟨Z671,(R u108 Z2271 108),Z3828,(R Z7290 u119 119)⟩,⟨(R u91 Z980 91),Z2859,(R (R Z4848 u8 8) u72 72),(R (R Z7739 u99 99) u119 119)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3219,(R (R Z6478 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u37 (R u1 Z1666 1) 37),Z3579,(R (R Z7085 u71 71) u82 82)⟩,⟨(R u46 Z690 46),(R u46 Z2439 46),Z3880,(R (R Z7449 u52 52) u116 116)⟩,⟨Z1095,(R u121 Z2933 121),(R (R Z4891 u8 8) u72 72),(R (R (R Z7849 u52 52) u116 116) u119 119)⟩,⟨(R u91 Z1380 91),Z3281,(R Z6736 u71 71),(R u91 Z1380 91)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1422 91),Z3353,(R (R Z6878 u52 52) u116 116)⟩,⟨Z486,(R u108 Z1859 108),Z3668,(R (R (R Z7143 u71 71) u99 99) u119 119)⟩,⟨Z783,(R (R Z2642 u116 116) u119 119),(R (R Z4787 u8 8) u72 72),(R (R (R (R Z7535 u52 52) u82 82) u99 99) u116 116)⟩,⟨Z1137,(R u57 (R u27 Z3012 27) 57),Z5494,Z1137⟩⟩,⟨⟨(R u1 Z43 1),Z1542,Z3433,Z6979⟩,⟨Z566,(R u108 Z2145 108),Z3786,Z7228⟩,⟨Z904,Z2797,(R (R Z4827 u8 8) u72 72),(R (R Z7682 u52 52) u116 116)⟩,⟨Z1229,Z3158,Z5870,Z1229⟩⟩,⟨⟨(R u65 Z116 65),Z1628,Z3517,(R Z7050 u71 71)⟩,⟨(R u46 (R u13 Z675 13) 46),(R u46 Z2348 46),Z3835,(R (R Z7406 u82 82) u111 111)⟩,⟨Z1001,Z2874,(R (R Z4855 u8 8) u72 72),(R (R (R Z7764 u52 52) u116 116) u119 119)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z3262 u111 111) u119 119),(R (R (R Z6673 u52 52) u111 111) u116 116),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z1734 u38 38),Z3615,(R (R (R Z7093 u71 71) u82 82) u119 119)⟩,⟨Z711,(R u108 (R u104 Z2479 104) 108),(R (R Z4023 u8 8) u72 72),(R (R (R Z7457 u52 52) u99 99) u116 116)⟩,⟨(R u21 Z1099 21),(R u121 Z2941 121),(R (R Z4898 u8 8) u72 72),(R u21 Z1099 21)⟩,⟨(R u91 Z1387 91),Z3294,Z6754,(R u91 Z1387 91)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1428 91),Z3376,(R Z6883 u119 119)⟩,⟨Z498,(R u104 (R u103 Z2043 103) 104),Z3722,(R (R Z7166 u71 71) u111 111)⟩,⟨(R Z801 u8 8),(R u37 Z2703 37),(R (R Z4798 u8 8) u72 72),(R (R (R Z7561 u52 52) u82 82) u116 116)⟩,⟨(R u21 Z1151 21),(R u121 (R u91 Z3038 91) 121),Z5574,(R u21 Z1151 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1564 27),Z3446,(R Z7008 u99 99)⟩,⟨(R Z589 u44 44),(R Z2193 u44 44),Z3813,Z7254⟩,⟨(R u27 Z941 27),(R (R Z2804 u102 102) u117 117),(R (R Z4836 u8 8) u72 72),(R (R Z7693 u52 52) u116 116)⟩,⟨Z1238,(R u46 Z3174 46),(R (R Z6016 u52 52) u116 116),Z1238⟩⟩,⟨⟨Z161,Z1648,Z3525,(R Z7070 u71 71)⟩,⟨(R u46 (R u13 Z680 13) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3859,(R Z7425 u99 99)⟩,⟨Z1032,Z2900,(R (R Z4866 u8 8) u72 72),(R (R (R Z7791 u52 52) u99 99) u116 116)⟩,⟨Z1330,Z3266,(R (R (R Z6693 u52 52) u116 116) u119 119),Z1330⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z1760 u97 97) u102 102),Z3633,(R (R (R Z7114 u52 52) u71 71) u116 116)⟩,⟨Z724,(R u121 Z2516 121),Z4563,(R (R (R Z7479 u52 52) u111 111) u116 116)⟩,⟨(R u21 Z1103 21),(R u57 Z2949 57),(R (R Z4902 u8 8) u72 72),(R u21 Z1103 21)⟩,⟨(R u91 Z1393 91),Z3314,Z6763,(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z1494 u77 77) u85 85),Z3384,Z6934⟩,⟨(R u27 Z518 27),(R u57 Z2074 57),Z3746,(R (R Z7170 u71 71) u119 119)⟩,⟨(R Z827 u72 72),Z2753,(R (R Z4814 u8 8) u72 72),(R (R Z7566 u82 82) u119 119)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R Z3074 u52 52),Z5747,(R (R (R Z1197 u71 71) u85 85) u119 119)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1586 91),Z3470,(R (R Z7033 u52 52) u116 116)⟩,⟨(R u108 Z609 108),(R u108 Z2262 108),Z3818,(R (R (R Z7283 u52 52) u111 111) u116 116)⟩,⟨(R u91 Z967 91),Z2815,(R (R Z4844 u8 8) u72 72),(R (R Z7727 u52 52) u116 116)⟩,⟨(R Z1251 u72 72),(R Z3208 u110 110),(R (R (R Z6154 u52 52) u71 71) u116 116),(R Z1251 u72 72)⟩⟩,⟨⟨(R Z189 u72 72),Z1654,Z3566,(R (R (R Z7078 u52 52) u71 71) u116 116)⟩,⟨(R u46 Z684 46),(R (R Z2404 u39 39) u45 45),Z3864,(R Z7439 u111 111)⟩,⟨(R (R Z1041 u82 82) u116 116),(R u57 Z2916 57),(R (R Z4884 u8 8) u72 72),(R (R (R Z7843 u52 52) u111 111) u116 116)⟩,⟨(R Z1357 u82 82),Z3273,(R Z6722 u99 99),(R Z1357 u82 82)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z1787 u39 39),Z3641,(R (R Z7126 u71 71) u119 119)⟩,⟨Z733,Z2551,(R (R Z4750 u8 8) u72 72),(R (R Z7483 u52 52) u116 116)⟩,⟨Z1108,(R u57 Z2955 57),Z5292,Z1108⟩,⟨(R u27 Z1398 27),Z3321,(R (R Z6825 u52 52) u116 116),(R u27 Z1398 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u27 Z1403 27),Z3341,(R Z6846 u119 119)⟩,⟨Z475,(R (R Z1840 u40 40) u44 44),Z3661,(R Z7136 u71 71)⟩,⟨(R (R (R Z774 u71 71) u77 77) u111 111),(R (R Z2593 u82 82) u116 116),(R (R Z4782 u8 8) u72 72),(R Z7509 u82 82)⟩,⟨Z1114,(R u121 Z2979 121),Z5421,Z1114⟩⟩,⟨⟨(R u1 Z40 1),Z1538,Z3417,(R (R (R Z6955 u52 52) u82 82) u116 116)⟩,⟨(R u91 Z557 91),(R u46 Z2134 46),Z3757,(R (R Z7198 u52 52) u116 116)⟩,⟨Z887,(R Z2778 u38 38),(R (R Z4824 u8 8) u72 72),(R (R Z7658 u99 99) u119 119)⟩,⟨(R Z1224 u8 8),(R u57 Z3118 57),Z5752,(R Z1224 u8 8)⟩⟩,⟨⟨(R u1 Z92 1),Z1620,Z3508,(R Z7043 u71 71)⟩,⟨(R u13 Z672 13),(R u108 Z2274 108),Z3829,Z7291⟩,⟨(R u91 Z982 91),Z2861,(R (R Z4849 u8 8) u72 72),(R (R (R Z7759 u52 52) u111 111) u116 116)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3233,(R Z6487 u119 119),(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u37 (R u1 Z1672 1) 37),Z3604,(R (R (R Z7090 u71 71) u82 82) u111 111)⟩,⟨(R u46 Z691 46),Z2445,Z3881,(R Z7451 u119 119)⟩,⟨(R u21 Z1096 21),(R u121 Z2934 121),(R (R Z4892 u8 8) u72 72),(R (R (R Z7851 u52 52) u116 116) u119 119)⟩,⟨(R u91 Z1383 91),Z3282,(R (R Z6739 u71 71) u99 99),(R u91 Z1383 91)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u91 Z1423 91),Z3372,(R (R (R Z6879 u52 52) u116 116) u119 119)⟩,⟨Z491,(R u108 (R u104 Z1862 104) 108),Z3670,(R (R (R (R Z7163 u52 52) u71 71) u111 111) u116 116)⟩,⟨Z784,(R (R Z2644 u99 99) u116 116),(R (R Z4788 u8 8) u72 72),(R (R Z7536 u82 82) u99 99)⟩,⟨Z1141,(R u57 (R u27 Z3014 27) 57),Z5496,Z1141⟩⟩,⟨⟨(R u1 Z44 1),(R u27 Z1554 27),Z3441,(R Z6980 u119 119)⟩,⟨Z570,(R u108 Z2158 108),Z3787,(R Z7233 u111 111)⟩,⟨Z906,(R (R Z2800 u102 102) u117 117),(R (R Z4833 u8 8) u72 72),(R (R (R Z7683 u52 52) u116 116) u119 119)⟩,⟨Z1231,(R u46 Z3166 46),Z5871,Z1231⟩⟩,⟨⟨(R u65 Z117 65),Z1634,Z3519,(R (R Z7051 u71 71) u119 119)⟩,⟨(R u13 Z677 13),(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3839,(R (R (R Z7407 u52 52) u82 82) u116 116)⟩,⟨(R Z1011 u52 52),(R (R Z2882 u40 40) u52 52),(R (R Z4856 u8 8) u72 72),(R (R Z7765 u52 52) u116 116)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z3263 u111 111) u119 119),(R (R Z6689 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z1735 u38 38),Z3616,(R Z7108 u71 71)⟩,⟨Z714,(R u108 Z2480 108),(R (R Z4043 u8 8) u72 72),(R Z7458 u99 99)⟩,⟨(R u21 Z1100 21),(R u121 Z2942 121),(R (R Z4899 u8 8) u72 72),(R u21 Z1100 21)⟩,⟨(R u91 Z1388 91),Z3302,(R (R Z6760 u52 52) u116 116),(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1429 91),Z3378,(R (R (R Z6897 u52 52) u71 71) u116 116)⟩,⟨Z504,(R u104 Z2054 104),Z3742,(R (R (R Z7167 u52 52) u71 71) u116 116)⟩,⟨Z819,(R u37 (R u21 Z2710 21) 37),(R (R Z4803 u8 8) u72 72),(R (R (R (R Z7562 u52 52) u82 82) u116 116) u119 119)⟩,⟨(R u21 Z1152 21),(R u121 (R u91 Z3040 91) 121),Z5576,(R u21 Z1152 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u27 Z1566 27),Z3447,(R (R (R Z7027 u52 52) u111 111) u116 116)⟩,⟨Z602,(R (R Z2222 u99 99) u111 111),Z3814,(R Z7255 u119 119)⟩,⟨(R u27 Z945 27),Z2810,(R (R Z4837 u8 8) u72 72),(R (R (R Z7701 u52 52) u99 99) u116 116)⟩,⟨Z1240,(R u46 Z3175 46),(R (R Z6086 u52 52) u116 116),Z1240⟩⟩,⟨⟨(R Z162 u8 8),Z1651,Z3546,(R Z7071 u71 71)⟩,⟨(R u46 (R u13 Z681 13) 46),(R u46 (R Z2355 u38 38) 46),Z3860,(R (R Z7430 u52 52) u116 116)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u104 Z2901 104),(R (R Z4872 u8 8) u72 72),(R (R (R (R Z7792 u52 52) u99 99) u116 116) u119 119)⟩,⟨Z1331,Z3268,(R (R (R Z6694 u52 52) u116 116) u119 119),Z1331⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z1761 u97 97) u102 102),Z3635,(R Z7115 u71 71)⟩,⟨(R u13 Z726 13),(R u121 Z2523 121),(R (R Z4741 u8 8) u72 72),(R Z7480 u111 111)⟩,⟨(R u21 Z1104 21),(R u57 Z2950 57),(R (R Z4903 u8 8) u72 72),(R u21 Z1104 21)⟩,⟨Z1394,Z3315,(R Z6779 u82 82),Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1498 u77 77) u85 85),Z3385,(R Z6937 u99 99)⟩,⟨(R u27 Z522 27),(R u121 Z2093 121),Z3747,(R (R Z7172 u71 71) u119 119)⟩,⟨(R Z828 u72 72),Z2771,(R (R Z4815 u8 8) u72 72),(R (R Z7639 u52 52) u116 116)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R Z3076 u44 44) u52 52),Z5748,(R (R (R Z1198 u71 71) u85 85) u119 119)⟩⟩,⟨⟨Z88,(R u91 Z1590 91),Z3472,(R Z7034 u119 119)⟩,⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R u108 Z2263 108),Z3820,(R (R Z7285 u111 111) u119 119)⟩,⟨(R u91 Z970 91),Z2819,(R (R Z4845 u8 8) u72 72),(R (R (R Z7728 u52 52) u116 116) u119 119)⟩,⟨(R Z1252 u72 72),(R Z3209 u110 110),(R (R (R Z6156 u52 52) u71 71) u116 116),(R Z1252 u72 72)⟩⟩,⟨⟨(R Z192 u72 72),Z1655,Z3572,(R Z7079 u71 71)⟩,⟨(R u46 Z686 46),(R (R Z2406 u39 39) u45 45),Z3866,(R Z7442 u119 119)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u57 Z2929 57),(R (R Z4885 u8 8) u72 72),(R (R (R (R Z7844 u52 52) u111 111) u116 116) u119 119)⟩,⟨(R u27 Z1377 27),Z3275,(R (R Z6727 u52 52) u116 116),(R u27 Z1377 27)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1788 u39 39),Z3642,(R (R Z7128 u71 71) u99 99)⟩,⟨(R u13 Z738 13),Z2560,(R (R Z4770 u8 8) u72 72),(R (R (R Z7484 u52 52) u116 116) u119 119)⟩,⟨Z1110,(R u121 Z2973 121),Z5313,Z1110⟩,⟨(R u27 Z1399 27),Z3322,(R Z6827 u119 119),(R u27 Z1399 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1404 27),Z3351,(R (R (R Z6852 u52 52) u99 99) u116 116)⟩,⟨Z481,(R u108 (R u104 Z1855 104) 108),Z3663,(R (R (R (R Z7141 u52 52) u71 71) u99 99) u116 116)⟩,⟨(R (R (R Z776 u71 71) u77 77) u111 111),(R Z2616 u52 52),(R (R Z4783 u8 8) u72 72),(R (R (R Z7518 u52 52) u82 82) u116 116)⟩,⟨Z1135,(R u121 Z2980 121),Z5425,Z1135⟩⟩,⟨⟨(R u1 Z41 1),Z1539,Z3425,(R Z6973 u99 99)⟩,⟨(R u91 Z558 91),(R u46 Z2135 46),Z3763,(R Z7205 u82 82)⟩,⟨Z896,(R Z2779 u38 38),(R (R Z4825 u8 8) u72 72),(R (R (R Z7678 u52 52) u111 111) u116 116)⟩,⟨(R Z1225 u8 8),(R u121 Z3132 121),Z5796,(R Z1225 u8 8)⟩⟩,⟨⟨(R u1 Z101 1),Z1622,Z3510,(R (R Z7044 u71 71) u99 99)⟩,⟨(R u13 Z673 13),(R u108 Z2275 108),Z3830,(R Z7292 u119 119)⟩,⟨Z989,Z2863,(R (R Z4852 u8 8) u72 72),(R (R Z7761 u111 111) u119 119)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3234,(R (R Z6554 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u37 (R u1 Z1678 1) 37),Z3613,(R (R (R (R Z7091 u52 52) u71 71) u82 82) u116 116)⟩,⟨Z708,(R u46 Z2451 46),Z3883,Z7452⟩,⟨(R u21 Z1097 21),(R u121 Z2938 121),(R (R Z4896 u8 8) u72 72),(R Z7852 u119 119)⟩,⟨(R u91 Z1384 91),Z3291,(R (R (R Z6744 u52 52) u71 71) u116 116),(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1424 91),Z3373,(R (R Z6880 u52 52) u116 116)⟩,⟨Z496,(R u37 Z1883 37),Z3708,(R (R Z7164 u71 71) u111 111)⟩,⟨(R Z799 u8 8),(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R Z4795 u8 8) u72 72),(R (R (R (R Z7557 u52 52) u82 82) u111 111) u116 116)⟩,⟨(R (R Z1144 u82 82) u85 85),(R u57 (R u27 Z3015 27) 57),Z5498,(R (R Z1144 u82 82) u85 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u27 Z1558 27),Z3443,(R (R Z6997 u52 52) u116 116)⟩,⟨Z576,Z2170,Z3810,(R Z7236 u119 119)⟩,⟨Z908,(R (R Z2802 u102 102) u117 117),(R (R Z4834 u8 8) u72 72),(R (R Z7684 u52 52) u116 116)⟩,⟨Z1234,(R u46 Z3172 46),Z5872,Z1234⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z1642,Z3521,(R Z7052 u71 71)⟩,⟨(R u46 (R u13 Z678 13) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3854,(R Z7408 u82 82)⟩,⟨(R Z1014 u52 52),(R (R Z2884 u40 40) u52 52),(R (R Z4857 u8 8) u72 72),(R Z7766 u119 119)⟩,⟨Z1324,Z3264,(R (R Z6690 u52 52) u116 116),Z1324⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z1737 u38 38),Z3620,(R (R Z7109 u71 71) u99 99)⟩,⟨(R (R Z720 u77 77) u110 110),(R u104 Z2481 104),Z4259,(R (R Z7459 u99 99) u119 119)⟩,⟨(R u21 Z1101 21),(R u121 Z2943 121),(R (R Z4900 u8 8) u72 72),(R u21 Z1101 21)⟩,⟨(R u91 Z1389 91),Z3303,Z6761,(R u91 Z1389 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R u13 Z1455 13) 21),Z3380,(R Z6903 u82 82)⟩,⟨Z509,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3743,(R (R (R (R Z7168 u52 52) u71 71) u116 116) u119 119)⟩,⟨(R Z824 u72 72),(R u37 (R u21 Z2716 21) 37),(R (R Z4807 u8 8) u72 72),(R (R (R Z7563 u52 52) u82 82) u116 116)⟩,⟨Z1158,(R u121 (R u91 Z3041 91) 121),Z5601,Z1158⟩⟩,⟨⟨(R u65 Z66 65),(R u27 Z1570 27),Z3449,(R (R Z7031 u52 52) u116 116)⟩,⟨(R u108 Z604 108),(R u108 Z2258 108),Z3816,Z7256⟩,⟨(R u27 Z954 27),Z2811,(R (R Z4838 u8 8) u72 72),(R (R Z7703 u99 99) u119 119)⟩,⟨Z1242,(R u46 Z3178 46),(R Z6129 u71 71),Z1242⟩⟩,⟨⟨(R Z163 u8 8),Z1652,Z3550,(R Z7072 u71 71)⟩,⟨Z682,Z2389,Z3861,(R Z7432 u119 119)⟩,⟨(R (R Z1038 u82 82) u116 116),(R u104 Z2905 104),(R (R Z4874 u8 8) u72 72),(R (R Z7794 u99 99) u119 119)⟩,⟨(R Z1354 u82 82),Z3269,(R (R Z6698 u52 52) u116 116),(R Z1354 u82 82)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z1763 u97 97) u102 102),Z3637,(R Z7118 u71 71)⟩,⟨(R u13 Z728 13),(R u121 Z2529 121),(R (R Z4747 u8 8) u72 72),(R (R Z7481 u111 111) u119 119)⟩,⟨(R u21 Z1105 21),(R u57 Z2952 57),Z5082,(R u21 Z1105 21)⟩,⟨(R u27 Z1395 27),Z3316,(R (R Z6789 u52 52) u116 116),(R u27 Z1395 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1501,Z3386,(R (R Z6942 u52 52) u116 116)⟩,⟨(R u27 Z531 27),Z2117,Z3749,(R Z7188 u82 82)⟩,⟨(R Z829 u72 72),(R Z2774 u38 38),(R (R Z4819 u8 8) u72 72),(R (R Z7648 u52 52) u116 116)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R u108 Z3097 108),Z5749,(R (R (R Z1200 u71 71) u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z89 1),(R u91 Z1596 91),Z3475,(R Z7038 u71 71)⟩,⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R u108 Z2265 108),Z3823,(R (R Z7287 u52 52) u116 116)⟩,⟨(R u91 Z971 91),Z2824,(R (R Z4846 u8 8) u72 72),(R (R Z7729 u52 52) u116 116)⟩,⟨(R Z1253 u72 72),(R Z3210 u110 110),(R (R Z6218 u52 52) u116 116),(R Z1253 u72 72)⟩⟩,⟨⟨(R Z193 u72 72),Z1656,Z3575,(R (R Z7080 u71 71) u119 119)⟩,⟨(R u46 Z687 46),Z2435,Z3868,(R Z7444 u99 99)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u121 Z2931 121),(R (R Z4886 u8 8) u72 72),(R (R (R Z7845 u52 52) u111 111) u116 116)⟩,⟨(R u91 Z1378 91),Z3277,Z6730,(R u91 Z1378 91)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R Z1791 u39 39),Z3644,(R (R (R Z7133 u52 52) u71 71) u116 116)⟩,⟨(R u13 Z739 13),(R (R Z2589 u82 82) u116 116),(R (R Z4773 u8 8) u72 72),(R (R Z7485 u52 52) u116 116)⟩,⟨Z1111,(R u121 Z2975 121),Z5380,Z1111⟩,⟨(R u27 Z1400 27),Z3325,(R (R Z6835 u52 52) u116 116),(R u27 Z1400 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12507 ok12507)
