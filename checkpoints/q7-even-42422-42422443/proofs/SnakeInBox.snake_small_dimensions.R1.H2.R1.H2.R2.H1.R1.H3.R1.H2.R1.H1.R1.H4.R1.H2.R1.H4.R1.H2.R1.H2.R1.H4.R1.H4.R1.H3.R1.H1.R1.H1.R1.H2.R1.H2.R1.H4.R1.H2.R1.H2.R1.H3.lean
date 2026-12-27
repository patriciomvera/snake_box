import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s27580 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 95667176431662) (lf 1138823) (lf 1138823)) (node (lf 3557105701) (lf 1026906485001322524) (lf 3557105701) (lf 3557105701)) (node (lf 12953559217) (lf 8781370829800298774536) (lf 12953559217) (lf 12953559217)) (node (lf 16980418733) (lf 8781541988576371720240) (lf 16980418733) (lf 16980418733))) (node (node (lf 87420906365063) (lf 878300894926897196) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055082509) (lf 806222407751811080) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 6936714439023520940044) (lf 1794243) (lf 1794243)) (lf 974951)) (node (node (lf 14429659287) (lf 1135033563021803622) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 846775146168942612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 7674728318260832927758) (lf 14832803989) (lf 14832803989)) (lf 3178761)) (node (node (lf 103914386186381) (lf 109960827240520) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 990899682174271556) (lf 68723570860077) (lf 68723570860077)) (node (lf 119861130412190) (lf 8117450182627737239578) (lf 119861130412190) (lf 119861130412190)) (lf 3260747))) (node (node (node (lf 303117) (lf 9664815216) (lf 303117) (lf 303117)) (node (lf 6912548903) (lf 954849990474891294) (lf 6912548903) (lf 6912548903)) (node (lf 954875284611965122) (lf 7674692286165279014920) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 140203773452463) (lf 8781587035567761784900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773263) (lf 878304193998700596) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449485359) (lf 1112503466297262088) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7305793435686459179020) (lf 5436465223) (lf 5436465223)) (lf 17114816747)) (node (node (lf 10805780629) (lf 810733704497758236) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 891811142845382682) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 6493974571253223391252) (lf 14430134471) (lf 14430134471)) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 9297870665461944008728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138605) (lf 5460866824533992112136) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 7674638256163890004000) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 107212585238552) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 7084387488397454164012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453701) (lf 6936615359831718608908) (lf 44535120453701) (lf 44535120453701)) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 107214866874426) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 806241099718197260) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 7305577264003856629774) (lf 62128917192777) (lf 62128917192777)) (lf 2072821)) (node (node (lf 6862900449933387776138) (lf 837761899331797032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 846775147242684452) (lf 3825639449) (lf 3825639449)) (node (lf 1810651) (lf 8781442893991406600212) (lf 1810651) (lf 1810651)) (lf 3326241)) (node (node (lf 87421577519247) (lf 83570937692184) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 6936615357632695353352) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 8781587015776552484896) (lf 16443547813) (lf 16443547813)) (lf 3539313))) (node (node (node (lf 1155085) (lf 107212853477404) (lf 1155085) (lf 1155085)) (node (lf 3959808045) (lf 837768493180338228) (lf 3959808045) (lf 3959808045)) (node (lf 1712329) (lf 5903651734897633214476) (lf 1712329) (lf 1712329)) (lf 8121131093)) (node (node (lf 99516071190675) (lf 1135017070347386952) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390276241) (lf 806234502782550030) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 6493992582353198022670) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089199)) (node (node (lf 18143888187405) (lf 95667176079406) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 936847140595564592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 7231844337501482516506) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3522875)) (node (node (lf 106113677910173) (lf 783712105122873372) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 5903651732698609958920) (lf 17114325167) (lf 17114325167)) (node (lf 15436906696) (lf 8117459195324550135844) (lf 15436906696) (lf 15436906696)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 107214867136570) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 1144000075715772444) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953526433) (lf 7305649318299359805448) (lf 12953526433) (lf 12953526433)) (node (lf 138554170441900) (lf 7674728343549600366652) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 6420178585566483398790) (lf 954870334929666092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 806232303356608520) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925259) (lf 8117306059743079727116) (lf 1925259) (lf 1925259)) (lf 2023639)) (node (node (lf 1253401) (lf 139651063988336) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 891811142442729492) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 8117459183229922230286) (lf 134705007206597) (lf 134705007206597)) (lf 3260685)) (node (node (lf 103914654638229) (lf 9664659552) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 1112519962998456388) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144034166482518174) (lf 8117504225823265783834) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3244369))) (node (node (node (lf 565285) (lf 138548129915004) (lf 565285) (lf 565285)) (node (lf 11342766215) (lf 7084324435803647606824) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 8117450172732132589576) (lf 1630279) (lf 1630279)) (node (lf 1144045712428351662) (lf 8781641079862801956934) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 97316510998665) (lf 107214464090164) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524477583) (lf 1071955126732570632) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 7674737324360576057356) (lf 5302181903) (lf 5302181903)) (lf 16846119099)) (node (node (lf 101715631349897) (lf 85771571429404) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 1071941381091909658) (lf 2023609) (lf 2023609)) (node (lf 14430150857) (lf 8117288049742616723476) (lf 14430150857) (lf 14430150857)) (lf 3162395)) (node (node (lf 18144022454287) (lf 774702705234247704) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 6493884492663606050824) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876195) (lf 7305757417884556427296) (lf 1876195) (lf 1876195)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 878294296783290396) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 7379562415175108132908) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8117206980551277395980) (lf 13490512069) (lf 13490512069)) (lf 2007251)) (node (node (lf 10403094675) (lf 954870336271843392) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 1112496869495832588) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 6493947546356924235790) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2072765)) (node (node (lf 8043618172539877081226) (lf 1134999474738790440) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 936847139790258212) (lf 3825541145) (lf 3825541145)) (node (lf 1794259) (lf 8781496937186935144468) (lf 1794259) (lf 1794259)) (lf 3195179)) (node (node (lf 10671546511) (lf 711654511084814364) (lf 10671546511) (lf 10671546511)) (node (lf 8523341883) (lf 8117206978352254140424) (lf 8523341883) (lf 8523341883)) (node (lf 16040911075) (lf 7674638258362913259556) (lf 16040911075) (lf 16040911075)) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 107212853608476) (lf 112711552868493) (lf 112711552868493)) (node (lf 163834346455084) (lf 9298059832039456702516) (lf 163834346455084) (lf 163834346455084)) (node (lf 745551) (lf 7231817308207136849932) (lf 745551) (lf 745551)) (lf 7852564565)) (node (node (lf 117110136348821) (lf 116561319690324) (lf 117110136348821) (lf 117110136348821)) (node (lf 797232803100295312) (lf 1112496869630050318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308438262509879364) (lf 8117306060842591354894) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114718399)) (node (node (lf 51129505521677) (lf 900818891184865332) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 1112519961656279088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 7305649328194964455450) (lf 139103053717661) (lf 139103053717661)) (lf 3350935)) (node (node (lf 106113677893785) (lf 7379535384781250838556) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238779568176) (lf 7231817306008113594376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15436677288) (lf 8781641061171104284708) (lf 15436677288) (lf 15436677288)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 109964250185800) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 7379472335485979164702) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 6936768480020026228744) (lf 1630403) (lf 1630403)) (node (lf 138553767592108) (lf 8117459208518689669180) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7600842271574514024582) (lf 878300895061114926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686285) (lf 806241099449761800) (lf 11879686285) (lf 11879686285)) (node (lf 1712333) (lf 7305703363693911605260) (lf 1712333) (lf 1712333)) (lf 2056315)) (node (node (lf 88520954929301) (lf 837753103238774808) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759956) (lf 1071938082557026324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 5903651739295679725588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 121508719763613) (lf 6641530511643681980440) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899919622172) (lf 1071965574978715718) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 193520556703776) (lf 7231862355198526914592) (lf 193520556703776) (lf 193520556703776)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 6862972516317008347180) (lf 11745419399) (lf 11745419399)) (node (lf 1468229559387799623) (lf 8781541966586139164680) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1657386792661942320)) (node (node (lf 114910844559501) (lf 107214464286772) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403519221903) (lf 806225706555179020) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448463) (lf 8781587004781436207116) (lf 14027448463) (lf 14027448463)) (lf 1711436586065756220)) (node (node (lf 6789122479188201341064) (lf 1144000076923781148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564839) (lf 1112492472791433248) (lf 1564839) (lf 1564839)) (node (lf 14363033800) (lf 7674584206371291693076) (lf 14363033800) (lf 14363033800)) (lf 3326235)) (node (node (lf 88521357615247) (lf 6862999526919656341528) (lf 88521357615247) (lf 88521357615247)) (node (lf 7084401006900703232156) (lf 7674476113383164837896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789605) (lf 7305793446681575456800) (lf 15369789605) (lf 15369789605)) (lf 3424615))) (node (node (node (lf 756688309946753158) (lf 878300893853155356) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121808009) (lf 7084360467899201519662) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 6051198665889813790732) (lf 13490512009) (lf 13490512009)) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 107215269593152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 990890333708189708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912791199888) (lf 6051252710184853962766) (lf 114912791199888) (lf 114912791199888)) (lf 16980353213)) (node (node (lf 33537319477275) (lf 864785696119324716) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1071946878650048548) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 8781532965983954173972) (lf 16846119067) (lf 16846119067)) (lf 3457327)) (node (node (lf 53328528793625) (lf 9297915703657241051164) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 6051198663690790535176) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 7305757420083579682852) (lf 16040911015) (lf 16040911015)) (lf 3506553))) (node (node (node (lf 918828891648401546) (lf 1144021518205829148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 954865383637680186) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 8781343810401557757964) (lf 1679555) (lf 1679555)) (lf 16980549845)) (node (node (lf 954862087519248530) (lf 125357412614240) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 483379) (lf 1112503466699915278) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 7305703364793423233038) (lf 14832804051) (lf 14832804051)) (lf 17047716032)) (node (node (lf 51131384569877) (lf 954865385248292922) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 936852088599216188) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763637916) (lf 7305703371390492999706) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522881)) (node (node (lf 864779649745649808) (lf 9371783744745506291740) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11806208974138999439392) (lf 8781343808202534502408) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1958123) (lf 8117414165925346115632) (lf 1958123) (lf 1958123)) (lf 107212585435160)))) (node (node (node (node (lf 172041) (lf 9664815200) (lf 172041) (lf 172041)) (node (lf 1026919682362613922) (lf 6862999530218191224862) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55531042054213) (lf 8117360100739585015816) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574767) (lf 7674737355146901635140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059469) (lf 95666840666158) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992653) (lf 1112496869227397128) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 7231970430594467725324) (lf 13758931085) (lf 13758931085)) (lf 17114833147)) (node (node (lf 10805780631) (lf 711654512695427100) (lf 10805780631) (lf 10805780631)) (node (lf 466983) (lf 846775146571595802) (lf 466983) (lf 466983)) (node (lf 14430134471) (lf 7674539170375017906196) (lf 14430134471) (lf 14430134471)) (lf 3326223)) (node (node (lf 121508719730829) (lf 7084261376612771282968) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1112519963803762768) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772459235) (lf 8781388857392947822624) (lf 15772459235) (lf 15772459235)) (lf 3178845))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 5460875833932270125068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958563)) (node (node (lf 114910844690577) (lf 954870335869190202) (lf 114910844690577) (lf 114910844690577)) (node (lf 1071961176731410598) (lf 806232303625043980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1958095) (lf 6051198666989325418510) (lf 1958095) (lf 1958095)) (lf 16980599005)) (node (node (lf 1270064574955225115) (lf 837756401773658142) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2023575) (lf 936847139521822752) (lf 2023575) (lf 2023575)) (node (lf 14362935448) (lf 7231916391796985692180) (lf 14362935448) (lf 14362935448)) (lf 3522847)) (node (node (lf 10805829783) (lf 864774697781821464) (lf 10805829783) (lf 10805829783)) (node (lf 9298010295745849426076) (lf 5682236760618164142088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443547845) (lf 7674737335355692335136) (lf 16443547845) (lf 16443547845)) (lf 3342703))) (node (node (node (lf 900812294652559497) (lf 900827138327379996) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416589993) (lf 8412580084404233699374) (lf 12416589993) (lf 12416589993)) (node (lf 114912455598217) (lf 7305577262904345001996) (lf 114912455598217) (lf 114912455598217)) (lf 9224480056518695862450)) (node (node (lf 46732801155093) (lf 1026930679290298440) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 1112519959240359948) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 7305631307199385174030) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640382)) (node (node (lf 51129237069845) (lf 1135001673762045996) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 882803945067020336) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 8781587009179482718228) (lf 53332555767837) (lf 53332555767837)) (lf 3391797)) (node (node (lf 53330676293657) (lf 774704905868115996) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 7305577260705321746440) (lf 12819325103) (lf 12819325103)) (node (lf 15504023753) (lf 7674728330355460833316) (lf 15504023753) (lf 15504023753)) (lf 3375485))) (node (node (node (lf 148437157003279) (lf 107212987826206) (lf 148437157003279) (lf 148437157003279)) (node (lf 4094009381) (lf 109959216627784) (lf 4094009381) (lf 4094009381)) (node (lf 1695939) (lf 7674566187574735667212) (lf 1695939) (lf 1695939)) (lf 16443416757)) (node (node (lf 5838725143) (lf 125357412778084) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 806229005626982420) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 7231970431693979353102) (lf 121510330785941) (lf 121510330785941)) (lf 3318163)) (node (node (lf 121506840682651) (lf 105562780729408) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504365) (lf 891820490371940420) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114554527) (lf 7674692296060883664922) (lf 17114554527) (lf 17114554527)) (lf 3211591)) (node (node (lf 15235063971) (lf 954848890963263516) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 7231844327605877866504) (lf 12953575585) (lf 12953575585)) (node (lf 16846282987) (lf 8117450194722365145136) (lf 16846282987) (lf 16846282987)) (lf 107212988088350))))) (node (node (node (node (node (lf 1204359) (lf 107214061830190) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1035913684256079900) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559201) (lf 6493992579054663139336) (lf 12953559201) (lf 12953559201)) (node (lf 15369609389) (lf 8117504237917893689392) (lf 15369609389) (lf 15369609389))) (node (node (lf 96216999387271) (lf 878304193461829676) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538393350157) (lf 806225706286743560) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315)) (lf 974935)) (node (node (lf 14429642899) (lf 1144040762276560998) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 1112492471986126868) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 8117450176030667472910) (lf 16443416773) (lf 16443416773)) (lf 3227913)) (node (node (lf 121506572230797) (lf 109960827371592) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1112510067393658948) (lf 68723570860061) (lf 68723570860061)) (node (lf 139652608213150) (lf 8781532969282489057306) (lf 139652608213150) (lf 139652608213150)) (lf 3342667))) (node (node (node (lf 565261) (lf 13087408240) (lf 565261) (lf 565261)) (node (lf 6912598055) (lf 86868935573534) (lf 6912598055) (lf 6912598055)) (node (lf 1026932878649893058) (lf 8117414143935113560072) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1144045712696983758) (lf 8781641078763290329156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817679) (lf 878307492533633076) (lf 114909770817679) (lf 114909770817679)) (node (lf 61026184060943) (lf 990890333439754248) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 7674728317161321299980) (lf 7449747535) (lf 7449747535)) (lf 17114816731)) (node (node (lf 101715094446217) (lf 837755302262030364) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 1112497969947000858) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 7231844334202947633172) (lf 14430134423) (lf 14430134423)) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 756688306724732952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138589) (lf 5682227753418909384712) (lf 106115557138589) (lf 106115557138589)) (node (lf 1603345245797105732) (lf 8117360113933724549152) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375457))) (node (node (node (lf 1188989886728962057) (lf 1135014318682636312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 10920724719606218129416) (lf 7379535393577343860780) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 40136939708425) (lf 7231763265011608305676) (lf 40136939708425) (lf 40136939708425)) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252850312) (lf 107214866939962) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695688749) (lf 846775145632071692) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513262256791076936) (lf 7674512145478718750734) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549853)) (node (node (lf 8043492070650799079562) (lf 864783497096069160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 882803944261713956) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 7231970434992514236436) (lf 14832853203) (lf 14832853203)) (lf 3424553)) (node (node (lf 105014032031887) (lf 6346391615862070296604) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 7231763262812585050120) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 8781641058972081029152) (lf 15369543845) (lf 15369543845)) (lf 3391859))) (node (node (node (lf 147337511141389) (lf 1026927927893983260) (lf 147337511141389) (lf 147337511141389)) (node (lf 7181033517) (lf 864790090944610356) (lf 7181033517) (lf 7181033517)) (node (lf 14027399305) (lf 6051225687487578062860) (lf 14027399305) (lf 14027399305)) (lf 8121131061)) (node (node (lf 99516339658901) (lf 1144024269602144328) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766673) (lf 806241099852414990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 6936714440123032567822) (lf 1744981) (lf 1744981)) (lf 17114718399)) (node (node (lf 33537319477269) (lf 95667176210478) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393243) (lf 1112503468981616688) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 7674566195271317061658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178813)) (node (node (lf 106113677910169) (lf 6862999529118679597084) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 6051225685288554807304) (lf 17114325151) (lf 17114325151)) (node (lf 15436906664) (lf 8781541981979301953572) (lf 15436906664) (lf 15436906664)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 105562781081664) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 7822176178857304195102) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953460897) (lf 7674584199774221926408) (lf 12953460897) (lf 12953460897)) (node (lf 128658162942124) (lf 8117450201319434911804) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 7600770206283894702214) (lf 1026927928967725100) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686309) (lf 1112477078017802248) (lf 11879686309) (lf 11879686309)) (node (lf 8634058124478226382986) (lf 8781388846397831544844) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 206716307161204)) (node (node (lf 18143619751945) (lf 138551552344184) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460773) (lf 936847138716516372) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 8781541969884674048014) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 121506840682645) (lf 138548129792096) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810925) (lf 936857586157355078) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8781587012478017601562) (lf 53332555735073) (lf 53332555735073)) (lf 3293521))) (node (node (node (lf 9597689991) (lf 138551552508028) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 7822257249148155150376) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 8781532959386884407304) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 8781641085360360095824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697043081) (lf 1026927929504596020) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403519221927) (lf 1112519958971924488) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 8117459182130410602508) (lf 7449731087) (lf 7449731087)) (lf 9372081034554964132026)) (node (node (lf 10805780617) (lf 85771571560476) (lf 10805780617) (lf 10805780617)) (node (lf 1564851) (lf 806234503990509600) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 8781370836397368541204) (lf 14430150809) (lf 14430150809)) (lf 3195163)) (node (node (lf 10551681742394114621454) (lf 9297933715856727310360) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 139100905971885) (lf 6936606350433440595976) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 7674692299359418548256) (lf 15369789637) (lf 15369789637)) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 783712106397941788) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653543) (lf 864785692898099244) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8781289767206029213708) (lf 13490512069) (lf 13490512069)) (lf 2007219)) (node (node (lf 14161191059) (lf 107215269396544) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 891811141905858572) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912791199944) (lf 7231817309306648477710) (lf 114912791199944) (lf 114912791199944)) (lf 16980353213)) (node (node (lf 1286173) (lf 783720902826508332) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 1112503468176310308) (lf 8120639529) (lf 8120639529)) (node (lf 2056411) (lf 7305793440084505690132) (lf 2056411) (lf 2056411)) (lf 3260715)) (node (node (lf 12819095695) (lf 6862945485923151052828) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 8781289765007005958152) (lf 4228243487) (lf 4228243487)) (node (lf 15504007367) (lf 8117360116132747804708) (lf 15504007367) (lf 15504007367)) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 85771236081692) (lf 112711552966797) (lf 112711552966797)) (node (lf 1342130966965370924) (lf 98964100350004) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876635) (lf 7305604284502109274124) (lf 876635) (lf 876635)) (lf 7852564533)) (node (node (lf 810733705035423890) (lf 116561319755860) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 864788446912512144) (lf 891811142040076302) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308438262509879316) (lf 8781388847497343172622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114833089)) (node (node (lf 51131384602653) (lf 98965710962740) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450842) (lf 882808893070671932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703500) (lf 7674584209669826576410) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3375425)) (node (node (lf 106113677893777) (lf 837755299040804892) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238779568160) (lf 7305604282303086018568) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15302459560) (lf 7231970450385677025328) (lf 15302459560) (lf 15302459560)) (lf 3473791)))) (node (node (node (node (lf 1597603) (lf 116557897359444) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 774706003769131038) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 7231916385199915925512) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 8781541995173441486908) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 878307492130979886) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915460010125) (lf 1112485874110955528) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 7674638245168773726220) (lf 14027432077) (lf 14027432077)) (lf 8523849851)) (node (node (lf 84122774184073) (lf 954846693550620696) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 1071955127537877012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 6493947549655459119124) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 103914386137229) (lf 702645111196188696) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 990906279244038224) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401323032608) (lf 7305649331493499338784) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 7084333445201925619756) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520135) (lf 8117504215927661133832) (lf 127007083520135) (lf 127007083520135)) (lf 1657386792661942320)) (node (node (lf 97317584773257) (lf 1135014320561684532) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403384938639) (lf 1112470481216372748) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695943) (lf 8781641047976964751372) (lf 1695943) (lf 1695943)) (lf 14020088513050675216444)) (node (node (lf 1269787) (lf 756691608480841758) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 882803943993278496) (lf 1564823) (lf 1564823)) (node (lf 117661972889752) (lf 8117306064141126238228) (lf 117661972889752) (lf 117661972889752)) (lf 3359007)) (node (node (lf 105014166282395) (lf 9297969744653746339864) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 8117197971152999383048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2007269) (lf 7674728328156437577760) (lf 2007269) (lf 2007269)) (lf 3211631))) (node (node (node (lf 900803498022609030) (lf 878304192388087836) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879653541) (lf 810743597954924590) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 6493920523659648335884) (lf 13490512009) (lf 13490512009)) (lf 1859795)) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126824) (lf 1112510063635562508) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912791167120) (lf 6493974567954688507918) (lf 114912791167120) (lf 114912791167120)) (lf 2089087)) (node (node (lf 51129505521691) (lf 954857688666898476) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 1071955128611618852) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 7674737328758622568468) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 53330676293663) (lf 6641602571436743295004) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 6493920521460625080328) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 7674692301558441803812) (lf 15503777959) (lf 15503777959)) (lf 3539321))) (node (node (node (lf 7527046286980976582794) (lf 774706006654812190) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288703013) (lf 102262635233338) (lf 3288703013) (lf 3288703013)) (node (lf 1794253) (lf 6051252709085342334988) (lf 1794253) (lf 1794253)) (lf 16980549813)) (node (node (lf 954862087519273109) (lf 13087211616) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482931) (lf 990890333842407438) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 7674638246268285353998) (lf 14295916741) (lf 14295916741)) (lf 17047716032)) (node (node (lf 51131384569869) (lf 102264245846074) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 1112503469786923068) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 7674638252865355120666) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3547567)) (node (node (lf 864779649745617040) (lf 864776896805077020) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575613) (lf 6051252706886319079432) (lf 12953575613) (lf 12953575613)) (node (lf 1925347) (lf 8781496952580097933360) (lf 1925347) (lf 1925347)) (lf 85771571781660)))) (node (node (node (node (lf 303113) (lf 13087408224) (lf 303113) (lf 303113)) (node (lf 1026919682631049378) (lf 810734802398773278) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6778691653) (lf 8781442887394336833544) (lf 6778691653) (lf 6778691653)) (node (lf 69826438291503) (lf 8117459212916736180292) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520417992841) (lf 107214061568046) (lf 88520417992841) (lf 88520417992841)) (node (lf 846773498580074636) (lf 891811141637423112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1810637) (lf 7305757406889440149516) (lf 1810637) (lf 1810637)) (lf 16980599019)) (node (node (lf 10268893321) (lf 756690508969213980) (lf 10268893321) (lf 10268893321)) (node (lf 466967) (lf 1112492472388780058) (lf 466967) (lf 466967)) (node (lf 14430134423) (lf 8117261028144852451348) (lf 14430134423) (lf 14430134423)) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 711652310450946072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 1071977664975962163) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 6936768493214165762080) (lf 15369789603) (lf 15369789603)) (lf 3195229))) (node (node (node (lf 13356032135) (lf 107212585041944) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 7084360466799689891884) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 5682236762817187397644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958547)) (node (node (lf 6493974569610265067656) (lf 107214866743354) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1071953480082833550) (lf 1112477078286237708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695887) (lf 6493920524759159963662) (lf 1695887) (lf 1695887)) (lf 16980598973)) (node (node (lf 10404369013426501156891) (lf 86871083057182) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653869361316282518) (lf 1112510064977739808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14228717720) (lf 7305703368091958116372) (lf 14228717720) (lf 14228717720)) (lf 3178785)) (node (node (lf 105014166282383) (lf 864774699392434200) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808193998979228) (lf 5903597689503081414664) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547813) (lf 8117459193125526880288) (lf 16443547813) (lf 16443547813)) (lf 3441009))) (node (node (node (lf 1155211) (lf 954848892238331932) (lf 1155211) (lf 1155211)) (node (lf 11879653513) (lf 864786794020339758) (lf 11879653513) (lf 11879653513)) (node (lf 1646789) (lf 7674512144379207122956) (lf 1646789) (lf 1646789)) (lf 2007157)) (node (node (lf 46732801187861) (lf 1035937878545055816) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 806225706689396750) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 7674566188674247294990) (lf 14698586323) (lf 14698586323)) (lf 17114816751)) (node (node (lf 33537051025421) (lf 837765197866680366) (lf 33537051025421) (lf 33537051025421)) (node (lf 864792845361676440) (lf 1112496871911751728) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 68725987057693) (lf 8781641052375011262484) (lf 68725987057693) (lf 68725987057693)) (lf 3424565)) (node (node (lf 10625756950164884652056) (lf 7084333436405832597532) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 7674512142180183867400) (lf 12819325087) (lf 12819325087)) (node (lf 15504023721) (lf 8117450188125295378468) (lf 15504023721) (lf 15504023721)) (lf 3391869))) (node (node (node (lf 148439304486927) (lf 1135014319085289502) (lf 148439304486927) (lf 148439304486927)) (node (lf 3020201997) (lf 8053981280) (lf 3020201997) (lf 3020201997)) (node (lf 1794255) (lf 8117288045344570212364) (lf 1794255) (lf 1794255)) (lf 1135041811574325428)) (node (node (lf 10268893331) (lf 1144039662764933220) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 806234503185203220) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7305757407988951777294) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 86322065875085) (lf 105562780860480) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 1112497972765573188) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430101663) (lf 8117414153830718210074) (lf 14430101663) (lf 14430101663)) (lf 3227975)) (node (node (lf 1017911383462019235) (lf 9371900838335818137628) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557171377) (lf 7305631303900850290696) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980467941) (lf 8781532981377116962864) (lf 16980467941) (lf 16980467941)) (lf 107213659177000))))) (node (node (node (node (node (lf 1335431) (lf 107214464483380) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 85769960947740) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 6936714436824497684488) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980222125) (lf 8781587024572645507120) (lf 16980222125) (lf 16980222125))) (node (node (lf 96217938927759) (lf 878307491996762156) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124849165) (lf 1112470480947937288) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 7305649320498383061004) (lf 1925339) (lf 1925339)) (lf 2089207)) (node (node (lf 14429708439) (lf 13087211632) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 882803943187972116) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295802005) (lf 8781532962685419290638) (lf 14295802005) (lf 14295802005)) (lf 3178765)) (node (node (lf 121508719730843) (lf 116557897007188) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 1071964470836232243) (lf 35738221977645) (lf 35738221977645)) (node (lf 139652608147614) (lf 8117459189826991996954) (lf 139652608147614) (lf 139652608147614)) (lf 3178833))) (node (node (node (lf 303125) (lf 9664815224) (lf 303125) (lf 303125)) (node (lf 11342766243) (lf 86869472444446) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276696404162) (lf 7305793433487435923464) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1076488969238724782) (lf 8117504250012521594950) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 114910844559503) (lf 900827139937992756) (lf 114910844559503) (lf 114910844559503)) (node (lf 7449468943) (lf 1112510063367127048) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 8117450174931155845132) (lf 5436465167) (lf 5436465167)) (lf 17114816699)) (node (node (lf 10268876937) (lf 864776900026302492) (lf 10268876937) (lf 10268876937)) (node (lf 1515687) (lf 936847139119169562) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 7305631310497920057364) (lf 118211661586583) (lf 118211661586583)) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 6641602569237720039448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472885) (lf 5903588682303826657288) (lf 139101174472885) (lf 139101174472885)) (node (lf 1603345245797105700) (lf 8781442900588476366880) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 878288799225069596) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 837764095133827116) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 7305550241306580729868) (lf 44535120453641) (lf 44535120453641)) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 1135014320964337722) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622121) (lf 1112492471449255948) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 8781316789903305113614) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549821)) (node (node (lf 8043618172539944263818) (lf 954855489643642920) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 1112496871106445348) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 7674692292762348781588) (lf 16846135515) (lf 16846135515)) (lf 3457321)) (node (node (lf 10671579279) (lf 6420178592157042720796) (lf 10671579279) (lf 10671579279)) (node (lf 8523358271) (lf 7305550239107557474312) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 7231916400593078714404) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 1035935127148740636) (lf 95118293082253) (lf 95118293082253)) (node (lf 7181131821) (lf 9298023803242437673012) (lf 7181131821) (lf 7181131821)) (node (lf 14027399305) (lf 6493947545257412608012) (lf 14027399305) (lf 14027399305)) (lf 8389566549)) (node (node (lf 117108525703317) (lf 116561319559252) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751733905) (lf 846775145766289422) (lf 106114751733905) (lf 106114751733905)) (node (lf 51132995510293) (lf 7231862345302922264590) (lf 51132995510293) (lf 51132995510293)) (lf 2089151)) (node (node (lf 51129505521685) (lf 837768496401563700) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 990890336124108848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 8117288053041151606810) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3277117)) (node (node (lf 106113677910161) (lf 810733701276532764) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581121) (lf 6493947543058389352456) (lf 1581121) (lf 1581121)) (node (lf 126459139653800) (lf 8117504231320823922724) (lf 126459139653800) (lf 126459139653800)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 107215269789760) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 6420241643651337650206) (lf 99517413531813) (lf 99517413531813)) (node (lf 7121298999747529801888) (lf 8117306057544056471560) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138554170245292) (lf 8781532987974186729532) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 7600842263877932630150) (lf 107213927350316) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 806234502379896840) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 6936768482219049484300) (lf 14027432133) (lf 14027432133)) (lf 1693419988264583224)) (node (node (lf 10330428900450345598996) (lf 702645114417414168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 6936804533563976614036) (lf 1112503467102568468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8117504219226196017166) (lf 134705007206549) (lf 134705007206549)) (lf 3326221)) (node (node (lf 103914654638221) (lf 138548129792120) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 1112503470458011718) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556802128) (lf 6493992592248802672672) (lf 193520556802128) (lf 193520556802128)) (lf 3342673))) (node (node (node (lf 10134560903) (lf 139647641542782) (lf 10134560903) (lf 10134560903)) (node (lf 11745419427) (lf 864783495485456424) (lf 11745419427) (lf 11745419427)) (node (lf 1468220762757857351) (lf 7674737322161552801800) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 202317723713616)) (node (node (lf 97317584773261) (lf 1035935128759353396) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015240155279) (lf 806222408020246540) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712335) (lf 8781541968785162420236) (lf 1712335) (lf 1712335)) (lf 2072701)) (node (node (lf 12416458905) (lf 85771571626012) (lf 12416458905) (lf 12416458905)) (node (lf 1466535) (lf 1112479278651703328) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 6493992585651732906004) (lf 14430052505) (lf 14430052505)) (lf 3277083)) (node (node (lf 10551816850933027094542) (lf 783709904489005080) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100905971869) (lf 7231754255613330292744) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 8117414157129253093408) (lf 15369789605) (lf 15369789605)) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 878297595318222876) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 9298023798844391161900) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 5682263784414951669772) (lf 110514274869385) (lf 110514274869385)) (lf 2056439)) (node (node (lf 14161207443) (lf 1026927930309902400) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 936847138179645452) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 7305604285601620901902) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549853)) (node (node (lf 18143888236565) (lf 810742500590780460) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 990890335318802468) (lf 8120639513) (lf 8120639513)) (node (lf 1794203) (lf 7674728321559367811092) (lf 1794203) (lf 1794203)) (lf 3309867)) (node (node (lf 7010483411371519295630) (lf 7822176177757792567324) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 5682263782215928414216) (lf 8523341871) (lf 8523341871)) (node (lf 15504007335) (lf 8781442902787499622436) (lf 15504007335) (lf 15504007335)) (lf 3449251))) (node (node (node (lf 774704907479523466) (lf 107212853674012) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 163834346553388) (lf 864793389479493690) (lf 163834346553388) (lf 163834346553388)) (node (lf 181426532859982) (lf 7674539165976971395084) (lf 181426532859982) (lf 181426532859982)) (lf 7852433461)) (node (node (lf 954848893111279762) (lf 1135023667417153620) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 864788446778294416) (lf 1112497969141694478) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308434414017740820) (lf 6936768483318561112078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2081020)) (node (node (lf 33537050976269) (lf 864793392700719162) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 1112496872717058108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 995415378645057692) (lf 6936768489915630878746) (lf 995415378645057692) (lf 995415378645057692)) (lf 3440961)) (node (node (lf 106113677861009) (lf 8412553052910864777244) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806208975238779502624) (lf 7674539163777948139528) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1925227) (lf 7305757426680649449520) (lf 1925227) (lf 1925227)) (lf 3506559)))) (node (node (node (node (lf 873787397950750854) (lf 116561319952468) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 810742502202319010) (lf 774706005379743774) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1859779) (lf 7305703361494888349704) (lf 1859779) (lf 1859779)) (node (lf 69826572574823) (lf 8117504244514963456060) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520417992845) (lf 900827139535339566) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684992677) (lf 846775145363636232) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 8117360102938608271372) (lf 14832738501) (lf 14832738501)) (lf 8389615675)) (node (node (lf 10268893333) (lf 83572548173848) (lf 10268893333) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 806234503587856410) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949585891350) (lf 6936669407425293664276) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3260687)) (node (node (lf 121506572181645) (lf 6198817661073102192664) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 1071971067906097203) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 7674584212968361459744) (lf 6913040483) (lf 6913040483)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 878304192119652376) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 783720899605282860) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 8781587002582412951560) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 202317723467824)) (node (node (lf 114909770817673) (lf 878307492936286266) (lf 114909770817673) (lf 114909770817673)) (node (lf 131404458745999) (lf 806229005090111500) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 5682263785514463297550) (lf 16040714439) (lf 16040714439)) (lf 1711436585662906428)) (node (node (lf 32437673631771) (lf 774706006990356510) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 1112496870838009888) (lf 2023615) (lf 2023615)) (node (lf 14363033752) (lf 8781388850795878055956) (lf 14363033752) (lf 14363033752)) (lf 3440927)) (node (node (lf 10805829787) (lf 837753100017549336) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401697948) (lf 8781280757807751200776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876165) (lf 8117450185926272122912) (lf 1876165) (lf 1876165)) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 878307490923020316) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12416524453) (lf 7084387489496965791790) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 6936642381429482881036) (lf 14027399365) (lf 14027399365)) (lf 1859763)) (node (node (lf 29139004497941) (lf 954873085252239432) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678124) (lf 1071933684510515212) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912656949392) (lf 6936696425724523053070) (lf 114912656949392) (lf 114912656949392)) (lf 14093884496544902529086)) (node (node (lf 15944730714125) (lf 94567664582700) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 846775148047990832) (lf 12953526441) (lf 12953526441)) (node (lf 53332555816989) (lf 8781541973183208931348) (lf 53332555816989) (lf 53332555816989)) (lf 3211569)) (node (node (lf 53328528777241) (lf 7084324429206577840156) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 6936642379230459625480) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 8117414159328276348964) (lf 131407143526599) (lf 131407143526599)) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 878296495940796446) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094042157) (lf 105561170116672) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 6936696424625011425292) (lf 1925325) (lf 1925325)) (lf 16443547861)) (node (node (lf 2080579607) (lf 138551552344160) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 1071934784022142990) (lf 1532083) (lf 1532083)) (node (lf 14295916693) (lf 8117360104038119899150) (lf 14295916693) (lf 14295916693)) (lf 2080960)) (node (node (lf 88521223397525) (lf 102264246042682) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 1112510066856788028) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616360984732) (lf 8117360110635189665818) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3195205)) (node (node (lf 864779649611399312) (lf 9298023790048298139676) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115691323553) (lf 6493974564656153624584) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056427) (lf 7305793455477668479024) (lf 2056427) (lf 2056427)) (lf 107212853870620)))) (node (node (node (node (lf 565257) (lf 125357412974692) (lf 565257) (lf 565257)) (node (lf 1026919682631073957) (lf 837756400163045406) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459221260487163973) (lf 7231970428395444469768) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 110620845065368920025317422) (lf 8781541999571487998020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97316511015049) (lf 1135014320159031342) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 1112497968739041288) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 7674692288364302270476) (lf 14832738445) (lf 14832738445)) (lf 16980599003)) (node (node (lf 88520954912905) (lf 774704907478728732) (lf 88520954912905) (lf 88520954912905)) (node (lf 516135) (lf 882803943590625306) (lf 516135) (lf 516135)) (node (lf 1761479) (lf 8781343814799604269076) (lf 1761479) (lf 1761479)) (lf 3227925)) (node (node (lf 8117288054694580748428) (lf 8412426949922274918424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021037) (lf 1071977669606621276) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 7231916398394055458848) (lf 15504007331) (lf 15504007331)) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 1026927927625547800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920724719606218145828) (lf 810742497369554988) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 6051171644292049518604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 1026927929907249210) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1071961176731410574) (lf 806234502648332300) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 6936642382528994508814) (lf 16040714383) (lf 16040714383)) (lf 16980599005)) (node (node (lf 1270064576834273307) (lf 86871083253790) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515577) (lf 1071944679626792992) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7674638249566820237332) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 10805829775) (lf 83570400690200) (lf 10805829775) (lf 10805829775)) (node (lf 1564735) (lf 6051171642093026263048) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8781541979780278698016) (lf 15369543845) (lf 15369543845)) (lf 3457393))) (node (node (node (lf 1171595) (lf 954870333855924252) (lf 1171595) (lf 1171595)) (node (lf 12416524425) (lf 95665565466670) (lf 12416524425) (lf 12416524425)) (node (lf 13490495625) (lf 8117234002149041668108) (lf 13490495625) (lf 13490495625)) (lf 8389599349)) (node (node (lf 10182981059645553180693) (lf 109964249923656) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 106114751783057) (lf 806229005224329230) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698602707) (lf 8117288046444081840142) (lf 14698602707) (lf 14698602707)) (lf 2089211)) (node (node (lf 51129237069837) (lf 864786795630952494) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 891811144321777712) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 6051252716781923729434) (lf 68725718556701) (lf 68725718556701)) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 783712103512260636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 8117233999950018412552) (lf 17114325179) (lf 17114325179)) (node (lf 15503794345) (lf 8781532974780047196196) (lf 15503794345) (lf 15503794345)) (lf 3416479))) (node (node (node (lf 148439304617999) (lf 900827139132686376) (lf 148439304617999) (lf 148439304617999)) (node (lf 4094009357) (lf 806221308240166920) (lf 4094009357) (lf 4094009357)) (node (lf 1925327) (lf 8781370831999322030092) (lf 1925327) (lf 1925327)) (lf 991351)) (node (node (lf 10671562903) (lf 126456924340326) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 1112479277846396948) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804037) (lf 7674692289463813898254) (lf 14832804037) (lf 14832804037)) (lf 3547567)) (node (node (lf 103914386186389) (lf 105562780926016) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 936856486645727300) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114521759) (lf 7305793443383040573466) (lf 17114521759) (lf 17114521759)) (lf 3162443)) (node (node (lf 1351717) (lf 963856090218020892) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 7674566185375712411656) (lf 12953559225) (lf 12953559225)) (node (lf 16980467885) (lf 7674737344151785357360) (lf 16980467885) (lf 16980467885)) (lf 94567664803884))))) (node (node (node (node (node (lf 1597575) (lf 102264246198330) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 1134992876326813724) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953526449) (lf 7231862342004387381256) (lf 12953526449) (lf 12953526449)) (node (lf 138554170441932) (lf 7305793462074738245692) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 96217938911367) (lf 900827139401121836) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 806229004821676040) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794187) (lf 7674584201973245181964) (lf 1794187) (lf 1794187)) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 138551552344176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1112496870032703508) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 7674737325460087685134) (lf 16443416725) (lf 16443416725)) (lf 3195149)) (node (node (lf 88521223348365) (lf 1135023663994601556) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 1071964475467087940) (lf 35738221977629) (lf 35738221977629)) (node (lf 139652339712158) (lf 8781541976481743814682) (lf 139652339712158) (lf 139652339712158)) (lf 3211601))) (node (node (node (lf 565269) (lf 13087408248) (lf 565269) (lf 565269)) (node (lf 11745435815) (lf 6862963506918730334248) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276964839618) (lf 7674728314962298044424) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144045712696787118) (lf 8781587036667273412678) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88520417976457) (lf 954870335466537012) (lf 88520417976457) (lf 88520417976457)) (node (lf 91277957943850287122137102) (lf 1071931485487259656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 8781532961585907662860) (lf 7449731143) (lf 7449731143)) (lf 16846250171)) (node (node (lf 12416393365) (lf 954848892573876252) (lf 12416393365) (lf 12416393365)) (node (lf 1515671) (lf 1112503467505221658) (lf 1515671) (lf 1515671)) (node (lf 14430036119) (lf 7674566191972782178324) (lf 14430036119) (lf 14430036119)) (lf 3522841)) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 6051162634893771505672) (lf 106115557073053) (lf 106115557073053)) (node (lf 1603345245796859940) (lf 7231970441589584003104) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 756690508633669660) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 9297996777246626889772) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 7674485122781442850828) (lf 44535120437257) (lf 44535120437257)) (lf 2007267)) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 882803942651101196) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 5903651735997144842254) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2072797)) (node (node (lf 8043618171440365453450) (lf 92368641196072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 891811143516471332) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 8117414150532183326740) (lf 14832853147) (lf 14832853147)) (lf 3162411)) (node (node (lf 12819095707) (lf 6862900449926877265948) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 7674485120582419595272) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 7305703376888051138596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 85771236016156) (lf 112710479126669) (lf 112710479126669)) (node (lf 163831125229612) (lf 900818887963639860) (lf 163831125229612) (lf 163831125229612)) (node (lf 1646729) (lf 6936669403027247153164) (lf 1646729) (lf 1646729)) (lf 8389566517)) (node (node (lf 117110136316053) (lf 1026937276360065108) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 882803942785318926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327135043605) (lf 7674584203072756809742) (lf 64327135043605) (lf 64327135043605)) (lf 17114816751)) (node (node (lf 33537319477261) (lf 864790094165835828) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261234) (lf 1071953475719815216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441811996) (lf 7231862351899992031258) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3309885)) (node (node (lf 88521223381137) (lf 7084387479601361141788) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221944865) (lf 6936669400828223897608) (lf 35738221944865) (lf 35738221944865)) (node (lf 126459139653800) (lf 8781587017975575740452) (lf 126459139653800) (lf 126459139653800)) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 109960827592776) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 6862963501421172195358) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8781388844198808289288) (lf 1614019) (lf 1614019)) (node (lf 1135035764260307116) (lf 7674737350748855124028) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 7600842271574581174410) (lf 1135014320024813612) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685025453) (lf 1112479277041090568) (lf 12685025453) (lf 12685025453)) (node (lf 14832771277) (lf 7231916387398939181068) (lf 14832771277) (lf 14832771277)) (lf 206716307161144)) (node (node (lf 10330428900450345598984) (lf 774702708455473176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002857885867424759972) (lf 990890334245060628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 8781587005880947834894) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 121506840682637) (lf 6346382606463792283672) (lf 121506840682637) (lf 121506840682637)) (node (lf 95507501207548606221221916) (lf 1112510067527876678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556802080) (lf 6936714450018637217824) (lf 193520556802080) (lf 193520556802080)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 139651064135806) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 92367030583336) (lf 15503515811) (lf 15503515811)) (node (lf 1468229558850879559) (lf 8117459179931387346952) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 202317723713584)) (node (node (lf 114909770817677) (lf 107214464221236) (lf 114909770817677) (lf 114909770817677)) (node (lf 131404458762415) (lf 1112467182681440268) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730831) (lf 8117504218126684389388) (lf 16040730831) (lf 16040730831)) (lf 1711436586065756252)) (node (node (lf 12416393353) (lf 1134992877669023772) (lf 12416393353) (lf 12416393353)) (node (lf 1466519) (lf 806241101060374560) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 7231862348601457147924) (lf 14295834777) (lf 14295834777)) (lf 3293467)) (node (node (lf 88521357615255) (lf 783709906099617816) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 7305541231908302716936) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789637) (lf 8781496943784004911136) (lf 15369789637) (lf 15369789637)) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 810733704162213916) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716705222821) (lf 94566053838892) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646791) (lf 5903624713299868942348) (lf 1646791) (lf 1646791)) (lf 2023603)) (node (node (lf 14161240211) (lf 107215269527616) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 1112503466565697548) (lf 62126769446953) (lf 62126769446953)) (node (lf 941365585509941392) (lf 7674539167076483022862) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549821)) (node (node (lf 18143888236557) (lf 837764098355052588) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1112510065246175268) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 8117450179329202356244) (lf 14698569883) (lf 14698569883)) (lf 3326251)) (node (node (lf 1318945) (lf 756690507358601244) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 5903624711100845686792) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 7231970443788607258660) (lf 16040911047) (lf 16040911047)) (lf 3473785))) (node (node (node (lf 918820095555379338) (lf 1135014318951071772) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 163834346553390) (lf 9298023806540972556346) (lf 163834346553390) (lf 163834346553390)) (node (lf 1695949) (lf 8117261023746805940236) (lf 1695949) (lf 1695949)) (lf 16980549861)) (node (node (lf 954862087250813074) (lf 1144030866671910996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 434227) (lf 936847138313863182) (lf 434227) (lf 434227)) (node (lf 12544308438262509764628) (lf 7231916388498450808846) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17047716032)) (node (node (lf 51129237020685) (lf 900822189719748666) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 891816092325429308) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 7231916395095520575514) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506497)) (node (node (lf 864779649745649816) (lf 837755300651417628) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11806208975238511067168) (lf 8117261021547782684680) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 909419) (lf 7674692308155511570480) (lf 909419) (lf 909419)) (lf 83572548526104)))) (node (node (node (node (lf 106505) (lf 117660831580246) (lf 106505) (lf 106505)) (node (lf 1026915284316102818) (lf 783713204097630238) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 7674638242969750470664) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 8781587031169715273788) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 97316511015053) (lf 1035935128356700206) (lf 97316511015053) (lf 97316511015053)) (node (lf 11611185293) (lf 882803942382665736) (lf 11611185293) (lf 11611185293)) (node (lf 1679557) (lf 8781442889593360089100) (lf 1679557) (lf 1679557)) (lf 8523833403)) (node (node (lf 88520954929289) (lf 1134990678645768216) (lf 88520954929289) (lf 88520954929289)) (node (lf 516153) (lf 806241100657721370) (lf 516153) (lf 516153)) (node (lf 1761491) (lf 7231817312605183361044) (lf 1761491) (lf 1761491)) (lf 3293455)) (node (node (lf 121508719730837) (lf 6641539518842936737816) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 1071971072536854608) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 8117306070738196004896) (lf 15504023779) (lf 15504023779)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 783720900679024684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 8781641045777941495816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1007733)) (node (node (lf 114910844559497) (lf 900827140340645946) (lf 114910844559497) (lf 114910844559497)) (node (lf 855780697969049742) (lf 1112473779751305228) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 5903624714399380570126) (lf 13893165199) (lf 13893165199)) (lf 2072827)) (node (node (lf 1270046982769180699) (lf 783713206245113886) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1368215) (lf 1112497970349654048) (lf 1368215) (lf 1368215)) (node (lf 117661972889752) (lf 6936768486617095995412) (lf 117661972889752) (lf 117661972889752)) (lf 3490079)) (node (node (lf 88521357582479) (lf 9297996766251510611992) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 5460875831733246869512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876133) (lf 8781532972581023940640) (lf 1876133) (lf 1876133)) (lf 3309935))) (node (node (node (lf 900812294652502150) (lf 900805696709787676) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11342749833) (lf 7379562416274619760686) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 7231790286609372577804) (lf 14027399365) (lf 14027399365)) (lf 1728691)) (node (node (lf 46731190542357) (lf 109964249792584) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661736) (lf 1071955127001006092) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167571) (lf 7231844330904412749838) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141374)) (node (node (lf 33537051025429) (lf 94567664648236) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526425) (lf 1112492473865175088) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 8117504222524730900500) (lf 68725987057749) (lf 68725987057749)) (lf 3309873)) (node (node (lf 53330676293661) (lf 774704904257503260) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 7231790284410349322248) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 7305793448880598712356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847))) (node (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 3288702989) (lf 1144019866924875840) (lf 3288702989) (lf 3288702989)) (node (lf 1679499) (lf 7231844329804901122060) (lf 1679499) (lf 1679499)) (lf 16443547829)) (node (node (lf 5838675991) (lf 125357412712548) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 1071955127135223822) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 8781442890692871716878) (lf 121510330785989) (lf 121510330785989)) (lf 2064576)) (node (node (lf 88521223397517) (lf 1135009370343440442) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 1071960072789655603) (lf 68723839311931) (lf 68723839311931)) (node (lf 17114554583) (lf 7231970438291049119770) (lf 17114554583) (lf 17114554583)) (lf 3162439)) (node (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 12953575601) (lf 6936696422425988169736) (lf 12953575601) (lf 12953575601)) (node (lf 16040943843) (lf 7674728336952530599984) (lf 16040943843) (lf 16040943843)) (lf 86871083409438)))) (node (node (node (node (lf 172045) (lf 126456924602470) (lf 172045) (lf 172045)) (node (lf 3154452519) (lf 864777997927317534) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 7305757404690416893960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 110621361578709332567638062) (lf 8117504248913009967172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 114908697059465) (lf 1144021519413788718) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719375) (lf 936847137911209992) (lf 3288719375) (lf 3288719375)) (node (lf 1679501) (lf 8117414146134136815628) (lf 1679501) (lf 1679501)) (lf 16980598971)) (node (node (lf 101715631349909) (lf 783712106733486108) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 1112496870435356698) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761431) (lf 6051252713483388846100) (lf 1761431) (lf 1761431)) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 711652312061558808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 5239505895649074839560) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 7305703374689027883040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342685))) (node (node (node (lf 1122313) (lf 107212585173016) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 9297969755648862617644) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1646665) (lf 6493893502061884063756) (lf 1646665) (lf 1646665)) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 1035935129162006586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1071961176664227982) (lf 1112479277309526028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 7231790287708884205582) (lf 1712209) (lf 1712209)) (lf 16980598973)) (node (node (lf 102815008792731) (lf 783718703803252776) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 806241101328810020) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 8117360107336654782484) (lf 6241869851) (lf 6241869851)) (lf 3277089)) (node (node (lf 12819112095) (lf 83570937561112) (lf 12819112095) (lf 12819112095)) (node (lf 4362592315) (lf 6493893499862860808200) (lf 4362592315) (lf 4362592315)) (node (lf 16443547845) (lf 8117504229121800667168) (lf 16443547845) (lf 16443547845)) (lf 3482023))) (node (node (node (lf 1269899) (lf 963877533110681628) (lf 1269899) (lf 1269899)) (node (lf 6789194545579406164104) (lf 7084387492795500675124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490495625) (lf 8781316788803793485836) (lf 13490495625) (lf 13490495625)) (lf 8121131109)) (node (node (lf 86321931657363) (lf 109964249989192) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751766697) (lf 1112477078420455438) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 8781370833098833657870) (lf 14430134419) (lf 14430134419)) (lf 17114816703)) (node (node (lf 51131384569883) (lf 900815592649981998) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124059) (lf 1112497971423395888) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861204) (lf 6936696432321592819738) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3359035)) (node (node (lf 10625756967207516209176) (lf 783712104586002460) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 8781316786604770230280) (lf 12819226783) (lf 12819226783)) (node (lf 15369576617) (lf 7674737337554715590692) (lf 15369576617) (lf 15369576617)) (lf 3441021))) (node (node (node (lf 1216014783430770703) (lf 1135014319756378152) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538393350181) (lf 1112466082901360648) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695883) (lf 6493992581253686394892) (lf 1695883) (lf 1695883)) (lf 1040503)) (node (node (lf 10268893319) (lf 126456924405862) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 806241100255068180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 7305793436785970806798) (lf 16443482325) (lf 16443482325)) (lf 3383707)) (node (node (lf 121506572230805) (lf 1135012668878323776) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 1112503470323793988) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652608213198) (lf 7674728324857902694426) (lf 139652608213198) (lf 139652608213198)) (lf 3195211)) (node (node (lf 29140078370853) (lf 85769960816668) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 8117288043145546956808) (lf 106115557105825) (lf 106115557105825)) (node (lf 16980418765) (lf 8117459201921619902512) (lf 16980418765) (lf 16980418765)) (lf 107213927612460))))))
set_option maxRecDepth 524288 in
private def p27580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1962321c7c30c853c460bd80c901e13c3e00282168e6f1ea439b4f0d8a9a1b12785c15118d93c260a881631a313c1e3cd87868e371f5c38d4f0588c2134a781c33308191c763e2871c9e031f2c3d247958f9a1e5277fc22705710d9e17a83669dfb1b843764efb8056024c7304ef98a8215c277bc02b0126015277ac5470ae11d063b487409de717e42fb86589de30f9c0ee4eef869e1032776c40f08ba108a183c219060e0cea4a5c29f12953bae3708626908b21140f288549dd31b8437a4ee78d3e0d9a772c48b0ec7105432c474786ae10321c8c3910e8e1f543b14ee39d0e07ca770c11d00a51ed62478eb48ecb1ed43b24edf8a82127476ec19507c51cfe3da873e9db71d1c3ea87528f371f5c3cd4ed98056031276bc5410b093b5602d802b0126022a769c40f093216f42114ed180ba00ac04d808a9d9f03242a681429d9311cc2378ec58d121a142bf4ec181da0e8c077472d8f6a1cb275fc501032e15ba752c1bd0d8b1b842c246bb8d761b1432c4e8787f2102419d4d7588e211dc68ac2f905ee00523abc7a10ead20b60de85809053002424f8074904b09740918056901712542858420900f06dc0dd833a8b0f126403a45838b0e11ec2c147ef88fa12142c0478385e6038c1a9831086cb0bd41b2470d8f0611b2381c70d0ed21e321b2c3db06c91bc623084cc8d1f1f14381400b8de21fbc414800b039e1bac3fe400b90161fbc00581cf1a2a017c02e848708fe15fc08281cd07b60ef44168807104a19fc34b83470dae1a3c3f1cea50fc5202e40587ef839e017402d87ef01813456005848708fe1612005c00b039e1fba005c1cf00b60174060800a8de3073c3f786f08017002c40547fd890e017c23f805d0b0a15fc28f8e868fdf11dc02d847f00ba132c268846301751bc60e7805f00b6017406088190de235d468a87ef03a23b0476483d5081a07341d38397066e1ff440382b704c2200268acd750de2017402d81cf01822064356848708ee017c747852b0a5a34542b58813101e06742ab8ebf1c0637e42238c189d1f121c23f8e8f07ae15fa6bac05d00b6073c06086ad090e11dc3f985711ae91bc602e805b039e0304356880b00161bc26bac05f00b63b1463281691ae90d86178813506c13b3617883609d9703044054ec980be0174763c32706460732762c14f02a63252761c7e50fc53b060e7805b00ba03043fb47758fae1dd2724c4fd08410f8e280856c81f71dec3e28712801b392403d400b839e017c006800b000211fc02e8ec10afa0f8c0e680fb103207643f74ec18fee074c40c4ebf80023af609280528eb71f343ad4ebb81b20c023afc7e50ebd3ae633e868e861f19bc1aa82f3074a08441874eb78b52196274ace9506013ad623084ca9d6704ac02942ff85de198c17f4eb18a3a1602757c12b03dd3ab6278865885ff19f41a182fe9d5704840754ea987c21892753c17118dd345623b800d0a5614b4210475d8eba3452180c2ef06011e3e3ee878e8ebb034c02f805b0eba017c02d8161029a0594637472585e60e941a7867306211bee33e87250df61f443464ea58fca1f1a74dc34b0cfa3a6a751c74504813a8617a86a506d93a7e3b687cb8f9a1f2a74ece830fa10c5617983148eb30bd43ac4e9b84821a343a2c7450f7e1f3a74cc2f3069e0c4274bc34b0cfa0bbc33181ff05ff1a3417f8e958dfe1f22744c3e303993a1e1ea81cc8ebb1d740b78d2982b2318268ac05f00b63a1c69447719a2a05746a346fd8dfa1dc2694c05f00b634a2743ce871d1134a67438d1a8ebb017c02d8c7b1a5205546b247238f9a1c8a3acc3d106c91c8639086ff8fba1d6218fc6ff0eba0c7a3a1c7cd0e851ebe3f287ae8f7b1efc3de4d1182d23442749c1b9020d3a4634c86589d1f121c23f805f00ba003400580010b0203ec0f181cc862719dc1894e8d88ce04ac02b4e8b88822a6a744cd1102d23132743ce85189e054c62e4e8582ba053c6944e838df61c92740c2f50d0a1a9432c4e7f85e60c3a189c2f3062539f60008e7b824a015a73cc46700a91e463f28790857b2ec45d68441175d0aee15d8331057939de090818b03e919360fb82368367151c0a141af836606bc0a382f506ce193419d430d85e60c3273ac2f50d3e0daa739c2f506c901be0c7806e9ce3061c7364e6f81ca39b602d806e9cd7101c1fb833a9cd3147421b4e6780b60a5c24f80709ccb12740ca806e8873104421c4e6380b612640384751851201c2153c67f079a1b6415387eb0f7e1d4207dc0fd01f6160424380149cc301740464e5f80ba022c046805500a604141ef83591c81135602d84d49cbb1f543a3479d8e121ed43ce474d845e08b431246f98df21d3272dc5f1091539662a486588e931f5c3a44e57854601f272ac07d1c8b39143a44e538a9a122a728c5ef054209a23bbc7d50eed393e1e982be83b7042c0ed4e4d8e8e1f543824e4b84ae0152724c7050e1f1f543874117822e0cea394c7d50e51391e3958e458fae1c4226ac49300e1134e269846f09a91e9e3d487a69c87135c28a40df81be0052314c4b90c513906343822b067538fe1ee86a506d138f625e80909c7712642114e398786074c1f74e378d0a188471ac2330bad38ce03281e70349081619f82ef040a0e1417f4e3184b2092c19d4e2f867e0dc41f44e2d8b2a171a345c67d0d15) (ReplayFast.packedGroup 6 0x201c768500b8bea40262f98658a00f03ac07690058cf239fa801c1b502854006217829d0b8a18927ffc27b1eff17bc7bf4ffd882200dc3d64ffb9e7e19642fa848a9fdb017425e85f10b6e3fb27fcc40f092e122a7fbc5ef0efd3fd624b8fae9fc3125c7f04ff38cb2172c2f04ff1801e085a7f7c5b704a617aa07dc42f01f638f27f6cf691e513e060da8f809ecf153c32c41b781423d9c158808d037606dc4038e31080a0baa794c49b0c0e1b3435e8f3f1e5219627f5c49b0b6616a479f85710ada1af47564fe987b21dca7f3c5f10516182a7ddce2f0e093eb625e8ed4889b11347dd80a71cce374c0c380251a89113664e8fb51f76113467e8eb3813600ac22f8eb2889b32747dd8fad089a383a7f2c6c10cb13f8e24d86c70c0d3f862e18422889b3ed424b844d1f5f16d42114fad993a3eb40a58fdf1bde3ebc7da4129851604a27efce2d1fbb1c4438380629f5f32747dd80b31f5e00846e94faf892e0a2c2e182511f5e109a7edc5b508b638ea7ddcc211f763f227ecc0ad1faf0a447314fd58896108a7e9c5c3084d3ade2d98eb69fa300dc7e64fcf8d8e1bda7e6c411089e1eb27b2c4ab1ec93f2e237847d0c153f26610801719393f1e2da8fc09f8b06f472f4e4d9c9a09a27e1c08b00660cea7e0c505084d3ef624b85c308b6108a7d6c2711f5a127c7de80a700e13ef67de8c209caf12ac72b4fbf8e5a11b27decfad1f77061c00c8d449f7317c43054fb7897616127d6cc9d1f5a3ed60118e089f5b32747d68271092e170c2138b7116e63ece7d58f558bea17cc7a8c4f30a061962094c0b304a20ba47a882ed05563d5408bc129022d3ec62db860a9f5f085c10e80050cf21e0c0284f958a0a3e527d6c27b1ba53eae24b85b50c153ea6144806c9f4f095c0284f858d8a1b847c24fa58dc215fa7d1c15902713e86387807a9f3f1cb438a807a9eb312747ac4f9d8cea14427cdc00300a53e662e784349ca712e47294f978972122a7cac45d08413e4e01880149f23147421a4f8f88163ba27c6c71100f93e2e1348f898e9e1c327c3c4991cd93e1624286229ed307e47b44f8388ce14ea7c0c1751edd3dfe15282689efb14fc09d4f7b89f619627bcc54d0d893dde394853f02713dd63948f738a7e04f27b8c45f00b13dbe06481429edb173c37086288a17125428584269e433c846f74f6b896a173c3124f559eaa014208fc111023e0cea7b4c5ad0b92167a7b3c0a1056212f40474f65854a01f2790c29f00fd3c7614f826a9e37095c02b4ee78b0a0f7635283dd06cd3a961518e3c9d0b113c21c4e698b9e10e272fc4b7006e022a721c1bd09763b42717c70f1c5b0a7c71e4d5f853e01f23f2c2f51e3506be02f81ae8fbb00ac72f47db89723c823ebc4bd1e391f5625c8eea8d8b12e436247c5897a3a923dfc1551d091eb62598e688ea3016c3a846818d0238b22e3c6810b8d145634185148daf1a0c721468d8cfa1a3233fc67f0dad1b6633f86d88dab19fc36a47a9877e38ba3b9c2f51dcd1da625d8d5e8ec31dcc3b047398ee61ce2393c7730e4d1d3e3b4874e8e631da439847198ed21c623bfc7d70efd1e5e3d487968f431efc3d646438fba190a3c0c7dd0fb51cce3f287328ecf1e843b3477b8f8a1dea3bec7d50ef911b63c0846c8eff1dfc236477d8efa11b27b1c1771cda11cc0a14e3d895201f22c3c05b0b0d06ce02f81b2828b017c0a2414180be05020a3c05f028d052602f8148887b104421e4435882210d2044c05d011138d602e8e3c81230174048436d85ea0db21b5c2f506d5050e02f814289c3104c270407380b601ca03ac05b00e901b602d806c8843103c21040d185f20342188c2f3062119ae3438e348baf1a1c2eb42058cd6081221dc411087510de20884368b3f10542cf441f881e107a213c40f084d1096207842483f70bdc0fd408f80ba023a045c05d011501c602d8070811b12f4046480b881e202a732c05b1cc938ee2078e3a9ec312d42454f3f8a8a3cfa299c51d0a653ac62598eb09ebf11bc23d856c9ebb0aa419d47b78f421eda416c4bb105916e62d585b90cb13d6e24a8f59881e13f42134f57897615044164f4d823a3d327aac4051e9d3d4e0598f4988ce3d227a7c02d1e9d3d461fa82af05d53d2e0538f4a9e9f00bc19d4f4d9e9a03b2037c05b015a01ba7a6c00300a13d2e02d806f893a01ba7a4c12b04b601627a3c48f09a13d1628f8e869e87095419d408d80ba00d4159808c9e830d3c1ab80ea8383070419d4f3f8a86196279ec46700a53cee0d0891c9e17097419d4d639ac6059c7854d6398f2056c6b14f3984d63cde37c872e9e6b0d7c4b9472b8fae1caa799cf3302be05ac6b14f339b7e05446c44f3186aa1032797c7cb0d153cb62f585e90b2e175a795c25704393926207849508be3922792c40f091a10826afc05d0a9a07147924c759abe31d46338153193d357e6af814f02d235ea6afcdad02ba357a383c7d70e0d3ca6209848a8847103c2114ecf80be3b3a71fc2f51c7d3c9e2a0856c9e4b050c001808a9e4711942694f2181463a9423984d09e3f00ac0284f1d8dc60ad43134f1b9dce15c278ccf0302610da617a83db06d13c5e78b816702a205ac6374f179e2e05cc0af8c609e2f31ec0ad8d649e2b0bd41b44f1387ce0b523e6c5bd04310f8e2a083e28f631f343d847c389b2)) (q (ReplayFast.packedGroup 6 0x4436252807c9e2b007400d8b4286d30da478a81f2a2170d3406c86faa21316a479f5107894a01fa882c4a50989440e24284730c0d420e3319082a2031f2c3dd50ff8ebe1f6287ec4670a7143ee242847b21f31a1c3428622a1ef031c075479d9e9e015a2bac79d0ac115be2b784730ae943d611990f387be0ae2878c05300aa089c09750ef8a9a06d42c04fa38a7e3e8a3cfc7310f3d0c1622090748247048c18280ea8367000c2a38183028e06cc03a857107b60e743b950ed897a3982835c49f20d5184632f868a8c13182423a86109d37010474d50eb8a9a051234ec0151a2a08b419d410f81ea0744087469b8d361a7424550e9879a1b52873c2b50376023a872c2a104d5438e22084c2a1c3103c24a848a9e2b0f4478a50df806e12dc73050dd8d261b5237dc6610df6043286dc3c307d543661d68782a1af19cc3c150d581b204321b4c13f06d1434e2f8860ca1a312442654f978a823e5a853c4bd0c491df621f844d0efa007460f8c1109424334013802917aa301484c82890ea22fdc03a8097214e2f02867c28900e943360118baaa1970a943888e3ca0f741ec7b750c98142431e0de81f287c7062c1f150c58a82419a861c4850c1542ce2a3856ca15f12142b6477d8efa42ba858c0331cd540863468e9f07d11df6859843f089a42c422d8e070efa37aa76ec19500e91df625080191a863b74705858b20ea1e1c3c2879b0e1e40843be85ed0522183403a86ad0296158a810c53d0a7e35dc0bd8ecf1ede408467c50c189e213fc8054f7b8a1e3dea85cc2910b6a42e285fc54d217b05ec7b750bb885a144c7d250b980ea109c2b48610a16b151c0a350b3a166116c6d390b51bd542de0968119067542d605690689f4b12e47d250b3a15e42c600b845b19314026308860b0d364022801c54d200542be22d8c1ca15b094c14582eca15712ec0de808aa1531b1c2b884850c0d07c620581b503e114262fa85f30a1213dc32c50a7832a05ec6118be720ea06a47d050a38b1606a42528fa10985428638c878ca13f14fc3be8784a13302b47384fa19f421e1283ac58b098541ce3bd87889e0f3c1c2b35067897616027dbc53f0efd3c760de8fb69c131c3c3a94dd38e1e1f926a2c00300ad32762a68146889b32748398d45089a374c24f8f1d0052382278ecf1d21413fde2f88626889b3274226814b201d3efe38c870c9d9f07147674f3d8cee427a790c49f1cd93c76833801d1c11385e7df813c9c2b0d9c353848a9843049479e4b738d3e3c525b8c50501dd11365b98b71089a308483a8c9d212612ec76a81c901263c2c0928f1e9843419c6104e0f894e3fda6f7c1c9011536ae2a585490b7135e624c8fc699fb152c24547e5895201ea226c44d093e3272226ccfd21321f9470a9075214635e47078f210e221e6c64e817b1cda02a46f78075019211346d5854d1ede051c0e3835d1e3a11ac2f685ef1c2e394c092883101da03ac271856103b23bbc42a4f1d8e9209c478e4e0f819232740bd84ab0952385c70784110a9a394c7b781470bf2071c1b34f21a14e32740bd8e6d01523c82853cc9d02f6069c76747e5a132327483a8cfd214635e40bd80c90a8e06cc0a383db0fc9428e8298e0f0952428c70a844d204a36aa852c46700b141de0bd9076a1334264610ce09003a3082851cc9d20ea3b762a08edca1433e54610509f842639fa84ec45f1fe9426e3708622a1333f1c83a509788b6202a84ac50520b9424e25d909183963b52847c2a300fd423614f8266a02b051c80a8142a117095c10c50898d8e15aa3eec451096e00c421c87dd086d41560189054a0a700c42089052a10f12740c18e6ca10b1c3c840508386861a32840c2a51c7941fe19b82b89cd3113c734507d8d4e412a83dc3db028d41e628e8530a0ef39b403a8291018541d66a29073a0ce009c7045071833e41be25d81c51da941b63c086b0a0d702a4834c29100e1419e7ed8c9ca0cb09c41528f7f1c8a38f2831c61d0f6e1c5a830c1a900f5417e27e905d8892108282dc49909fa416622d8420a0af08bc2ce81faa0ab114c734505388a21eb2828c1a71edd413e19d81231e3d3c2e1268f0a825f04bc08d833a9dcb150424d856d0ae213fc27886bd8d7a402c7724f5d81163d74730504d86a60c42825c3d906cd233620c88cca0931504823c49b0d8e15c2822c2b3056a0cea27cc4f92015410e0e481cb06753d761ef8f5ca08307140a4503f82fe40f60648146a077122c0a386a706cd40e62a0856a8a47148c27050378842108c2d58f508417082c00a50358bae178a819c5ef04d140c625e808aa05f00cc01a833a9fcf12ec04541c3892e3f9a0e0c1c3038140b6805848a8f27135c28a84eb0f1e1e4a815c4971f2940a61ee8588a04f125c2828420a04b14fc0d48f9f0271049e09381150675408e722807e9ec310447b05021834e01ea80fc03b067540760648501024a03b280dc51709c1143624d86cd0a1a15ca80cc5f11ca7017c72950178ae6051c80ac3db0ee5404e085890c9fcf170c7f3450b8b86142a734c4b51cd13f262da8e3a889b113464e849f1f9240460538e6c9f933f24610500f893e0a5c03a4fc9993a127c226801b00ea0a5c6e94f618be23d827dac49f015a0a44039443b8ba610ea64ecc9d1f923fd47da500d89c614da7e4c4671f913b4604d84bd011a) (ReplayFast.packedGroup 6 0x36f20e4c57d0a69045601981c90a3e031c08a8106a3a30a3c5884ffb89363fea8e7c49b0c0e12142b54b5188de2d428e6c4bb056217c47755183849e460a8e5c2f305ea0ee28e4c2f905ea051a77ac6c71de9471e23285eaa38b110426240b1830a02c28e1c003011541460be9050a38303240be830901e1436604f90d89ecf15447b34ee18056026c77051bf838a0242307c473090a183a8dec74f0f1946e625d81bd011d464e25d8090a3070c0c10e517f819205228bbc3d10ee53f0e33b8e7e900f201c7e141058d12041419d516d8d0e178a8a2c6270dd60b9a894c5b7225d439e24d86d103223be286cc4b108ca451285fc1131e3d42a6184821c813b02747304f7582be3dd281bc45b206d40960a99024a0470a948114f3784ea3cda0d9c49d03650c1625083049f0b126c85446fb869a1bea791c4b91f0902d605a8f228277054c09d50b98cbe1a32853c49f2171423615890a69f630a2c7d8501d893e46e27b1c0951ec5406e254842e9ef312b48684f73897a439a7b4c54920353b760da8f789d5305647b94b9b8976072c1f08090972b127476e4b85893a45da5bbc3a323052d9e1d29192884f12642134af58ce643622fbc5f71ed101e603c8af496a311f4306426d8bde09b259ec6d10c112ca6147912e9623126c8bf4ad5887e4452553c25b12b716dc3b3c4670bd51d9605b8f2282ff05fc80e40b1893602c2397c54702f215c226ac25700b112be257838f88c24342177cea90c4502c62a3918880f301e456a801f162201e456a801700462a9c8158b8480f301e48d184d5162202c45b382f105de052c0c3819302f6065459e8b7716522e6c1f3813b0e5e1d9c13a838e89ab00640128027154e2d445c2846988ba3f82058c07908d22e5405884d488d301e43b28b1108d2161c0368b85015200745534469894a11a23b2c019004a009c5538b51170a02a424c875088d3052c0c3819502f62cf45cd9025165101e603c8b6708d22a9c00b829115a911a603c8b6708d20a2c5a8446980f22d9c835802115a901e6138908d0df21c5c14f80791abe11a42528b950eca2b540118021170a115c5a84765834e09c4846874b0eca1cb414f82c100ee0aec4ad912922da2a9c59e801903522c4485f8b2892b709c417882ef0296019409e895b16520e6c0bb8b77167a0f9c1c7508d85e242328ddc4a1088a10ba8dcc29900e146de2f886248e0745a43819178a36b12cc2455129815644a28d9c49109a146c60708014a35f14742278f98a35b00dc734476388261d8a80bc49d032a03242a39017217946ae14b860ea353116c769514382f63b3a3d6c0370f59115e22b85bd22853e062a68f809eb716d47ad4faf892e115c7d7505d892e41727e9c4971fa5417e24a905e9f4312947d09074a1671274859512789fa449a8d3c145029203240d251a5894a41d27f4c02b013a43b21cec39d1fd1468e24f80749c2f0d7c2f78e16828303240a051a1815a399a8cfc6950d653c5e02f805b18eb3c5c63a519d8cf2039c82650d781c6435a8cdc2230c2e1a028ccc34b0d19461e1a58eb887930f248c34f2f9e5e1f7a810c0f70219090633190208083010412051978cba1a328cac6670601464e1a791918ce639fa3e0c6fd0f81463e071819a998f33541af8cc6a31b094410b4801853e20028c5ce5d04cd408e25590231efd46263658570a30f1a5c33f5185895240028c1c67901d23a628c0c6c90c19435e02f805b0336435c0d1517f8da218327efc2771fbd435e071848708ee0d4c0c8831121ae19e42b5517d9036206400a4f1986ae07a478c4f63836205dc7b18e6d000611bc04551538dca06fc2c24f378a7e0d7c8a98f3721c945ee1ac833aa2f305a40314f1384fe3c4a8bbc19922c945d60c18074a2e705ec73651719abe38241694ef38cb23bcc20a8f96a2df1b2c0cc849d1df145b624980af1cd945ae24980af1ce145a62c584c6a2cf14fc8a95165852601d28b1c1010afd076e0b281daa2c31b948afc035057143962f790e4a2bb0d6412f515b866e097a8acc35306193e462598f90a2af14748915085a10a1e127bac35f1ee945560928058a1db0ac487647b98c3a1d3c3dc41bb837638c209dc53f035204ea8a9c35f02be04f28a8c1a903ba1cec3878078a29f0d441864ef182d63bc28a6c3090429452e0be8ecea29317042d88658a18711cc8615147879e1b628a2c491099d450e2468422a28316dc24f82971f7140063878777200201f289fc217043a07e4185865880e7127c14c8072a27b0f9c16b513b892602c43a841398a7e054c09c50f19df642448785139891e132a89bc08b03e600cc01a8e86a26b191c28851338b6e18227e2c0951f891eb620884490f5943d672f8e610a3a43d421e513188221eb21fdc3fb05cd44be36486088aeb15d4031512d8a82422624d9088a257112c7f050d58682435236bc0f90dad13be2ab866509dd44a62498e6c887700ec21d501f8072407a893c499084142ce0c190b2a24b012c1ac8130a2471504259857ea243129c216511f801e03ba88ec23d0e8a1a3288dc4d709d5446601b84b7086d3e6625a8f98a22f111c2615115894618ac2625113895210b2888c495083d443e258808a9d0b19843464a4d893a066403a4a47806e3a1251fd10f149a28fc1b88a46a21f443c520837d1475443e1bb83891471))) (q (q (ReplayFast.packedGroup 6 0x1e1c3c287772242144c64c8e0f1eea14f463484bb038a40a48bf52dda5864b6e00d8c82a5af10fc81352a9950a007496b92a925b3125c7e352d7802e328c96ac5c31f83125c7e050a984a642a2969c0291bc94b46214828b0c26094c2db821703f240d235ec05d0976150476285410936140406590390d9a1af2967c54125154b362fa836ca06b07dc81a52cb887e449a542d2ab15094aa69548dd8849f033c127522986a648a2964c1c50b094b1e2898538a58b10fc7f752bd8a2e1442542d2c5150a4b1c04e92bca0cf15340e29066a58f007454252c580462a12961c28b25831b1c89952b9819e3da2542ca8525724b0404e85bd17594b0654292b904a60a2c2db821d22da0bcc95d801918ad2a1695c801715094afe3568566950b027400f8a8517ae2a0c95dc28b1f6516f612985bd08b617aa95cd2b92576027401192b7174d4af60138ba0a39f1b1c24d91cf2182181a95dc02925734ac494a52b7803231427d9cfb320b14ad634d8658a56713f484445e588b616d42f252b188b63fd2957c5eb05c22482594c5b516514ab618a89e4a013125c2da905909e6402282cc49720b12cf614786d1167a47448ee85b3201613c484452a184f24a82955c09720d3127c83452a98052027400d8c26a54f069c7f352a5838a45fa951c35f1afd4a861af826ca53f06043b4423d869608f294ec17b1f0d4a6e2078d14a5333dd43c243b187660ec4368819c8f7317bc3dc9032a52f09f413d8dcea52b4a4c62b802519054a4e010801f1a5d37be25d8dee956f2adc55a833aa52309e45614fe988ce17a204ec4bb013a119c8298fe8a17f456402c4d1b82aa35ea3b8c77102b605cc68d504fa17e413a947c49b1e4d4a367e191910c114a2e2809088a51305a46ab5287a4ca3cb2942c929098224aa7f4c25b24ca3fa41548f2ca5072cac0b48b4c849f13c42704245849e091419d4139835204e2940c397029149fe3638ef8a3c30a2c8f050e38942438a8f0c2530b6e4784899527d85ce0c9419182bea4f7102c37b41af835e050a804c28f0c121b3c804527988c23de2576caeb15da196293bc4850ae549d612d92629e9b02cc7a651399ebe44e277ac49b1de910de2298436a4e73c3c92350a98b6e42a2938c6b70cb149be12985b7043949b6200926b8d921bda176c2151cd60bb2175c33b05560bac934c3d70c4d45562339154a4c700c49015001895212e480042ab8556498a920c2f924813dbe0be8f6e842b0bcc17b8214a4cf12ec0e2808aa4cb1a1c2f45263855e0cea7a3c4b11e8d406e71e8617203502960528f04a4bb45b492e52618cd6178a183d20f000a00cc183525f9c6217aa92ec21924770bcc91d464d806a193292dc40105cd18a631484850ba239ac28f8fa4a3071534758511d81fa04c2864c17302b63622202c6ad07650ab61439182814302848dc82ad037a48d4855803509761012403c34b2239101685b8807080a432292cc1b51d61495e0d38136a4430c24910914c9e9b062c7a650a9850e42a292ac6850de9494e80f9130a4a342dc29c524f9ece05222ddc5bb0ce60872926c5cf0bd1492e2e785e2817302e478244d188f211c42684ead89fe3ab28f4c30923d10fce1f992498dca1bd2923c1251e354916280856e87330f440d8c3990ee505e60bc85470361490e20a81f90029490617980eea47f147c87e523d8a8e052291dc34f067543ce12b85eaa1bf437c11990f2a4730d7c8724fa3897606f404846218c42178a3cfc5610f3e3e8a72fc1a71cbd427e2f7909ea46f025485545618a7e13940ac8560a46b1a243428582a46702347b984bd05e60d3c4034f8b854217bc7c55231830e07d2917d0b71bde3b8a916cf0b022e0162915c02718ca3e046295229a33a0c44339856ea44f1b2c37b4fa7813600ac0958fa6a44b0f4c15c522386ae04c2910c00f01d5032e27a80caa43f1a9c1b540cb81963da290ec23b05fd486e0fc859ea433145c7d24ef386be05444f346c38d721b0c77942d587ce0a8413a82d4a07b05ec81e4a47896e291a90bc4670bcd48560498c218056308278dc4671e3541fe199907ea4270f541d3840ca423119c12b8ef69e733ce409b520f85e60bdc10c520d8a5e15aa905c4bb2413119c87852078b8a1872902c35d04dd480e2338e7aa40305f40a3411381fa0cea083c113018e041a8ffc5c50f1647f63db861ca3f70f6415c51eb84ea47aa30ec5ef0c39476e25b91daa38712ec0e291c302913c3625e81c51e1947d629f91f4a3f30a8430f51f79e863fc28fac1530ac1405e2809016a2eb12748ba42b5856a072c71a51f3849a17442f451f1897643c28f7c49d0a8206642b64f4384923d0a8f6c5470ae519362e8864ca3d70f9c1af82d523161d4a8f4c0c902fa03aa8bfc54d22fd43ce72f90f321bd1876150861ca3cf0f5420650f18056024c87851e582f605028f1c5710ade13fc79f503f8a8e40fa6b2c05d1a2300ac68a47bf8f7e34440b0816f1ac934463df8d111a35478610e872505d90276015809ca3bf059c0b98dbe9bdf00cc6f751dd88e612143064f5d806a3d728edc6870d1200dc21e41b1836205120ddc28b0b6e094c8b6821d05e606ea8ecc4a3094230c20ddc0a11f9606ec15482ad100e475e202825905d906ee0508e61011e0ba401981baa3ab0a3c59e51d3804e34922bec4a30942) (ReplayFast.packedGroup 6 0xa44190832f05e62e044db8b951fde2dac582813116860bf413c810b134925ae835829112d62b9c54b89b51f422e045ca8019160926d617a82f9034e06a43b68b1c92d70a444b584a509462bdc4d8c5f11f5525ae148858720d60bd417c89b1150226d45438183154646943c2870f12d601ea4daca81065a0cbc02d840f1a2a00f40d4807b0e1e1e148d2905f154526c6196832f20d6016c2078d15007a127c4d88019212a2b6a4d8c32d065e41ac02d840f1a2a00f424f89b100f641840d3849f05ea0be400c90950eda2be24d8c32d065e016c2078d15007a1c3c3c28019234a417c84a8b0e8d1f1a3c4d88fdb166526c6347808320d6007454449938d8e434a3e6c40107651a3e3478b330e034274380468f80462ae210ac2510429010e041809d00862a244da868e8f13025c7eb470195121a3e00b8ab88087020c4da89f50f5a010c347844514c91a3e021843f013a29f481389928087027425f82f505e60be4530804313622a6c9528a870a0a03bc3478aa3101615042968fa48d1f128483a853f0f0e1e143bf87770bda10bc2e2908c80872984532801705ee0bcc17c850501de04243478043003608e43e68abc8d1f12fc8148ad709421c0434787770f1241d44f98ad094cb005c5654a6194ca005c5304a65813a29f400f8a8294c7008c5654a6180322ac252fca4b152e11145bc4a4b888e3a2a522c6d1239527d64da8083013a27d451fca97002e2b1a4fac4bf1fa2008c5659029239a2b5a4f9c4a10a8242ea4f3c2f305f22dc24dad2ab010526ce17e835f12c926c604e8aa920522a6a4d6c2b1097a46da4c9c01f002e2a0a4c4c41105ee0be47c9497d8a020dd24bcc54d238525ae0d3876d8a9a05223b5c9f506fa279a358c18513c50dd60929240808f011c68a433f80623af2041cb2f06560c84041837515820cfc20686b10b1625f45b2475b8cce467a358c32b064210341b78ac1165e0bd4179897312d61d6c4c586950cce1ac43ef87cb05e625ac84189888eb71b2c1d48b6502d224a219fcb2f06ea020c4c98b5512f226b45b2858b067e1b244c5433f85e625ac19f82f512e60efc5608b2f16ca05a449487a90cce1a543b6876b0eb61d7c1808ecd01a604cc0ce49ad86ea2b044c98b5512fb1b2c2a08ebf135925e65aa82f505e625b44b389790b162d94365897f0d2a199c35987df0f96420c4be4993965e020c17a82f3132625b44b3897906fa162c4bf86c716c9264e1ba8ac1132626b600f8afe93272cbc04189930b164b3c5b2499385ea0bcc4b9837112d50dd60418b2f05ea0dd45aa89931cca2d942c58f2102f63cd458b499386ea2d541958321081a020c59782f505e6264c5b2858b12e625ac1b889789327020c195832106ea10345aa8b2f15fe058c4c9800b05ee0cbc17a82f9030626b44b9896d1012074c0ec8939122200540e6802b026126b6041832b06420dd42068b55165e2bfc0b1899303060d7c58b499385ea0bcc491892106e224921bac08306ea20ee0cc849d1cd90dd6041837503263c821bacb2f16ca162c041864b0cae2bfc1ba883b16b21444272898490772cbc00582f705f2103c7c3801503022c5c0158ae3094a40921bacaff01062cbc190832f152204c4085891481072cbc00584bf06420bdc19782f505f20dd44d98b650b1626c44f980c3152228ec57f813102ca042c4da89931076019400a89a9010609844d64a3b8326286614c91a293e7024c57184a516ca27ac8128b1693d715340c091c893632cbc00584bf01822b04062802b253626c24f1c547239126de0cc86d10532472a4d9c375097e45bc56080c51c9226c60118b589323066424e918886eb2cbc25f8321065e0bcc5aa83750b162d944f581d703a607644d8837106ee0dcc4d980c51dbe04c44c88065134926ce2a082f31c92414c5ac8b5d088226dc24e86c71366483453449b780462b024d8cb55097e0bd417989b7143226c44f189f3018203140e28125033527ce1958321065e3b7c0c18131012607324dbc541165e002c1c4832105ee0cbc17a82f90d8e4a2c46289b70262011400a49eb965e0dd42c58b650a822d541958321081a12fc17a82f313e6297c45a849b0d8e15c4537838b13d527ce59783750b162d945aa84bf13e615041958321081a0bd417982f909361b1c945857114ca0e0451d8065018241040cd49f3965e0dd42c58b6516aa0cac190840d097e0bd4179837b06f20df436388d313ea27ae51f806501823594062437596aa0cac190840d165e002c25f82f505e60dd45318a6d11960dec1bc89f325e2292a1bac2f705ea0bcc17c837514c222ec1c3838513d6291403289e581820314015801486eb0bcc1b8837506e628f44f288a925e30194977c0c11a23344406252ed952218ac55443ad851e094c2db9133075a0872975c5b31ff548062db85ea86c703241b19200a5d319dc32c52e79fa23092968c1651949093e28c824e950b4aac54292d9205202749688bf925cb008c5d252d1a5a240a496fc017003a31da814d2ab20524b4696c8a84a05340a404e92d125be4b8e5d692e18042301a96fc023205202749688029174d4b76854827d18394aa68e7928b221316cc88450358b6e17cc81a8216a0534aac54292d92051109622d8424a24309e41345029a5522a1400e8017205242a496d5029888a129c96e8ca520ea)) (q (ReplayFast.packedGroup 6 0x228c45a837d11a61c66300908a8e0306140068533097e2b0c380871916de1dac02e802b2536008c5b5476b95ca3f7c0a5814f147e2c6238cc2c1065a0cac20889891aca030415b880115c91c060c2871915851a3e02e8411006e3452132c18504ca2b0c25f800d030a0ec413287010d1e1c6600b8a948d1f0ec4347470185820cb419580c1056e252c572468f85ee0be402e802b1312005494d8b6f16d61104233888684cb12fc00681850a660ec4160832b0642103417b82f907ce09944a8888513c90ec61388185001a1a3c13983b115791a3e13b800c8caf0a545254533830a2ae42998023166519463648efc8aeb0a542db8f2a8a670614380426580ba3b2a0c2c18504ca10145954265801a0b047ed8575030a1c64041849f04ca27ac14c89b700ea064c2998b7915ce2c745c084a1204914ce202853284cb127c00682c1065a0cac7ed8575030a1c6415b80830caa194432583210cae1034132876b053e2b845768ae5052e110413a83e70d1d1dae041805b080a2d1c5a0844107ce224c52b804712b90996160832d06560adc5a18b6b15ce0a5c13a83e704c91c6602d832105ea0bcc01580931aea3454736807108f220244028ed5242620341b88e67203a2d020c2c00d1fb615d401481848d1f016c0388a49110a011a0c2c27301060b04196832b065e2ccc5bc868f15ce0adc14f89b51c7a1c5c3ab818513d60a640e68a0c830b2ccc160832b06420bcc2068b6b07ce0b44528820303091a3e599805b05820cac190802b0126345480e840d16d60f9c4064575880a3f6c78a8a8d00522a5a299c02715f511b617a82f30d920ee2202c29707630bdc17985b704350dd64e28065126d099614f8a3284c70bd4179896712da0df44bf4215955208ec5a9418585ea0bcc4ae8a3314aa296452880650c020dec3b5408380b62622021c05b25350036347804301060cac19782f505e614cc0c28133039a003455681a9042a098c132828f0da21f32132c13305ea2b0c1af8151138e25f40cd426392d62af40d484a502660bdc17a82f915a2162c0a9853f04ca098c1ba835f15860a3c43988751386011c0ce8a11131200545658045088249042828ac686eb283c4e3828f0341098e29f81a925220dd409d872d0e2a11b4131807e86eb09c429f815303520bd417982611eee45443cc83e5080a158a132c2f50fee24e448c81a113120a3c56589350fca09947df4215801a2ab40d484a506560cbc1968133039a12fc17a80bd127201ec1af871915860a3c49a826504c224dc15f85f116222b4429f870c801b0dd40068215002e2a0210ac0231c922b9a006c375029e12940d483b1042a09c40068062842b08540d484a5029e003400f8063004209f457d8b41032e29121d8c14f0352005c1ba832b065e04cc0e684bf05ea0bcc05e891912720d7c54a828f032e10041d8437586ea12940118021204a2e045a6828b14950dd60a78af30b1614fc00f8adb0aea138c00b8375150115d62ba827104f62b8400b82151501061629980830d1e010c25f818501a6278c51c8a6114c606744d2909d00462c72531c1a705ea0be43b64a61834e0bd417c876d156928e60c28a61155a2b44252807b0b161c54387873f0f0a076c8d28a3914fa2b2c220909d158d298600f8184947f15348e449f38d92434a1d9c6c90765278e04180430d1e14cc0c289e30a8e009c95989f29473414c53e49f3803e2b1a4f1c185065a0cac190832f003e2ada4d2c32b065a0cbc1908ab702c2034c05e813120262a1a4b5c28b042906164b5818505ea40fc195832d065e0c8455b897d002e2a1a0c2c49b05ea0be45588adb15f2129402f89e30a8e052c0c281491602069c13e80630e0a1c3c3f2807f16120a947b08b1292d725ac21f89a513e62ac40118b051fc2008457d49f393e628e496b8a3e947327cc21f8a39204e2b1a51cd2d7163a2e044da805f131228e45bc8dd30e0928e621f917904e2008410a9027168527ce22389f313eb008c53e49f3888227cc93a8b2093e7110402f898914c5269656d92d713e62b9a4b5c9a513ea25ac5408add15e62ab402f898915d6128483a87870e0e45e4138827b042a2b824b5c96b14722a8c5c0902b161d28e625291a502d21e1c3c287070e1e018c010827100f6069c4da8a4b14722bea525c2f705e6170c10d4a3985ea45fc58a496b894a0bd44b549f585ea27cc252802312d72ad45588ad1234a1e14387896b00f527ce0118aac934b27cc4d2801715a1269617a8fa1002e26924f9c0171559269655a8ab112d7069c8bf453380861a3c041829120d625ac299801d150226945518027234a2a0c3c3872b234604e40bd8a86934b2e542b3c027150514ce4b5906b05220bd4179843f088e14cc55189b7172a3fbc54a8a83151a058c17e827913a628e40c1835f150d14ce835896b088e2a042528a4b087e0a4424f82f30b16468c299814b1f7218243058aa90d5a17b4152807d0e221e6c3bf8567004e14fc2718a831e222a1a299c5b7151a2a04195832f05ea468c299817b032607345438a95035209e41af8a0e8a67154c20b864b0642195c19781310a2214ca4b5d06b12d610fc4d28fc9152d26964b5843f052226944f98fc915cd27ce2c584a51f9226d403d87110e2a1cac39f81db160a468c0bd8193163a2dac1af813a934b10fc7e4843f20d6) (ReplayFast.packedGroup 6 0xac046805300aa24e407e917a962f3ba429c91f31e892c561068ab4844b089400a43cd8c320f3434687e30db12c4e24f805b096610442a0848b211217cc27884ff1ff52c2602e84bd1cb52c067a885c90bc12bfe2c58f0720e92bee2a0851d22623ac489180391d112be637283df0b092bde23a90ae95e7198c841906d0f912bb6576900b0d8216cc3044aed8c1618342d985a924e12bae72282668b37373c1af8d6683f7166c0fd4a7d86be35823f5c6970da918ce30c86d50c661ef43f545519ce60d9c064855114f92b96198832304bd2b8e2078dab2059071e2a690bd207a071c4bd8e1495c31474090844f0a712b763f290a121c52b6e2f884b91ff11a3e049868e8b3313f424a8541097640e47b4866f0b312b5e2a69258948b291424c84b915812b4625684ca92d3453c4b44acb89fe40e22ccc40f092a43842b5859925692b0e02c8055005e04ba560c40f19fa40da522c47514892ae62609187220218ca55bd0ff1d992ad61a8919087db0fc418b83ec9563198c556ce9521052aa620785af1ff52a8e733900f031e030a3eec0931cd91d6e1be875a8d1f1a3c3ee464d8492193254dc1e124252a561398e508bab16c42ea4a8d819241ea4bfc49f12fd093e2a7824e9513008c9494107805a041a543c28b22652a0e1a591969503003459c4a7d80be40ea537d20f227d29a62568eb4936b12844da8ea494cb0a948864a63881604849184a618a9a069c0a1445188a23af207dc6e10972189c311829d0b8a03ea52cc4ab2049295e7c08d7694ab481c0794a4b8062392a26ac0a70256119c26a49b393661e1a524c5a925d517560fc85d5128529162fc9036947f43b404690b094730a5c3054a1185de0ada507c1691fbd27d623e860693e712ac84749eb81323d1a32ac66b0466195419d49e7800601520f9c3d307be07ca4e2c49f13891c0614f87011abd279622a85051e490d8e2a8836293c7024c73249d18126421a4e3c0971f0d27160bb9010810739dc0c5808316ce49120bccee702f1270e2a6805f082246d24dbce4504dd26d6315870f0f0a45a24d9c72b02712696015926693273d547fc47798e221de43c3901b2209262693381c512f200d48fd808e8d8715047d286e10a2e1b0c376497f853227ca4bec62b0946131a4a4c9d100ca25224bdc18122c92556015919292a306a43f2428584e63e2a10dc21b05060a046e7421b9bd60a146e240ff8612086a07ec0fd01fe022a4a5cc9f18aa056463349438be6167a49cce6107be022a49bc49b13251cc60c3901089bf061c061410389be040c06846b184ee45e22b3c731027906160068b7c81e700dc25b84388107062c09080f2808f020c958800d008e2b1c24f8567152e029c8088e6700e639c40bb8b4316d62c140c28b1c8acf101478a4175831a403a023c083256200340ba827704fa2d640238b6a82eb4ac4041801f001a05d458242f985e60be4755417585e60be400b8a97023a03ac0a58189031605d40318b6b17022c747ba870481e7140407940838106008c44c86b1001a3ed483581870acd24d6056906891330bcc449c28b24dd0bde227924c8107020c44985b705ee0bcc449821b052e00744fa489380520074546488d893e02547384073831a01ca439d1151003428472b4567803a159a3e6d1ad056e3daa38cc12b0a750ece2f8849b1f2d020e04183b300461ac60148abc87670bdc17985b721150ec60958f8281070034053849f0106399c80e8e711cda01c40bb82710e32390c1d986b1014e399c24f806107622cfa38ccb6f168e2c240c28b2087670ecc57046b18d621c4471646b18e92009c5808af9053e0d7c133464f9ea60032299c49d1e4d11b6006811d13cd0ec656080a71cda4074738817707610ece5728adb030a2b72132c49704c9098e131876a87632d5457f8185162d09962da8fd4808f0bd4179828f008d098e364829a842b3b6c169418585ea0bcc4d9404787fe0eca006c185001a0b0425f8719042a1f3402380c112c60a841324047808e21cc13183b10a66018c01088010296053c358846d052a2c52023c05d0f9a085443987190a66061400684bf0e0e1e1c44980470c9e45a425184a100462e445c380372535193e1508b9c808f12fc00681850762098c10a86c90e161d5c3e6805d05820cb4327849b1df222641f283a705ae25544468239018a011c8298f2c913349ac131489380ba0b0444d8d1112c508563e682148caf053c7ef4215842a003431588731eb6008c5c3421584c61b24006862b10e61c642998185058212fc19683210f9a2e740b48023170e195c84e85b5018a085412f8609127e246c16483a7128521d625e88751c692006439826307622002439c185001a21cc31587cd15ad21ce0c28719001a0b0425f8873053e0a845568ad70be212f477548759db2023a439c89911364bbc4b1480180c600840a59283052a11b23fbce370bd11f3632882628ed7125c2da86068e330034160832d04c60cac32882b88e0338241684265853e2bda131c00d0a661c041f381850582099414d832b0642103425f82f705e61f343b580c10e32098a3e6c00d0a661c041f38185058209941958321081a12fc17a80c5101a098c4b685fd0c0a25ec1af800d0c5606143e68ab51ca62b5a3e6c00d0582005c5438e5325d91dae006853307ce0bdc17a82f31aca)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a2b6c85b10d6211c530884a89130fd415481e901c6067c23f819b22b21274026875088ff0d4c59d44339cda0b8c03a43f580be2aec1a982f305d603840718141028e078c1ea8b41090211cc24283f51cd638c401a8ac50452178a1fac6451f6239fa175c2a906a6102c2b6421385b22d520e0c1f7042d01260248353038216dc7e140498092052c55d919d06a60bcc1728253156a456473f86450ade01b41fa8e308383178c8b6804908fe052c1548abb06a62d1c17481ed009a04c4230844f0426070403a809708de11c423a8ac5169a00f431391b10b3a175a0e0c0e102960d4c1798c75017a05040a381c109022b12109c3530092052c8ce82f30ade464410b81f71cd50126205804882cf04840abc15702ce1dc40b78d1a82cf055c4a5404982962aec0b384730092051c070828b22b101260b3847508e211bc16f82e308fe052c154835305e6012463a8fa922b23f0c73f916d0c8e178c562905705d646c421985d68093059c238846f05b20b7c171847f02960aa48ce83530ade48a48c88213041246c4024844f0bc62b1492e803d07aa023a0b3c2e3029612240b38e6d18ea12240a5919d0add059e0a5919d23da0aa41a981670adb119c098416782962aec1a982f301c239b41fa816715ee48ea244c3530516464223fc48708ee017c02d814b233a15b42058c74855346741548477090e435c23f81ed091215b478b448988fe0b7417182e50552435c160919d06a6216c423884b091246440fe8a6110d5122624484770c1911fe154919d08ee435c243805f00b611fc40787f31026133c410856d103215642608d89089a056c6574b559236249c48f892d14c3087c5304af78282051c0f18b5d16812ae623a927685530aa433b864505e617ac1fb8e3085530d4c188812106a639fc15482530bd617a41098b4705d10aa61a98e7f04a646743c182a9157244e418882e305ba2e5405e919d0f062bdc7af926506a60c440708e7f05e617ac2f485ad1e7e15b42388229158a00dc5a686271e592ae61a98125062121c634286ec85530d4c73f825324ca0d4c18887831cfe0b041798e6b03ee2d545ab82a9006a46c43b1886910b2213442486dd10da2184438861915712d5e1a98311024a0d4c18880e10f062d5473f82f31cd62d5c5b282130bd52d960fb82e9042e08c43fa822896af1e0c1a983111cfe17a4562847908e23ad486780bc96ab0d4c73f82f31cd607dc18880e10f062aec5b282e316ae085c5aa8b6b219e11c456285e896ab02a45aa4b6b817a31d401a8147090208a25b2cfa916a92d7623d8f5c96af44ec5aacc9d18e92d061ea8b40969b1a141eb923a968f0f4c343823324752d0664e81cc87eb0f541fa814118e92cee0f480e302612ce6322812106212cc607181a4965f069491e819a82af2cbc0ab8c4d02be31720abc1571d4d2cbe0b6877096570c4432480d0958b08bc5624b218aba156c4724ac5846a46c23a2c55d0ab6261211ec23d0cba1d1255dc3d107ba1dcc3764a618cc2201a3a2c7450d15059e0b38abb15a605ac562416794c22dd40b38b3a94c305a40b98b30930300d4887480b8efa24a42ab89268efb24bc4c38559131508a61058fc2844b08a411246c386b24494025915a891f150422786c28017123c84e800b169a32320bcc12b1ee1040e09590a480b3016c522400b968e002c6cd8103004e34dc24f8e708017073c02c8df102f237ac405844d165e002c0bc8deb165e2604646877d16ae2d548f8498182f22d323bec1791bd6119c597417982f201646f884951c92260422a877c930301646f88e491822449c59c417994c201646f8801702f1202e02c87b51be1016602c844d02063c1219fc97920fa023a02cc80b1bd62cbc02c8ced101637ac0818c2116550166081833f1bd6260402c843f214635b494e8c8d002e117c6084059867e37ac02c8c11002e3f246464059867e37ac4c08103164201647cd825d04ae14147e08fc301dd2c860928981867e37ac5908ded1302111484e8c10967f069449449819a6e0cfc6f5858b02060064608845d13012c8619f82651bd50cfe19f8b2a94c3414c608433f867e37b45308304867f12942c5810314c2445c8d28c11087e0cfa530c1030f0e1cac0118139191a35b40bd8f2082072cfc2478b21191a02ac226809319da029c6cd81031be2202c6f58441060a009c85187851a6e35b4387817b019229843f24b3f9bda414c247446388c63de2590cb4d10174274247c48f191a005c6084599892629a2247cb21167e3f22081c103091e16d46f54103891e37ac0818f591919123e3da844d0206323459780a70126002e0058cec82f332345ab8b551625040e08181791bd611542478ad0820701840818b4c82f301845a04103889a202c7248b5716aa031405f8f5702f2040c2cc849520be1df20bcc541097606f40bc459980ba13f42cc911096a7126c1f1480b9c92202c82f8dec901712fc405849508521df25a6c0231bd5002e7248deb00162d3259fc45b16432cbc6f546c38a3a2c84758400b9b36002c03b84bf16ae2d5424d86c31be62cfc060904900ca44b42788aec8d87126c3614b4da0a637b25a3d09d1bd52c860df8b20967f2cfc5a0c02319192cfe24f906500e11ed625687b49673005c6464b2f803a3042595c0271a6d2c8621d9250963b024c0384939897a) (ReplayFast.packedGroup 6 0x4d61a98049008a0cc420681ed1576050409a897706a601240228331081a07b455d8975028a0d4c0248045066210340f68abb12820d4c0248045066210340f68abb12e601241a98045066210340e7855d04520bc209ac14106a601240228331081a05140f181ed046a157433283830d2a0bb43ef87d90f961d7c153813500920d4c0228331081a078c0f6893c854f0f1c1b0413585e23a1418b8ecd026a24ca11ac35300920114198840d03da262c0a2814100920d4c0228331081a04840248353008a0cc420681ed039e0c4432d8559046a26320a0c35300920114198840d03da46744c3835300920114198840d03d246742b781ed130a05141a98049008a0cc420681e903c62aec8ce855b054e288453883c7026a0e0c34a8ecd1af61d840a087e10622196c17642a7828a156c1a98049008a0cc420681e31576467432e82a703da156c32e91990f921e044b882ed8706467a153ca0b14560f1c09a83830d2a2adc8cf414586a601240228331081a07a40f6919d124e0d4c0248045066210340f4814503da24a43568433039e155c49682358d1608a6780858e828b01240228abb06a60cc420681ed03d2467449786eb08fe135a07ccf010b21021e42b8859002901160a2822907ea011404383bd066a03e45a68049157646741a982f3046a46440fe84770c6e15b474382ed08fe16545008211054d16568ce863705da15b433089fb13ee0f2410887e9139a1f2c8c3447f924e19844964477809208d4392814504520fd4022808707aa0cd45a68abb05e611dc743847f024a031423081f715a10226015808889131864874447f88fe248a23bc045010e051411483f5169a282455d89ef0d2e03e44f08353046a46440fe83bd066a012417984891d0e281431984bf08ee24b411c82a6891327bc4f08595091209d44ec448994121a5c1a9919103fa2c5424481ed054d16560058261140a27641638b15139d15b632f866913f1135e4918489925a11fe117893088ef24b44e7804b018910ce3308665140d0fd60f4918e85e30d2c742422986a608d457a8228854f28244f08a05139e0f2430c821f058e1fa431982a70e8612fc03b823f007e030a176c9f113de19fc3f487cb0c22461c4f6821113950bae2268c1d088a381a0a2c08707aa2aec8ce82eb08e605140a481e90f06038c23f867722b20bb484481a485db01ac12b8ff085d7021c1ea8abb233a0bac0f48af50f06038c23f867722b20bb459883f508ce0bb41788e331fe21db21fac20d224a01c2178c9e70ed90bb62a3856a85d72aec04383d521d508be34587e30791089624f8606808b052c04383d5157646741128045028208bc9478c74855307e432c4209855208246da81511b010aa67058d7702a6369a117c22f046b2d34376422f82960d4c114d00f232108260b5815f1ac1038604880c2808b089404383d5169a2aec1a98131029648a43ae8229008a052c914915921d607dc070815700ea082400a847909021612114c14b245243ac0fb8e6d02ad08961fc80868427052c3a2877c83ef11bc2398584810f0d4c024808681f301241a983d3010f103459c923a81030adc81882b88093021c1fa80e108e211dc1a980490452020407c9159158a08942f140f98102021c1fa80e1009211c423b81f700290206154852d157612241fa80e1010203e42ca42078b3a113c2eb4081810e11c423b835307ea0384024822908de0bcc04e80811cc207b417281311d9246c4735822f0bc50206043847108ee0d4c1fa80e1009208a416d8b470bc50126154852d010e11cc2378049006a2d342bf4049810e11d4237804907a608c410990f9057d01262448235010207f41038049058246745aa4081810e11cc154852d08de2aec24483f501c2020407c858081030aa4043852d08e611bc0408580846b081c1a982f31f8639fc3228e6b046a178a109c3d3046248ea103c35305be094c94640e186a6038459540f983c62d02043c08716ce0aa429683531cfe19141798e6b07ee3f0c1758e310bc63a3c56284830c0d021e0fe848900920b048ce80f9010e094c178408784260bac0908abb01c212245a0805d010e0d4c17991b10452081c0fb916d1cd5084e04382eb055214b407c81fd01c2122402482c1233a094c17882130ada46c40fb859484270b745a385e30fe6082a043c25303fa122402482c1233a021c78782e30425021e175812101c2122455d83531e7a10cc16e823105da48d40438b4088674674024848903fa2aec175812502420aa429680e10866135c31c8081168118e623080bd006a16565a6858289af0b045aa42f1909221741788661168e201c110886485e321344248a6110b903e6175848900922aec8ce835313f227bc07c8b4d14120bc431c866914023cf410889d9139e135c91d86870792281450187e90c2a08843d885c689af27bc1e9826113c10bc62448049055214b44fe80f9169a282455d89ef233a27e417883d513921b5c3cb87ed07910bc60248abb09120aa44f780f9169a282434b852d13fa0bc48ce89f909ae1a0c436886b024203841a9923b0d0e0f2450187e70fd2190c3ca85950dae28044e48f3d045208445a0808701020ba207cc0491576122415489ef10da21ac8ce89f90a5a27f44ff812101c2034c0fb91b1006a2d044e480f90dae1e5c3f683c914121bac50386650aae)) (q (ReplayFast.packedGroup 6 0x23a24e7c6790a21212645480db11c920e642488a701aa20e24e6c8e901b622ba4e4c879107e241447488af01ea442a4a1c3dd12852636241847913170f4c934498789061204209833507ae0f443558eb6863319c42884243a546113211fc243063208fa4c2c3dd118525de0038e8c92eb004c2db821889d713ac15282a119dd25ce0238b7c92e31a1434c876292b3155c430421b84363264647827f1905255e09a818492a70d7c09b486584fa45e242fc675102910ae432842b10bd253e11585d6919b207c30a882e910b119c06243818cf20c521bbc8cd11910dce1c0837306ee223a1c0c8850702234a4a5c94b110a0de4451494b86e60dc444049439286220c1c588c492870de41be888e927b11c403883a71cd91fb62c587ec926726cc8b44931890611c42db8a38925f46143c24389901a20ac1c48804924f18ac8e2435ba16e0d6a036c49700d910de01884368d6b0a94883415998da316c0ac8cae8d5f3a9485091148b4b07b429a44eb9bf60a7c682443388ba2b0a089c35902250c363e487810f1e1f3c3d086f70d6a1abc1a7836f0c7a13ac2d280d3061905560aa843319290c360fe830c90d704d422a803d1665216e1e982dd10ad20661a6881890af07b43a3484d8a9a12ec964455d87aa0f4c047450d85b6143209fc13f07b615721d5c3ab162915be1cd856e841b08348a743e983d21d1a16fc35505be10320e6c19d21e207321e0c3c107d11c7e1a783a1081918ee1a383ef1d3e42e228ac45d00ad03de1a680f720421c7c39387910fa6145431d868c9097407c21e4009801203aa048d02f01211c861a0919483a320c4422885110de21741a081d101b21c848ca484981b6035c4194821853211da40cc66301aa2ab219dc68704660cea409cec723cd203e31182330c4d202e0b2816b18a9108624b84208fdb12944d984c68c531b8477486290fa91f9e2f886228fc7395c15184ab20c51f8635b86068fbf1a5457944cd8d1214e223dc47b08e613323ecc5f1093612f487c87631e7e2c223dfc48716111ee67fe8afa8227089c08944f989f22ae22e1c5450ae513ee0de81ee85531afc3678fd30b8613ec15487608f63100c37b415582aa05843d88638886b1a2434384348f0705540b086390f061ec603080d302ae1e5e201926a8f0705540b6878302962c6458d87959fd63e123c9c49b0da23fac8f185710b9611ec4a1800508711e0e0b0815521ce18e22ffc0db060117ee2ab875a8a8717ec2ff848a890f150c243847b14911df66d58ada8ee3064c8b2470d890611c414c870d0c191db623884791d691d8614a80fe8ebb0d0c55847458d6e1b043b1470d8d7e1b3c3b146b395ca3cc2188c6730621191e13986468d070254039467f893e41da334c4a1088a41d22c3c181051a161a274c27b2045038e071915889631e3c3c084b109d106ce57d81b31f99157e29e855e8cbf15340a1464fa37a4452153c695054d14361aa822704bd13e6242850d09f113de27b8aa88c8f0a843dc4643852e2e5231cc6391aba191c6b0864323523182321c643002e2f82323c643003a2f82321c6391aba18fe12b895a842b085454a431f8c560c7a31cc01b17c242740148d608c6f1e1c319c749152916fe1298207842e07042f182070bd5167614891a28b2b09dc72843df81aa043474e908282270f7c08944eb8c6e18fc275411f80ca0692022c2f3008a0e8419b833922b2047c3a3456f827e0d920e8c0f503a243522aec39f16e512c631f86b2891b025c3a8446d84ea439208bc117005e00b4916411780a601541268116826b115401e8135008e02e45be4455803a115222cc5ef094e1c3222ac047008649e454f40b7808e1152021c459008602da22cc135008e010c835845580462b3205bc135007a193c5be40438eca04d201ec135008602dc4f280b708da00f44b58b48807b008401e40b7807a02dc7a9800d003e2c2a05bc0b708b2134a021cfaf026a011c01e8017153d00f6023803d159a1154023803d091a2b3201ed2ab04ca010c196832f20d600f20bcc251016605e209ad279026912362468ad0889717143dc43b5897606f476b43a3857246e21c7ca950df21c5c752436185ea0bcc20183b4863f12a41519170848f0f9c4ae41e39c8a443209ac04716c102ee2258f9908ea17e4210842309b216e203ac3cb01ea0c7a036c5bf15c501161a9804507460e84036813503da04c405d807514760314073c4b1071d02ee200804480db0114200804507420e8c09a835306c204c4036830901ce091c1c983a503c602ec4a9891d12b2253c4ab86611e5e0bb2123c135008a0e8c1d283530ade039c12341358aba16dc09a458f8906124a2b6c413081e11c42b885108abb04d41a981250625135e3558762892711c4306447f95060d2c75141458cc21a2a05dc14504ee09ec6e54075818601d405d43f587ea31dc9688c5688ef1efc23b8c6f18ba053463d447788ee34a4627447782ca054c626443382b231921fac3f51a9e05846da43f582d205bc691408987aa0f4c0444075892601d21b0c40300890bc62f58e410bc1091e2018130846b091c0e04213a512349a0f1c2131015051664a8273191104d602283a507421822024c035011501160248353008a0cc42068135024209248ac413586a601240228331081a04d409087248283208c40182c70ff5) (ReplayFast.packedGroup 6 0x1b240d241e18d8201120aac0450d8203dc0aa820303ea059c022848108f21fd4762841508261aec0ff865882cf1344540415582aa1b240224155808a1204008901502aa059c3fa415598ea1fd207cc0111e8103de0aa80450026001c0088815059e073c19a81e1233a1c943f880d3104e0d34411917d01ee205c2948811098203e475c41e180260044003804502aa20540f08671059e0c748be8553100a073c1148220866b0b3c0228155102a19c40f083a50da20c76207841300223aac28842cf808a055440a867103c21fd42388e6d059e0c741d2880506de103c20986cb104e14441a180d315610c7620a841303fe0b6432c832100f10b66194833508190b3e23881e11cda05540228481082a103c20984790582102c20084d112ae20543fa867103fe3b1432c41ff8902004434f86b9028e31d20f0c2d903c201141678b770ce207fc18e882701a61fc440288090ffe0d341bc8ab0863b01141d4917685b301140aa82d883c301140aa81e105b32054072c0e50479078618e815503c20b6440a87f11046209c4018b77069a0f34331880483c301141d481e10682103419483210e890d0619a832b0e890c7602286eb105d0b3e0aa8814847b19c40ff41e98ce225c20f0c1e103d2073c0228155102a1fc43fc8b770ce207fc07a880501a60d0408687270fa60886841882683ff103c20985690a2106c6424886082ab055402286eb104620bc413834b0cc20f34117880310120f4c0d84155808a1fec0aa86eb0cfa208c46684d1104e198434587c70f5e3b0c0ff881d0bbe01140098011000e45f437588cd102213045cc8b970e8907fe33e881f008a1bac4178681063a1b620aac7fb06aa138c241848108e2103c009800708f20044411898d02aa188c2ed85dd099e23c4408917d09822df472091630a75055637580448283050448189088283186430d88fc80f30cac20640458dee11c4241804500f202061d0860c80f301141a78075890611c43038f3d0c19011603c882b05b60114167848100221fec4118827100a466416587c90ffe1e0403a875d01a6020449e8403074e0e543fa8147101211dc2a9875a8103209c415880500ea08841ee882f0d262bca03ac079008a1fec41182cb0ffe0b3c0a083d3100a20ac03a8483000e11e41b7850d06fa20241ee856f0116020440782ba80f3011403a87f7047a1fec4158823104e201416d81ff00f21fc40aa836f0a1a0e241be83e907a220220aac7f7047a208c413882b05b601143fd880503fe01e43f88a830fa61bf43ff89e5069601d420a841100161d741f885e902aa1bbc4068e370782200a0aac48108e2004449e83a7072a1fd40a3918902a90fc602287fb1056209c54187c90f1e1f1c3c88013000e004437b917d07fa100c36b4079808a1fec4158a830f8e3b0c03c847f0fa61bf43e486ff0f9e1ef41a5880500ea3a6c40885d90d1a002c3ae872102160fc4406468d900a20ac20a841306fa20242d9862f1d02233211ec0450ff620ac413880521061f1c7618079047914364158805071a1fd2167c7fb10460b3c406420f8db63ada082c41508260bcc97440458dee1a3403a81050a1a0f4c415848308e2001c303860d0bbe209c0298045100a083c1b7839504432bcc34a8808841f0f4c003805304420a6a082c82b03fa1fdc1078211104e1ffc08288048fef120c23886068d1b1bb4346882a8de30a841528cf28d1b1344342800700260044401882322fa209c32e868d0cfa207c36e86170d161f1c3e887af0f4e466c40e86f10982177c40846f1882a104c5cb858d0cb2155c42f468d8cba208c24184790c2618942ee868b10221f3c26087bd0c5919f620a8411129d0bfe1a6868c85b7199c32e88b0844311c4736893d07d1080e0098007002220348be81d90fe104161c582fe80eb0b0441588270cba1a2c3e787bd00ea204441186350982206a03ac0751056209c32e868b0f8e1ebc41185df0bba207440f919b10060b6c37b4079882a104418e821f044227b4401881f105e19ac30990dc80eb20ac3fd8827150619741608013000e00448be86f70dda100420389e70fe21fdc40889ed100e07f403a85d9103a080c4028e7f0cf220542ab830c80eb20ac37b86ed104e0b043fd89ed13de200c23c80071cc2279c3f883f7080e208c54187c7069619f420784710de2255c2418013103e189411b861700f201d408287f893df120c23882d90c1927b620a8411043e08844018e37103d1fde41387fb058210fc74d87f7043e200a4f3c82b0dee102c20380130022001c8be87fb1046209c54187c90f1e1f1c3c8865d13ca1b5c40884c115061f3c3de82c10c691b5e297852d102a205c2ab86d722361fe4069911c820b1bb434284150826104408285351dfa1b742eb86590cea178a4f2c0071cf1240e30b8902912f185444b489991324aea26bc3d709ad1f862fa87e0901709d491c466d82d2202a2ffc66d0bfd2786147918093b30d0475d464d893e46aa153c383054d0ace159864c92af11544ab496b88aa2d62021c043152103ee25480fa860f00d418346558d0e1952094c96b02511fde20a84110fed1c861b788050ffe1c841d380d50fe923c640e881108322052472c8f111c923de0098007002221840f5917c89af120c240833507a2135a477c8e311f6106447748f1883223c2474c8f70832))) (q (q (ReplayFast.packedGroup 6 0x1bac84188cb119e1f3c26087bd0bc2175c309862c810302040e981050dd6233a082c08102ce0bd40e988c10d0a1a6408288af08e211e41b88047099605520e9c08102ce11543428699020a11c423c81d3059a132c02381d50c0222020eac2f502aa0dc4300888283a7075404381d30102059c17a86850d320414337847108f2228c45a86630686420c3e487d10996232c37f87a7098207d45858221119213942c64221881e104c288823d0d9621541bd844c83eb034c180860112950756375808083a70204043816705ea230c3428699020a22c4482847108f21bac26588f311a213041b881558d921132087c04b22b902060408087090211c423c801109961bdc1eb810f120e242c47a84c10cc60d0c84187c90dfe074c1b784030602034c0aa83a7072a21bc2b8814710410556485866321061f2437f834306de0c0437b847908e2132c4478e9710fe055411041d387ae11344a182fb008a0044171885703a603ac108853a83a701141718857000e0982087c6f707ae11e423884cb0102021c0228007021e23cc1a190830f921bfc0ea858f05c6215c0e9838d10c223dc11441d38cce0bec0228411089a0c0422081d30046019464d41d5a1061f2437f83430cce0bec1b7830103a60e5c3ef88ba83a7034c10881b0821f020433386f705f6075448283431d721f2437f810f06de0c04069858f074e21a410889cc821f0754482808106863ae43e88e830dee120c23881d30c1a021c22383d7008a0b8c42b883f021e21e40f2840d05be07d20eac47908e2132c04080870982088c0ea844d06fa26120eac4c10dee120423880110822100c2c783a7072a15c40a3886d0ab638946df8d89088607540a68c33108204946ab4223810e130437b84710906074c11183950c19088e0408667010e420c3e486ff068613040e9836f0602034c3c086f70b1e0e9c1088223117221742ad875a84470d0c2ff85fb10a5088637b836f090608841d384928443034c17d8211107221744ec88308423120411041d38dee0f5c23c8471099602040228007089a0e341be894305c6215c0e9826110a5074e20a84131d0219d429d4081810e120c238847901021bdc1eb84cb03a622bc16d88a91162130434587c90fa21e043d382110c1a011400382e310ae20cc111885104c307ac114c06505be015c06242238ab607542c942118b1e0e9c1ca88511142156c17640818d0a10542088907121622cc082808111a61b7c36d834704220dbc1118e370cfa227443f82c907823a7c8c3422386de242c1a38907090611c448089e10bd23bfc44e82c90c2e0f043e0862e842308442c78f3d06a217a2108c685020a1b6c46986a5118a241c20a84111c6e175c33e889d064a0b2479e82e706e6002a040c685020a1a944628677120e242c20a8411069e02041b78e7f1e7a07f4108888f10fe17a41bf82cb1c6e21bc44e8b7714c223b2040c907010e120c238847911ea132c26080810899088633a856c840722e420c88bc83a71a1436e810482cf19bc4b84087810e1bd40b380870ded059e0b3808724aa1d120b3c087118e237420a841108aa0b241668895110e38dc30085e0810f059c37581d302ce011400980070022237c364820305e60c8419588a510ae10341a18837039e07940f58877010e03d41ef420382ce238c46e88df090611e41018221112a189c30c82c7058621f4443867d0756236c452822321061f1c3d78ec30b8e18f4244422182ce074c46e86c904c208a41aa822084530a9c0b3420382ce238c46e81d30406098411482a7a4ca1d12130c4150822184c30a866b11b508a61aa8483082a104c23c82210d7643e45b4422187a6237c022885b081a20dc0f2834d1d7221dc3e38ec3228d080e0b388e311ba11e40e98483112a189c30c8b690e89074e0b3804505ba0b8c44a88870732098445b4167808a1bb40b382dd03a5059e37686e10dda059c44a8411082a38dc1eb81ff8572089c2f4416791c21bb446f865d07ae01140b38857106e0bfc3e3875f03fe10341aa81f583ea17a20ffc0450902004c003801103ca07ac43b808702860a9c71f88b683eb1054208832503c31b842eb41678dda237c23883d70906100c0f0883702ce18320f0c8e10dda237c46e847908e2132c1eb815510fa0b1c10f801d08fd075e062870d0e8d074e44a804505c61004443826107ba22da0b3c36f0026001c008871f074e229440c808682ab0114172848308e2012c0f68747018a0a64306413f91d6237c20c88f881cb0bcc3398658808b0394363804481ef23ec3f588bc81cb03940098011000e45f407b804509a249540aa80f7101a04fc022847100e239b41d781f506e20782072c0e500260044003917d01ee0b04022813f02ab2014179867303a504fe07b880d104e0d1c02290830fa61bf471c87a90ff2202409f87f503ae0e1c1f640e581ee203407b925509a205540228167075e03940f0c44d008e1d12072c15502ce03940e781e103ea0114404813f0c021fe440e83c30c76209a0fac0451012208c1ce82c91005078607b9255008a0dc43a282f31009059e07b9255008a103c0b3896b0e890396072882682cf1ffc166882281cb0784072816701ee01140e9c9710de90396022815501ee080c0728af510362034022834703a620544028e850ff219843e4813f0dfe20241b8830101a6) (ReplayFast.packedGroup 6 0x11e4265404b8026103c0a28e230c5637e410186f6800f11c423c80070996004c207804b035e06144bb8056835f17ac33a852b01da021c3b1404b88e211e400384cb01da011424184130096015c576874505c21bdc303898703da075a003c48308e2001c0b3c6710cea181a003c47108f2132c003805701da1d14076847108f2132c02b811f8ec61b7437640578026103c2088a5f16f9001e2388479099603b400980450902103c20980070022015c78d825d04b606c40b389730ec606bc3a28aed0ada047c37b86ed153601941d386a5165d059e009847108f2132c07680450902103c0b385e11dfa072477486e10b0a0f540f281851c8107260228011065e0ccc0f081e901f2401c0e986f4836319c433a8efd02cd06be07685070ec61404003805708e2104c412825b0d6e2bb437b84d7035e08a42018074835f0044206871f074e03aa0a2c6db0dd9047e022821103d61bda07cc40f082619c428886b90ec503b6266840f08261914076851101ca10440098b7b08e211e409284cb153211145bf40ed81ca103c208801316f61a143438689008a140492a86ed099a08f458386cb03da10ac5b681631669039646e80130906103c23c86870d0a43e446d88e30c2a2e22070c013081e25ca027c4a121c641cc2174013809e004c37b407988ce2f52009c079008a004c0f5804f0b1e0b8c03280af808a11c423c8eb51109004e00980790a5e013c00880af042203ac07c80d780ea120c1d08492815f013c3fb4013840a013c0728261002602bc47688eb10ba197434587c90f020bb445c839307b902be10282a7009e1204238856b015e0f5c07080e504c2004c07684150826139c06b886f10da05143e4830d0f02218c33b8e811d320dbc0fa40d781ae21040a288430f921e0420a84130cca0c3441e82ed0cee3a0441a40ed80f2119c00e8bdc8027039410283d7054e02bc2088415002638dc02780ed06de047c0ea840d06aa06bc2f140ef81de21720d7c685082604fe36e8eb6823f0dbc1eb80e1090211c42b58685008a120c20984790022073c0f289c9028638fc16380ef161e34fc75a8d570c56356c107860681df20e441880d910a103b6072820507ae0a9c05780e1009e1204238856b07ca011407684031a8e20e40e881b081db0394027848108e215ac1538079008a11e475a8467018a24c450c80291ba9039610283d7054e02bc070804f090211c42b58045090607ac08f860c81c30114008813f01dd02be02782a7040a0f5c022848308e202ba009c04f054e08141eb8045090611c400980af83da215c057860d00221c7c1d380f0815f01e4022804d054e08141eb885706ae07b43428471082611e40988eb5065e031414c8aec8027013c24084710ad60a9c03c83e5008a120c009800708f2004416186070bbe17642db8625046e03840e781eb03ca102420181af01da0b2c03a829b0482272405782231072356c072862b1aad0386102847100f20a9c022800708f23ad423381c901c1047e1d3811e859723b4485887b108621bc07a80d70df50b1e476885d070622e2161c04f0b1d0a9e027820284c30904476886f0ab223d2120cb2112b22172111c845106203d41114203808a120c23882e30c1903be00880ef04063bba111c86d10622174885885084430c9c7814205809e1bb2101c0111d8104fe0f580ec809f013c2308078809f04fc027848108f21bd4364834103aa3b143a241d586421154160840c827f013c022848108f204fc37a40e59a26002c0af8d3e809f1a1402782c108aa1d12027c68500f20114241847101ca013c2ef860b0e8a0c841968047153e097c14b801715990396342869901ca25d40148745020b011c5a44087890211e436e857e8103060450c407981021bb403c920100f217a49328221020a080c040804509061204238841508f2004420883410e8a0bd41968455008e175c31382b7010a052475a8b49089a2c94139835f110501e604086ed0446080c043820504ba3f0c022804b044219bc36381d5099a14ec11480790e8908a602281eb0639081611180870442080c04086ed0cde1b1c37a8ab515ca0114359885703d60812111c5b7010d0886160845508e20414241860d0e8a0114932808105ca1bd2082c0870c020412102c31d0a75080e04086c90dd907d6429885d10de13948cf41e1882a104c19783390d75021e0438105081e19c420981e10d8e14420f0c105008a07542f585e102ce0b941aa8687131a1b2420681eb05f21d120eac0810de9074e0f5840c827f07942c240f78d1214c2043c08111de04fc043848308f223a408281d306ee0d1c1e281670c2643e431380f7083242e43e387c91d861bfc36a86910d2e039410188a7073a081444440f7878a0d1c47381450f8e3b0c36a80f70d220e74072888b11560b341c2824083a704140408479008a120c0b386270d92216c29d41678bd619f42f041058dda0206040848308e2041430341559e1617aa082c10501021a140438471082a104c23c84cb02aa059c0f486bb11d22394260844d06e20f74101416781021054208832d03c217820aac1050d0a1a640728081010e105420888ab115e106445381e908aa0b242f08e3711210416342869901ca055408286eb1145039620a841301c9055637588d0820b0204043810503d21bac1bb4105810e020420a8411065a)) (q (ReplayFast.packedGroup 6 0xb1c16582cd9c5a1c443a4829f22820b3416d8da714fa099a16dc441059f17c407d42cd84e609d46c742cb99ae110466a8275198e18e40af849f08ce0b2c03289e907ba39cc73a83d10ddd0b2e8698e7514850b1e31c8cdd1b5a0a7c13a835f15d638b2153c63900aa12fc06182c7213a0a9a163c57d1b3e36946698da30bde4204161c53f1f7d0a9e2be82a71b7a36a46dd880b0bde14fc7c442a7842a09040af820519be09b671687110e56459a130c6af1b31090666a8daf011a369a11ecf9f1ef908566da8cdd1b86023675290a1124d01569558055011a080e003805b0765023610a901d040608544d2805504060854006849f097a42447d6808d1cda067c2f890f9209e09748214203800e015425e80f9093e2c245458202842b085402a4237800e127c80c421581f2085210ec6a906d50856049849f000e2c2454584bd040700340724055842a01547c38203210e066431c8e4901f22fd46008bf710164b2c32742038406427402a4203842a01547c3814b093203e45fa8c0117f62ffc150862b203a2fdc10286390b6a25e43f0904b12c5015610a857d01f201547328203041f474c6d84203843a399c24e8e6d0332052c58e8271210e18e40158e650406083c005835f04da1d2c7f3872d24ad083e10786f90f16249c6c88229804a348a107ca951016363a101c20300eb00a46db4055842a15f407c805517f6367c6de8dbb1cce364c11e828480ab0874733802b041e10fc22080551b3a36dc6c88239054218ac03a420f845208dc10791150f0e383c11ec53f134a18e211bcda31b2e36d4117ca95237a249a114cdb71842088e0138d2a843b2fd46008bf91cce249c31b8bf2842b03e40498bf518022fec2be849f042a2fcc54a86f90f16249c5fc85b515aa108a10ac0931516016c0068297042a2fe47e98fe1087e44543c384bb1c1e14f44c94215924e1e1c3a48e0f042a2ffc8b7917517ee202c31c42158a7e009c31c9143179d084600385f1093e2c242438fe2841f127c6d284bb203a39b4005814b040a262431c42058a7e0d7c2b384588407399c6cc41f5947e3ba2078c5f1097a26b487c85c901e1050613c80ec81f3006c0a081f50b7a03e20fac1f5002e31ca0facfdb028107b68218090815f02bc54341e98516078e2db85be82834b7c07c814103c3127c1488fb104a6450481a41d78536430a0e9c3b31b4903e600d80f883a336340c2c297258103e60c280f925be005c00c8c730a16313a0e4c5f11fc5061607c8fdb030906c614b9132830b007400c8d910c86348a077c05b01dd03e600d80f9030a116c96c8fe11a3e007c63940d989720364072921881b717dc06d4185a5be03e60c280f882cf00340b341858036001c2f8849f00b600348a08b2d02cf12e4072848a81f33f6c00d80f8828b09c40764141803a364207cc0f9003a00646c88db71b3a348c8078a3b02f6369c08fcf370c7103e600e8db481ef0ac431440f1800e17c425e805d09361efc79440ef801a2912076c2a503c63dfa072c5490dc203642e487e681c318ac04340db8196036677e86b71fc9011629d80450a71035e0068fb2815f12f42f882b10516094c8a24087854208ec03ac2730429015e10b821d03f219e432c404d99ca375c8408ddc808b19d43e1401389524092008c29b15d9001e00886f7000e004600880db0e89004624084791d89001e37684710906181c0098011000e105420985b30bb23a0447f8901115a22fc34a837d15e5004e1a780d68023004c24184710c1a004c008804500ea0d3c37b404580220364009c01105e617143648745065246442db80570756178a008c04d0022171400980450906103c23c86c10d92036c3a2897121f22e2492a80af010d036e0098471081e11e475a8972815f07ac16e82d8809b00442c7804500ca001c37b820303d602ba008c04d000e0044078852f01d50136009848308e2103c209804d160a2c1c3a286070b66038406d851081c3004c2078481160a2c1c3a284710ae609846a740db81f211c420a91e2809b120c2078413009a036c07085111fc61b1c10840e1890611c40b340db907203ba026c471081e104c23c80db0d6e1b1c36085111d6a001c022804d0026103c4b989710ec614b437a83390652169409840db800e0114026848308e2183437b86ed040607b41eb876d018a0a6442b40d987421bda02bc48308e2182a025c4eb1c79001e003847108f2132c07b804b0e8a1bb420985310dba1b9429d81010dee0d5c75b82f08097012c0038013081e015c38c8184810f050444d8141112e227a025c00708e211e446a80e5010e237c33084cb01c21d8c02589710d3e238c11788b68097235c04380e511ba05140708763000e2354009848108e2103c470856b0aae012c70f408791be196c34587c90f1e1f3c3d0865b000e2354009808701a613b432080db01b2238206dc65b002619bc2d188d8810f192c07287450f921e3c00388d50026238404380d989de235a043c7cf0f42001c46a8045090211c4470856b010e0dbc07688a501b603641c58859106e38cc44340ed8cb6004c33b88d90b4e07f48a785ea810f004c00388e10f92196c46a84b10aae235a003c48308e2059c00380ed028a03843b1811f0d3e22dc0f488e307921fa43e580870a56237c41b81af869a3ae208fc0ed028a038408f414588e2) (ReplayFast.packedGroup 6 0x18ac4c1438b974e320c19ac4971f8e4ada112c0551fb608942c583350cd2304c4be8c2a866b3f6c19a83739826006c6e2433580aa0dcc3c3874906690dce3c58757180e377431580191a5e28ec16a8dce866b006c54a8c2a844b37e46ed8e2301c230a2027c055066a013c2f8822500520dca1c4c2cf18910dce2208c89004e0c14628878506e60e1e8008c3c86e72afc233802b2406209412682cb801a045416542258052119c0068373060a1e1401384670be21104006822515fa0e1c8008cb8844b0c143c287770882128421685130f0e1dd43cd858b08ce17c40928a3b242a08948008ce2844b05ac112900d083908962d0841b257e08921b9c441169e0dcc1c3c0931271013e19a804f070700a41bfc01d174d013e027837b80520dea1bec4b901ca03ba1bdc027003a2f42027c44100aa12fc51d801d005230146068c030b160c1402787870f1a171439587411de2069c1bd867f177a428c5f1437b9476301425e87e722ce0f748f28be286ef05ac0a98be686e70b3c67443358882128402a83730052009c23383350b160c143c387850f361d243bb842d0a260ddc6458c5118fe02340928c3d201a47d46318e5104ea452c640437788ce11041bd8d2d1a6a0234315837719710dee18287850e1e48541bd8dcd210233821bdca3b060a1e14387878b0eae0dec046862b05aa338a1bdce2d19d50de629f8e0e86ef024c4c14335894232246f48dcb066a127c046892719d21e2c58e8ef70eae09c414c8239227a37521b9c4a100aa007401480271806303c5e88ba70c56249c51d878b180a0d5e3ab82d486ab30dc3158c18868732543158cb28683032c57643359bd218ac6e5432f803a303218ec505024a447a186c4b901963fdc37386e91d6e0552180c60501dd0bfe368860685f7119c8f9812f1dfa039491f800702a905260a18149034a0e6c1cb82e685f315e437a42cba08a0b2a042c627010a07da003c0070a85071e00381c685eb001c58442f1800e4062105c00704150bb60038d6485cb001c7fd42e3800e3452170c0070d350b760038f96859b001c34e40f9800e394a077c0070915037e00380de802b001c00a405580aa03bc07c909d003e4b645e7405580aa03e45d2909d01dd0b2e00684bf208621d2163d207242d0a9e2a692810cbd099e2a69050845f0a548944223894208ba077c0f901de088c31f8bf884c344543c382418e921652111c023044508de12b81d7045303048aa422381de015407c863f1749083e12b876683f7094404e828b0b6e42b417482351c9d075e015924683a7001c24d83b32032066c43341d184f23dfa0b3d14f217d0516003849b1612121c0eb40ef80aa03bc63b80211b2103be0118055005231ca06bcc751e7501d682b84bd0be218943f3874d010a0f740fd90c3029101560e8807520d203bc06b8d9f053e059c03a8d9f00aa36f415d862b12c5035e07780d70596035c03a901d01de08dc16640d781de01d424f807101ae05146d240d780ea035c80e82e101df03bc0e8d09d01ad03be02a8cd700ea399c16340d780ea015407c8bbb17f6074406b80ee83a32eec06b8c0103a62fe206bc1d117f2035c752870f0f0a4454101c43f1f91074604680d7a0d22fd2046c4a5011901d603a81d101ae0a3452641d181f201d40548bfb00aa2eec5ff80d7051a2a2c02d800d093e28ec5e781d118023ee4013877d17f1074684087111c1e14fc31c8587004e2fe206bc075015203e406b8bf681df300454580ee81af01d405480f90522074454580d683a301d405480f917f601545fc81d303a230020e9c441059e2eea0e8c075015203e45fd80551776420415285ef0e2207843a4912117e501d6107916f00ea0154669820f00160744003805b04f203b40e94075841e45bc1078055097e030c724820f040601d41078055097e030c02a8cd91b7a0a8c3158da90576085431c818302fe42cc27f8d251b52403c6c9831505fa294a10ac80b0df21c5c72b4075841e01d410a82232282369c6c8827f053e38b4388874904ce29f480b82288447088c14b8936844700a42f8800d165a24dc7f180651fd5085602a820f00ea001c2f88adf093a003449b86c71fc60194243857080eb085402a84a104820a7c71682750e221cac3a4807504460a5c8079175029618e41af826b08d604f203ac27501da01d2111c2610882364210ac05519be128466b89270f0e1d24120880b152a18e4668829722e9083e02a84bf01860a9c1078a3b213a34840138d9c841f0a9c02a84bf018642744bf8a3b00aa0854107805514760b7450c81810c720b94171911504450b9602a82dd0a7e11046db8ea51c1e1c4216eccd7004e32da153c055097e030c15382dd213a001c6ce849f0a9a009c690817b024a40f454690bd21fa15ec2a842dd854e08dc02a84bf018642741538055097e030c16e821505c236a46de82a30c5615f402a82bb04ea20044be8a3700ca0a5c4ef8d930aaa0a12170c57d00aa090417084411b6e3a9438887491b6e09d47bf42e38f0a1c3c7528223844636da170ce2d0e261c3c3bd8785222644542898db7004e43f40928d2a842b15f410a8dba85bb015466b8027196e05ec80782c780523342153c055097e030c84e82a700aa0b1c6cf8cd305970b6c6ce42c7854e01541638167800e2cdc2f8849f00b6059a163c4bf0186))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3425f8cb3150a32541a181c71f7a32920e3c4a1124e1e1c3c587490eae1edc00e8bb30bde0a84707861f0a7a1b4c16a8c9f038e17d435f92050d55071e12b85b715a612ec14a8575046a29bc18190430a2e16220a2c1450976015400681c70b16127c17f91a918522e0c90442ff80aa071c2c5800d23522e0c14b8aed0196088600c8d4e838f127c0e380552352128473385b70126025c6158c29182618ac26387870f160bfc3ab8be912f60b5460e41c7893e46a402a800d088a128414b81e10b6e071c30585ed044241d43c387851f6e1ddc216851320ce360c3158d6e8443388c3158df8838f16dc22284bb00ba128426487870f161d243ab801904420bfc1aa81c712f6354469c82d51a850d5614b8b1f0682345a17fc79b201e052c7db853f0bda158c356864c8443388c6fc8d4f0ee2450c705880b1b01051624f92110882015400681450b160a5c0f085b7003a30dc1aa8aa518324454576912f0f16032c3ab83c0828b484425d805d00aa438c3c3878b0f361d5c00e81e10b6e0bfc0a281c712f60f141e0862b04410f160138bd28783009c5ef82d517a90bfe807814b08d617b432686ad0ac617bc61b4145894205141aa8fb717e218ac5f241458e9212840a28fb7186e30644058c231476009c5ee414597e22f940138bcd0ee20b545f340f1897a126c2f880f105ea43e40a2910905fd0ece0a08baa8757427465341398272301a1d4c72b026d0e76363887107390e868e7910921110e768e786ed0b52442436d8ead211108462f88211097a43e200ac1dd00290e363ab8f1287171b1c43891ce8713127402d83878a8212ec07743838bfa13e21b9d1dd0c1a21c4860856a865f022416f42eb9fb632fa153cfdb1bf508963668aca83bb00340a4c6c7225a21c437684f1027e473a083c51f020d04e6672809d1b8904be233898280eb0fdc924404b897243ec7624015802a01d4025906b00aa42741128c8305d608942c584a1001a427404e906b1886096c09c873b204a31a4178812f0c061d9a097c05f213a41ac19783f509722b240a484b908ce17c412d906b1fee189417386e90ba20f9409781dd1a8a069c153432f8972119c84e906b1592096c9018e7d005a0c340a4c2af05f504e625c84670be2427404e906b18862b2412d870f0e521ddc09c87e51c7a31a40d3829d0a9a3fdc31286e90b8a1744218812f0a260cbc6a28148854f197c15381a4865f119c083830c85d741ac84e8ca7013a310c12d84671fd24a1c119814101da3264138925a844b02748358441060a1e1411285f100520e1a112c3050f0a1c3c014809d20d60cbc645404b802a01d40258055044a0baa027c04f17550cbe8408c3c85d700341758a7f174e2eb4804845b092e16d47e390591f662eac0d2866d1742140c17e8315255d0bae00d838a844b01d400a83830097012c24f82911f72434c337800d0be2016c084c5a9018d012e24f829100aa128400684bf1fb64aac112832f18562a646038bc306e610fc57680cb17ae05948128be9019e0e24388871b0a2e3da4936853909c60bac084804a871342046154373978612848429074865f111400c801b097e339469790a30cfe359a112c441004e007401484bf177a2f44851867f17c50886013801d17bd01d600a807520d6322484e8029194901d600a807519122ecc2228221239a0e22110c4bf19662a146248cb324da050464f40c789720b841ce407580ea3f6c112407580520cba027c16b15fe1ab43b5404b85fa037200ac04f0096194402a8373213a0e34652858b191e128425f8c9904360f9c0b580150182310c59f915504721c0200ad09d194a32640b58c8f07ce086c5648c8308ce17c400a8c57034a0bf43eb91f3053627544e9822124750056015805d213a2b2423385f1001a04946109203104a1f5c78580c7200e00540d0829b00e90e7625c90f91cb203ba1c6c5f1001a0df625c90f9093e016c2f8837c86e70dcc958838c872b1f84580438da5b62eb21b9cfdb044a0dcc7ed849f094200341c6801b072a2f0c178902517d10e567ed801b093e0bd425e8a9901c90e362c584bf180e19a43c387850f1a1cac3bb8741237600642e28d2f1476373c77881a7071a339433f81391acd0e3651d8dcf0be212f4312862307ba0a7413a91e50b36462a112cc2903bf006c6ed404b809e128402a8225213a012c6418c8f194a329c2c5862b00a718dc263404ba13a0154006804b072a014c6e28dfb03be33bc1c6839b804a34e21c6ca3b0282002a029c58b213a25f46ee8053071a0e660128d50871b2e2424f8a3b1c1a05ac0658aed09d60aec4b0820d80ca2772029d09d1712127c23380930056485477b8b1d203a014c6a8824d041a0e347064395a13a388c6fc8ddb072a0e3c68143978c661c421cad09d1706127c23380930056485477b8b1d203a014c6a7824d041a382c1c6c12f07ce0bf404489668097427400687870f0a1e343878741071a012c6fd81df210233ba0efd09d16b6482a025c58b0e1e1d24233909d072a077c54a804a83bf127c049802b1cda4074029814b0212077c1f38a951c190e56233909d001a2d146ee89b523e23392025c04b1a090e363c387491c4637e454a8dda844b013c11284bf018a0e346478ba9092e3f1c00c8c52871b0e3421f844507273fd45d6438d8716006c5d68bb508b6) (ReplayFast.packedGroup 6 0xeae1d58e67012a46a4665914110e6360a1d5ce6704da029c04a8fdb09420da467c8205228234121b4cd5f0e221cac8b3801918390bae2c58054856709b42cd4223844603ec03c81f3213a00946e2426d831a2862111c0fb044601e47ed80610852051407180250453390c6724223844601e40f9909d10e60b3c6c142239fb603ec0308429028a01e407180a7203a38b4388872b1d5200942cd40fb81f601e40c38223235234e2111c079030e088c8d48d168447088c0c38061085205148078e67031a025465e9141040a3312111c18700f221cc8d491411aa103ee0308429028a03ec03c81f3030e390c17541f39fb6038a07dc187094210a407d805520ea428c3c28e2f1a2503ee03c8223030e03ec439822881f70acc38880a7030e1284039822903e63edc13685ed01f63522159c1871c5a08a684e8d38844701e41118187094208a415984c50f0a1c3c72b801b1a590ace0c3862b1fb634e2114cfdb0565088e0c38fdb17ad01e6030842900f205120f2c093093e40740cf8e6c80f301e48d0801d00f2061c7338095014e0f140138bb7011a0b3c5ef4079803a009c03c804701423d4c056818717a22edc0398bd5059e05045ef4079830e01e40f280a71c8608a411180271a2508a605381871a7e372c03982290015088e0138187197601cc0058205059e35020f2c029180501e603c8e4303c901e60c380790756088c0138cb484530bf423389690205088e013849f2022029c039812b030e016c65c8cbd06be088c662846704520da44b7407980f202340c3802703e70b3c68e407983ca01e40138187005234ca03cc0270256011c03c4117837e3b8a03cc0a7030e01cc136829f160601e408b81f312bd07960c381e487530ea438841879dbe061a1bdc6c710e21e52071c061085205140c384a104d20dec07183c18032006c69740e38d063d8c5eb8c13180e2fa460e817105fa14fc07182851855038e3418c1d1ec62fa454c80951ee639cc1af89651246038c91990c686f7061c1bd426984d20f0400e83aa879305dc80143c1997e009467243ab976e00945de426989420dec16582b321020a942f787110e1e3edc3a48785222a35bc1348177036a09c4414865e85670b3c15942cb97ae009460341e58052009c5e8418780c210a40a281871e42011c16580610852051477486e103ca0fe420486c50b063c8c242851f06761f521aac4b9018e172484d431f815a298a182c441088a30a2114c4b904510c0e2a580ee8597018421481450596127c39842e984720c7a102c15f04090b2e0308429028a061c446849f201e16748d1827105963f1c18182e906aa0c14603435581da088c5e14305811a2ef2181cc2b0052303a174c0ed177d0b2e7ed8061085205140c391a304e21674807888d05960ba400e80ed19dd0ba6222862b003a021c4398ce4859701842148145030e403c00e82b380363772154c4bb237d08d6220844517850516027863f0029022e2db90f2809f00540a2914101160154174823509420aa42f889b11fc23f4c14a843f09c6013a11ac4bf05522eb415e90a30be22e8c11a80f88553111433487850be24002045c05505d200540a291410942022c334830520ea2eb421f8fe081170ba400a81452282128402a800d01162abc5cf8445003a00642f88c4318721dac7e986ad0552138c57f816b1881022e00a8145015e1e1c3cd805505d2162c00a8145011612f402e85f11fa61dac7fc84e30d5a157a045c015028a450415984bd0f1a1d0402a82e90be216dc87c8303175a009c5d082cb175212f42f890f9097e03142c587d7060e022c0d38ef1042e2eaa181c145002a450425e87850eee46ec2e285f1003a006462b90f90b6e0acc2f182cb84aa0b2a174c015028a4504174863f17650ba600a81452282006462e801d25b2329215fc29d10e908d623a846f088224bc18242298a9617e40774145802a3ef40a241e19c5a325a0a2c015028a078402a85b7060608a415f825705d20d54145823486ab26d4647908506090ba62c584a1194e1104013830515ba428c62f8785034e31c4387877722fe15346af91131ede325c28983dd05163f2c2c442bf8b6e12fc05e8355136a0eac1458253215a0ba41e981c1057d0eae5d48357803a323a1aacca7068700745da42298b6e310c0138c39003a2e7c12b8229051649ca114c4bf04510c0e6598c49194a02341a18c94846b463411a81f906050d0e14585be83c312fc0f082970b6e08d402d82571e1e3fc492183038bae485a0f0ce6703c2030a17fc3ab1769085e14a912e838f0d5c3c54145828a3ef400a414580aa00540a281c70b16128400684bf06860bfc6538ac9175a2a142db8257191e18ac4be85ef0f0e1e2c7db875718d20b540e28c9912aa0a542ba8217046a3fc418581f923f6493a17fc055002a05140e385b7097e0f04542805507820c143c587570f0e009c00682ff06060d54629430383ae003402a8027060a1e1c1e082ff0f161d5c1aa8ba885ff1d2402e84a105fe2e845598c5318aa00ac12b8575052a07047f883030616490c2f782a120863edc1378c4d06ba493a17fc4a10792452c184857505fe2e8a1e4c1d717550f060138bb503ae317a1a1c4a1097e19a43c3878b0eae006400e8ca718ae2a141e0834319310f0664783558c560b521a1d14b18d20bfe2f78fb6838f)) (q (ReplayFast.packedGroup 6 0x7ea016c04f001a16dc25084bf085200b422082bd1886323c12b862b1cae1c5c3db82c6805b013c250802d10e6325464790810bde1c447db922a805b013c2508c43189230fc49387870bde3edc013802c84b33ef4006424b801a06ee2db838a8247013c0dd800d024608d67de801d194d06ee21480550376048a114c5f50605088e2f9921a837700740068fbd0376111402784a1191e12ec0de91150f0e1e143bb842d0a26160429e8e0e824710a40918054827317bc8fc412f801a16dc023838a824700347d3800d009e16dc5da804f001a06ec5d48429097e03ec88a878b0f6e1d5c31584a10c3a17140dd8ba90f2e178c5d58239054209d416940fb887e3f8415e408d834e493a00ac4971dd9003600a801d001a013c04692b11905023600d8014805b30e47c08c3a802b10a40068015011a013c0168f53174d00b601684410852003400a808d009e03ec04d8b9f0452013c04d8b9f0f2e0eca07dc429001a03ec00a402d8852003400a808d009e00b47a98392809b3e045d0402d88b63d4c5d6400d80460084046812f2562005c5a281cf001a0b0409c8c0704b607746ed80131ace153400f8d2f2406032401687110e0e45e494b817d151a048c7a7402d84b6480c016846700ee2d142148e3d053a0c3402641dd839e0772097d2b1025d086e84e8bd0825f008411a842900aa03ee7a9808c8097012c31440f78976092c12c81ec81c703dc615409b858204d4050408d81c6023410d804f005231fa046c0e30436088c027837f009e10a400a808d1916026c16d8c3c8137013c55f8abd01f50236027862b011a30f404d8441025d08a61678bb4844700a4071421b8046038e02780e30436088c63f909d00362ea2111c0e30446008400b8c028447427410dc04f01c6088c64741f18d8216cc37b86ed07ae0552081c6b70ddd038e08180210206038c0f88ddd0436376c5a18148843718ac25084290436098c02a421b802e301c00f8d2f024a119c0278ee119ca3a9438887070f363e0429d8d6709c6057429f80630aca086c35687b083e3040c00b909d03e1040e0818429002a038c114804f194e006c5d68e43009e0e3c621422984ba040c214801501c6013c25082290036011c02e8eb314fe41647aa84bb1ff214f4142425d8206038c84e804f04ba006c5cf425d88b6011c027822910e6111453f9059092e16d42798aed04e20ba42f54229809e006c17f4103809e320c0718c8b085200540818c3d1d660cd45d34103809e21cc222909d174d038e958810301c608a4027825d04d200340784269897e09a4233812b099a25cc07d4269809e005c54b80f084bb2b9c1ce422981c6040c958822904ba12f472185f121f200340f9426384ee1c0a12ecae915ce07ca114c229002e304a072c0e500a908a602784bf008e08a411a82811dfa3c3407286c9018a0a6c06b40e5897a17c487c80e4846b005c60340e581ca1f12114c017178507c600f92d917a1040e214801501c6013c9588c4319062b1c56480fb00362eb207dc09b1da2097408140e381c6011c1ce40e383e203ec071909d0042376a0f8c1f101f6038c84e8223804237120f9c4670972039477486e1030e1ff410141f181f6008407180fb03e2011c2148b4503e601540098d6700be1534101c5f109721f5457c82fa83e72d142338047030d07c621481f1141e01520f8c0470256117c266818782562c5a07dc0e3085200540238ee90be204ac25c86e108120fe43ea923f06761f9a071c0e301f6011c167843f00422a3c60384970b6a0e5482c40e381f6013c0718bac827b3d4482c40fb888a0b3a071c5f104c626c2053cf510a75013e02780a71e960772053c04f030a029c2228203014e10fc893804e814f013c1d5807983063bd2027c04f00f2029c0308429027a0512027c04f014e0184214814509aa10fc7698304809f01842148145014e1354030842901c6013c8d080a681c70184214804f01c6029c0c380fb054e08d20c3c0e3014e061c25080fb088a11046098bd7201e09b40bb836917d103ee05380fb027b05dc80740e3814e3b4c21f81f0814f061c0718441014e3f6c6ed80251a9d029e030842901c605142208445030e029c0568fd91ea601cc0568bd70522088a053c0610852038c0a281f3014e09a42208229030e009409e426983e609a4071413d9c8632fa053c1f300c210a407181450882061c13480a707363712053c0a700e6029c2208187138a127c03882710596009424f9011029627146b382b30a7e04f47238e2c8597350c68b8e2d053e0d7c5754269888a080e0c38441059507ce10180e283e346a4071c3ab00c210a40a28f6303e2038c0f989c5179107ce00d81f101c60eac030842919d23d8c0a241f183e6018421481f1028907ce1d58061085205144e281f281c70184214814501c607c61d581df82ee02b40f840e39fb6038c7ed83ab03be27141e641df83be01dc1d58187138a21cc1348c3683bf3b741d540e381c600740ef40e3807e038a1e6c0e318310eae023814900f33f6c03c42a7812a399a03cc0610852051407d8079030e353c15380a71cce00946ed42a781f601e46148079030e088407dc0fb00c210a449a81448447301c60e827923ae0bf4946894c81f7088c07d807900c212842148145075609b400582a7235235ba153c53f201e052c8a08e17054d) (ReplayFast.packedGroup 6 0xf4156828b2266224c1d282e705561afc2fb86cf0cb242a48f080af0a3603e431f80bc81f316dc14582531fe23c3c08c8e928027004c06d804303860034057821a81ef3c6c901904c8027036c07b800d089a010c06d81c30be23ec424d80231b66387c43280130e0a074c6bf40f7808617c425c90f90252070c00680fe81b7010c160803d001a036c14780f9159e06dc62382b1097a03da0dbc0f9001a010c06d828f1362328c125826901f3003402180db051e26c410040f7935a3fdc2e886e901ee0fec0f640db81b603e411f92b1001a010c11a8203036e311a101c00d1946080c125cbb108860b3a101c00d0a9a2b3c02f8203008508d60068ca3001a3e0411a41b7856207140db4203858200f4101423f81b60acc11f41d38e1e1f9471e81a7053a06de25c854d1fee0f748d340f980860b0401e839c81b7003406d8c6d004235aa06dc00d089a010c07c81b71e66036c6578c7906be05148e68c46828b12a410740db808617c425c90f901f2003422681b71e66068406d82c1007a074c12582b1135a3fdc2e486e7047e16d40a241d380860b0401e85f100ee08fc24b909d0b6a1dac05e84250fe6143c1aa41b781b600340db8c8725b2003412e41b78be2010c160803d036e00340e9824b8042339a0e9c23f092e16d4211843f059d06de25e90f9036d036e00680db03a503e607c85f109360b7402e800d089a092c623835f07c6358c63c81a907522542125d097047f0034100421b80463402100c023004237620e9cc87004a316a07dc021003e34c207cc5f109360b7402e8541001a113402182c10c2603ec6b1819b03a61fcc07c8631017a213c3dd803f04b61d0c4238201047d03ee7c7804281b7008c00b92950042007c10d403d807a255a021c0fb2282010c006824b159a2b3c06d80fa8497010c125426382be31b207dc26325b2003407d8281005225cc0ea4281969207562f8837c839301944b640fb80860034643826325b2097207cc49b062a19e4366857281e30a64588406386560752021c0fb0c7e03ec0318e4900862d4c5444043808603ec031802301e200347248db31a02126c2f880f90cae35fa078c0fb00c603c417681c881e303ec031802300c239244b980f083f73fb407841c989360bd42a281c90b6217043ec404381f6018c01f8043073903ee00680fb002e305a07dc02301f60b2c7ad8973073904be5868b0b0cb103ee13192d901f604bc011800d1a02283c6d9412f84c6008407d92d90242008c00682811bb23404007812e81f703ec13140ff8046005c613400f852a07ec00780fe81f7008496c800d00462df46ec85f1097a43e406d4063801a427403180231bed03968bc80231b65018e01082b504c6427416582d7000a0b4c13b909d001a03ec7dd802300c60a046ec817301c903ee0068aef15e203ea169c061001a08dc16942d784c6008484e800d248e0b4e0118dd8856b098c2f884bd21f2017401582e3056a0afa165c00d059632bc00682d31fb6387a169c00d22824b4a165c263001a008c96c8e1e858f008c70f42bf8056480c08a8f0a8567125c17842818b6e16d46ec42638496007c13142598be212e412c426384960034131801717b5098e0068b0b161a07ca125c24b05020acc15f802504c50afe01382b3801a0acc7ed8d4c856700340148d308503092c0068c8700524ac46514269801a2b3456781f284c700347ed8dd884bb00a46514259a1f207ca125c00d2282316c0138fbd194506360c68fb4847b00346518235804e316a107c1a90479061e13680c3203905167bd8424825f11340b98fde81cb1d8422640e39422189206cc2751c05013e13a8df6805b127c58e400d801a3ef412c8187025e00b454b824a805b0964097802d030e30a2016c12f009e061c0718c13001a4b14097818701c6304c006802d01b20b3c61587790e0e007c03192dd17ad038e006802d025e061c7ef80d9885205cc0ae816f02d230745f48bd7046a0152027c259030e12fc02782c112ae04bc5e180a1025e2a6425f82c112ae2a14071404f825e00b40c3804f002e30a2027c187005a083c0a2802d002e061c107812f005a2f0c6098c29183a0a0c031870b0e121c1c3ab873f0f0e04bc250802d18260a0c54b800d009e12fc214825d087e480411c82550492098c260862b18560364072426385062a6454b82d305ae0a741f286f509761b940f6425d952e445483a80e51855096600b802c846b04848f4420f845e00320fdc309031203aa0f0c12b0a7105162148169028a01520eec5011e99061e011802c828b05cc0b7815d14ae350a097c63f0019048e141891c81b3073c77883e7034e0afc168402d81b20774016411d8da2065c14a830907720eec1e8836c81b310a401681cf0289013688186c1018d00b602680d9088a0b3c01640fb88ce061a06cc04d001a16dc107802d001a013c25f842901f60b3a026c02d001a17dc0278047009a2abc06c404d808e00b421480e4805b10a402a802d009e003402681fb046a2ed2026c42900aa00b4091804f189609646538343009e0964653844103c21c4c3bd80272226317c289811d21f900b6097802d03d20032016c42900aa048c0168445009e0964026887306ad0136027801d188500b60278259001a00b40fd8bad17662e7c02784a1210217bc3888fb71746009c02641fb8166))) (q (q (ReplayFast.packedGroup 6 0x1cf410540758c2601d40f18d9080eb01d40bd858b001a154c1158ce51bae34bc53287150e7e082a115c61303c5082e0ed81a7024d01d603a858b097e299438a873f201e2d14148849f0cfe20a45768d2f0c92194c0ed81a7041501d68078ce480770004115807500763e3c03ac22b097e00f40008075055636dc682858b094a0a446828db7046a40946c14235893e2e240fe80810cfe38346a8827905fa2bb43248315147908ae00082ab03c6377203ac4bf001a3f44115403b863e0e62000c4bf007a08d40068ca11592154c22784b31f9a049c000803b0072001e03a8e6b24be0be400386f6846b08d400b92e0824f48d403a844f1f9a14747589253007614e42988549080e1bdc0938318855712fc0094235846a00341038ca0846b003400b8207184908ae0098e1c840f113c7f741fb9466276c032895c80a300ac197822b00a1037e25d802b00ba127c049906f21263bec3ee81e505723bfc78f822d01bd07c62a691a6836b00346ff418b801a32aa0b6d0531b8d055667d8d0b1e6e3332095c00d1c35045e3c38749040d043e0068c8481b713ac0fd40d7801a33c2021c6ad2265005600a80470086117424b84230b5e108409584cd1ea21b7435b86ec80870054023804302920bb2021c12b002a011c02180cb08ce13340c586b71d6e055437283f90de9005600a849f0e6242740958f4b05ad005600a8c9301b6125c2348f9501f5005600a814b20921e5c0b64015802a035c566814881af005484e8caf002632c47218c4709562b3c566812b20a632a406b8f810086032c636853f08ce0ec4271850703161ab435b85651d6e19643cc85e102aa0adc2e68777021e045a0c5c4670dee0abc78582aa81af04ac5678acd08ce046c0f880d6802b062c0a59049031605b40a586c9080621c41b086f30dba00540b68403029608d40da8eae846b0ba40ae82c6831708d47248541208e062c00f82e6846b1e5c11a82ed08d203ea176c12b05af119c08d84cd01ae192c0f84235889a0a0c81590530026390c0118fdd05ad05b611a8f8102d90b5e71082d71c310ba60118d7e85cf008c6a642e1801a32b216ec24105b71c4472b42d79bee3a9468042d3801a3242167c54713210b2e0068c44856f119c12b85ad0bd50ad6388807e855f1bdc1eb86ec84ab003465040f3896e4464079852b0b2e0954022422b81120fa2087c5e10bd617141158431021e4b1a131c453149509769038a4684ab0b8437686a104aa03ba09ec5f30bea04f2125cde3004232b207ccde31c260bf46aa401581f216e400a423f85222e5436891d123aa2e140cc823f04964b320f1c29103c5085e12087b2840f2a546424203801a37d20fdc2bb12c50786319875483830aec4ef40ff808e064410040e38a7e385a06bc53b257a0782063c5b7040d02be1508962810b080c739805f01dd013623789f4802717c407f80e3002616dc8a085f7055e070402e84bd015e43e40fd87d70dc2085c12e804d1dfa1dcc36080c70c0a02144bc80d6809b1b8402e85f1037a1f140fb804c8423145c41641c18be212e477481c10dc2098a0a2c153028907ee10881fa8367113c0d9428f8b820a3a0b9c68502e5046e08d923e85170a8401e422589360892111c5b104450806227879283673ff40d94041869201020e0cee901fe16dc1458fcb040203fc44985b704a645b41458a870e4a070491d85bb0bee004c07182af0d6e196409384f50a3614d2066c0cd0a450ace57f8054855f011c5c542ad80aa36e2155c3f9081204ac3ce425d84ba002c13b8c9a84bb09d413e8c9084ab1a14351865909ba136c29b40e381fe17c425a85cf05de038c12a82f3065a224c3e64255896a17c42e782ef0fce43e42db8f6d0baa1bac310825d04aa3d0c292884a81c717c407f85b7150e12d42e791ad01c60924925429583d615c2131c98b04c50a3e18586cf0cf50a0600e8269804e008c5d0416d82da1132081c1031fca1bba131c80f056e189a12ec6f70db63f9211ac235089905ce3388e9082db05b4657817118b505b60b9816d1aad08d68648263195d082e7b3814284030abc3718ff683ab082c188860881ff08d4100801301fe2e2c0ea4259847e0db4125c23f06460f4418983ba847f0ee41db834f0625080607f84b50b9e17c417790f904020b0401e81f2847b250403289ca84071aa41b342018406080211ac0ff008e0752100c05b093e3d8425a85f104023db2118cc19001605c45e94071893e468c26f80708437002c17e8cba8403173c100823101c5080e02d849f1ec200dc100c4b50b9e1f9c2bb843c83a705ec8d140ff81fe074c1008013235e3022100c1d3002e004c8d78c8483a746bc0e941f39cd200e471882f683a703fc009802100362eba036c06d0029070e84e8df481ff415407f41b98062114207fc0ff008e09620dbc58b03521e7a094cb8f0fda2c8a088c4a51bfe24cc6b84109864a1032083c1071b8e09d46e8410784f209cc00540ff80262e345c581f281f31174279842081ef0c240c4811121ed036e6fb80231925010e0dc81068027004c24f80430522434c02d8fb90cde0b0401e85f10211004e021800d01b6004c07b80af188d03de02180db0386004c07b90a9047903de009800d01b6010c1458253226616ec2db8f0f1126070c65180f70495004e02180db002616dc129916d0582) (ReplayFast.packedGroup 6 0x1e000803901c6012c039829103a6003400381a1804e2f62003c04b0002038c25f803d00be001a039c04b097e00f4000803901c6017c011800d000e2eba02cc1c500e607c2003c417000d012e10580e30072068402c8bef18460d7c5ff804b097e4aac5e481a90282004c61b414187521ad202cc4bf002600e407181a12556003402c8be717e22ee45f5820702822f8a02cc0010072038c10581a12556003402d804b082e12fc01e8059000e307a02cc05904422f2c1af84a5041d088629f84a31c2d01665dd8c0117ee18e425280588343082c0d080390096000425f8235017a08846118bff17de2f240d4835f04562462110c4bf002612fc05e81a100964b949428220846b082c01c8001097e004c11a8023176508d600692e50442008c116c43f1ffa2eba110c2210b1608b4118c023176908b6251909f0985012e0258c2317fe05445f7404b80960ddc5fb40a7882e12fc21f80a7057908ae1b289228417082c49a80e28417000401c820a8443008c5d1420b801a076c570826883b7008c5d740e38072076c0718a93097e00f40068b131829023e24f805b097608a40e2929f12f2412c0474209812a437a071c039097e004c60d800d182a076c104843f1ffa2efc0c3800b01c6030c73381411805038e0ed84bf007208240068c15087e3ff40c3800b0026306c2518c1915ae082c5f2823101c5082601c8c1903b6000425f8209177e08845fa802721462f4c33f8be4844300e400083c5041700e40068ae11829082601c800d1fa23052101d0ab076a45848dc41db8072076c5d441e3832a0e0c5ca41df8a82063c823408d99ee33240468ce083b7008c000415fa16e14d2095c6c706e5049e8ed80f280e70f7442640598a7e057c70b4039803a0002003cfcd00721474227843b096610d40038126800301cc0ed812b00e600046fc8059040612fc5ad803d1625016603980590257077c82d8073000200341328dfe80e704ac03980011852078c037800d036630920f1c12b00e600046148bad00424b0c603412b800201cc0958f5b001a30ba09ec1a9204504ae25f803d00f501ce25f801303c6000425f803d00e604ac3c4813d093a1234006801b1bad04f625f8e23027a386a095cfd100e7078c00084bf007a01cc7ed8149025501ce0f1800100e601bc0d9407384ca12fc6818e2300e6082433f8220841312940398db51b02418438887490412081c6ed4209a4da36049508e0a80e702b403991a11c1605046ed41e38556000425f803d03be08240f140f3893603ca104c017194a12fc65380a109362a146508ac901e7017422783a1071613fc07941f38da6455a0f1c4bf007a00040ef81e2814f029c24741e3802e32946218ca7001a3284564844f1fde320c0a08b3d1931077e00082651eb6005c0c5407b8b6a417422484970fc2178434385cb1ea10006000807b03b7304c00682651829051e22d85b9083d01ee03d800104063f6c000807b001a005c648407b9fa246bc132800119de129425f8dfb028e077c6ce80c30b16078c0d3807b0e2a1cfc0ed8d390cfe033c6b741e38b16460c6b781a91275077e000826515ae35bc6fd80cf19dd051e132800100b3005c647404b82d6057c31c4045845a0ae2000c001008a012c02c40bb82ba038a02cc4bf007a051c05d800d153a016205dd1d9028e3f6405d418d801a30c20a3c147001a2a7444c80211811051e0068bae8097099400040458002012c022408586ce1a9c042404b84ca012a053c6871f21012e25f803d0096029c25f813d81422a12053c0170aa6028402a82eb1652029c3c48c9b25b241647de8c59034a140c64282fd2559012e00b804a817716d47e482910b3a109c21f86090296138c35682b2809700347ed8fbd1652311464281411935011600080450f5a012c0008045001a005c3c48cac814f052c0b589c71935012e02284bf056200f4025404580023f6c05d8045014e00341328cac814f029c25f803d089241742da850309e6102c93d86b724aa3fca053c00d25b2007c6aa4045817612fc01e840b24aa116c37a86e30db6029c2d58045023242dc71885d10bc9029e20586f50db61b8c22d925524be178408c85c9014d0376143922081773f6c25f803d01760374132805481bb0aac00b84a5001a2b646568497204a31c409e89c2817702ec00b8c4a817712fc0068075007a12d422484350b9e02ec17781f280eb004c685403b8026337a000c001007601d406e84a303be2fa48d0818d180e023460e40dd897e037454292e681bb2fe45e184a30bde03740d482c30d6903765e1829101ba30741158141180d03765f4818110520a942f7854d0cbe051c0d3835d136e1ad203ac001126a01d2046c53f0bde3e24950407580024aac25f803d000200ec03a808d19ae18e4067c53f094617bc7df8a64811b12fc01e8001007601d4251926d011a033c81281411aed033e5748291093e0d042a9819f0b3902362a982090b16128c04690250c26078c6b3408d9996339467c853f1eea1e642b186ad150d01d6955808100ea023466b81411b4d023625f867f00ea03740408291093e162c2f78a65054a0504388871516da350c3a4873f15da09bc0ed86490ca6033c1ae808c81bb162c03a8081001a154c25f8ae919fe33e4148849f0cfe05ac65f82fd02162bb4067854f0a32138427180dd0e3a)) (q (ReplayFast.packedGroup 6 0x414c08740bf817e008400680390002414c6eb40bf800241ac05f40ed808e04aa071c00104b6114c0188047096610dc21c85270a42172c73585eb027e040a06bc0010126035a070c0af0002414c02a40bfa0a602fa06dc001007200348298e1c819f414c17040bf80720952057c001097e00540598001097e3d2400a40a78fda0034635404b80963112043c4bf000200541758c91022e25f2025c04b193501ee0fe81071efd01ce000862b0385012e0e88c848073427400040379c9a45e2003d0530003003401c8037000e30947ed84bf002600e401b8c31000e30940008baf009630247f0843f04c1012e01c803700422eba01cc039097e004c003800d006e012c7ad8e1c809700e47ad8007000200e401b8047001a03840dd8dd68073001c0068037097e004c02580391fb63872025c039000e003401b804b1fb6386a025c04b0b6e00e48078e67097e004c0038001001a00dc1608073030e030c0bb815510e610fc71d80cf1af901ce2db82970c56128c00682a700aa45a43c587571fb60b548978e06809700e401b800700023f6c315800d010e375a01cc0391f7a12fc009800d006e012c65684bf002600340108de28097001c0008037001a18ac00b8087190900e601b8007001a005c6504037806e00e4039804b20be001c00084bf002630ac3158bc305460b040ef82bb0186258a039c0370072012c03984bf000e00041608e670186403c0bb8187002609940038001185630a460e8f3717d101ce01b803904ca12fc009800700022f0c6158c0704e603b2025c0370072012c8958007000212fc0098bc3175a0b74615404b808e00e403d800725c500de1328039008e012c0038037024e30a201bc00700023f145fc84bf002630ac31584a3096e00dc8b4404b80721eb425f8013000e00045d68c2b042e01ca01cc2651fa2012c053805b000e000416084bf093e399c8078297030e030c0c78177000e000416084bf002613ac15d84b304520dac05f80391c1a02bc6c14039800e000401c87850e1e395c67c8f37199500e625f800700020b0401c80c2817f382c6c080af84ea0d7c5184039a22a10fc28e8038814f001c0008fd1097e004c05382c1017e18ac06d40a7802e329a039c4a30c56029c130404b9fa2001c00d8ce5097e004c6ee80010c5617bc3f185c5089e3e42003c4bf00260074025818d00be001c025800d003a01cc51d81a0800f012c006801d185e12fc00991d9000e307c160862b01c62f141518073015e015406191691cce1e2c1c68c08815f01cc003801d001a012c0718bc5054602bc31582c1183e30bc25f801302ee03cc5ec8171038103ce7c080ae81c702bc003862b0096003400e8c1f185e12fc00991d900e63d8c0ab8054815f001c025800d003a307c5f580af042a2f12057c00d0096007460f8c2f17d6001c31584bf0026476403980af00aa4a648b440af97d614fc1538285181101ce006804b003a076a025c0af00960204039801d097e004c02580af1fa22fc4071883b01e608fc06140f380e612fc009801d015e2aac07f40e380e6007425f8013009602bc51d8bdf1fa22f2c61b81b704da3002057c4bf002601cc00e80af004e2f7a057c4bf000e0b047e8804b093e113c570851d20f2030c737853880e701cc05780b1009601cc05780e3097e01cc02580af107603cc16081df0185038e11f80e2815f01cc02584bf000e0b0405780f30186421c02580af097e001c16080f30186399c00e862b027230145f38bc117ee09cc09e413982822ee409c8be31db607420a0c2a123d608545dd40f3a3b603cc03940af8096077c03940a7887e2952039c0730582012c25f80a7030e050403940a780e6029c7e884bf0582030c3158013057602ba0a0cffd087e079a01bc0370a3a47fc21e413997ce0b5431c40a780e6012c00e8fc515ae04e421f8f910b8a029c31584a30282395c8fe871682832f0479b8bb88273012c7e2807315c218ac25184c5003a009c4008bb6814f2f24611821517dd017e0238148809712fc009801d046201cc025805f0f161edc31584a303e604e202fc0a7009601cc0239115087e017c3dc404b803a029c0118ba500e618ac2518bb322d21e143878191050205045cf89b3009627ca0a0c0a7097e01cc1608140832301cc31584a3014e00740118bb3174a2eac0abc1c722d1029e25f8013003a08c40ab801d008e029c0c8802314fe0802053c157003a011c01180a7003a008c03981571756126c88a87870e921b1c397880b1745055e3cb84bf00e60b041038023041202fc3158ae115ae055c0d1892a84130074214822c840f01cc00e91150f0a0a040118bab17663dd47c08ba283e31b4481c40f3808e03ca0f3c62b094644543c587b704b906ce1048a468283031401b84b7002643d2039c00724da038a025c267174500e60f38538800f001c071804b007212740c18547052220a40a19015216a0f6c5a880848073003401c800103b6012c00384bf007a017e24d89c30be612cc02f9157049e089434282e480970aac01c80e30416012c955800d028201545f58bc5186201cc60f41418416001c0d9804b897e004c00080390416012c0a0412b893604aa0a0d0cd00462e8c5d28bb5173e01ce0a8835f03520502025c05d001a001c1058039097e00f425d804b03363f4454e8ee48097001c25f803d0d79) (ReplayFast.packedGroup 6 0x6fe00d80e0823f047c11a4179844202bc081853f094e0a1209ac13d020e14fc22c40f782f2005205ac0b500290376160813503120ffc07b80dd03de06fc12242b1895e004a054c0f30152080210ed21f043a03ba155c18901b905161af814481573064055820880ff099403f42539fbe0782109c15302d208820b0c1610425075612985b711262a1c1d68f0f1fe20754392927c850f2a540704279865209e206fd06b01bd056e0ad8952850300741e042118a920842134c26905e109e6190835a80af483c02b4237802a08da0f6c4bb03d909be01181da84d31244009426787ce09fc168410987a60422023c36f039e06a40a88047102607ea027c74903a10006000804e81b3000406c40fb800203ea097c001025d039600080e484cb0004378426380023c220acc00102b1090e00082428427000410942618002477a12ec001153d096e0008aa084ab0004593424f80021132125c001159908fe0008cb0846b00046e0423180022c2a116c001172d08ae0008bb0844b000463c4221800231b210dc0011731085e0008af0842b000431a420f80021642106c0011bed082e0008e0484130004701420780022d8a100c001195d07ce0008b9283cf000461341e1800238620eec0011c3d076e0008db2839b000468041c7800235320e1c00116fd07060008d58836f00046ab41b580022f6a0d0c00118b506460008d26831b000469e418b800238820c3c001186905c60008e2a82db00046d04167800236fa0abc0011afd05560008d1882830004667413f8002362a09ec0011ad504e60008b24825300046c4412780022fb208dc0011ae5045e0008e26822300046a9410f800230b2083c0011bbd040e0008ca881ff000471240f9800237f2079c001186503b60008bfc81c7000460b40e18002376206dc0011b91035e0008c0a819f00046ca40c78002379205fc0011a6102be0008c86814f00046f3408d80022d2a043c001194501ee0008c9280eb000456740738002330a02fc0011a1d01560008cda80a7000467340518002343201dc00115dd00e60008d06806300045e3402f8002311a006c00119e5002e12881dc800f150407740018002008c00384bf0026036a000c00120a6002c018800d000200bc04e8467039e001c25f8013195a127c9088093163a1f7490a901d00a2059c07c8e1307ce259a018c001005e027400581cf00be001c25f801301be325a017c001000e00bc25f800d20a601d2005c05f000e00bc25f80130002029c625803b20d60052003c007004600048298007001a12fc000800b013a00540308039003e00846a582371bad002e0038023005e00e400080af001a33fc0188453096610e42e2800b0002114c01884b30872174c017803915d2038a005c039005e001c0068cff00c2128c00084bf018233bc131862b0c8e3392003c00120a612fc000800720d60054009805f0016037c25f800120d6005402a800d0c56128c0178d0922d21e2c3ab8053198228ec03d4053894612fc000906b002a015431591690f161d5c3c3879b05d600e4017800d19fe1584666808100f5002e02f84bf0002001c83580150026037c000800720d600bc06b901d0016127c733805f097e005423384a3002633d40298cf119c20bac220808d22e6059c10d8a66800f000482984bf0002001c160801500be062c006807318b208dc0434073801a00e40138ca0800f001c0008073013a0b4a053c4bf0002027400a801301be31f203dc2d519f501ce01782ca80a700bc01c800119de41ac621402f800218fc017404b84ae031a017c053005d011e1ba8a0c805f012c01780e1001a01dc25f80130002011c2c59053195a378c70082bb053e09cc4b08a3500ca0a644ee816b1c25012e0258053804612fc009802f01b5011e017800d008e12fc009800120a60524714404b800241ac053802f809618ac017800d0002014c82980211b8d014e025862b005e017c070800d00ee011c25f80130002414c6ff8c9116be162c24f82bb054a25840298d3b1476032c0058aed02d60832029c4bf002601dc01782bb01c2003402f804b0c5637fc2c582a512c201cc0b281b713ba35c40c08065020e28d2017c0bf00460004835800d097e004c829810f08ce096c943802f004a39ec62c404b80a6003425f80130002012c03090530495012e02f80530096038400684a5097e004c0009053195a378c7148e010fda45a46c3878b01021d5c709829f1e25014e000905300a6003401c80210046375a029c0ed019e1294029800120a6017c070800d01e601ec040812914320a6451d80ed0546012c0e78077008e12fc009858b1b0a119c0d4811b0d920fcc15d8b51039a285a03dc00120a603b415180e1019e017c025800d094a03fc03d84c681ff0004829800d0b1638440f08f1281e7017c025800d010e062a076c0e10096017c067800d094a00048298c91036a04448b4808100f5033e00080ed20a6033c02f80e1001a12946f087ed22d235a43c580810eae0b546e840ed81e60002067c04b001a05b4000407b8f0e1d2403d404b817e008c025800120d6029e25f8013019d012e07f80210002414c07080bf01da0004835800d094a01dc0c580a722d21e1c3c287490e1e153402586b5034e3dbc0138c5881ff02fc01180fe81db000425280ed04e20a9412d844b1fd103fe000906b01e7)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c2c2404b801200c400980f3036a012c7e8816e8097002400981870062038c02591431476049c79b824e8097038c076822b008f09dc358870b0df2394201bc28501ad003e7ed822b00423ef406b400b8016003c01b800919ea436410440378012003c04e876500a1003e00480f3001630640528bc88017002c00790d90c260b0400a80df21b2119c04580c700420802007c00908c60142005c0091792039c0794009a4f2012c00582b1008e08fc004807b072e003a004c009049e002c1588037047d0026004800b040201d41258b3c808f012c004804700ee28ec02b4077808e002403b87110e920ac405c817080ef002402382b11eca05c202bc025036d011e023849f24fd011e03b8199049e060c0a580570562011c01b813e80ef06540c780250321015e14882c1007a04aa01bc0371ec9012e040804b00ae00240c28077049e05d451d81b700fe03cc234802703b901de1588009030a05c4733800b00ee02a407980ab01b2394437c87171c5a03fa03bc2b1001205c415284ab1cce403c03e87110e9201dc05681770412202c0944077856200240b882a5095601f4388872b007e403c0a5807702ce01fc33f81290352254a03fc077007e399c06182b1201e0a5c02d81d4808f06a403b82b105760d7c09b872d0e2a01fc10583e7053e011a03fc077095601fa025c0810b3200240058457009632940a7801d1765012e363804a810349e4040404784ea011a040c009020a0524063404f8476099a026c54b0d4203ba025c4610b6e01348684009a4f2002201bc04f0e2100a61c8826a801302d402b80bd0166002414b82b1009500260599053005217bc15284ab00ae002401b816d01b603e484080c10e22046c3a480ba806f00a415284ab00ae00247c685ef054a12ac3a48a9501c2033c060877f027a14f4040824f08da0d7481e8036816702cc014807700ae002406180e31cce035c54a8749019502ce01482a50956015c0048077007e030c03e8e670e221d2400e80e1152a083201bc027017d00a603b82b10576015c00482350316082c14f802920a6030c0c38e67014e08ec80e893f049e1acc12340298562002402b80370052029a01bc2b1052e00dc0e98a3b0166093a05ec0b5056202f40c582b100ae41ac00e8186817b015c8358291016a002425582a50bde02f40f380ed0182049c0e980270369032e15284ab1f1903060d48fb7056902f62f782a50956015c14880b5001201f4388872b017a074c51d80c1003a055c121813a81833edc31c40bd816a006400e81c68177020405cc1d1049d02d67ed8056816708d408b8145027d015e0058057016642740434057801608ac00c80568167009c02bc00b0342015c05792d9010700a4043405780164b640438057046e00741154057856207a2007c2b1001608fc72b807a8013003c93c800b0012015c1108f8100c3009c0d04057a4f2003c158800b047e12ac15285ef1f6e3e32007d2790012003c49a80b5003a038a01bc0270381003e007801d0011003e93c82c1016a003c01b8ae1036900de0138008801f0b0405a927900120ac400e8187021e0b6c0c382a30e920de4093803704e240ca004d2b1001e0024005849f010d003e2488009a4f2002c04382cb0012083416a87110e92003c143403782ee20a41e4400f841a05d4807824f02ee000412190e4801300240e3800b010e02b43a8802501c10026158800b001e002401b80872132083201bc00b0562003c004916b0172323a007c18b22d6329a004c12101960b047c0800b0012021c0ab82d50e221d24405826d049d00260058f81095a45ac5638ac918d2395c388874910162a5464c8c8303120c24004800f04524522005d279001600dc02b8017259e03ca02bc01f006e06dc1188148806f002c00f8037002e06d201bc00b002e00dc093825b010612ac16e80bb14b2038c12780ed03120ffc09081ef01ba069c27480d6806f002c00b825d04b6032c041806100ee15347c080bd01da05a415285ef004200dc06b827104fa093c1b1817d23d247047b79149123e044c02b4083a4f2002c1588017030d002e0ad801f0562002c0e080232056062a005c15b0166002c0108082816740ac0cb400b81823d4c005815b023a056c00f80f7016611a401181c68167049405980c104a2056c15285ef006e09c413e824f00460c248f4914d063a055a07bc0b3001612ac0ad801f032218e409282a523d2093c130827d1fba01f2059c0c104a2002c255815b0166498c07b817f0a7e29641568e0f219505fe0ad800b023b008c23481dc81ef049412880f70556093c05d802303b902ce060800b02b6007c0db8a591ea60642005c1970166008c0ad80c104a2498c005817f1c9207840ab81db12a206a4388872b023902ce724802102b6020e01180e0801702cc0058082832f056c00f80c105a62a9c05f415b8eca030601180c0829f16dc12b91c68183118c00f8015029e071c10680c103b5053e815846901f50306060814f02d2055c0bf81dc818301dc0308015018206e4129411d8a0204740ad824e823b126c0cb811d0da2170a16bc021019d0b561658e57041903fe82980fe85a712ac1528e551ffd0b2e158818a858f3d4c00a42c38382081408842bd847e2a14081416f813a061c542810e82bb05bc0ae8154856f008c11542b3853200b2122c4bb1311) (ReplayFast.packedGroup 6 0xf9c06380bf02ca0414046836f039e01d40d280af124a048c01b808905be10cc0274075806e0dbc0e790711e4100b602e83868007000c0168501002a096c12e92a8805b00b401281b4805b000c0fe836f039e00dc00a809d1c920e040008013005a0cac1968455045a08c4145806307ce0bf415c8a50805b0524001c0030026002a001c00f000600b401b809d03fa0dbc040829a805b00dc0168021006e00ac04e807b002608fc2338e7b00ea017417181fd0976414c412824d057e410c5cd85850a9a05e2001c00f039e021484e8002810b073c20b80688107008c000407784f609fc03d406b80ee0002034c00100ee000402380690aa641bc033406980020196013806480cf007400740478aa6011c007803700020794027806580460682027c0270001011e00e800180060384023808700020a5c02781e7038625cc24f8aed09ea00640e3404fa422020a023c0ad000618fc0704003800600940e34003808e28ec0014047808e0834041809d0036079a023c001004a071c023850103b9011e1278003008e076c0b585530106004c06f80c0808f000c01281c72286020a01cca95054239743a9804e800707f40238086800302cc0438001041a033c834400181b2004c059808700d201940338003010607142a68001049e0604071400380d20834033827301c216dc03280b3010e020c24f81c312e600e457681cb09763da42a4851700062e6c2c4403980d208340338065017202cc043827301c2127c04184bb00ba070c4b9806b01de0a3c01c900b23ee3da2035c6c90c1d01a604181c312e6033c0fa80b50315019e0e381db002a079c085806500ce033c487801300d2062a033c1c703b601ac1278163002a079c08580650166021c0e18973041a021405c898f121e019c95c8aec80d7004c0c581c703b600540f3810b00ca02cc04391ef03ba01a4035890e80d3020c0428fd100d20832035c1db002a079c08580650166021c0418097041a02144d386c9019101a654281e080cb01a403281c703b602cc043801501060214106828d019e0a241278def01c245640b1813105fa248419180dd1ce6090c4b240698166021c06c8291041901960ed801503ce071c0858083097602cc043805d00ca083414680cf049e058c486806b01ba0874121891080cb076c00a81e7038e042c059808700d202ec05c806503320ebc48b891303ba155c48a4069802a079c04184bb016601a40434085810612ec0598087002a079c04780cb00d307142a680dd0ed243ac0a1806900060aa41ec808512f606fa06ec54d038a12ec02e818100d6019419f80ee819703640478015038e0b040ed80b3010e079c0418157017602e40a6806503320a4c1d781dd01c2032c11d89451292155c4a340d98166021c06c8082811f02cc043808301ba07142a6808f01c720a40a140dd811e02ea06cd1430176064c05c40cf8106025c066c0b3010d023e067814b010612ec02e80150166021c24f82290026062c16081c312e6033412780b90a9a450c04780ef1e32419c95c8fd1000217cc080852d1d6e0a840fd91250cd6179a066c0150166021c24f81c312e628ec3648aed23ba033491186f6819f076c1f283e724d6093a065c6c306b237bc09840c99356155c4d440b983b6055c05c80b3010e0054060c1e703b6093c1f381570582090c0008013031617bc40582a11cba00a43a986ad009e06c407040bd8392290205dc1db02ae02e40598087002a02ec0ed824f07ce055c1608083097601740f3900f093e038410e824304763bcc35989ca817702cc04381c312e60a6424f88291ed22bb205cc0b3010e052c0a9853303b902d65428fd103c102ce00a80ad802e079a004c009042d02a600481aa811700240d640838012073203ec0090281017e004805e80ab002402a40538012014a028c00900a100ee004803a80630024018402f801200ba006c00900190056009912d0029011e01080e0802b022c03e80150106008400ac037013a0054045807b00fa008c106401580fa022c01b809d002a021c0578027046e068200ac0a9007e002c01b809d002a01f4023826e815301f40458037013a062c0538027046e070202cc0590316008c11f405980b20a8413a803f001600dc04e801520a602ac08f824107ce119c3aa82d1047202a2055c103040a0882054c03704ea027400a802b1cf6394437c870b01ca0184043405986de00dc04e801500b1022e89680370026027400a80de8103485401b407fa42200da03ec45d084101ce0b08165034100e619c833706660c9c01c404b850602ba01cd07f03d900de004804b002a0154006801300be00e412783e7006e00bc14182650042014c120875505a208e44ad4037801200dc84e81cc806f002401b80511dbe01ca01bc0090026012c15d800d00be0a8401c824f002a01541f3816b00ee049403e8141040a00da03ec17b0192403c4ed80eb069e401a03bc00900e500e6004909d039a00e451d8073804e01ca01cc0090071012e84e8009039a00248358039804600ba01bd0530071002e0058170801f002400781e70062012c01b81b5111a0ada01bc0090062012c01b81271ec6007c11540378012004c0c380f3001e079c0258077021e129c018825d0142038c29f807d054e00da03ec00f056e079a03bc00900623f1415b404b801e079c013804a80af)) (q (ReplayFast.packedGroup 6 0x142c085490a9611cc3f7805d15823adc021827901d2273a021c5dd0b3e05cc37b402f837a160c372803101363bfc0de9235097600e42c186e50b0215242a5803101361fbc01785350a0e19640228eb7008501160de84bb0b0215242a59235006200bc01c85830dca045429a85070cb201642e6865509f603a413c402f807200ba021c0450b3d00be0de84bb0b02152401890c50a6a14e422d802f1f3a498201cc1bd0b061b9425d85810a9243bc91a805d023242dc090812d006a03441668090806706f491a84bb014646e489b803915f20f8401985828073028c0de9235130212ec917400fa4f2003a019c52d08f5003e02980430066013c295804709b206f491a80311c8612ec153851f00aa003c288803900ae1adc32c914903f2088c02c84fb01d208649248f4280b30fe420486550121015e018804f054e00cc02184d900a60154721800f0072147c0de923509761bb437b82af0dba102432c80910caa088a02ac09b0062150424d82030d8e0a5437b4053837a48d402180330c9619c433a851f0a521bdc2f582491d0d013e28e8032808f010c01985291fc1010e7e982a7007b44b47218067019900e600b824a8067026c02e803305c600c40de90c5013600cc85580a31c863e8c91b85830dca12ec8779235045e12ec1278039047e080415c83250466212c0554039802e003a019c22f037a160c37284bb21de00c4862915f2372028c0e7824f006608b443581391e6e07ca019c1bd218a12ec2c084730b061b9401c8033006a15242a590ef246a3a1c85b914909f6068c7a18306807300d40188095091a0e8a018c7db002500a60ac878302ba06da012d27901d9006e04a8e710029002625d84b9095a017c004802d006e001e00b80308007000c01e80150076001c7328097040e078c1c4400780a2000c01d805300264aac104820b023608147e880f88007014401d8015111a014c00980030c72001c01d8015111a000c7ed8001003a278c0764007846a059c1028fd10559000e028801500a6004c24f8003000e04fc01c813d052e04e412a8340800f0144001803f07ce09d41608fdb00760054446800100a60dbc0a8835f003600a403186b305b21d64003823b047a0092003c03b002a014c0098051014e202c3a784bb000e031c7e88134805301441af83e704ea00a405e8ef280530144029836f0076127c02d84bb0439009651387591451006e0288015093e0a5c20280130036086c1a0401b86be05441f382750bde0a840218028802b014401d8015054e014c1b7900f030a067a00acfdb002a013c029801300a200ec00d8105014e04f40ef80c71e6e028406d401b804a005600a8053002601440c881c102aa02fc00d8111008e08140db40478462063c1bd401b80a2004c0e0805302aa4a843a5872d003606cc01d401b80a60554028835f007602540098fb500de052c0db82c31cbe3df200ac0510006014c7ed81cf06de011c00a803f00360522029c01300f23f6c01d8f630002037c033401b820a006c12e40519fb6014424f803b00b612ec114405180a2014c127829903322e1451d82cf049e1b44304824f0da20962029c05113d600ea028c03b00a60264028847d2365014e01d824f0d060acc033800080a31664127803b14761a0c14c849f00b644bc25d80ef0b5216cc2a4804f025d00ee00692790075001e24f805b03c6001a01dc01300bd003693c80098c2600dc0188009001a00ec06180551cce014c11d80510532093c15d826507ce24fc359895c80a300dc06180711cc601aa01dc009001a014402c8053201e05d40bb824f1e6e01f2004c49f006e00c4004909923423f64140400980ae127c148803b00120d0202bc291007600247d9806a80a3014402b806f05222e54853806a80af014402b805300b300dc00d803080af00dc551402f8ca644d2016d279005d005600581cf033e403c00d80c68017000c1278059006e0acc0098059006e00ac04e80150006093c005914b038a1534154802d00c2015c15c8eff046601a405890671f3a14a42f3406989b2419a02bc54d038a12ec015805680c3027425d802b0a2a16145cd8efe805b14ac833400b802601a40058059006e126c00a806100ba12ec0168541045217cc7628ead00430414010824a80d301840098059006e0274034823f00f6414c0bc4069839e020c02c8061002a141407d406180c201640e784690105018602c8037013a08dc0e7806900c20002034c46900b3000c1278059001e126c0f84059839e000c1278069001e096c12e912f1fc60a64284805880d3003c03484fd0006093c0e78001056e11f4078800e80d3003c001824f0062017412d825d039e01b4000802300d208aa036c67509ed01a68b7800e80b3020c115400380b2003c00180d704ba06ea032c10924490166001805900d200540e7806d010201fc03240818a020052034c0370056027406d827500d2278c4e88093027a098c1af8013014e0a842f792a71e7101a600a81cf00d201b627e800080d3008c0574059800601a40368037013a036c00a80810a0a0162040c037018e024c790817b027a1a3c0098107040a029a036c06903ae00da034c00300da073c234801300d2002a03ac27d04ea01ea036c015006e0174046810500ea024c25d808109e601b2040c037013a036c02cc01300b101d601b809d01b6) (ReplayFast.packedGroup 5 0x36006927900bd004693c800b000a0092007c2691311001e2a980050296084c7678072800b49e4002800f005a0b1c003400f807600160e7800510d60b04195800f0022028c04a8020802300c40de84bb00920e8a002c01b039e12ec0de8e43006248d40078033000a147c04d80110a5614a401780351d721f443d3820f14461f3c3de9137012a1e5c10a824f007a0a6c5094035897606f47218031246a003c01980050a3e026c28e80110a5614a400d802f042201740e78a25041e1eac37e80351d0e13ec50f928704be0d4450d86f50dee15dc3388039049e0e148058301142900e61b7839f07d60efc50e402f839e0cf4017820f0f4a1f2c01c899f006a0d241a28e8704be28b201cc34b21061844345834d068e267432e8995132e266418789a0805f266c1a68a24803706f491a84bb000a0044295851f0a52026c01881cf00360c5c18d808b0e721eac107802f006a3a1a017c02f14ea0d344dc402f868a0d1c4df401b837a48d425d8005002214ac89b8095013600cc00781cf00363ae43e387d10fa61ccc74187a70dfa083c017803913720f0c86d83ef06de00f414d89a8807b01dc025403981ea022c05483bd079e0f1c1e1813314ee3a84536402fa26e02540e78409080607ac127900500ea0a6c51e89a913ae035407a810c8037006c0de923509760014008852b226e025428f8529013600cc0078031039e00bc52e803914ea100c12780750536293a01cc9bf01ea0f0c04587350e6e1c8c3b7810d006a436c069836f070229ac1b891fb14e500be0de923509760014008851f0a52026c01880351d0e00ba01ac3250662024419d81fe805f073c10787a30e66006c04d8031005e022c1de83c30572296a017c0050a3a0044295801b0a52026c01880f5135e1bd494386e51dfd006e0de9235000a0044295851f0a52026c0078e43039e0a741e58fa3006a3a1c00d831b01ea00bc75c89bf1376083c3d586fd07de0b244e0402f87961f443e987a70dfa083c4dc83ef059226f200dc3cb00361cd439c87370f961d0c3d5876f041e00e40179187043e26fc53a8a79058a010201cc7cb04be0cf475c8a7507de0b2453d402f945e06bc4d1401b8796022a008c033037a48d425d8005002214b489b8095005e00f2008c09b042200cc00781bd246a00e4239801b0f2e004201cc53b025a08440de923509763c748a986dd216e024411382331d6e179a017c211037a48d425d805d08b614ec01781470a96013478e402f825a116c10881bd246a12ec23981f722a61b7485b80910b72089c11985e6800b3f4401781bd218a00e491a85830dca12ec0488539081213ec7d1803502be))) (q (q (ReplayFast.packedGroup 4 0xd4016402b800600da012c04306b200e200fc00b0027007c016400d8f6a0034913800d08061b4424d8013074e3be2009c00d06de0144368887109364774306856b004a17d42f98001016e3ab2006c7b50d8e006c00a80130936001477c802b001a066a015c6c71f9e006c00a80130936001477c80370096066c0158048807700dc0058224803b0014004890d003a249201cc03f026100de01f803a80231174008403588ca0042019c033002100ae01580108053006c014403188c60042017c01b034100b600d8190804700b40018023006100b60168faf005e001401a402f805a3ebc00d80370032002a016d27900710076023804480374b640028001000a006c00e800a801f0024007401b805a089416b801b25aa0002016c01b1af2000200dc01b003a004200dc03d005e008c112400d805a006a003c0070019012e0168064801f00b4007800c80930aa400640478aba0032022c02d0e8d010e07e800c808337bc006403d9842003201dc02d018900e6016820c806f00b40c64035805a05b2019c09f001900ae015800c806300b403d402f81260032010c92900422432016c00d005a027400b8010805b003405280050006004c01682bd001900b67e8800c804b13f424a856a80430764492401b848a003693c80370026004400680170059) (ReplayFast.packedGroup 2 0xe2004c003005d000600081cf24f2002c015927900360054004800d000249e4005802307ce006c0e783e50082003c014819d004200e401283531236248490e892c800300140009279003200b2000c0010066004c00840018002009c0188012804f134c008c01b002a0892000c027006a00440004027804e)) (q (ReplayFast.packedGroup 1 0x2c0048003040200ec003800080130044005800f02160022008c00f000a0042007c005002e007a000c00f033a00044928041000a006c00e890d07fa) (ReplayFast.packedGroup 0 0x18a690001000e2488001801a006c002800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27580 : (runProg 6 (evenMask 217) (s27580,get4 s27580 0) p27580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h47 h52 h54 h85 h108 h111 h116 h118 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27580 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u2 Z897 2),(R Z5180 u124 124),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u128 Z1647 128),Z6791,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u118 Z2797 118),Z7658,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z331,Z4320,Z331,Z331⟩,⟨Z1107,Z5958,Z1107,Z1107⟩,⟨(R u101 Z1898 101),Z6948,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z548 91),Z4704,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1330,Z6190,Z1330,Z1330⟩,⟨(R u108 Z2156 108),Z7129,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3351⟩,⟨⟨Z705,(R (R Z4861 u8 8) u112 112),Z705,Z705⟩,⟨Z1509,Z6546,Z1509,Z1509⟩,⟨(R (R u111 Z2430 111) u112 112),Z7356,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩,Z3666⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z4034 u8 8) u120 120),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u27 Z945 27),(R Z5282 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1760 u66 66),Z6831,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2850,Z7746,Z2850,Z2850⟩⟩,⟨⟨Z387,Z4424,Z387,Z387⟩,⟨(R u21 Z1152 21),Z6000,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1959 37),Z6992,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z604 108),(R Z4755 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),Z6258,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2207 111),Z7190,(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z3433⟩,⟨⟨Z721,Z4935,Z721,Z721⟩,⟨Z1537,Z6714,Z1537,Z1537⟩,⟨Z2541,Z7426,Z2541,Z2541⟩,Z3756⟩⟩,⟨⟨⟨Z161,(R Z4112 u124 124),Z161,Z161⟩,⟨(R Z1014 u52 52),Z5443,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1819,Z6890,Z1819,Z1819⟩,(R u57 Z2926 57)⟩,⟨⟨Z403,(R Z4500 u120 120),Z403,Z403⟩,⟨Z1201,Z6054,Z1201,Z1201⟩,⟨Z2028,Z7044,Z2028,Z2028⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨Z665,(R Z4787 u8 8),Z665,Z665⟩,⟨(R u27 Z1397 27),Z6358,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7236,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3475⟩,⟨⟨Z761,(R (R Z5051 u120 120) u124 124),Z761,Z761⟩,⟨(R u27 Z1558 27),Z6737,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u118 Z2585 118),Z7466,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3832⟩⟩,⟨⟨⟨Z247,(R Z4164 u112 112),Z247,Z247⟩,⟨(R u21 Z1044 21),(R Z5591 u112 112),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6917,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z488,Z4584,Z488,Z488⟩,⟨Z1239,Z6114,Z1239,Z1239⟩,⟨Z2112,Z7083,Z2112,Z2112⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z682,(R (R Z4819 u8 8) u112 112),Z682,Z682⟩,⟨Z1470,Z6462,Z1470,Z1470⟩,⟨(R Z2351 u38 38),Z7297,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3596⟩,⟨⟨Z806,(R Z5112 u124 124),Z806,Z806⟩,⟨(R u91 Z1597 91),Z6764,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7533,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4004 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R Z5191 u124 124),Z914,Z914⟩,⟨(R u128 Z1651 128),Z6797,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R u118 Z2801 118) u120 120),Z7689,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨Z347,Z4336,Z347,Z347⟩,⟨Z1133,Z5970,Z1133,Z1133⟩,⟨(R u101 Z1903 101),Z6953,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,(R Z4720 u120 120),Z565,Z565⟩,⟨Z1350,Z6198,Z1350,Z1350⟩,⟨Z2160,Z7139,Z2160,Z2160⟩,Z3376⟩,⟨⟨Z709,(R (R (R Z4886 u8 8) u112 112) u124 124),Z709,Z709⟩,⟨Z1513,Z6564,Z1513,Z1513⟩,⟨(R u111 Z2434 111),Z7371,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3691⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z4042 u8 8),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u91 Z970 91),Z5316,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z6842,Z1765,Z1765⟩,⟨(R Z2857 u120 120),Z7785,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z391,(R Z4444 u112 112),Z391,Z391⟩,⟨Z1180,Z6022,Z1180,Z1180⟩,⟨(R u37 Z1971 37),Z7001,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z608,(R (R Z4761 u8 8) u112 112),Z608,Z608⟩,⟨(R u91 Z1382 91),Z6285,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2251 108),Z7196,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3441⟩,⟨⟨Z726,(R Z4959 u112 112),Z726,Z726⟩,⟨Z1542,Z6719,Z1542,Z1542⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7435,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩,Z3763⟩⟩,⟨⟨⟨Z176,Z4128,Z176,Z176⟩,⟨(R u116 Z1019 116),Z5454,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1846 108),Z6895,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),Z4520,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1210,Z6064,Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),Z7056,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨Z670,(R Z4797 u8 8),Z670,Z670⟩,⟨(R u27 Z1402 27),Z6370,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7246,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3519⟩,⟨⟨(R u111 Z768 111),(R Z5070 u124 124),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u27 Z1566 27),Z6742,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2621 116),Z7504,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3859⟩⟩,⟨⟨⟨Z289,(R Z4176 u120 120),Z289,Z289⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5615,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u37 Z1879 37),Z6922,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z504,(R Z4608 u120 120),Z504,Z504⟩,⟨(R Z1250 u120 120),Z6132,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2138 u44 44),Z7089,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u111 Z3257 111)⟩,⟨⟨Z686,(R Z4828 u8 8),Z686,Z686⟩,⟨Z1496,Z6488,Z1496,Z1496⟩,⟨Z2374,Z7311,Z2374,Z2374⟩,Z3613⟩,⟨⟨Z815,Z5128,Z815,Z815⟩,⟨(R Z1628 u64 64),Z6769,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7555,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z5212,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6818,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u118 Z2805 118) u120 120),Z7699,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨Z352,Z4372,Z352,Z352⟩,⟨(R u118 Z1137 118),Z5982,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6973,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,Z3105⟩,⟨⟨Z592,(R Z4739 u8 8),Z592,Z592⟩,⟨Z1356,Z6225,Z1356,Z1356⟩,⟨Z2168,Z7173,Z2168,Z2168⟩,Z3384⟩,⟨⟨Z713,Z4908,Z713,Z713⟩,⟨Z1524,Z6594,Z1524,Z1524⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7401,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z5419,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6854,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨Z395,(R Z4460 u124 124),Z395,Z395⟩,⟨Z1184,Z6034,Z1184,Z1184⟩,⟨(R u101 Z1988 101),Z7014,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z612,(R Z4767 u8 8),Z612,Z612⟩,⟨(R u91 Z1387 91),Z6308,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7207,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3449⟩,⟨⟨Z752,Z4979,Z752,Z752⟩,⟨Z1547,Z6723,Z1547,Z1547⟩,⟨(R u118 Z2574 118),Z7444,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3787⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4140,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1027,Z5510,Z1027,Z1027⟩,⟨(R u108 Z1853 108),Z6903,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z455,(R Z4544 u124 124),Z455,Z455⟩,⟨(R Z1222 u8 8),Z6078,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2061 u112 112) u120 120),Z7068,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,(R u118 Z3204 118)⟩,⟨⟨Z674,(R Z4802 u8 8),Z674,Z674⟩,⟨(R u91 Z1422 91),Z6393,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z7255,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3540⟩,⟨⟨Z784,Z5086,Z784,Z784⟩,⟨(R u91 Z1580 91),Z6750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2627 116),Z7513,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3863⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4188,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1095,(R Z5677 u124 124),Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z6930,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z510 u66 66),(R Z4652 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6140,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z7109,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z690,(R Z4840 u8 8),Z690,Z690⟩,⟨Z1501,Z6502,Z1501,Z1501⟩,⟨(R Z2379 u112 112),Z7334,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3619⟩,⟨⟨(R Z827 u112 112),Z5137,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R Z1632 u64 64),Z6777,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7637,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z4022 u8 8) u112 112),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z933 u66 66),Z5235,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1726,Z6823,Z1726,Z1726⟩,⟨Z2815,Z7733,Z2815,Z2815⟩⟩,⟨⟨Z383,(R Z4406 u120 120),Z383,Z383⟩,⟨(R u118 Z1141 118),Z5992,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1938 101),Z6982,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z598 108),(R Z4751 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1364 27),Z6250,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2198 108),Z7180,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3390⟩,⟨⟨Z717,Z4926,Z717,Z717⟩,⟨Z1530,Z6624,Z1530,Z1530⟩,⟨(R u121 Z2519 121),Z7409,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z5431,Z989,Z989⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,(R u57 Z2916 57)⟩,⟨⟨Z399,Z4480,Z399,Z399⟩,⟨(R Z1196 u85 85),Z6042,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z7039,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u128 Z3187 128)⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4772 u8 8),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u91 Z1392 91),Z6318,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7228,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3467⟩,⟨⟨(R u111 Z757 111),(R Z5005 u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1551,Z6732,Z1551,Z1551⟩,⟨(R u116 Z2581 116),Z7453,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3825⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4152,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u116 Z1033 116),Z5536,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1857,Z6908,Z1857,Z1857⟩,(R u121 Z2945 121)⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨Z1229,Z6096,Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z7073,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z678,(R Z4811 u8 8),Z678,Z678⟩,⟨(R u91 Z1428 91),Z6454,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,Z7270,Z2342,Z2342⟩,Z3564⟩,⟨⟨Z796,(R Z5099 u124 124),Z796,Z796⟩,⟨(R u91 Z1590 91),Z6755,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2676 116),Z7523,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),(R Z4240 u120 120),(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1100 21),(R (R Z5771 u112 112) u124 124),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1894 101),Z6938,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z531 27),(R Z4684 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6170,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2150,Z7118,Z2150,Z2150⟩,Z3326⟩,⟨⟨Z701,(R (R Z4852 u8 8) u112 112),Z701,Z701⟩,⟨Z1505,Z6534,Z1505,Z1505⟩,⟨(R u111 Z2424 111),Z7345,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3644⟩,⟨⟨(R u65 Z866 65),(R Z5162 u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1642 128),Z6783,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u101 Z2740 101),Z7646,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z5184 u124 124),Z898,Z898⟩,⟨(R u128 Z1648 128),Z6794,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u118 Z2798 118),Z7661,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z332,Z4324,Z332,Z332⟩,⟨Z1109,Z5962,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z6949,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4708,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z6192,Z1344,Z1344⟩,⟨(R u108 Z2157 108),Z7131,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3353⟩,⟨⟨Z706,(R (R Z4864 u8 8) u120 120),Z706,Z706⟩,⟨Z1510,Z6548,Z1510,Z1510⟩,⟨(R (R u111 Z2431 111) u112 112),Z7360,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z4036 u8 8) u120 120),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u27 Z954 27),(R (R Z5294 u112 112) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1761 u66 66),Z6833,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2853 u120 120),Z7757,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z388,Z4428,Z388,Z388⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨(R u37 Z1961 37),Z6993,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z605,(R Z4756 u8 8),Z605,Z605⟩,⟨(R u91 Z1379 91),Z6260,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2209 111),Z7192,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z3434⟩,⟨⟨Z722,(R Z4945 u112 112),Z722,Z722⟩,⟨Z1538,Z6715,Z1538,Z1538⟩,⟨(R (R Z2562 u52 52) u54 54),Z7428,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z4116,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R Z1015 u52 52),Z5444,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1822,Z6891,Z1822,Z1822⟩,(R u57 Z2929 57)⟩,⟨⟨Z404,(R Z4504 u124 124),Z404,Z404⟩,⟨Z1205,Z6058,Z1205,Z1205⟩,⟨(R (R Z2033 u8 8) u38 38),Z7045,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3196 128)⟩,⟨⟨Z666,(R Z4788 u8 8),Z666,Z666⟩,⟨(R u27 Z1398 27),Z6362,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z7238,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3510⟩,⟨⟨Z764,Z5058,Z764,Z764⟩,⟨(R u27 Z1559 27),Z6738,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u118 Z2586 118),Z7477,(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4168,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1046 21),(R Z5601 u112 112),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z1862 108),Z6918,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z497,Z4588,Z497,Z497⟩,⟨Z1241,Z6122,Z1241,Z1241⟩,⟨Z2117,Z7084,Z2117,Z2117⟩,(R u128 Z3246 128)⟩,⟨⟨Z683,(R (R Z4822 u8 8) u120 120),Z683,Z683⟩,⟨Z1483,Z6464,Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z7299,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3598⟩,⟨⟨Z809,Z5115,Z809,Z809⟩,⟨(R u91 Z1598 91),Z6765,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7537,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4006 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z918,Z5199,Z918,Z918⟩,⟨(R u128 Z1652 128),Z6798,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u118 Z2802 118) u120 120),Z7691,(R (R u118 Z2802 118) u120 120),(R (R u118 Z2802 118) u120 120)⟩⟩,⟨⟨Z348,Z4348,Z348,Z348⟩,⟨(R u118 Z1134 118),Z5972,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z1904 101),Z6957,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z576,(R Z4724 u124 124),Z576,Z576⟩,⟨Z1351,Z6202,Z1351,Z1351⟩,⟨Z2161,Z7143,Z2161,Z2161⟩,Z3378⟩,⟨⟨Z710,(R (R Z4887 u8 8) u112 112),Z710,Z710⟩,⟨Z1518,Z6570,Z1518,Z1518⟩,⟨Z2450,Z7375,Z2450,Z2450⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4044 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),Z5354,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z6846,Z1773,Z1773⟩,⟨Z2869,Z7806,Z2869,Z2869⟩⟩,⟨⟨Z392,Z4448,Z392,Z392⟩,⟨Z1181,Z6024,Z1181,Z1181⟩,⟨(R u37 Z1974 37),Z7003,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3155⟩,⟨⟨(R u108 Z609 108),(R (R Z4764 u8 8) u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1383 91),Z6294,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),Z7200,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3443⟩,⟨⟨(R Z746 u47 47),Z4964,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1544,Z6720,Z1544,Z1544⟩,⟨(R u116 Z2570 116),Z7436,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3764⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,⟨(R u116 Z1022 116),(R Z5457 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1847 116),Z6899,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),(R Z4528 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1214,Z6066,Z1214,Z1214⟩,⟨(R (R Z2058 u112 112) u120 120),Z7058,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,(R u128 Z3200 128)⟩,⟨⟨Z671,(R Z4799 u8 8),Z671,Z671⟩,⟨(R u27 Z1403 27),Z6372,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7248,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3522⟩,⟨⟨(R u111 Z770 111),Z5076,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u27 Z1570 27),Z6746,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2623 116),Z7506,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3860⟩⟩,⟨⟨⟨Z293,(R Z4178 u124 124),Z293,Z293⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5635 u112 112) u124 124),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z6923,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z506 u66 66),(R Z4612 u124 124),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1252 u120 120),Z6134,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2140 u44 44),Z7093,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 Z3294 128)⟩,⟨⟨Z687,(R (R Z4831 u8 8) u112 112),Z687,Z687⟩,⟨(R Z1498 u85 85),Z6494,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2376 u112 112),Z7312,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3614⟩,⟨⟨Z817,(R Z5131 u112 112),Z817,Z817⟩,⟨(R Z1629 u64 64),Z6770,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7633,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4014 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z927,(R Z5215 u112 112),Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6819,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,Z7703,Z2806,Z2806⟩⟩,⟨⟨Z380,Z4380,Z380,Z380⟩,⟨Z1138,Z5984,Z1138,Z1138⟩,⟨(R u101 Z1935 101),Z6974,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z593,(R Z4742 u8 8),Z593,Z593⟩,⟨Z1357,Z6226,Z1357,Z1357⟩,⟨Z2170,Z7176,Z2170,Z2170⟩,Z3385⟩,⟨⟨Z714,(R Z4914 u112 112),Z714,Z714⟩,⟨Z1527,Z6606,Z1527,Z1527⟩,⟨(R (R Z2461 u44 44) u64 64),Z7402,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z5420,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1801,Z6857,Z1801,Z1801⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z396,Z4464,Z396,Z396⟩,⟨Z1193,Z6036,Z1193,Z1193⟩,⟨(R u111 (R u101 Z1995 101) 111),Z7025,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z618,(R Z4768 u8 8),Z618,Z618⟩,⟨(R u91 Z1388 91),Z6310,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7209,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3460⟩,⟨⟨Z753,Z4989,Z753,Z753⟩,⟨Z1548,Z6725,Z1548,Z1548⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7445,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩,Z3820⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4144,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u116 Z1028 116),(R Z5517 u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z6905,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨(R Z1224 u8 8),Z6080,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2062 u112 112) u120 120),Z7070,(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,Z3211⟩,⟨⟨Z675,(R Z4804 u8 8),Z675,Z675⟩,⟨(R u91 Z1423 91),Z6394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,Z7257,Z2329,Z2329⟩,Z3545⟩,⟨⟨Z787,Z5089,Z787,Z787⟩,⟨(R u91 Z1584 91),Z6752,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2630 116),Z7514,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3864⟩⟩,⟨⟨⟨Z297,Z4194,Z297,Z297⟩,⟨(R u21 Z1096 21),(R (R Z5690 u112 112) u124 124),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1891 101),Z6932,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z511 u66 66),(R (R Z4664 u112 112) u124 124),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6146,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),Z7110,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z691,(R (R Z4842 u8 8) u112 112),Z691,Z691⟩,⟨Z1502,Z6504,Z1502,Z1502⟩,⟨Z2380,Z7335,Z2380,Z2380⟩,Z3620⟩,⟨⟨(R Z828 u112 112),(R Z5141 u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u128 Z1636 128),Z6779,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7641,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R Z4024 u8 8) u112 112),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z934 u66 66),(R Z5244 u124 124),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u2 Z1732 2),Z6827,(R u2 Z1732 2),(R u2 Z1732 2)⟩,⟨Z2824,Z7735,Z2824,Z2824⟩⟩,⟨⟨Z384,(R Z4408 u120 120),Z384,Z384⟩,⟨(R Z1142 u85 85),Z5994,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6983,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z600 108),(R Z4752 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1365 27),Z6252,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2200 108),Z7182,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3413⟩,⟨⟨Z718,(R Z4930 u112 112),Z718,Z718⟩,⟨Z1534,Z6665,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z7423,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4096 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,Z5432,Z1001,Z1001⟩,⟨Z1815,Z6885,Z1815,Z1815⟩,(R u57 Z2917 57)⟩,⟨⟨Z400,(R Z4488 u112 112),Z400,Z400⟩,⟨(R Z1197 u85 85),Z6044,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7041,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z642 u5 5),(R (R Z4777 u8 8) u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1393 91),Z6328,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7229,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3469⟩,⟨⟨Z758,(R Z5009 u124 124),Z758,Z758⟩,⟨Z1552,Z6733,Z1552,Z1552⟩,⟨(R u116 Z2582 116),Z7455,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3828⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4154,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1034 116),(R Z5539 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6909,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2946⟩,⟨⟨Z478,Z4572,Z478,Z478⟩,⟨Z1232,Z6102,Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z7074,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3239 128)⟩,⟨⟨Z679,(R Z4814 u8 8),Z679,Z679⟩,⟨(R Z1446 u124 124),Z6456,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2345,Z7281,Z2345,Z2345⟩,Z3566⟩,⟨⟨(R Z799 u8 8),Z5104,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z6756,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2677 116),Z7525,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4248,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1101 21),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1895 101),Z6940,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u91 Z541 91),Z4692,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z6178,Z1307,Z1307⟩,⟨Z2152,Z7119,Z2152,Z2152⟩,Z3337⟩,⟨⟨Z702,(R (R Z4855 u8 8) u120 120),Z702,Z702⟩,⟨Z1506,Z6536,Z1506,Z1506⟩,⟨(R u111 Z2426 111),Z7347,(R u111 Z2426 111),(R u111 Z2426 111)⟩,Z3645⟩,⟨⟨(R Z878 u85 85),Z5164,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1643,Z6784,Z1643,Z1643⟩,⟨(R u118 Z2784 118),Z7650,(R u118 Z2784 118),(R u118 Z2784 118)⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R Z5187 u120 120) u124 124),Z901,Z901⟩,⟨Z1649,Z6795,Z1649,Z1649⟩,⟨(R u118 Z2799 118),Z7665,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨Z1112,Z5964,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z6950,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4712 u120 120) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1345,Z6194,Z1345,Z1345⟩,⟨(R u108 Z2158 108),Z7135,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3372⟩,⟨⟨Z707,(R (R Z4869 u8 8) u112 112),Z707,Z707⟩,⟨Z1511,Z6561,Z1511,Z1511⟩,⟨(R (R u111 Z2432 111) u112 112),Z7364,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩,Z3689⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z4038 u8 8) u124 124),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u91 Z964 91),(R (R Z5295 u112 112) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1762 u66 66),Z6839,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2855 u120 120),Z7770,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z389,Z4432,Z389,Z389⟩,⟨(R u21 Z1164 21),Z6008,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),Z6995,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z606 108),(R Z4757 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1380 91),Z6262,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z7193,Z2211,Z2211⟩,Z3437⟩,⟨⟨Z723,Z4953,Z723,Z723⟩,⟨Z1539,Z6716,Z1539,Z1539⟩,⟨(R (R Z2563 u52 52) u54 54),Z7432,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3760⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,⟨Z1016,(R Z5447 u112 112),Z1016,Z1016⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,(R u121 Z2930 121)⟩,⟨⟨Z405,Z4508,Z405,Z405⟩,⟨Z1206,Z6060,Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),Z7051,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 Z3197 128)⟩,⟨⟨Z668,(R Z4790 u8 8),Z668,Z668⟩,⟨(R u27 Z1400 27),Z6364,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z7240,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3512⟩,⟨⟨(R u111 Z765 111),Z5059,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u27 Z1560 27),Z6739,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z7502,Z2594,Z2594⟩,Z3854⟩⟩,⟨⟨⟨Z287,Z4172,Z287,Z287⟩,⟨(R u21 Z1051 21),Z5606,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u116 Z1863 116),Z6920,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2952 57)⟩,⟨⟨Z498,(R Z4596 u112 112),Z498,Z498⟩,⟨Z1244,Z6126,Z1244,Z1244⟩,⟨Z2135,Z7085,Z2135,Z2135⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z684,(R Z4826 u8 8),Z684,Z684⟩,⟨(R Z1494 u85 85),Z6470,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),Z7301,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3602⟩,⟨⟨Z811,(R Z5120 u112 112),Z811,Z811⟩,⟨Z1606,Z6767,Z1606,Z1606⟩,⟨(R (R u116 Z2696 116) u120 120),Z7540,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4008 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,Z5208,Z920,Z920⟩,⟨Z1653,Z6800,Z1653,Z1653⟩,⟨(R (R u118 Z2803 118) u120 120),Z7695,(R (R u118 Z2803 118) u120 120),(R (R u118 Z2803 118) u120 120)⟩⟩,⟨⟨Z349,(R Z4356 u120 120),Z349,Z349⟩,⟨Z1135,Z5974,Z1135,Z1135⟩,⟨(R u101 Z1932 101),Z6971,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z588 u44 44),(R Z4733 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1354,Z6204,Z1354,Z1354⟩,⟨Z2162,Z7146,Z2162,Z2162⟩,Z3380⟩,⟨⟨Z711,(R (R Z4901 u8 8) u124 124),Z711,Z711⟩,⟨Z1519,Z6572,Z1519,Z1519⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7399,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R Z5370 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6848,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z393,Z4452,Z393,Z393⟩,⟨Z1182,Z6030,Z1182,Z1182⟩,⟨(R u111 (R u101 Z1986 101) 111),Z7007,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,Z3158⟩,⟨⟨(R u108 Z610 108),(R (R Z4765 u8 8) u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1384 91),Z6296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z7203,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3446⟩,⟨⟨(R Z749 u47 47),(R Z4972 u112 112),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1545,Z6721,Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z7438,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3780⟩⟩,⟨⟨⟨Z185,Z4136,Z185,Z185⟩,⟨(R u116 Z1025 116),Z5462,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1848,Z6901,Z1848,Z1848⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1216,Z6070,Z1216,Z1216⟩,⟨(R Z2059 u112 112),Z7059,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z672,(R Z4800 u8 8),Z672,Z672⟩,⟨(R u27 Z1404 27),Z6378,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7249,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3524⟩,⟨⟨Z771,Z5079,Z771,Z771⟩,⟨(R u27 Z1571 27),Z6748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2624 116),Z7510,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3861⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4180 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z5656 u112 112),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z507 u66 66),Z4616,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1253 u120 120),Z6136,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2141 u44 44),Z7107,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z688,(R Z4838 u8 8),Z688,Z688⟩,⟨(R Z1499 u85 85),Z6496,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u112 112),Z7332,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3616⟩,⟨⟨Z820,Z5132,Z820,Z820⟩,⟨(R Z1630 u64 64),Z6771,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2700,Z7634,Z2700,Z2700⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4016 u8 8),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z930 u66 66),(R Z5219 u124 124),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6820,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2811,Z7706,Z2811,Z2811⟩⟩,⟨⟨Z381,Z4384,Z381,Z381⟩,⟨(R u118 Z1139 118),Z5986,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1936 101),Z6976,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z595 108),(R (R Z4744 u8 8) u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1358,Z6238,Z1358,Z1358⟩,⟨(R (R Z2193 u44 44) u47 47),Z7177,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3386⟩,⟨⟨Z715,Z4921,Z715,Z715⟩,⟨Z1528,Z6621,Z1528,Z1528⟩,⟨(R u57 Z2490 57),Z7403,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),(R Z5424 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z6861,Z1812,Z1812⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z397,Z4472,Z397,Z397⟩,⟨Z1194,Z6038,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z7037,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z621,(R Z4769 u8 8),Z621,Z621⟩,⟨(R u91 Z1389 91),Z6312,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7213,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3463⟩,⟨⟨(R u111 Z754 111),(R Z4995 u112 112),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1549,Z6729,Z1549,Z1549⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7447,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4148,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u116 Z1030 116),Z5521,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1855 108),Z6906,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R Z1225 u8 8),Z6093,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2063 u112 112) u120 120),Z7071,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,(R Z3233 u64 64)⟩,⟨⟨Z676,(R (R Z4809 u8 8) u120 120),Z676,Z676⟩,⟨(R u91 Z1425 91),Z6450,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2333,Z7263,Z2333,Z2333⟩,Z3546⟩,⟨⟨Z790,Z5091,Z790,Z790⟩,⟨(R u91 Z1585 91),Z6753,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,Z7516,Z2632,Z2632⟩,Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4196,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1097 21),(R (R Z5735 u112 112) u124 124),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1892 101),Z6935,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z518 27),(R Z4668 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6161,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2147 108),Z7112,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z698,(R (R Z4846 u8 8) u124 124),Z698,Z698⟩,⟨Z1503,Z6512,Z1503,Z1503⟩,⟨(R Z2381 u112 112),Z7337,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3633⟩,⟨⟨(R Z829 u112 112),Z5146,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1640,Z6781,Z1640,Z1640⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7643,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4028 u8 8),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z935 u66 66),(R Z5255 u124 124),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6829,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2829,Z7739,Z2829,Z2829⟩⟩,⟨⟨Z385,Z4416,Z385,Z385⟩,⟨Z1148,Z5996,Z1148,Z1148⟩,⟨(R u101 Z1940 101),Z6984,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z602,(R Z4753 u8 8),Z602,Z602⟩,⟨(R u27 Z1371 27),Z6254,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z7186,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3415⟩,⟨⟨Z719,Z4931,Z719,Z719⟩,⟨Z1535,Z6666,Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z7424,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3746⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨(R Z1011 u52 52),(R Z5436 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,Z6887,Z1817,Z1817⟩,(R u57 Z2923 57)⟩,⟨⟨Z401,Z4492,Z401,Z401⟩,⟨(R Z1198 u85 85),Z6046,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),Z7042,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u118 Z3192 118)⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z4781 u8 8) u124 124),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1394,Z6341,Z1394,Z1394⟩,⟨Z2276,Z7230,Z2276,Z2276⟩,Z3471⟩,⟨⟨(R u111 Z759 111),(R (R Z5038 u112 112) u120 120),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1553,Z6734,Z1553,Z1553⟩,⟨(R u116 Z2583 116),Z7459,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4156,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1035 116),(R (R Z5569 u112 112) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1859 108),Z6911,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z482 u9 9),(R Z4576 u120 120),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1235,Z6106,Z1235,Z1235⟩,⟨(R u121 Z2102 121),Z7076,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z680,(R Z4815 u8 8),Z680,Z680⟩,⟨Z1447,Z6458,Z1447,Z1447⟩,⟨Z2348,Z7293,Z2348,Z2348⟩,Z3572⟩,⟨⟨(R Z801 u8 8),(R Z5108 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6758,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2683 116),Z7529,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4276,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1103 21),Z5954,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1896 101),Z6944,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z544 91),(R Z4696 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1324,Z6180,Z1324,Z1324⟩,⟨(R u108 Z2154 108),Z7120,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3339⟩,⟨⟨Z703,(R (R Z4856 u8 8) u124 124),Z703,Z703⟩,⟨Z1507,Z6538,Z1507,Z1507⟩,⟨(R u111 Z2427 111),Z7353,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3661⟩,⟨⟨Z883,(R Z5169 u124 124),Z883,Z883⟩,⟨(R u128 Z1645 128),Z6785,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u118 Z2788 118),Z7652,(R u118 Z2788 118),(R u118 Z2788 118)⟩,(R Z3990 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4002 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,(R Z5190 u124 124),Z911,Z911⟩,⟨(R u128 Z1650 128),Z6796,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R u118 Z2800 118) u120 120),Z7688,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨Z343,Z4332,Z343,Z343⟩,⟨Z1132,Z5966,Z1132,Z1132⟩,⟨(R u101 Z1902 101),Z6951,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,(R Z4716 u120 120),Z560,Z560⟩,⟨Z1347,Z6196,Z1347,Z1347⟩,⟨(R u108 Z2159 108),Z7137,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3373⟩,⟨⟨Z708,(R Z4874 u8 8),Z708,Z708⟩,⟨Z1512,Z6562,Z1512,Z1512⟩,⟨(R (R u111 Z2433 111) u112 112),Z7368,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩,Z3690⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z4040 u8 8) u124 124),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u91 Z967 91),Z5315,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1763 u66 66),Z6840,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2856 u120 120),Z7774,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z390,Z4436,Z390,Z390⟩,⟨Z1173,Z6021,Z1173,Z1173⟩,⟨(R u37 Z1970 37),Z6999,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z607 108),(R Z4759 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1381 91),Z6264,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2214 111),Z7194,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3439⟩,⟨⟨Z724,Z4957,Z724,Z724⟩,⟨Z1540,Z6717,Z1540,Z1540⟩,⟨(R (R Z2567 u52 52) u54 54),Z7434,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,Z3762⟩⟩,⟨⟨⟨Z174,Z4126,Z174,Z174⟩,⟨Z1018,Z5452,Z1018,Z1018⟩,⟨Z1831,Z6893,Z1831,Z1831⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1208,Z6062,Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),Z7053,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨Z669,(R (R Z4792 u8 8) u112 112),Z669,Z669⟩,⟨(R u27 Z1401 27),Z6366,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z7242,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3517⟩,⟨⟨(R u111 Z766 111),Z5061,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u27 Z1565 27),Z6740,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),Z7503,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨Z288,(R Z4174 u120 120),Z288,Z288⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z5610 u112 112),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6921,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2953 57)⟩,⟨⟨Z501,Z4600,Z501,Z501⟩,⟨(R Z1249 u120 120),Z6130,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2137,Z7087,Z2137,Z2137⟩,(R u111 Z3251 111)⟩,⟨⟨Z685,(R Z4827 u8 8),Z685,Z685⟩,⟨(R Z1495 u85 85),Z6485,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u38 38),Z7310,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3603⟩,⟨⟨Z814,Z5127,Z814,Z814⟩,⟨Z1620,Z6768,Z1620,Z1620⟩,⟨(R (R u116 Z2697 116) u124 124),Z7544,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5210,Z922,Z922⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6804,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u118 Z2804 118),Z7697,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨Z350,Z4364,Z350,Z350⟩,⟨(R u118 Z1136 118),Z5976,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u101 Z1933 101),Z6972,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z590 u44 44),(R Z4736 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1355,Z6210,Z1355,Z1355⟩,⟨Z2163,Z7150,Z2163,Z2163⟩,Z3382⟩,⟨⟨Z712,Z4906,Z712,Z712⟩,⟨Z1521,Z6580,Z1521,Z1521⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7400,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4048 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R Z5400 u112 112) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1788 u3 3) u33 33),Z6850,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z394,(R Z4456 u120 120),Z394,Z394⟩,⟨Z1183,Z6032,Z1183,Z1183⟩,⟨(R u101 Z1987 101),Z7010,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u108 Z611 108),(R Z4766 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1385 91),Z6302,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),Z7205,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3447⟩,⟨⟨Z751,(R Z4976 u124 124),Z751,Z751⟩,⟨Z1546,Z6722,Z1546,Z1546⟩,⟨(R u118 Z2573 118),Z7442,(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3784⟩⟩,⟨⟨⟨Z186,Z4138,Z186,Z186⟩,⟨Z1026,(R (R Z5491 u112 112) u124 124),Z1026,Z1026⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6902,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),(R Z4540 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,Z6072,Z1219,Z1219⟩,⟨(R Z2060 u120 120),Z7060,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u118 Z3202 118)⟩,⟨⟨Z673,(R Z4801 u8 8),Z673,Z673⟩,⟨(R u91 Z1421 91),Z6380,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z7251,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3525⟩,⟨⟨Z777,(R Z5085 u124 124),Z777,Z777⟩,⟨(R u27 Z1572 27),Z6749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2626 116),Z7512,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3862⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4184,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5661,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1889 101),Z6926,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z509 u66 66),Z4620,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6138,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2143 u44 44),Z7108,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z689,(R Z4839 u8 8),Z689,Z689⟩,⟨Z1500,Z6498,Z1500,Z1500⟩,⟨(R Z2378 u112 112),Z7333,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3618⟩,⟨⟨(R Z826 u112 112),(R Z5135 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R Z1631 u64 64),Z6773,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7635,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4020 u8 8),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z932 u66 66),(R Z5231 u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1712,Z6821,Z1712,Z1712⟩,⟨Z2813,Z7710,Z2813,Z2813⟩⟩,⟨⟨Z382,Z4404,Z382,Z382⟩,⟨(R u118 Z1140 118),Z5990,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6980,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u57 Z3118 57)⟩,⟨⟨Z596,(R Z4749 u8 8),Z596,Z596⟩,⟨(R u27 Z1363 27),Z6246,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7178,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3388⟩,⟨⟨Z716,Z4924,Z716,Z716⟩,⟨Z1529,Z6622,Z1529,Z1529⟩,⟨(R u121 Z2516 121),Z7405,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,(R Z5427 u120 120),Z985,Z985⟩,⟨Z1813,Z6872,Z1813,Z1813⟩,(R u57 Z2915 57)⟩,⟨⟨Z398,Z4476,Z398,Z398⟩,⟨(R Z1195 u85 85),Z6040,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z7038,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4770 u8 8),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u91 Z1390 91),Z6316,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7227,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3465⟩,⟨⟨Z755,Z5000,Z755,Z755⟩,⟨Z1550,Z6731,Z1550,Z1550⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7451,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩,Z3824⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u116 Z1031 116),Z5532,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),Z6907,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2944 121)⟩,⟨⟨Z472,(R Z4564 u112 112),Z472,Z472⟩,⟨(R Z1227 u8 8),Z6094,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2067 57),Z7072,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z677,(R (R Z4810 u8 8) u124 124),Z677,Z677⟩,⟨(R u91 Z1426 91),Z6452,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z7266,Z2341,Z2341⟩,Z3550⟩,⟨⟨Z793,(R Z5095 u112 112),Z793,Z793⟩,⟨(R u91 Z1586 91),Z6754,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z7522,Z2646,Z2646⟩,Z3868⟩⟩,⟨⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u21 Z1098 21),(R Z5737 u112 112),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1893 101),Z6936,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z522 27),(R Z4680 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6162,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2148,Z7116,Z2148,Z2148⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z699,(R Z4847 u8 8),Z699,Z699⟩,⟨Z1504,Z6525,Z1504,Z1504⟩,⟨(R u111 Z2420 111),Z7343,(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3642⟩,⟨⟨(R u65 Z859 65),Z5159,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1641 128),Z6782,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u101 Z2738 101),Z7644,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z4032 u8 8),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u27 Z941 27),(R Z5265 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,Z6830,Z1759,Z1759⟩,⟨Z2830,Z7742,Z2830,Z2830⟩⟩,⟨⟨Z386,Z4420,Z386,Z386⟩,⟨(R u21 Z1151 21),Z5998,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6986,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z3138 121)⟩,⟨⟨Z603,(R Z4754 u8 8),Z603,Z603⟩,⟨(R u27 Z1377 27),Z6256,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z7188,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3432⟩,⟨⟨Z720,(R Z4934 u124 124),Z720,Z720⟩,⟨Z1536,Z6713,Z1536,Z1536⟩,⟨Z2537,Z7425,Z2537,Z2537⟩,Z3749⟩⟩,⟨⟨⟨Z141,(R Z4108 u120 120),Z141,Z141⟩,⟨(R Z1012 u52 52),Z5441,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,(R u57 Z2924 57)⟩,⟨⟨Z402,Z4496,Z402,Z402⟩,⟨(R Z1200 u85 85),Z6048,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2011,Z7043,Z2011,Z2011⟩,(R u118 Z3193 118)⟩,⟨⟨Z647,(R Z4785 u8 8),Z647,Z647⟩,⟨(R u27 Z1395 27),Z6354,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z7232,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3472⟩,⟨⟨(R u111 Z760 111),(R (R Z5039 u112 112) u124 124),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u27 Z1554 27),Z6736,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u118 Z2584 118),Z7462,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4160,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1036,Z5587,Z1036,Z1036⟩,⟨(R u116 Z1860 116),Z6915,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2948 57)⟩,⟨⟨Z486,(R Z4580 u124 124),Z486,Z486⟩,⟨Z1238,Z6112,Z1238,Z1238⟩,⟨(R u121 Z2106 121),Z7080,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3241 128)⟩,⟨⟨Z681,(R Z4816 u8 8),Z681,Z681⟩,⟨(R u21 Z1455 21),Z6460,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2350 u38 38),Z7296,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3589⟩,⟨⟨(R Z803 u8 8),(R Z5111 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z6762,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2689 116),Z7531,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4308,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1106,Z5956,Z1106,Z1106⟩,⟨(R u101 Z1897 101),Z6947,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z546 91),(R Z4700 u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,Z6186,Z1329,Z1329⟩,⟨(R u108 Z2155 108),Z7128,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3341⟩,⟨⟨Z704,(R Z4857 u8 8),Z704,Z704⟩,⟨Z1508,Z6540,Z1508,Z1508⟩,⟨(R (R u111 Z2429 111) u112 112),Z7354,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3663⟩,⟨⟨Z894,(R (R Z5175 u112 112) u124 124),Z894,Z894⟩,⟨Z1646,Z6787,Z1646,Z1646⟩,⟨(R u118 Z2796 118),Z7654,(R u118 Z2796 118),(R u118 Z2796 118)⟩,(R Z3992 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27580 ok27580)
