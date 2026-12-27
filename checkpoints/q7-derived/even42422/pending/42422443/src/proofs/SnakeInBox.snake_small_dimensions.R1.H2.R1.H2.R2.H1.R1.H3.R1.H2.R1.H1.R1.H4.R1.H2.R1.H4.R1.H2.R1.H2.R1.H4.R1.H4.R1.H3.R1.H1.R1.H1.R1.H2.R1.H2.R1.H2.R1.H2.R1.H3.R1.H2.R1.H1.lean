import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s43680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 8707863086577828479002) (lf 57349)) (node (lf 15235063971) (lf 1144021519816441908) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 9298023806540972556346) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808365639) (lf 84671522357256) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 22541666164743) (lf 3408215) (lf 8781496952580097933360) (lf 22541666164743)) (node (lf 11342766217) (lf 1135032459752079460) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768226848834) (lf 1112503466565697548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332567834702) (lf 666609715362562060) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 963862689703706664) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052884099144) (lf 11006271524) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1135041811574325428) (lf 6936669404126758780942) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416393353) (lf 1026907585788018718) (lf 12416393353) (lf 12416393353)) (node (lf 1466535) (lf 10469965936) (lf 1466535) (lf 1466535)) (node (lf 8389353557) (lf 129750358917188) (lf 8389353557) (lf 8389353557)) (node (lf 17047486656) (lf 9932685332) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1335429) (lf 3522871) (lf 8781442902787499622436) (lf 1335429)) (node (lf 99517145063587) (lf 1008913531800387648) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592315) (lf 806221308240166920) (lf 4362592315) (lf 4362592315)) (node (lf 15302459560) (lf 96766150443016) (lf 15302459560) (lf 15302459560))) (node (node (lf 13490266249) (lf 3514795) (lf 103358791188540) (lf 13490266249)) (node (lf 59927477755949) (lf 756690509506084888) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027399305) (lf 16577052686) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 738667309400621068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645284720658) (lf 954870333587488792) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11879702697) (lf 94568469954604) (lf 11879702697) (lf 11879702697)) (node (lf 5704933445) (lf 1062939679999754276) (lf 5704933445) (lf 5704933445)) (node (lf 8523833403) (lf 96766553096206) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386137229) (lf 1026927928699289640) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120705081) (lf 6420241649148895789096) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 135805658841158) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 999880487445495828) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8781713118765142343716) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1135017070347386952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 135798813392904) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 8191201120230085984264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7527046286980775231620) (lf 3309933) (lf 1062971565098647620) (lf 7527046286980775231620)) (node (lf 846773498580074636) (lf 6641611576436974796824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695883) (lf 12013699092) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 8707655913298387664908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 107214061928494) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 954865386053599290) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134423) (lf 13960110160) (lf 14430134423) (lf 14430134423)) (node (lf 16980599021) (lf 8191201123528620867598) (lf 16980599021) (lf 16980599021))) (node (node (lf 6375858207) (lf 1035935128222482476) (lf 6375858207) (lf 6375858207)) (node (lf 138001394393243) (lf 6862999537914772619308) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321425) (lf 5460866824533992112136) (lf 15101321425) (lf 15101321425)) (node (lf 3522835) (lf 7674584209669826576410) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 14898937924) (lf 1543577607)) (node (lf 26940786663461) (lf 1135024766928781398) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 738667308125552652) (lf 12953526449) (lf 12953526449)) (node (lf 1135037413930401964) (lf 8781713103371979554824) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11879440521) (lf 3375481) (lf 11879440521) (lf 11879440521)) (node (lf 11142328850567594819598) (lf 774706007795662878) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989319) (lf 999897533499818004) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 8781587004781436207116) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 13087506544) (lf 14429642887) (lf 14429642887)) (node (lf 466995) (lf 116558702444628) (lf 466995) (lf 466995)) (node (lf 123159665246360) (lf 936845487502917680) (lf 123159665246360) (lf 123159665246360)) (node (lf 17114816735) (lf 84672327663636) (lf 17114816735) (lf 17114816735))) (node (node (lf 999903581552459918) (lf 107214061568046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311917) (lf 810743597954924590) (lf 68723839311917) (lf 68723839311917)) (node (lf 55531981545509) (lf 639585918440816648) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211553) (lf 8191147086930162090010) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 103365099356196) (lf 548869)) (node (lf 29140078370853) (lf 963877535123947578) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 8412616123096857378880) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911075) (lf 7674539163777948139528) (lf 16040911075) (lf 16040911075))) (node (node (lf 9740205143286557491204) (lf 3539287) (lf 1062946276330995760) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 126456924340326) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 1062947927746248716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 92369446699048) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206733) (lf 792723697793630244) (lf 15101206733) (lf 15101206733)) (node (lf 974951) (lf 8191048001141289992206) (lf 974951) (lf 974951))) (node (node (lf 10404369013426501148682) (lf 1135014319085289502) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2023615) (lf 139648446742648) (lf 2023615) (lf 2023615)) (node (lf 191323345518682) (lf 135805658841156) (lf 191323345518682) (lf 191323345518682)) (node (lf 3227907) (lf 130851816718356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3522875) (lf 936838887815807012) (lf 1335431)) (node (lf 99517413531813) (lf 107215269527616) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 806229004821676040) (lf 4228341807) (lf 4228341807)) (node (lf 8255283307) (lf 114358336749576) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 3457381) (lf 999902477678067772) (lf 221195)) (node (lf 59926403915789) (lf 6198817661073102192664) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 78073312083982) (lf 876623) (lf 876623)) (node (lf 1657386792661942320) (lf 96766418878476) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516071190675) (lf 1026927927625547800) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 837765198671986734) (lf 12953460909) (lf 12953460909)) (node (lf 7852433429) (lf 12013928496) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 114358739402766) (lf 16980599003) (lf 16980599003))) (node (node (lf 103364630364300) (lf 1135014319756378152) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953526453) (lf 7379481348182792060968) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1062963873282097232) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 999880487445512212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 114361021104176) (lf 4630618117)) (node (lf 6912598055) (lf 1026937276360065108) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 936823497270362120) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 936823494653018120) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 1062963868517138502) (lf 9961593097067773902854)) (node (lf 1062952877763625100) (lf 8264952076524132401176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 792714906264010772) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 8781496932788888633356) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 107215269888064) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 1135009371148746810) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 14899634270) (lf 14430150857) (lf 14430150857)) (node (lf 16980549821) (lf 999877188910612494) (lf 16980549821) (lf 16980549821))) (node (node (lf 52231030431759) (lf 1144021519279570988) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 6493884492663606050824) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 96767358402586) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 14898937926) (lf 2617368583)) (node (lf 26940786647049) (lf 1035951072684589152) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9395658764) (lf 581699) (lf 581699)) (node (lf 62129856929895) (lf 78074720927756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026907785) (lf 3473785) (lf 14026907785) (lf 14026907785)) (node (lf 131404458762415) (lf 954849992890810398) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1112479278249050138) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 5682263785514463297550) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 138551552606332) (lf 1677910025) (lf 1677910025)) (node (lf 417831) (lf 1008923974744932438) (lf 417831) (lf 417831)) (node (lf 745555) (lf 1062952873400696883) (lf 745555) (lf 745555)) (node (lf 17114587327) (lf 8191048004439824875540) (lf 17114587327) (lf 17114587327))) (node (node (lf 6510092319) (lf 878304193998700596) (lf 6510092319) (lf 6510092319)) (node (lf 11658900734477227950124) (lf 900815591039369262) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 13134604257418382426180) (lf 8707502788712033533960) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457315) (lf 84667093516314) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 122056797306916) (lf 548871)) (node (lf 55528894341157) (lf 1035935129162006586) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 9298059838636526469184) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023721) (lf 90169080578056) (lf 15504023721) (lf 15504023721))) (node (node (lf 10268778631) (lf 3277149) (lf 1062946276331012144) (lf 10268778631)) (node (lf 11879653513) (lf 9329115248) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 1112519959240359948) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983758) (lf 693631313126834188) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403111059) (lf 138551552344075) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 810742501396086828) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 90164651515940) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 6493992582353198022670) (lf 2023639) (lf 2023639))) (node (node (lf 6862900449933387776138) (lf 878300894658461736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 774706004842872862) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 135803645329478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 8191147083631627206676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3309885) (lf 999889283538534436) (lf 1597579)) (node (lf 125905424130181) (lf 954873085252239432) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 9127223304) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 792708305771692040) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3424615) (lf 8781713131959281877052) (lf 1155085)) (node (lf 130304007577765) (lf 711652312061558808) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 936847138313863182) (lf 1695949) (lf 1695949)) (node (lf 958563) (lf 114358605185036) (lf 958563) (lf 958563))) (node (node (lf 117108525703317) (lf 1135014318682636312) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 963865988238589998) (lf 483379) (lf 483379)) (node (lf 134154714497172) (lf 16577429564) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372081034554964132026) (lf 792711604306575374) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080595991) (lf 878304193461829676) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 8265042157312772997160) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1112519963803762768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162383) (lf 8707800032884510294036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 12617023548) (lf 9463472261)) (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 4362543153) (lf 1062947927477813256) (lf 4362543153) (lf 4362543153)) (node (lf 13429788193594314358828) (lf 936823494653034504) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222791) (lf 3482023) (lf 1071986461069115462) (lf 11745222791)) (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432077) (lf 81371846967316) (lf 14027432077) (lf 14027432077)) (node (lf 2056419) (lf 1062926485121695756) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 116561320050772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460773) (lf 105563586166848) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430052505) (lf 15838666860) (lf 14430052505) (lf 14430052505)) (node (lf 2089087) (lf 999877188910628878) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 900827139535339566) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 9298023798844391161900) (lf 35738222026805) (lf 35738222026805)) (node (lf 106993846205060452603936802) (lf 8190984947447971807240) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424537) (lf 114359544709146) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79187223900077411688054791) (lf 3260753) (lf 129756331606096) (lf 79187223900077411688054791)) (node (lf 10920688686960707141640) (lf 123158389522528) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1859779) (lf 846775145632071692) (lf 1859779) (lf 1859779)) (node (lf 62129856897103) (lf 7674485122781442850828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 114358739894408) (lf 3219847) (lf 114358739894408) (lf 114358739894408)) (node (lf 855780697969049742) (lf 86871888560158) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 792718200235491354) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 666610814739972110) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 878297595452440606) (lf 3825410057) (lf 3825410057)) (node (lf 974871) (lf 123155772276832) (lf 974871) (lf 974871)) (node (lf 6376087579) (lf 7986528324) (lf 6376087579) (lf 6376087579)) (node (lf 17114833121) (lf 738671707312914452) (lf 17114833121) (lf 17114833121))) (node (node (lf 158336117375006) (lf 963877534721294388) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115557187741) (lf 7084387492795500675124) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418382180388) (lf 6936642379230459625480) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309861) (lf 1071941381092048922) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 792723698934480932) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1144021520219095098) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808194401632412) (lf 1035945570093285462) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15436906664) (lf 7674584199774221926408) (lf 15436906664) (lf 15436906664))) (node (node (lf 11342520453) (lf 3211615) (lf 8781587024572645507120) (lf 11342520453)) (node (lf 33538393350181) (lf 138551552344184) (lf 33538393350181) (lf 33538393350181)) (node (lf 1477220814650114056) (lf 738668412200583182) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1144045712428351662) (lf 90169349013516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46730922074131) (lf 878296495538143256) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161333678120) (lf 1008900885000749100) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916691) (lf 936847139790258212) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 7674584203072756809742) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 8265042151815214858270) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664186958) (lf 129749620408371) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178761) (lf 846758098504220692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1026930679290298440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 792708304630841352) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890263601156) (lf 3178861) (lf 130849266253892) (lf 1206988890263601156)) (node (lf 103915460010125) (lf 6420241640352802766872) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679499) (lf 1112518859862933518) (lf 1679499) (lf 1679499)) (node (lf 1007699) (lf 792710504794947596) (lf 1007699) (lf 1007699))) (node (node (lf 117110136348821) (lf 107213659275304) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 95667981582382) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 1466438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566573) (lf 8707655914397899292686) (lf 8389566573) (lf 8389566573))) (node (node (lf 2080563215) (lf 963877534184423468) (lf 2080563215) (lf 2080563215)) (node (lf 11585104751533025091634) (lf 7379481350381815316524) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510338129) (lf 1071986461069115443) (lf 6510338129) (lf 6510338129)) (node (lf 3293455) (lf 90170288537626) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 129754989428796) (lf 11074117765)) (node (lf 15503581351) (lf 1026938375871692886) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 806222408020246540) (lf 12953575601) (lf 12953575601)) (node (lf 130307497500845) (lf 8191291192222633558024) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 8781713150650979549278) (lf 7600842271574514024582)) (node (lf 61026049777679) (lf 1008889886931681304) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 81371846983700) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1062926485121712140) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 125354795688036) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 109961632743496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101141145) (lf 135801497747504) (lf 15101141145) (lf 15101141145)) (node (lf 14093884496544902398014) (lf 8707800029585975410702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122608365592719) (lf 1008913530592428078) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 1008900882584829996) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 5682236760618164142088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 6936768489915630878746) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134610055) (lf 3342675) (lf 130857722298476) (lf 10134610055)) (node (lf 97318121824421) (lf 125353654616164) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 98415686500364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438324327) (lf 6051198665889813790732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 114361021595784) (lf 3441021) (lf 114361021595784) (lf 114361021595784)) (node (lf 8781505959783715618958) (lf 837761900137103400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 98416626024474) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 8707529813608332689422) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 1135032460892930148) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 122057803939908) (lf 14698569883) (lf 14698569883)) (node (lf 17047716064) (lf 8781388850795878055956) (lf 17047716064) (lf 17047716064))) (node (node (lf 2617548835) (lf 1035935128759353396) (lf 2617548835) (lf 2617548835)) (node (lf 103916399599773) (lf 9298023803242437673012) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676901) (lf 8191020976244990836744) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 1071941381092065306) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 8781650062872800903194) (lf 90117)) (node (lf 1017911383462019235) (lf 878307492936286266) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139101174472885) (lf 900822187572265018) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029808136231) (lf 6936669400828223897608) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 40134925950983) (lf 3424599) (lf 96761721421872) (lf 40134925950983)) (node (lf 101716705222821) (lf 1135032463510175844) (lf 101716705222821) (lf 101716705222821)) (node (lf 98530627489893313900199942) (lf 999897532962947084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567834670) (lf 7674512144379207122956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 1008898685977493544) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 12013830180) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023543) (lf 693632412504244238) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 1026927928028200990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466519) (lf 138548935098480) (lf 1466519) (lf 1466519)) (node (lf 8389402709) (lf 135805524607044) (lf 8389402709) (lf 8389402709)) (node (lf 16913268928) (lf 114359142055956) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 1597573) (lf 3359035) (lf 846766894463025188) (lf 1597573)) (node (lf 125905424130211) (lf 1026926277485690944) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592303) (lf 630578722608611336) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 103363220307976) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 999902477678051388) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 774704908015599640) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646729) (lf 792711607729127438) (lf 1646729) (lf 1646729)) (node (lf 62129722499121) (lf 7674584201973245181964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981059645083369476) (lf 963877532842246168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460911) (lf 1135001674567352364) (lf 12953460911) (lf 12953460911)) (node (lf 5704933397) (lf 1071946878650048548) (lf 5704933397) (lf 5704933397)) (node (lf 8255266875) (lf 103363622961166) (lf 8255266875) (lf 8255266875))) (node (node (lf 846763051944411276) (lf 1035935127954047016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825541145) (lf 7084324435803647606824) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 999913478498795600) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 1062930883168206868) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 103365904662576) (lf 4630585349)) (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 98415418064904) (lf 12819226783) (lf 12819226783)) (node (lf 62129722662957) (lf 8707709954294892953608) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1171471) (lf 3342701) (lf 1071978764487606340) (lf 1171471)) (node (lf 1062952877965025444) (lf 8264925054926368129048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794243) (lf 9933086740) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 846753700323491852) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 107214464581684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 1026922980091658298) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 13959618640) (lf 14967038103) (lf 14967038103)) (node (lf 16980598973) (lf 8707709957593427836942) (lf 16980598973) (lf 16980598973))) (node (node (lf 52228882915351) (lf 107213927350316) (lf 52228882915351) (lf 52228882915351)) (node (lf 138001528610971) (lf 7084360466799689891884) (lf 138001528610971) (lf 138001528610971)) (node (lf 1843423) (lf 5682227753418909384712) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 8191093043734633545754) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 15838576708) (lf 2617319431)) (node (lf 22542605918217) (lf 1144031966183538774) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 806234502648332300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9298226494919463764140) (lf 5460875833932270125068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026924169) (lf 3408249) (lf 14026924169) (lf 14026924169)) (node (lf 97318524477583) (lf 783713207050420254) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 1062947928283119636) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 8707863078881247084556) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 10470121592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 116558702510164) (lf 516153) (lf 516153)) (node (lf 123159531028632) (lf 1112519961656279088) (lf 123159531028632) (lf 123159531028632)) (node (lf 17114816703) (lf 6493947549655459119124) (lf 17114816703) (lf 17114816703))) (node (node (lf 999903581552427150) (lf 107214061633582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570810925) (lf 7379562416274619760686) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328745918533) (lf 639585918575034376) (lf 64328745918533) (lf 64328745918533)) (node (lf 3277089) (lf 8707655920994969059354) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 90119) (lf 3326257) (lf 11006410788) (lf 90119)) (node (lf 24741763391493) (lf 1008913531397734458) (lf 24741763391493) (lf 24741763391493)) (node (lf 103915996946589) (lf 8486403099391829803072) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040911015) (lf 8191047997842755108872) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152082650513412) (lf 3178845) (lf 1071953475719954480) (lf 9740205152082650513412)) (node (lf 12416524453) (lf 126456924405862) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1071933684510515212) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 6051225687487578062860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 1134999475544096808) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 846775147242684452) (lf 15101206729) (lf 15101206729)) (node (lf 974935) (lf 8707556835206096961550) (lf 974935) (lf 974935))) (node (node (lf 10404369013426299748362) (lf 1144021518340046878) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1368215) (lf 1144052854287220860) (lf 1368215) (lf 1368215)) (node (lf 191323345469524) (lf 114354578571315) (lf 191323345469524) (lf 191323345469524)) (node (lf 3252619) (lf 792714902841458708) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3178813) (lf 999889283538518052) (lf 1597575)) (node (lf 95119098552453) (lf 107215269593152) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341791) (lf 738665109102297096) (lf 4228341791) (lf 4228341791)) (node (lf 7449960547) (lf 122054918258696) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155211) (lf 3539301) (lf 1062952873400778812) (lf 1155211)) (node (lf 59927477723149) (lf 6641539518842936737816) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 98415820718094) (lf 647179) (lf 647179)) (node (lf 1657386792527724592) (lf 103363488743436) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 117108257235091) (lf 1035935126880305176) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460905) (lf 864786796436258862) (lf 12953460905) (lf 12953460905)) (node (lf 12544308434414017740820) (lf 12616958003) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980598971) (lf 122055320911886) (lf 16980598971) (lf 16980598971))) (node (node (lf 846763051944411276) (lf 1144021519011135528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622761) (lf 783718701655769128) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1062963869255565392) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260685) (lf 1062930883168223252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 122057602613296) (lf 2483200005)) (node (lf 11342766243) (lf 1035944475614822484) (lf 11342766243) (lf 11342766243)) (node (lf 4362592305) (lf 1112503466297262088) (lf 4362592305) (lf 4362592305)) (node (lf 13429734148749317144620) (lf 999873890375729160) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593105863866925062) (lf 3375473) (lf 1071971067906097222) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 810731503327019032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925259) (lf 846775146168942612) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 76970512121868) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 109961632899144) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 1144016570403504186) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 16577708126) (lf 14430150809) (lf 14430150809)) (node (lf 16980484285) (lf 1062927584633323534) (lf 16980484285) (lf 16980484285))) (node (node (lf 86441664369572064459407374) (lf 878300895061114926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126003273486450842) (lf 9297996777246626889772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 630578719186059272) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 103364428267546) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 15838576710) (lf 4764852231)) (node (lf 31338833158153) (lf 123152819290123) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 12013633548) (lf 680003) (lf 680003)) (node (lf 69826572574827) (lf 6936615359831718608908) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027202701) (lf 3506553) (lf 14027202701) (lf 14027202701)) (node (lf 131403519221903) (lf 963857192145567774) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 10335182874) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 6051198666989325418510) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677893641) (lf 139651064234110) (lf 1677893641) (lf 1677893641)) (node (lf 417815) (lf 117658214137942) (lf 417815) (lf 417815)) (node (lf 1007707) (lf 1062952874139287612) (lf 1007707) (lf 1007707)) (node (lf 140204578824415) (lf 90169885884436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6510092313) (lf 878307492533633076) (lf 6510092313) (lf 6510092313)) (node (lf 11658900736126696718380) (lf 1008901981559586862) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 13134604257418382426148) (lf 6051198663690790535176) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522851) (lf 936833390257668122) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 129753378816036) (lf 155659)) (node (lf 88253503491431971867082756) (lf 107214866874426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 1008916275210747976) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503794345) (lf 6493992579054663139336) (lf 15503794345) (lf 15503794345))) (node (node (lf 11342520455) (lf 3293533) (lf 1071953475719970864) (lf 11342520455)) (node (lf 12416524425) (lf 13087211632) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 806225706689396750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983726) (lf 7674539165976971395084) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161240211) (lf 107212853936152) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681343016) (lf 837764099160358956) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5704933395) (lf 98417297113124) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 6936714440123032567822) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043492070650799079562) (lf 878304193193394216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515577) (lf 7379508364282998194206) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 122057803939910) (lf 53332690001951) (lf 53332690001951)) (node (lf 3358983) (lf 8707655917696434176020) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1335443) (lf 3326269) (lf 1062939679261245476) (lf 1335443)) (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 12013600776) (lf 8523341855) (lf 8523341855)) (node (lf 16846266603) (lf 792708305905909768) (lf 16846266603) (lf 16846266603))) (node (node (lf 147335430619140) (lf 3457383) (lf 114354578571332) (lf 147335430619140)) (node (lf 103915728511117) (lf 6346436649659320827928) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 999897533097164814) (lf 1679555) (lf 1679555)) (node (lf 958547) (lf 122055186694156) (lf 958547) (lf 958547))) (node (node (lf 99516071190661) (lf 1144021517937393688) (lf 99516071190661) (lf 99516071190661)) (node (lf 417827) (lf 1008901984512376878) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1466436) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 792711604440793102) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 878307491996762156) (lf 2080595983) (lf 2080595983)) (node (lf 12416524441) (lf 900812291967615016) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 1062971569863491678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211535) (lf 8781587009179482718228) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 12617039932) (lf 10000343173)) (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568176) (lf 1071931485487259656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127639781) (lf 999873890375745544) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 13892706439) (lf 3539313) (lf 8707863116264642429008) (lf 13892706439)) (node (lf 34637904994319) (lf 864774699392434200) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480269) (lf 135799618699284) (lf 15906480269) (lf 15906480269)) (node (lf 2056403) (lf 1071933684510654476) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 117660831678550) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460757) (lf 954873082634993736) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101239497) (lf 15972810803) (lf 15101239497) (lf 15101239497)) (node (lf 69827243663455) (lf 1062927584633339918) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 122606218076303) (lf 954870335063883822) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026797) (lf 900814490990870572) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 8707493781512778776584) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 122056126218266) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 130855843250256) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 1135030264486920288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 55531042054213) (lf 98415686483980) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856897071) (lf 8190993956846249820172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489046913160) (lf 3375485) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1071961176731410598) (lf 1144001177240715294) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 792718204798894106) (lf 16040845519) (lf 16040845519)) (node (lf 7852433461) (lf 666610814874189838) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 878300893987373086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123072213014) (lf 1144037461124431968) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 16576462916) (lf 14967070931) (lf 14967070931)) (node (lf 17114833089) (lf 7674584206371291693076) (lf 17114833089) (lf 17114833089))) (node (node (lf 1297089473536049176) (lf 1008913530995081268) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139101174472891) (lf 9297996781644673400884) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 666607516205088776) (lf 15906676963) (lf 15906676963)) (node (lf 3375401) (lf 936833390257684506) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 792723699068698660) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 900827140743299136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298010295745849426076) (lf 123153356292192) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 126459139653800) (lf 8191093033839028895752) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 110511187370117) (lf 3277151) (lf 8707863098672456384560) (lf 110511187370117)) (node (lf 26941055082509) (lf 139651063988344) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142137864) (lf 9529876494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372022478413690945710) (lf 6493992581253686394892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 878304192119652376) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333661736) (lf 1026915283510263852) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 936838890433151012) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 8191093037137563779086) (lf 8523849851) (lf 8523849851))) (node (node (lf 86322065875085) (lf 963877533915988008) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639541) (lf 900806794409476126) (lf 8120639541) (lf 8120639541)) (node (lf 105784551419033653416149022) (lf 129754385449030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 8781496937186935144468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3440961) (lf 8781587017975575740452) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1035937878545055816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 846775145363636232) (lf 17114341567) (lf 17114341567)) (node (lf 62129722712165) (lf 8781442887394336833544) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10537246853) (lf 3195245) (lf 999913472794427460) (lf 10537246853)) (node (lf 130304812884133) (lf 7084324427007554584600) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695939) (lf 806234503185203220) (lf 1695939) (lf 1695939)) (node (lf 1007667) (lf 792710504929165324) (lf 1007667) (lf 1007667))) (node (node (lf 6641530511650192507012) (lf 94568470110252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466531) (lf 1135002774078980142) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 974918) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566525) (lf 8781442890692871716878) (lf 8389566525) (lf 8389566525))) (node (node (lf 6375596055) (lf 1008913530458210348) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665754) (lf 8264925065921484406828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1071986461673111660) (lf 794719) (lf 794719)) (node (lf 3326223) (lf 6493992588950267789338) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 130854501072956) (lf 11074183301)) (node (lf 15503515783) (lf 1035945575126450262) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 806225706555179020) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135037413930598604) (lf 8707800026287440527368) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722761) (lf 3473779) (lf 9597722761) (lf 9597722761)) (node (lf 61027123585039) (lf 1008889887468552216) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376005711) (lf 135799618715668) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1071933684510670860) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 125357413072996) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 1135017067730141256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159665344712) (lf 98418102419504) (lf 123159665344712) (lf 123159665344712)) (node (lf 14093884494345342271550) (lf 8781587005880947834894) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 855771350710796430) (lf 1026916381881040942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860077) (lf 94566053969964) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 6051171642093026263048) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 792718201376342042) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 846773491532791856) (lf 11208351879)) (node (lf 92919941079177) (lf 125357412712548) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 76973800472588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833839) (lf 81373255860236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 864783497901375528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 999897533902471194) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547861) (lf 8781316789903305113614) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 1144039660147687524) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 135804584968260) (lf 16846119067) (lf 16846119067)) (node (lf 17047716032) (lf 96766955749396) (lf 17047716032) (lf 17047716032))) (node (node (lf 6644080675) (lf 107214464221236) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021037) (lf 900818889037381684) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813)) (node (lf 3522857) (lf 8191291202118238208026) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 8781713113267584204826) (lf 155653)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 7822320312737077985344) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400242012121219110) (lf 693629113969360904) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 40134926082057) (lf 3473751) (lf 936845484885573680) (lf 40134926082057)) (node (lf 97318121808009) (lf 1144039659006836836) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 999876091076919308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 8191020978444014092300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622121) (lf 1026913084487008296) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756680) (lf 11006828580) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 991351) (lf 693632412638461966) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 107212987826206) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 139648446742640) (lf 1564839) (lf 1564839)) (node (lf 1567320846489043028) (lf 130849266237491) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3162371) (lf 122055723565076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138823) (lf 3391803) (lf 8707709969688055742500) (lf 1138823)) (node (lf 99517413499043) (lf 1026927930309902400) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592287) (lf 1112466082901360648) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 9127362568) (lf 7449976939) (lf 7449976939))) (node (node (lf 106507) (lf 3375461) (lf 1062952873400762428) (lf 106507)) (node (lf 33538124849165) (lf 864776900563173400) (lf 33538124849165) (lf 33538124849165)) (node (lf 647235) (lf 78069889392654) (lf 647235) (lf 647235)) (node (lf 1657386792662171728) (lf 8191093036038052151308) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10182981059645284720644) (lf 1008913529116033048) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106114751766697) (lf 1144008873822109740) (lf 106114751766697) (lf 106114751766697)) (node (lf 7852433477) (lf 1071946879254511652) (lf 7852433477) (lf 7852433477)) (node (lf 17114833147) (lf 9530015758) (lf 17114833147) (lf 17114833147))) (node (node (lf 86321998758028) (lf 107213658914856) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120639529) (lf 774711502401011752) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 1112511167710609488) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178765) (lf 1071938082557165588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 11811717168) (lf 1409392645)) (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 135798813409288) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 8781496930589865377800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 3162479) (lf 1071986461069115460) (lf 43433863667727)) (node (lf 1062946280693858444) (lf 783709905562746904) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925315) (lf 16577101844) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 846753700457709580) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 102265051504698) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 102265051283514) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 16577593424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 78070023749646) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 107213927415852) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221082) (lf 810742498443296812) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321425) (lf 6051162634893771505672) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 8707601877799440515098) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 15972810820) (lf 4764803079)) (node (lf 26940786663433) (lf 1026943869671735392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 738667312688955404) (lf 1597507) (lf 1597507)) (node (lf 1135037413527748780) (lf 5682236762817187397644) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14027202703) (lf 3424633) (lf 14027202703) (lf 14027202703)) (node (lf 131403519221927) (lf 837756402578964510) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 1112518860265586708) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 8781650055176219508748) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 13087506552) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 1135023664799907924) (lf 466983) (lf 466983)) (node (lf 1794139) (lf 103366106054716) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 693635711039127572) (lf 17114718431) (lf 17114718431))) (node (node (lf 4362330137) (lf 1135014320159031342) (lf 4362330137) (lf 4362330137)) (node (lf 11658630518499585720364) (lf 8412616113201252728878) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 59930162274341) (lf 7674485120582419595272) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 8781442897289941483546) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 11006427172) (lf 155655)) (node (lf 55528357437477) (lf 1026922978950807610) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 900825486107148352) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 8707556831907562078216) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9740205152083657170950) (lf 3195229) (lf 936845484885590064) (lf 9740205152083657170950)) (node (lf 11342749833) (lf 1135033563021803622) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 1071955127001006092) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452495) (lf 84671790792716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 109964249595915) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 1144006674798854184) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322191048) (lf 98417297096740) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089207) (lf 8781343811501069385742) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 7379454321087469649950) (lf 2023591) (lf 2023591)) (node (lf 191323345518676) (lf 114361222430790) (lf 191323345518676) (lf 191323345518676)) (node (lf 3326211) (lf 792714902975676436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3195197) (lf 1062939679261229092) (lf 1204363)) (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 738665113665699848) (lf 8523341883) (lf 8523341883)) (node (lf 8255299691) (lf 129751499767816) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171595) (lf 3359079) (lf 1071960072789737532) (lf 1171595)) (node (lf 103915728511141) (lf 7379409281792660979736) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 78073312100366) (lf 876635) (lf 876635)) (node (lf 974965) (lf 9395798028) (lf 974965) (lf 974965))) (node (node (lf 86321931657349) (lf 107212585173016) (lf 86321931657349) (lf 86321931657349)) (node (lf 864788446912544936) (lf 900815593455288366) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916693) (lf 12617932860) (lf 14295916693) (lf 14295916693)) (node (lf 17114816699) (lf 129751902421006) (lf 17114816699) (lf 17114816699))) (node (node (lf 103364630315148) (lf 878297596391964716) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416622745) (lf 7084360464600666636328) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 1112518864292118608) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293453) (lf 1071938082557181972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 129754184122416) (lf 4630683653)) (node (lf 11745435815) (lf 116561319690324) (lf 11745435815) (lf 11745435815)) (node (lf 4362575929) (lf 999873890375589896) (lf 4362575929) (lf 4362575929)) (node (lf 13429788193594314407980) (lf 1062924286098440200) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593105864873598986) (lf 3441009) (lf 1062971565098647622) (lf 9961593105864873598986)) (node (lf 1433647) (lf 810731503863889944) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226382986) (lf 81368424275988) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056439) (lf 936825693676273676) (lf 2056439) (lf 2056439))) (node (node (lf 2080563219) (lf 109964250284104) (lf 2080563219) (lf 2080563219)) (node (lf 101716973625493) (lf 900825489059938368) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255881) (lf 15838576691) (lf 15101255881) (lf 15101255881)) (node (lf 139104664527037) (lf 1071934784022282254) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 878304193596047406) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 7379562415175108132908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 630578719320277000) (lf 7181475939) (lf 7181475939)) (node (lf 3375385) (lf 10335322138) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 15972810822) (lf 4764917767)) (node (lf 31339370061833) (lf 123152819290179) (lf 31339370061833) (lf 31339370061833)) (node (lf 811075) (lf 9396215820) (lf 811075) (lf 811075)) (node (lf 62129856929839) (lf 639588117464072204) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027202697) (lf 3539321) (lf 14027202697) (lf 14027202697)) (node (lf 131403384938639) (lf 1008893188419354654) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 12013748250) (lf 14966989007) (lf 14966989007)) (node (lf 8389566517) (lf 81373390077966) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 878294296917508126) (lf 3825410069) (lf 3825410069)) (node (lf 516135) (lf 1144031963566293078) (lf 516135) (lf 516135)) (node (lf 745499) (lf 1112519962461585468) (lf 745499) (lf 745499)) (node (lf 140203773386943) (lf 6493992585651732906004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 158333969612824) (lf 900827139937992756) (lf 158333969612824) (lf 158333969612824)) (node (lf 106115557187765) (lf 1008901982096457774) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134568224772871192612) (lf 81372987424776) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195173) (lf 999883785980379162) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 130852890460196) (lf 286739)) (node (lf 88255274414894044227608610) (lf 107214866939962) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697964) (lf 109959216758856) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369576617) (lf 6936714436824497684488) (lf 15369576617) (lf 15369576617))) (node (node (lf 110511187370119) (lf 3342685) (lf 8191291214212866113584) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 138551552344176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154308) (lf 693632411363393550) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1076488969238724782) (lf 8191048000041778364428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126824) (lf 864785696924631084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102157552558725185994768402) (lf 135800692457508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264583224) (lf 738668408778031118) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 8264952079822667284510) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 122053777408070) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 8781442893991406600212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1071946878650204196) (lf 1597587)) (node (lf 125906229436549) (lf 1008916274136809539) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 9127780360) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 7674638242969750470664) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 3506535) (lf 122052099489860) (lf 1206988890263601156)) (node (lf 130304812916909) (lf 6641584554839210524696) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 1062927584633184270) (lf 1794253) (lf 1794253)) (node (lf 958515) (lf 129751768203276) (lf 958515) (lf 958515))) (node (node (lf 117108257235077) (lf 107212988186654) (lf 117108257235077) (lf 117108257235077)) (node (lf 417811) (lf 1026916383021891630) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 2023492) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615725) (lf 7674638246268285353998) (lf 8389615725) (lf 8389615725))) (node (node (lf 4228112411) (lf 900827139401121836) (lf 4228112411) (lf 4228112411)) (node (lf 864792845361676440) (lf 6641611587432091074604) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9371950412022486253726) (lf 1071978769118249054) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244303) (lf 8707863083279293595668) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 114361826410556) (lf 11074084997)) (node (lf 15503515811) (lf 1008923977362178134) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 1071955126732570632) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127590605) (lf 1062924286098456584) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 3359091) (lf 8781650092559614853200) (lf 11745353871)) (node (lf 61027123601455) (lf 8265042148516679974936) (lf 61027123601455) (lf 61027123601455)) (node (lf 129756332400780) (lf 81368558493716) (lf 129756332400780) (lf 129756332400780)) (node (lf 2056371) (lf 936825693676290060) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 123155772432480) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 1008916278163537992) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239449) (lf 15973376110) (lf 15101239449) (lf 15101239449)) (node (lf 69827243532351) (lf 1071934784022298638) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 122608365592731) (lf 963877534318641198) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311931) (lf 963864886311043116) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789603) (lf 8781280757807751200776) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 129752707727386) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 129757271130206) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 1144037463741677664) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 55531042021381) (lf 135799081828364) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826572574767) (lf 8707502790911056789516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114361021612172) (lf 3391869) (lf 114361021612172) (lf 114361021612172)) (node (lf 1071953480082833550) (lf 774711505353801768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 98416626008090) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 7674512145478718750734) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 878304192522305566) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515699) (lf 125354795466852) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 114361222430788) (lf 16846151899) (lf 16846151899)) (node (lf 17114603713) (lf 8191093040436098662420) (lf 17114603713) (lf 17114603713))) (node (node (lf 158336117375000) (lf 1026919680415924276) (lf 158336117375000) (lf 158336117375000)) (node (lf 103916399665325) (lf 7379562419573154644020) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789605) (lf 666607516339306504) (lf 15369789605) (lf 15369789605)) (node (lf 3408169) (lf 999883785980395546) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8191147092427720228900) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 954870336271843392) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 135805524607027) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 126459139653800) (lf 8707601867903835865096) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 11342651529) (lf 3318163) (lf 8781650074967428808752) (lf 11342651529)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712329) (lf 12013649934) (lf 1712329) (lf 1712329)) (node (lf 62129856946257) (lf 6936714439023520940044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182836929063844724740) (lf 878307490654584856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702701) (lf 1035922482765021228) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 1112503468176310308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 8707601871202370748430) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386186389) (lf 1008913530189774888) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543145) (lf 1008893185466564638) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186910) (lf 135805524607046) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3227913) (lf 81368558632980) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3473729) (lf 8707863092075386617892) (lf 872488965)) (node (lf 8412526037914533249156) (lf 109964249923656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 74771354509320) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930667) (lf 846751501300236296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611119757) (lf 3244397) (lf 1062963868517138500) (lf 11611119757)) (node (lf 130303739076749) (lf 774702706307989528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794255) (lf 1112479277846396948) (lf 1794255) (lf 1794255)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 107213927710764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 1144009973333737518) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248573974) (lf 2023494) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389500989) (lf 846754799835119630) (lf 8389500989) (lf 8389500989))) (node (node (lf 4228112399) (lf 1026915282369413164) (lf 4228112399) (lf 4228112399)) (node (lf 11585104751532957909018) (lf 783720900679024684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338129) (lf 1112519965682810988) (lf 6510338129) (lf 6510338129)) (node (lf 3358995) (lf 738675005847797786) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1105927) (lf 3457353) (lf 573508) (lf 1105927)) (node (lf 8486285992611741450374) (lf 117660831318102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 1112470481216372748) (lf 12953559225) (lf 12953559225)) (node (lf 1135037413930598572) (lf 8707863076682223829000) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879440525) (lf 3539315) (lf 11879440525) (lf 11879440525)) (node (lf 11142328850567662002214) (lf 83570937692184) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 936847138716516372) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 8191291194421656813580) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 126456924700774) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 1008922875233304660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159665344664) (lf 135801497763888) (lf 123159665344664) (lf 123159665344664)) (node (lf 115457101795695841518534718) (lf 8707863079980758712334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999886538786652302) (lf 1026927929101942830) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738221977645) (lf 7379508373079091216430) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162520133) (lf 78074452492296) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440927) (lf 792718201510559770) (lf 3440927) (lf 3440927)))) (node (node (node (lf 747680011046158471) (lf 3391829) (lf 846773491667009584) (lf 747680011046158471)) (node (lf 11342766245) (lf 125353654681700) (lf 11342766245) (lf 11342766245)) (node (lf 11953940565910645915652) (lf 135799081844748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324271) (lf 6493920523659648335884) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 900812294920405032) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 1062947928685772826) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443547829) (lf 6051225688587089690638) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876937) (lf 963877533244899358) (lf 10268876937) (lf 10268876937)) (node (lf 2023609) (lf 126454307160166) (lf 2023609) (lf 2023609)) (node (lf 6510305365) (lf 129749620391987) (lf 6510305365) (lf 6510305365)) (node (lf 139654889996480) (lf 103364025614356) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 10699552943005363372067) (lf 107214464286772) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100906021021) (lf 1008905280094470196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260004) (lf 8781316786604770230280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359023) (lf 8707800036183045177370) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 96768029491236) (lf 286725)) (node (lf 55528088969251) (lf 954870335869190202) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472877) (lf 8265042170506912530496) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400238163494748198) (lf 693629114103578632) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9740061028098481635332) (lf 3490135) (lf 999895880608284720) (lf 9740061028098481635332)) (node (lf 11879653541) (lf 1144039662764933220) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1112511163147206668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567638062) (lf 8707529812508821061644) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570256915) (lf 3473791) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 92369446633512) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432137) (lf 16577232932) (lf 14027432137) (lf 14027432137)) (node (lf 1040503) (lf 7674539167076483022862) (lf 1040503) (lf 1040503))) (node (node (lf 10404368998033136959498) (lf 107212987891742) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564823) (lf 138548935098488) (lf 1564823) (lf 1564823)) (node (lf 191321466421332) (lf 130853897093188) (lf 191321466421332) (lf 191321466421332)) (node (lf 3195139) (lf 129752305074196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3440955) (lf 90164651655204) (lf 1204359)) (node (lf 125906229436579) (lf 1035935129564659776) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523358271) (lf 806225706286743560) (lf 8523358271) (lf 8523358271)) (node (lf 7315742819) (lf 9127378952) (lf 7315742819) (lf 7315742819))) (node (node (lf 122891) (lf 3391845) (lf 1071960072789721148) (lf 122891)) (node (lf 59927477723173) (lf 1008892088639291416) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 98415820701710) (lf 745551) (lf 745551)) (node (lf 1657386792662171696) (lf 8781388846397831544844) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 86321931657363) (lf 1026904287253135384) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686313) (lf 810743600907714606) (lf 11879686313) (lf 11879686313)) (node (lf 5704818709) (lf 11811577904) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 9530032142) (lf 16980599019) (lf 16980599019))) (node (node (lf 103364630364308) (lf 107213658980392) (lf 103364630364308) (lf 103364630364308)) (node (lf 8120639513) (lf 774711502937882664) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 1062963868517138483) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 936830091722801172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 11811733552) (lf 2483134469)) (node (lf 6912548903) (lf 1026937272601968724) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 936847137911209992) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 74771488866312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 999913472794427462) (lf 9961448981879698046982)) (node (lf 1062952877965025420) (lf 783709906099617816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 792714901700608020) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 8191201122429109239820) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 107214867234874) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 102265051349050) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 14898937907) (lf 15101255893) (lf 15101255893)) (node (lf 16980549869) (lf 936826793187901454) (lf 16980549869) (lf 16980549869))) (node (node (lf 52228882882575) (lf 1135014320024813612) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261234) (lf 9297969755648862617644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843409) (lf 76974940848136) (lf 1843409) (lf 1843409)) (node (lf 3277077) (lf 8781388854094412939290) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3293515) (lf 13959299142) (lf 1543626759)) (node (lf 31339370061861) (lf 1026943873429831776) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 1112479277309526028) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 11879424137) (lf 3449251) (lf 11879424137) (lf 11879424137)) (node (lf 105015240155279) (lf 864778000343236638) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 806234503587856410) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 8781713105571002810380) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 138548935221372) (lf 1677910037) (lf 1677910037)) (node (lf 516147) (lf 1144030864054665300) (lf 516147) (lf 516147)) (node (lf 778331) (lf 135802303053884) (lf 778331) (lf 778331)) (node (lf 17114718399) (lf 7674539170375017906196) (lf 17114718399) (lf 17114718399))) (node (node (lf 6509813785) (lf 1144021519413788718) (lf 6509813785) (lf 6509813785)) (node (lf 11658900736126696767532) (lf 900815590502498350) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 64328208785445) (lf 8190993954647226564616) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391779) (lf 846761396904886298) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 114360215797796) (lf 286727)) (node (lf 55528894308389) (lf 1026927929907249210) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971869) (lf 900825486644019264) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023753) (lf 8781343808202534502408) (lf 15504023753) (lf 15504023753))) (node (node (lf 9740205152083657170948) (lf 3244381) (lf 999895880608301104) (lf 9740205152083657170948)) (node (lf 12416589993) (lf 1144040762276560998) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 1071933685114978316) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 693631312992616460) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 126456924258315) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 783720903631814700) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 135800692441124) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 90169483231246) (lf 2023655) (lf 2023655))) (node (node (lf 102815008776339) (lf 878297596123529256) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 8264898036627138740254) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 114357195898950) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3277117) (lf 936838887815823396) (lf 1335435)) (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 1112479277041090568) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 130851011411976) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3408231) (lf 8707863105269526151228) (lf 1269899)) (node (lf 97318390243469) (lf 711652311524687896) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063621130) (lf 135799216062478) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007733) (lf 9395814412) (lf 1007733) (lf 1007733))) (node (node (lf 99516339658901) (lf 107212585238552) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 954858788983832622) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 12617441340) (lf 16443416725) (lf 16443416725)) (node (lf 16846250171) (lf 130851414065166) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 7379562412976084877352) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1071971072536854608) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326221) (lf 8191291198819703324692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 130853695766576) (lf 4630814725)) (node (lf 11342766215) (lf 116561319755860) (lf 11342766215) (lf 11342766215)) (node (lf 4362575921) (lf 999897532694511624) (lf 4362575921) (lf 4362575921)) (node (lf 13429788191944845590572) (lf 1071931485487398920) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671480967) (lf 3457393) (lf 1071978764487606342) (lf 10671480967)) (node (lf 26941189316623) (lf 7379562404179991855128) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 98416223354900) (lf 15906513101) (lf 15906513101)) (node (lf 2023651) (lf 999876089398984716) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 116558702665812) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 1008911880117026880) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255833) (lf 15839158380) (lf 15101255833) (lf 15101255833)) (node (lf 1139548161054703804) (lf 936826793187917838) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076311) (lf 878307492130979886) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 864785693971841068) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 7674476113383164837896) (lf 7181492323) (lf 7181492323)) (node (lf 3408153) (lf 10335338522) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 122059750096976) (lf 4765048839)) (node (lf 10920724719606218145828) (lf 123158389456992) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 16577036300) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 639588117598289932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96766553849992) (lf 3187075) (lf 96766553849992) (lf 96766553849992)) (node (lf 131404458745999) (lf 86871888494622) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 16577151002) (lf 16040730831) (lf 16040730831)) (node (lf 7852564565) (lf 6493920524759159963662) (lf 7852564565) (lf 7852564565))) (node (node (lf 31337759285257) (lf 878296495940796446) (lf 31337759285257) (lf 31337759285257)) (node (lf 974887) (lf 123155772211296) (lf 974887) (lf 974887)) (node (lf 8255168603) (lf 12013060164) (lf 8255168603) (lf 8255168603)) (node (lf 9408965512754617893054) (lf 6936714443421567451156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 158336117096472) (lf 954870335466537012) (lf 158336117096472) (lf 158336117096472)) (node (lf 106115557187757) (lf 95665565597742) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604253569890156580) (lf 6493920521460625080328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227941) (lf 1062934181703090202) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 6936768495413189017636) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1135014320964337722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 1135017065582559304) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15436906696) (lf 738665110243147784) (lf 15436906696) (lf 15436906696))) (node (node (lf 10268778629) (lf 3162463) (lf 8707800048277673082928) (lf 10268778629)) (node (lf 1417261) (lf 139651063988336) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 738668407637180430) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1144045712696787118) (lf 8781343810401557757964) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1220629) (lf 878294296514854936) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678124) (lf 954857689472204844) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 936838887815667748) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161144) (lf 738668408912248846) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 7379562407478526738462) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 135804584968262) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424519) (lf 846758098370002964) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1597603) (lf 3375425) (lf 8191291207615796346916) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1008916280780783688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 16577003528) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 8191147077034557440008) (lf 16846282987) (lf 16846282987))) (node (node (lf 147337511018506) (lf 3539303) (lf 129749620408388) (lf 147337511018506)) (node (lf 130304007577741) (lf 8264898033328603856920) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 1062927585371848718) (lf 1925325) (lf 1925325)) (node (lf 1007715) (lf 130851279847436) (lf 1007715) (lf 1007715))) (node (node (lf 117110136316053) (lf 92369446854696) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 95667981516846) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 573491) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615677) (lf 8191147080333092323342) (lf 8389615677) (lf 8389615677))) (node (node (lf 6375596059) (lf 954870334929666092) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 7084333445201925619756) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1112519964743286878) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8781713109969049321492) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 122058407919676) (lf 10000375941)) (node (lf 11745419399) (lf 1026938372113596502) (lf 11745419399) (lf 11745419399)) (node (lf 12953575613) (lf 1071931486091722760) (lf 12953575613) (lf 12953575613)) (node (lf 139104127590573) (lf 1071931485487415304) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 3391859) (lf 8781713142954398154832) (lf 13892837519)) (node (lf 61026184060943) (lf 900803495874592792) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 98416223371284) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 999876089399001100) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 123158389817440) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 109961632677960) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295834777) (lf 98418102403120) (lf 14295834777) (lf 14295834777)) (node (lf 14093884496544902529086) (lf 8191291195521168441358) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606218043535) (lf 1008901980485607470) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 1008900882047959084) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504007331) (lf 5460875831733246869512) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 130852219371546) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 130856782774366) (lf 11208302727)) (node (lf 10920724719606218129416) (lf 1035953271707844708) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11953940565910847266882) (lf 76970511982604) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856700463) (lf 8781289767206029213708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114361021612168) (lf 3416479) (lf 114361021612168) (lf 114361021612168)) (node (lf 1071961176731410574) (lf 783718704608559144) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 135800021352474) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 8191020979543525720078) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 878307491057238046) (lf 10268893333) (lf 10268893333)) (node (lf 1564857) (lf 125354795532388) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 135803645329476) (lf 14967070875) (lf 14967070875)) (node (lf 16980385985) (lf 8707601874500905631764) (lf 16980385985) (lf 16980385985))) (node (node (lf 1335331) (lf 1026927929504596020) (lf 1335331) (lf 1335331)) (node (lf 103916399665309) (lf 8412580087702768582708) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443613413) (lf 7674512142180183867400) (lf 16443613413) (lf 16443613413)) (node (lf 3424553) (lf 1062934181703106586) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 8707655926492527198244) (lf 1204357)) (node (lf 95119098552483) (lf 963877535526600768) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564735) (lf 630578718045208584) (lf 1564735) (lf 1564735)) (node (lf 15436677288) (lf 8781388844198808289288) (lf 15436677288) (lf 15436677288))) (node (node (lf 13490135177) (lf 3342687) (lf 8781713125362212110384) (lf 13490135177)) (node (lf 33538393350157) (lf 711654513232298008) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399305) (lf 9530433550) (lf 14027399305) (lf 14027399305)) (node (lf 62129856946225) (lf 738667309266403340) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981044251920580612) (lf 900827138058944536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783081) (lf 94568469889068) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1062939679261089828) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 8781388847497343172622) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1026913083346157608) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543129) (lf 1008893186003435550) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 130853897093190) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260681) (lf 936830091722784788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8781650068370359042084) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 109964249989192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 98415418048520) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478821) (lf 846751501434454024) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 13758734477) (lf 3260781) (lf 1071971067906097220) (lf 13758734477)) (node (lf 130304812884109) (lf 774702706844860440) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925327) (lf 9932529684) (lf 1925327) (lf 1925327)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987))) (node (node (lf 7822230220957885309074) (lf 95667981738030) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 98966516400180) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 13959299123) (lf 14967038163) (lf 14967038163)) (node (lf 14020088513050675347516) (lf 846754799969337358) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375596047) (lf 1026927928967725100) (lf 6375596047) (lf 6375596047)) (node (lf 105016045559963) (lf 783720901215895596) (lf 105016045559963) (lf 105016045559963)) (node (lf 794705) (lf 5239505895649074839560) (lf 794705) (lf 794705)) (node (lf 3391763) (lf 738675005982015514) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 13959299140) (lf 1006706695)) (node (lf 1384489) (lf 117660831383638) (lf 1384489) (lf 1384489)) (node (lf 12953559217) (lf 806229005090111500) (lf 12953559217) (lf 12953559217)) (node (lf 1067481769849749676) (lf 8781650052977196253192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026924173) (lf 3252619) (lf 14026924173) (lf 14026924173)) (node (lf 91277957943850287122137102) (lf 756691609286148126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 1112503467102568468) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 10470121584) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 1026937273742819412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117661972889752) (lf 936845484885434416) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816751) (lf 8781713106670514438158) (lf 17114816751) (lf 17114816751))) (node (node (lf 999903581552459926) (lf 1035935128356700206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311925) (lf 8264952088618760306734) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930162520101) (lf 6936615357632695353352) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178785) (lf 7674638252865355120666) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3359063) (lf 8707709976285125509168) (lf 1122313)) (node (lf 11879653543) (lf 125357412778084) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 936847138179645452) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 666609715228344332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 954855490448949288) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791076936) (lf 1071955127940530202) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 84671925010446) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393365) (lf 1008913529518686238) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 1135033560404557926) (lf 1564851) (lf 1564851)) (node (lf 8389402715) (lf 129754385449028) (lf 8389402715) (lf 8389402715)) (node (lf 139654889996480) (lf 9932668948) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 11208532131) (lf 1135014320561684532) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 7379562422871689527354) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 6051225685288554807304) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 8781587012478017601562) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p43680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490a923c8c7105d4916150829f1db1490e05684d7095612a490f88f1100a113c18b82cd01b201cc9218dcd24123952921ceaf244a488a920c8350f5d48fe25580b6a47b1d7c34b47e3918e1f8a91cc805062d48a691484a92472204291dc8f111192046326906a8d5b1ab447387ff05c11ab640d881106e61ab41a35239917e231c4489235894e48d291bc317059a1a5a91ac5bf0b1148ce45f9231a25e1622917c5c30b6148b606c922b80e603e290fc4a91176193490f5229a0a6489e150906aa44b00f490c5223815a42ac17e84d71db2487c4788805062e0c6c166825f01b2006c01480731caa00f413480b520661eb444e883124430fac19f82c7046d487e76c84ab0f4e02da90ec10d0aee064a854c4a9219a42a4150864ca43700f405a5219895247fa90bc7110e1a16d290ac4b50962484e388870d0b55484601e808aa41f04f42008140a37b47cc07f91bc8fb3231c3ec520d8eca16c23a4c7430e921b728ffd1ff0169482e39e82ab2413193487f80b6a40f1934902c5af1125480e25984b924030cf419d8038a3ff43fc32651fd84d2084a8fdc89d101147e643a889509fe129c2c351b9809246e28fbd1f505020e428fac29302f6028a8f9c0a5008a02ca8f8c24721b516ce2df85048173011405c90ff0c9516be44e88c0878b16cc25e85ae86b30ce41fa835b06b20f1402d8225021a00e28f7c71b0e0e19d43ab51ed866e04bc1d6835a8f631ec44778798a3d7182c12e486990d212ba8f4c84510d9479e02491e5816a478e27f91e18f5e20d443a51df91be1e724a2c94507b624ea8eac2f104b21a428c7d1d501e923fe8c788fea3bb1ecc8edc8f11175455e8ab8344a3b304c40d251d7815602b404f80eea39b02bc056843902be076a8aad1cd23aa45520f0c4c9015e130405685b10b56150c0f051d5897202ac26080ad23a7143424f80ee805f1324260802f087616aa8e8c209200d0eee19883baa39f0dec1bb81daa39b171c8aa51cb906e472648088fea38f02b407a51c58ae207140c351c381fe061a8e0d1b7016946fe3d9884591e221128dec1872377440c3d251b9816611e48dbc7af106a21328dac85311be1ed28d9c89711de21aa8d8c8371047240441183b8a35f239c40851ad82360d128d5c901104546a611482c08e2f1c1438b51a788860bc28d2c5cb0bd1467e21b919ea34717cc36e51a1829e144429d5177a2ee0d128cfc24d063e0bc28cec4c10972466e24e850ca2f30cbc3738705073645e28ccc5170a89465e2228694a32b05f40a0487f8e0a1b9487b8715231e21fa886c26f06e644343f951878df20d7240ac441230d1e463c88814868b0cbc1a2519391ee21f28c1d18302e5464619b840307521be41ad518f920223828c6c3a523031c148c0518ba2fe09d23fcc8d10ff146262d39166a30f02bc19c872d0799461641d88e591ce23928c1c78f11d50d7e19b835ea2e302bc19c9170a30309d438a917f8ff22344474517d866e0ea41ad517b874a1c1419786e7041245e638a834322ef203c471517582aa111c0ed41e18872076a0eec1dd070e07828b9c8f10fc120fe3c8883e8fa3239c3e85171886a0f1246ac8851167234445947cf91ee1f3a3cac79511aa1b028b7c80f0f9d455e41c880f91ee203a40bc795102e0dca3fbc8e70fed22b648088ac919f234446751398daa0e42012c7250db90076012801d22ad00be26484c1015e02b4018802f004a00742d6913903b545b63058390a2d71bf41ae5169891a310a8b3c16307211f4e13787f30f2a1ff416e478f8f1e1f4a8b1c49322c5459619c870d0e5a1b728b1c48f20cd458619b835886bb0cdc1ae515f82fa028a8aed007209a0aa4754515b8556410a8acc4290e3e0ee619883b8a2af128c0515155815a02ac07a5153915a24043f95151920221fa17bcdcf1b9612346e642f585ea0e1417b514f83fe09728a6c8490f8f231c3e3514b86720f1c366839086af0cdc1ab514986721cac1e54bad87420e6c5d6514786720f128a2c6f70e9d450e1b9910d106d45062308459072144fe45e884791be211a29ec70b0a791d6e3ff88e710350b7e38384310eb60b7c89ec90710032344400513b867a0564879513982aa054c2d684c9007144de18a91358f4e23c44025133876643ca3c5c0b50f521e2c423847aa2631eac897c8c7112144b623385e508f544ae23385e5009e11ea894c4cf006e00bc27791278c5e1332892c84b0fe322743f851238ae61b72890c4430721447e16b80caa23b15dc26650fd808e43f405a511b8e7a193a05ac0a5016944660278269091e445e032808a8197029c06551158a721b04440911391ee235a888c8ef109d443e34f864aa21b240440b510b82d607ba884c06b0195441e3d2910591de1ec2881c8ef0fa944063eb88f10f6543fe460889d0f5943f610b90fb8f521fbe46f87eea1f3108419883d3077143de2888538824f049c0968038a1eb13cc34c50f38e1e09441c850f188821cb41e450ef89ee0362118c3fd0359088e1118231007143b6386868f21d709643064bf787360e845fb50e98a8a055c2b150e78b9617aa872c0bd0359438e19380bd059543861ca832f04220f741a150df851e09fc1c84c198e121c2c60c50dd872a0f4422950db8b961812115c30f06022fba10fc21f045600e2389c7050e252b361ca839f1599) (ReplayFast.packedGroup 6 0x113c17e85072486118c1bd837d076215848cc85629b731d9c1778696954712ac25490d924163b921e4c339087e0f2245dc98d13660c144d6475b85c21704170875b09a24992417c4a9094e1cf455147d5929202f44d9475b8eb60b8406284e505fa135c45d87d51cea0a7c91f844f0f5a22744048317059a171491384b723a51f5645d875b1b720b8417e87d5105d36ee19c83c89b730a7c75a48bb85c21d6c45d8db905fa135c2e291d30eb60b843b285c5089e0a8426b84a9096e489c16687790e6648e26dcc2a105fa1f560e987d491770a84417c2fd09ae17143b285b10aee1f560d492208eb70b840628dbd09ca138c3ad84d109ae17148cd475b835e1f546dc8f5f1dce36ec0e9875a8fab06bc25584a90faa074c9058e768fab113c15084ab0952129c0d4873d0c9a22e445d88bf118223bc47888c7113a1f543f0882f11221eb41f5858b247e0cfc28f8e972386061c74480fb24e604fa3adc75b200936f617080c509c6139426b84a9094e36f426880df1ebe0a8439e864d117e231c44892230b1149e622783169b7b031427184e5095612a46de8e7724163d7a6dec2e1018a138c26b84ab015a038c93c8ee71cc2113c14f80b70f5a22744048831062e0c6c166825f04d20364820801b005201ec6de85c524f936f66de83eb067e49ea93ec4e309ae4314247926b233549e617080c509c61cf415084d701c602b4254864d24f222ec45f8c911baa23c4463844f100a20bc18b831b07d60b3412f8269067e0364753801b005201ec93dc49d047a187c2fa860ca4f312a432688c1113a1eb491f52778e7a1932458c8e71161202e41a880a962b006c58a52758eca1e0291bc2a120e148ce28b86dc954748cc32642e1818a1364170905491af235c36042e1818a138426c906f018a49d455180c505c249da624c057033604340a146ad82aa110c0ed42e1a46e074c0d782a10952129c39e864d117222ec45f88ef11e2231c3ea87e1100a20bc448858b089e0fac1f384e309ca136418b831b03da046c06d86ad18920b8470446ad872e10a4122832f02d209a4356527382ca07b291bc4d70542138c26c84a9094e41cc91b84d909c641cc938c5c324931ccc93052378c9a22ec45f88f1118e201444885890b6e113c3b285b1098e48da906c02904752c5601482369547031427084d9095612a45518edd2416434a551c0c509ca136425584a9154639c49058f589547031426c84e5089e138c17e84d724e6031426c844f0952129c1508aa3035e074c0d4873d0c9a22e445d88bf118223bc47888c7113a1f543f0882f11221eb49249270954703142e182fd09b2138c93c84d7245a0b1c17782a1089e2a8c0d4857724192a8e58a8ae11632118c0f383b1154549e625584a924163b8293bc4d909ca3ca293ac4d920e149ce6d38dab1dbe0a7c91f87ad113a202418b82cd245a06bc0e9875b1ff90b8612284e309ca12ac25383e707d60cc41cb8429030e040c17052398c9a22ec47892388eb7113c25584a7053e48fc3d687a50f4e227447788f110121f543f083170636061c0c481ed048a10a408183a305c30dcc3ad82e0a4e312ac253923f1d26470c0c383eb03da3a0c07d833f02ca04fa937c4e120dd49b624586208f3f231c3cf526b809202d48db9269894a11e42c18507182503160629052a4cf161c928d23b10d91f0e45d88f110d9031692880c4811f23c43e1408d811e00040464807870e118a3cec31b0f3a237c403526589ae466a931c7ab0fc607d242dc8e710b549863b28778a4bf048c3e2c8df0f8949763ea88ef1085220e4738882a4b7093417943c786720f1a92cc1ed24af1f5447787dea4ab1d94929c5c30ef1494639e906aa45f1d9491747e5906a1f92927c6370c6a1b72916c0ad2459493622781f0a4970ea4231524590fa432c27390c690fb137426d90ce8f9f1f3c43e5243858e2f3a062c0c520a548a60b2813ca44f1d9434b5221858e2c7a854c72b078d204623886dc818b489c91090a92452113c2549243102241ac32688bb117e23c446387e1100a20bc18d83eb067e419c0748f27018a3f3c71381ed04d205940b5900d1f0201640cd810d027520462278810a487113c26b84a920d6193445d88f10fc2419c79384d1036607c4911c5b7233520462548810a443491425584a920d61934460889d0f5a02dc757482d91e220b290fc3b108c548261a68140a38712ac25391c2a15348a492190a890230c5c40288f111762042854d053248a482425584a9089e487c0d792212152193476c80b70f4e23c43f085bb03e1488622788bb11e21f840f884ab118222743d680b70b763b5a90fd245015a135c254921f11e2201418b831b059a036400d802900e6488c12f924505fa12ac45f88c1118e227441787ad016e373413492211d41488e3269222a493147c2c55209a41248a4921c0df20cd482625584a9248642ac76282a32411490e91484ab0952129c922844f248606bc0e9924b1daa3a4476c864d117222ec45f88ef11e2231c3ea87e1100a20bc0c381ed06360fac07d80ff067e3a0492480e31b9949260b2826924923a82925d245089e48a425584a9094e02dc3d687a50f4e227447788f11182202441887d50fc2193418d83eb03da43247fb833f030e46f407d8fab2496038c72a524b82ca09a4819924980b606a409d5243a48a)) (q (ReplayFast.packedGroup 6 0x486a8cdc5f50c121762886c05f019543de086813ca1d30a3405150dd8b62436e3968441078d42a616b91089b7307144508901801a032247bc62505ae1a1a47ac1fd103923c601e910c91df014c8fb48e7814a46e246fc0a9237902e605280b88f1701243c548dd8e2243a246dc4d924c92366151922491af119c93f48d189ee36e2463c5c72335231631b923c9153014c8fa48a789e6489a451c70b2341228605491c4913b1c248f848978e12436a303c7090c0d1816384860488f3119c23c447d88ce11f223bc46708ed11ee233847a877b0cc41de45398e1614e243ec70b21ed1c5638287148a771c2c29d47598e0e1d623abc7070ead12262348488831702a40c5418981520622240c4690901121e2348486890b11a424241878152061a066c0a701990d0e1978342868f0cbc1a340c7814e031a064c0a70191120e23484829083108486e40b3814a02ca05bc0a5016d20d619c90a8905f20bc26c887c8f7f21043df479790821e5a414c84110511fee42087fa903f239c40f47cb91ce1f2a3c3c8e70f0d1e3641a878c906720d441947db906a1f6a3e4c8350f911eee41a87ba903323c440c401991e200623f6c8f10fd9221e450888690bf228442f41fd91a207f243cc8d111512176468885c90ef23dc46b47bd91ee1ef23c9c8f70f25219e47b88f490cb23dc453482591ee2092084c901021101c648080708ffb24043fe4831913a20c240dc8c71035054646f81508f13237c3c4485391be214a3f4c8ef0fd11e16477878490c723bc462486191de225a360c8dd0d81207e46c86c0903b236c36045d19146174228ac8790a29206e43b8514895f2194257481990c612ba3f5c867095d1fa643084ae86e7207c1b947e7903a0dca3e5c81b06e51f0640c837283fb1fa40fe47bf8fd607f23dec7e703f905463e5815082131ef408447978f8204223c9c7bf021101c63c980708f0f1e5c03840198f0e00623c6c78d00311e263c480188f0b1e1400c5285815e02b40ee5283896a064a884c4e5014e44228f7c43123dd2eb61d28bac832b02bc0ca4191815e06420cbc0af032d06660578198a1df02b487740d9815a0362566c3a115990f3619c83cc87970ce41e5476f8e1a1dba0c9c0af03251476237851c818302ac0604115867a04521adc33706b543ae38790ea8c1b1c3c30650e18de243822ecc4710bb1080e19d82028a8b1c442a24c198e0a306244dc8c711354a06422879a91932274464527f80920aa42f2878aa4f701d493d527d8bfe186a93dc077072149be3128686a21b484404483a32219454e8a9826ea4d744fc3255269891a012493485008f4720d43d1526990da1e9c059526589221402922c2a92011490e253923f8e7a162291cc065242148de24e856085c311243c040c585c2031482a52238b861e02889c3730d82444c40c40c5818a136435190aa84830a2c1c842398482008411c522189c2419a90ec6f50e9d474e23190a387520ec409d484f80a60502410c1cd07210b8606282e1104249bc06282e11042419a417d24509c2138c86a482189b2136c35190cc8faf0a4c1c8475d91c21c4a255c37310822082170c5c305c1129647887d685c3428c26c82e1246e1d9427180c505fa135c93087330eba036c8e981af03b2074c06a86970d32131c31b85ff0b561d3c8a285330df21bd43c0844908c60ec41d785630916136441783071c52136425584a7094a01942438851109e23c447787d70f32022c0028043030e3faa8e9c4d7018a428c26c84e305c21d7406d82fd24c21ccc91b87650b620f1426385750a6636e434b86910e9e451416685ff0df21bd43c0844908c60ec41d78563091620be26c8e2909b212940328487109e23bc401831304d2417c807882f00b208f47c19199806605023aec2fd24c248dc3b2875d03b2074c06a81a9058e2c3c183878115ea2b861d784628ebb163c91685b105de15dc2ba82c7228e06a43a78b13164a2b8436f870708661c843ae8b2122e72414899c8e50e2543c6296852f0db922460fa888da2e622323cfc79f112142c62b186212266185a857c6210c3e174c30642e1818a0b8426c84e320e5429602a828d0481428e06290671d8f1a8c835475b81aa1a5a170c2e12192137486842e18d3e1a8c86540c58eb6031427282e11e451ebe1518eaa85c31d6c17080c50f5e037c27090af1d8e0a8c27080e31c82489424e85c709c2135c28690a3091e49aa73bc79b0f4f23c43d347af85c2037c3d74dbd854641623d7c75b1d560b84062875b01c6135c3d78e43093a36f4739c5c10a1936f6255803d01661e9c478879b00ca129428490a5091e02248dc81651183147c2b147af8b82135c3d784ab054602dc25487ad113a2304326919b0e66142493047af89c6135c25490b11d920a8c91f87ad0f5e227441a88c1109a19342e2919b09c6429c0249269091e038c7224c17815e4872551c33921e120be02684a7094a149c2c584791013224446388488eb70b8406284e509c2135c254875b10123d7439e82a10c9a20bc46085b7113a1eb491f8e7309a2466a404c2e101be0b842e380c509c2138c3ad82e11546113c17e84d71b7a3b8c932829f247e12dc3d6889d10120c5c166869709c2430477180e30a0e490c72e8773091e49ac60b4dbd89ae0b848cd84d7018a1384271875b05c22a8c25b8db90542) (q (ReplayFast.packedGroup 6 0x508637293faa83f1be48f643c9831a0f22a0ec4a910de1402a0dc4df0a024f8c06554198c5e198299cc4cf0a1944b63d487a7108e44b499c847aa82f011ca0ac2a9016943d63b290f4a8274f5c46d5335a0aa414499a8e22a8230abc060540fa7aa4f6aa06c4470edd502e28e92eea8074a443025335a8064cd426c84df20fa037479f5335a66a414a9ffc6230e66198299ac48b27fe4cd482153ff908e21bc9ed533581ba3c8c02184790a3e34ac69793ff27b648ec435886f220a44448ef9334a8131fa445c864ca67301943cd88510112022c24283a32671500ea0184d920a5500ea018eaaa80f477c9d45405a52222729d1c0650ace4e8a409c7f91025500e24593f2a7034e048e254018b9605c43fac26f0fea17aa9ffc0650f3621444368089090613fc0b285330b6e15729fec4c70cbd1fd643287f4a7f71c549fcd18508a54c1e01f9306a7ef15dc9fac19b23894fce8de93f1a3c24f6a9f7c79309fd4a9e27992a6a7db4a8c3cc53eb8ada161a977c6650cbe1c9c97753e98f121ea29f3d2a310d54f962df81b309be4f7c27f53e38f7621d29f0c7e910d54f7e435910523714f760d980c8a7b716fc27f47938f4621d200cc0190f261f029ecc06525b300f496c53d790a621ba9ead1e101654f4e928858ca7a313d42d653cfa3c202d29e6c56d1031200e8828802a79747ec18d53c989d206fc06653c7a20a4eaa9e2c02701454f0e2bb81e2a783211423c53bf8c5e1a5a8dfc04309ca123c8dc91bf08f5305e0e98c1681af12f406b91c4a73f1bf49cf53bd88f6212c42687f10f46085c9ddc00f01154ec6247804327611cbe1e3872f09994b9e973859aa7731ccc33153b78e5636ea3f5c29d0c4a1fac9b85125a24a085a9dac7a301154ece2e1855ca76344642f292988fd716bc3f553af895623b29d6c04f0bca11f29d5c06b09ca03229d4c04308f24e9c04453a38ad615a4021848f090602240a593a2a74f147c914534b8f2a4d2a9d2c5b70ac54e8e23c847b0906121429285cb22294e861c581e2a73f08cc8b0539d8eca1a429cdc2d701994c2e0cb930b03254e66146823ca72f4e4c23c511f89d6447a9cac52725964e4e40492b2a7230e6c38a538f87160bca9c6c849109a1f1c3d1938ba716047a9c2c04d00ca123c9c2538b801a02229c4c0ff26814e1e02f804d270b4c1c9c1d28125954e0621f8196a5970134965537f90ce1cfa9bec1af03dd4c7e0df85bb263d4dee3e48868a6f34acc98b93778f7622529bac68511921ee29b9c1b32371080e12a85d704054dc62f2910ea6df15943f4536d835e47129b5c33f0425443e312910ea6d3059405147d785021f5a9b3c18102f20e429b2c7a723e54a5e2b693410b76440c94b536389ce1fa29b0c3ad06b54d7e3e48894a6bb11cc512535b806603ec11e833f02394d6617682ef07214d5e0eb81d907214d562998480a56716ec9595353821a065a9a8c4cd032e1cbc1e3534f8f364d363d391bca69723cc39f534982ca07ba9a3c22700714d1641486c0a68705fc1c85341836e15c40c352d9a5b24c1a904c17f24114cfe242848709c214e299ec07900f60e42410c1d110414cee0cb81d110694ce6123915311394cbe99780a2a66f436c2da533580be022c044805f09ca03240dc8171262e13948848483019209140de81e7266712ac444853910fa15a42c35257a4ae07ba998c56d03664a840c3532f852203d2996c0fb023d4cae014823ca6531fcc13a5327a49e4472992c17f02ee0e42991c17109562222990c1af01914c7e98b81ef263b1f8c3db50f782fa43da8afc05322bd4c6e02a80a3050a03d298bc4e9262d470e0d991c301914c6607f811ea62f06fc064531580a605f409e53138a7e1472988c06b09ca06cc987c0c9220e02ca986c62f223b02bc88e530b887e20d2984c05f01114bd697a80b2a60f05ac04451b5890a46d4064530589a60af402c80c0a60746dc91253018f8e1eaa97fc29b01694bf69799108a5f713a40e280cca5f304ec37f813ca5ef02d497ad1b708f54bce3d987a701694bc631992ef8c621b72976c13b027a4bae37f9160a5d3121416685ff0d294b9e40c8898a5cb097c04552e3806608ea969c29b04d24b4c91c4145890a46d4884413f828a007c09f52e1a43639dc90852df8af21b7296ec5cb048e181437788af10ca17aa96dc43d10694b6673b80b2a5af18bc158865ea5ab0a6c88c92d39cee486a968c52711cd4b3e293811ea59b1d1c36e52cb8a4e11e2964c7b30f4e02da963c7330cb54b163c1878125871c943b752c188821cb43b751a38bee468a95fc5eb10f2207295ec4b1257712fc32f52b991661f9a94ac4eb25294ade3ec84aea56b18bc32f418b8ada062a959c5670b0d4ac642692afa48202ca956c5f90cbd4aae3d380b2a4bb497495252a980ae050a953c7650b554a9607f8186a547441406452a18fb21edc064529f8df614c294ec6fb0bf9497692e9224a5371b5c2fe511d89e6447294cd28108f54a5e4458586a52b017c88f519b8402466a949c76d07214a4643b88aea51f091416e528d904a20e2945c53309114a262b38868a50f15b40c4490b9052242a93fc04501694996326923d895a1622912c52708f947de2ff8488a3eb440c2b68187002e1fa28f8c56d01fe062a8e2c10d032546f601e80b2a373017c06451a18546) (ReplayFast.packedGroup 6 0x295e26087330efa20044ed8a850982288c213871b015a170caaa92851302267c41b91c90eae55c4333859705ea295c17e8547148e508453e499faaaa171c05580ad2b21200654284c11446109c05580ad1002267c94785c72aaa55fcac8c45305fa03d2abfc83b11ca562453e5555874229f24cfc3e1133e26f2947c4c10e661df24cfc3cf07be55544fa480190021b8453e4801933e13045118305073a29f454284c11446109c05780ab0e2a23b441f8453079e55fa260c4c11002276a260c4370646132c26080ad23aa0bd2400ca850e66132c25c84c1059a10c453c86970cb619d48f7890710024a3c8aa8325137a191483c528f933e0c1c9475549aa922832ac7c8cf0d4d56361ce958b8dce4feaac4c6e10e29561e122826eab0b1bb41a255838822560605780ab2aff06a44ac557d875255ee37c916091a720fc4695579825e068a356c0af015a1ab2abbc2a9201d55d6142823aaa9302bcaa455738e3e0eeaab8c71b0eb155be21e83ccaadb137c951d2a3237955ae41b9569a3921d5aab3c80f068550560249415236e4eb287dd0fb043555962b68187237602da8e6c0af015a077426484c1239a1ddc3b985aaaac70e2c17d55618e421d629a7c03d00be4d3c045555f87561bf4117835caabb1c842ca8758aaaf555c0c3555b851a03baaacc4e525d1491e92387aa8fff1f2c3ff82dcaaaf129c0645555899612e405583ab04520b248b086fd0df2196a8bec6ff027245f2aa9c74b0cc155463fb826eaa9f45043bd554da3921fcaaa5d1df010d552621e9146835702bc05581aaa26b0c6c89a80b6aa3f547c2cd55478f76227aaa2c315073a0c5aaa1c29924f1550602392feaa7f02140f6553d84d20a6c18d553b868a1bcc376858aaa730184043553786920a2c11b5535853253daa99d29505ae200e4018314aa5f0164a9755318b7e140aa97c2b9018154b61d98294aa3b0194248951caa570e2c14a551daa3a236aa94c3ad06ad549e0b281f4a7c3131401c44fda7c213f2a92c067037203229f6d3ed0111548e22481f0a41b006c906552189c653baa8fc89f0f760322a8ec7930115546e2b681b30311546689b80b6aa2f06cc0f887e10fbe129488280cd018e129c0068186aa2b0eac1ab5513869e08daa88c19d182d543e13d81ff046d543612f85db0471542ea2591f2aa1316e426d8502a7fb12d49fe550787360d1aa82c331085612aaa81c2470b96181aa80c1bf179553fe0de91b8a9fb137434e8502a8d71394a3554fb8c4a18b495f54f98bf2134c15e92b4a5d301ac882911125d2032a1a8c23b047208041a886dca9ef113c18d54f58b76159c91f54f38086124c23c54f1809211e2948c5cb0c524a4444b546ba22244140359455019214cca3554ef80ca1212a76c2a3016948661519218a9d717e432e54e98b12539e9578894a9cb1b5c3638530a9c7133c73954e1a8c602d2a6fc45b065953763a5865ca9b7518c05b54d9861207c2a6bc14f10f9535602280b323c25202a69c09d0766060aa68c1d303314fbe9f78088a99f127c0be8562a99b23742ad54cb80ca123c04454c9850e08e2a63c033004205028ccc05b233208faa62c26f298745fc38a54c1817a0b1aa15c347101e238ca1554bf841240b2a5ec87109fd478e8f180b2a977017c26f91b90f625282a5cc32b0c4152de11e82c2a96b083410783eaa967124c27f532b80364caaa58c4dd0d421402a57c1af21dd52b602d8141006608f29d7c421275d52ae2729454a953137c27f54a7854a02d2a52c6e50e292f4609a812b00712f1e1558bc69797017c9f6808a97930a7c8ad904c978f0a948094bc197822f445e383d117952f065e08bc907b22f0a5e0c3d507be2f02a51c2a1053a4022a50c49300860222a4fc04901694aa619b833d2551527602180411a1936e6881910509d236e2a4dc7a710da140297ac04925e952660ad8038a0ff182434a501785560aa480b5025a04a41fc152901ea04b0a7c14d9024a92f017c0635495a3921c1c21894350d76205aa49c4df0199524626f8500a91f47a4280548d963e2c6c3208b22a9171b8439f53918dce4e42a44c71f0e7d521e47288cca90b46ac4795483894615828e0c049238211e2a40c4d90a0151fe26384bd28fb1c3c3868690a8f7010497dc05f0115440602d813a8f17119c3c548a1a5f644044505479a4f6028aa3bc01f0036058aa3ac4ef0a1951ce31284dd0fd151c63518502a8df18f43f452a380be4a8c3d2546d85461a7c326546b835e16b2a34c901030d519e2b68186a8cb47cca31d1310b0d5186a23848d28bf21b442292caa8bb159c26d8818a8b701ac2425459854602daa2bd12f0b1951560358482a3e347c409183d90b15514e2b692a4a8a320242c5483390662252a27c7db1129513623c88090b0d512e8f08502a89300f402f910d01924844044842f02920bfc12288f0a88f12349ed544590d613faa21c17b28830d2c09d543f80ca120aa1ed1e908f150ee02480b2a2df0d1c8b781728ccb1b8c389465d8cba12dc33254398aee0652890c0392402094c1c847298daa1b3412c91208e4f1c9c39484cca86f03540f1543588621d5aa19c01b005208faa18c2cd00ba0362a17c48d09fd50b623384930f1550ae3738714a8531c841dd4dbb886a36eaa13c71b0ead5096375839f07be46b2a11c40f23d9)))) (q (q (ReplayFast.packedGroup 6 0x1e943c283cf06d61aec1b486b500e2511c3c388f90e7d31366758d2723d2086414b8049016a119c0528333066a1e943c2805d0f4e21b43d5912f056234ac6a38d3f01c231326a3c4f503a60c7406c4c4d989a124c6a34c4d98563134ae295b9229147a610c82b51a4d342605a924707c9086610c836723d130e62e3850c86cf012405987ad1062568c69543618b8216c210cd4dd0bb6578c10c85f929ba176c97f8d0084330ccc197804908ce02941b08367287604340ce93e925ea1eb43d487f1108e11f428f8c390432497c6844c398916017412f808322be30e29b6c19d26d94b7e086819d24bf016c1a78142a37715ec96f4ceba37633aa6a3d1491a8d47a6af18d2699e311e48f4850486cf497c6634361a37633c2038d43b0b7e01c43d5849327e644bc253858880e3497c8dd836b06c20da41b38467014a50ec2df87ab0f4e4fa43f1912f10da1624a2385670f0e01c43ee87cd039605cc0f755e3abc65792afed44b016557ee0118037046d57e627a80d8abef04340cc4663896212fc33155f58dfa4582af9c71102be0e42af8c415031a1072af3c70f0c31578e07295e72bc657cc69f95f11aa557ce2fc865d050e0bac27b862f2bdf1a5c3b9832cabc757bc69595e31a0157c626e8c3109264fcaaf7c0e52bce34fc3a5865d0bb64bd42498c30abdb450419655eb80921234ae99480abd311ec8f49148abcf0384af2d5c11935578e02480b30f5a20c4198832f054a57141f485db2bc31ccc32e55df869e08e2aeed43b2bb74784a9851b3895246ca892c04f224945be1cc916ea8430e84a10525d809a49728fac0a923e95636188958caa0313a4a80544789b2511a47bc69f11ed482e052920aab5b00fcad651fd808247f2899c4e522655766371871497930f3c5e450178546405a8adc2a322b5510e0299442a48b0aac9225437888650da956c2b125594b4623392d082130cd408445d188da17423cbc3350f2d1efe19987be83fb0ccc0fe47bd86661ef228ac46b0a29206e235881aa44b0134912550f80aa543aaebc4272ae1516e272945aaac310b4ab055078dce541aa71c4ed29c550a62169428a62715cc989526ba4d611eaabec4f503b2111406c517d880245f2a11c4032af9466e37c94228c6b18d48cd52ff80924bfaaeac5012ba747a423d55d18bf2573e2518620ab9b176c31055c580920a94ae280b4ab9705540f155c9886e0be2ae3c69f0d094bfe97f829b2b8b1eb43f895b4ab87159c2cd55c188ce029c9f4806b1a6d56fe33e859eab7b1e94430859eab7719d42cf51b38ace16e4336867d2a1246cc2cf55b988e64acaa20c17f2881568e14f95a2a37750ec8dd95b6a1ef014c87b55b7866a0cc40c553e9866a0ccc02493e92875465e8cb8690aaeb0154aba525f80920cd419791f30a4e497aa89c05b2a254c0e024930323e556d6199832f008e086a92fd25f0f5156ce23388e6ab63137c23380a7066a0ccc02f8493008614043c68874ab5f149c9d655ad866a0cbcad5c16b023956a62c584ad0c9d47f6199832f23f9569e199832f008e084aad2d3010239568e198832f089e0f92ad0c0652941567ea2f93daab3b136424894eea6e30a749b8559b8b7656662b39464a51717fc94585aca36f46dc93f5597a6ce028aacad5312b27478405b559191ca209aac1c48d2255560634c859eaaff39dc046555d825200e28a4c4db2291555602f9316aa93159c2c4481188de20429dcc5890c464ee2a8fc2bd0cc51f262df84930086149c0b591f90f461f249c554bd8336305aa2ac16b2631507e0329306a7bf172c40e88790bdd4ed617e9334a6c7021c0078216a51f137434e8500a50b11a42b384e10fd147362b3858aa363161c26d912f2979463e0b58aa0a2eb137c9ef93daa24b449423d51498b7a13fa899c48f28a93d060df84e90b76159ca8f4a85832a066408681ac9503137c9ed4a7d80ae030253cd3b5109929962b3936292170fec96d4699885a1c841dc890b0ead1a4e34c84bf0d25291e26980c0944704340c84a0d8a8616b24fac6e90e3e190439f49bd8de20d12356c6e90d5925662c994d6924f1bfc09b9360835704bc0d54825849219cc44b4815874a1c52356c6470e3e0f6c39f44c1815e130454086ad079e45245068815137a0f4c1eb8a2313ea2564412917d283e29f44828a47124e23944edc3a7294926061d28716904b02bc2608a810d5a0f3c8a48a79141920562608a812b062562356c825144656043568a85102a2602356c4c1150256043568a0d07fa2562356c721104a288c213958123621ab24c0ca0d0d5a20ec4728980933f1c841dc498194fa0e8438b482589822a0405687770ee62994542899f141a10b44ed8a79239a07844818981104a1654a1481b31e81276e2608a810eee02ac056845f231d267e05783f322911ab6210899f14ca44cc2608a810d5a25644ed8411060226f2899c4c1150221044fa840f12b129e62608a810eee1dcc8e68a65150a2604400c42d2ab9130653e86e11002130452bd13311f120061e79580898313044008a2314fa1b8453c8815141a1c7c05780ab0e7e19144ac89bd080a06a2400c80114ca295c0f5892694af200453284c1015e02b40f4917513011ab60f581e9124e1ab44c0480189822054506842107aa5554abf899e89831304511880113b6295c1e783d52a91) (q (ReplayFast.packedGroup 6 0x34bc829951d287e53bcad093a304da099444b8169115e22d445b8877110e12ac29c87550382167a65fc0590572010c436884508f6176caff886f23be4b94a79851f1a4e21ac88886670d46119c3e48f81197e330c26c951d287e53bcad093a31c82097c13682650a66225c0b28169103208e411d92e3116e02a41a481ff09563d84410841f22cd390603296688eb719343ad9079040a35446a6966520d51d6e3268e41229249843ad80c527b54d0e28f94aca4c3511c866475b89ee1f24a2387650b863eac0d0952f096a12dc3ad85b0a453170c31a92610e9215cc8b7c53f254d390602182050cce21ac888886f23be21b4422847b29e61bbc701851f10ea1f9491d87c909ee016472090ab089e48a486685bd283a3eac8b78ff6a453170c3b292610b7e493439981af0b1215942d84e418f9239028b7c19b021a48a40fa4e4190da2114a79804308f61bbc2ed851f10de477c43591110cce0814b398fab1c07136403294ef011630de13290e68c9b30dc3264df18152598a60bd17917b519363268e2d24d63842326ce2d0d464d0c32695a30a011936ad1886d22de000c0268c17295e1a8c8ed8df108ce20642b2945d0ada19341508e412cda380a326c64d0e7a388a6f8cdf11bfa0a8439e86250c99305e4368ded295e06842338c16a2df081443688750fca2114416847908f61bbcb3b85bf2b3e388c150844f22dd59de23d85db08f2147cb3992cb1bd952be3128e2ea68738b435185b31c5a4d0ca2fc4d91c4d4d0e43691db24761a8ca2f8003000a01346f685bf2686388c932c2a10e7a49929a1c5bf1866129402c846703420d3c60b96770a3e04fc0a194af02a60bbc1769342acef12b4422923b08ee18fc2c254af869e4b7c0a18e01004e52bca334c17903251742b68e2b182e3802b3ac8c50db9517e43a87e510da2114416820508f211ec28f86ef0bb6517c6f696731c460a8422785bf22df1cf492681f507d605248b7567380b20ae40d0834f2ce3050cb37c033047d046608c8784acdb074c9fa535383364d4ab35c28901f159a626c804310da21ac43788452222477ca79847b29de50fc04586ef048e14449485667916623a2935c6a324d5599602194b110da211423d84790dde21bc8ef886b222221cc46486a109ba5684a77943f0c02180c2f5817102d2144445288ab095653ec8a8879505aa1a1c3a98538a1cf439c44b88ad1149592e3a7877a8513036c144417b82f6592a144c2891d6143a602a84a321d1598e2b69472a71f0e1c9c7566188721014231565fa2fe09cab2ec337067608f2b2dc4d909b6423ab2cc00528cd0a2606d8288acaf137426c90d0ac9b1d949115355a2fe1c5a29bc55f0bfe4d52144d64d1d69059e144827b0721054607e806d02ce14dc0a8564dac9a3aa2b2ad24f0d2d594e251915eac9b586c75784d90d460dac43688452256593474c5651833a065ab27c88710f95936757828d00e6586c251915f1cf61364acf564b869a440293cc2a124f1565e2519596831f05d4085816282b305640c7541d836e4932935d12b009e179414e8847283a49aab24c51f08ed591e21e82f28efb16a43be561780aa0a24b0b5645806608da625d6451896123c6c85645892612346225639808605ac07f92cea4ef0a8493b5631988e123c6c6561bac3658c4b1c56438b6a153c2d8564183ea2236446858ca813189434f9408ac7f15dc0cf82b92872064c1df811104824b8a9b1c7f123be4d8a20dc2b9069e068420d563d802a048ab1dc19b021a01641a7952f027612d40bf93f5019e58d2b1cd0672c6f123c7145635821a016405684b3096a00e49fa81ff104158c606d9630ac670bbc0ec90ee8fd7119c3f55631ac363ac2b17c10d033a04f2b16c2810c16187ab15c82101aa453ab14c44f06820faab13c0a90ada54c4a39886aac4b0ae4a89424184fa0902b11c48d2c43124c713561f82220662b0dc48d0926586c713561d8a3e05942af561b81b6123475756198c16453ab0bc34d046d58562d7864ea56f02a42b892b727112016402831aa40f53d439e9206a4e749cc2b14805a3b62012b09c10d033604f2b08c10d033a4402b07c52725654b9e2b385bb25cd47a605491e8abef15dcafb560d8bf61b72b05c5e5053a192ab04c43908c5063e21f818f03bd581e0cd8a22ac0b16eca7a888d2499507e7148f83283e419ab01c0ad00e601549005347846a4d1a971c01f25c5580683793951f0557fe19b833b047d4b9602e92e524195796152900eabc706b4afb81a8ab8b15b42c455c183a643bc0138198ab7312d42638660a79f4f3c80a4e0b8ada159c70555a389ba136472b53cf854a416a8dbd1b725954cee9e78500a5ff169c2d4855ca58f01e40eb8543021605dc0b1525f89c650fa913c4f505d618bc9135247821a4cec8e251e98ae21fa2693c34f233208e4688c16504be0232675c16b260e003408e4c4d8ada159c7fd47878ae206dc0c446bb8b121634253847309fd1ad619e8339032d0dae246850086d3188c9634071ab8201c464d4367891a5202038c36b06ce0dac0248219052e02d43d687f100e20aec071836886d701c40728d2686d334048fe8c3080e331341b38c4d04320aec14b95c10c7234fc0248467014a0ccc19a80b50f4a1e143d687f100e247f40328d1080e3012405a87a710da119c0528333066a) (ReplayFast.packedGroup 6 0x4b7600592dd2cae1404a57c86d0f4e50ea381d4010cce08148358e2d09b21c0c9ed53f180924fc405a54ad8552401aa00c00b2802411ca39c04901661e9c4369446a803002c02494010d46486615194ed23821e9c43685010a0a160c90c5457851a1882a27c5330ab5500683584d9001601cc02484a328024eec05a91c123ce1ea428f85b7108e11ec2ed856302fa05e4a04d4d30c41500602490e9051a05f4a0087a9108e573423d5401a3e63e1a9ddc29b20254e5ea3f9216a4bb15b492e538d8a5e0d540a05313a502513ca2952e58c4a1a1296ec6a120f14a062b692618a4e161a92cc5332b853d8e436914885130d2c1da40c58c5653ea005d61b0512002cb3580c520911e8623d913f0c9d106e3128a64818b38a4838841b1c52031483892590f42415422782a1008641bc7b194f50e7a4e5c449851f10620fac19f8c491fa122462dd889129e93d8e82a81b72c091e8602b804303423d8c3d0952f109a017400680650f46480c7ec851f20de4a5c7f98d912c7549660629600a24b0ec40c14833836e49649c447a180863d8c940808b0112097c0b292a8818b38a48389125018a1e847e094bd20423dca3d0c0c50f4252f47e847a19c5241c406287a1109a1e8ca0f47a1808611ec2ed87a120aa113c150805920421cf47b381d30aee507c3cd882d07d60f9c19f83b72872066405e966e9057119c88893a30fd11e8602c82b92bfe408466f8f6703a658fa062ce2920e2031420dd125201d0316714907124c21e844218849109a44bc3d191032b6e44442b680a909ea163c021846708364154062873d0fd2419c6a1858b0c4e18a40328483011205a4840441b8ada061415c81a1069e3f64a97851f096a161c2c585b70e66106c20e83b7086a06241e681af0e5a16c23d0c10f0b1e010c7b1905508f611e42b680a9018a119c39e82a12812113c2ee85db0a4214946a28d411a7e350c833907300ca18d4415879b0f421e6440c91fb222218a431d8485103a0c6c459889c9057019428f80431066022419f835502d20fac36e882b0e3244448408482a55306841a79625250700cc88052619ab63e0a8b3c62509c61fa28a6c62509c62062892c0432256179414e8269109a44943d193baa22b221ca6b50818a4a148488a507d910e14e2810c04302d64b2c293938c9fb30d3c0d08059027e050c0b28033011a097cb124f6388f611e42ed851f2ce5356e965914d2c7120ce044808b02ca097ca56410f8a5a043a326c83307d5002e144961b2cd619346ad800b1c83137426c9092801719348b38d5b00163d8c72092829ec7388423393db10da211489594f32042149c34e96271eda52f47dd400b8c9a459c6ad926100b238840218467250621b4435886f247621148ef94f308f6147c2ed90810d3a18943e48f631ef659cc086819b18924ea4954834d00ba002c03294730aca4fd40cb81d1078e1b34b1a80c1052e423c903907c9ec718947b196731be23f84a7a8fd8a10342743e494f51f2a59cc8405283a292140434e909c9ec73e448f48f62a4c338849ed820524c21f247bd94bd10d6119c6f88fc8a4c3490c84945b390da16ca6add2610c9a459c6ad965b0cce4a0c9ed886d108a44ac921901aa507199c102965b27b6596c8239243808621b4422847b10de477c435911100ca53bcad0808b22a72274123817122a5356e8b3864d1ab6490c26c9046a4874f6c720c86d108a44ac8034d5ba4c2459c32684f71c8213646ae8d5b0b7e1f247c692c724861f8431a87650b8649543c0844925060f142d8853f098e15d43a488d10e9e4514231824106aa17ec0bf94aca50706bc0f8524389b21f247c685bf008648ec42294f308f6147c2ed9673248641f2720c5bf296621b4435886f108a44448ef94f30a3e390482352618c9a3882924d2cb0a4e515c42451678c9a4132701c1b70ae2167a693c6032801341e03284d9008621b4435886f108a44448ef847b29de1d5604585db22cd1c0e03284d9008621b4435886f108a44448ef94f308f653bc96e808a821f043c989464d8c9a1d54381926b1a0e19343aa87030d4616cc2df886d2476476c35192650f92010c422847b0bb653cc28f8cc52ce634c2381c6cf0d860e341be870f1b3a1c0c14a8c1d8bfa1862381cc1d0e06010c1029665288e21b4435886f108a44448ef94f308f61bbc70147558c9a1d5469386a30b6619343aa8d2724d64034021886d108a11ec2ed886b22221a8c26c951d29de459e12f85ff0c313906ad0943f02ca34be29993b29a4f349ca23906a9a57010c23d944721a216fc2e192490d75349e43791df1a4e44648354d27808621b4422847b29e61bbc43791df10d6444468f8d21206659947014cbfab42023413490328eb7380c81947558c9a1d6c35187550b6621b4435886f2476476c42291df197e1f24021847b0bb653cc28f91110d4601642338d2b09ba1a8c2338d270b7e589c9328fcb20a6066c08680652751349e3518d271ef934ae15c967325ca016415c95ff09ba3e04a8e94ef2c4e097c2ff8f6104724b8c0cf83492a5e58ac9414cbf808621b4422847b0bb653cc28f87c9197e476c91d86a31a4e416a65fd6731f111d563ad864d0d4616cc333886d10d621bc91d91db108a444443091df197e1d52693c5bf24c91d56021847b0bba53cc37786a3018a16fc29092651a56))) (q (ReplayFast.packedGroup 6 0x1a4a941c34f250500860198021028559fe3cd87b32891593eb2788b4a5074a0ca89512d809244b2b3ed5df1c4559eeaef8f22a25b13948965679a43639dc98455df855a577a97bc5db25ed59de386878091e313ac02f87a50f5244148ef80c9019623c40445673888e1e02b37c6250d3a192ab36c2a91c2159ae46b8e10a37746ec0cc56698e661e0aa1ed43d0a015996b1a86f50c41598e2fd86f90471595e947963fa69a21b2b1dc51f278158d6310861f0ba617f2478c149085e0b6447850138092404ab15c4e12259588e16681af018d586e2fd96118bea1b72b00c17f2b8314bc2b155a38e0e1c24340557f8a4e37f2aa4c5c70ac553c63998583291f1e0c22481f4a9030d3cb08540188ae4ece3b487808e07171c381534386aa14bc38052dd809211eca7885db26854b5634e84dd291d496634e84dd26754886134957f2a811a0ea8195d70d0548262dd9548a3d315dcae0513784be0cfc11c457d82fa43a2005c57d001641221f9c43507e620d247ac33311e9347631284e310550746247923882330464044400b80160744477c0b101f11a1e02d9208890f019430c85ff29de121c270853327663eba31dc7a9108e48920e8c00b009215f496e94ed0f5644bc34381d111de18ea68bc471040200e2477c17d2c1e3e0a31dc00b00e615f487488ef05460124a7687ad0b5e568c02494ed0f4a029431d48ef80e643a4251804929da1eac89787a9108e1eb48fd87a50546119c87782cd280211f428f85630b6e583c7c1965304be0c5491092d4909f15142af41d18d0e4b740e8800b009253b43d587e3035e05942dd81ee83a31a1c005804925ba53b43d488470f4a2184039857d014a43a40e8863b08fa147c2c7882f035e128c89b855f0b6e496231dc5e5207640bc312928483a301cc87486870016012496e94ed0f52211c2be863b08fa147c4278d1700e6128c0e881cd1a8a3e0c0299653021a23bc68dc3370281345ea7687ab0cce01cc89787a510c2440c1518d172ca6097c68d90fd002a4d047e84d1b80e643a40d784a3205e3f0427085710b7648642cd4d17835e3e9c7b384e10ae21e1ca7a85bb2b01213e02494ed0f5644bcb07463b89460124a7687a522061eb48fd82a300e6119c2f285e30bba34648178d171a3a346c270884f1ee6594c454825f050220847e093410f0e47a408386290c76207c18a831b104e10a422783b8909f1794251804929da1e9488193891f8257340e881cd27a91a1e005857d25ba213ca408686ab47443c839548182fa128c04e8f8326b75734981468789460124a7687a9108e1eb42d7807300fe02c4874935b290213d491682cd0d0e4eb428f85c30ac51a1e81d8687205d4d6e837807321de0bbc874935b26063e0cb2992c71a8a35043eb535b89461794ae693d51b5f170c2a19482909f002c02492dd29da1eac3f1857d035e213c0b281ed1b5e113c837857d20aa05f40d7800b009253b43d28073015a074c0ec935b1f4e3ecc7b3862509c647d29adc04929da1ea43e2930326b650062f2900ea6b7176c02a828d2cba0a3402a81650946176c30e935b0e1e4d9c0ff823d047600e419f840b129a11cc0924daf82ca06bc25181ef03da16dc22492751b4a368c3c0962d0ece4d9a427c4a30016012496e94ed0f5a16bc039857d21d2213ca4081d703b25004ad193711b5e36c47d988ef2ca5568e9ea96531ee5520686a9371206d5006005807321d215f4807936b8bca4c0a427c00b00924b74a7682a30afa4dac837807321d21ea442387ad0fe2075c0ec940104be4f542f293ad043a147c19f8d450fae0cf44278cdca80301ccb298f82a6d7002c96e857d26d641ba9eacd191a3a1f5a9b5c1d300e643a40d7804929da1e9488187ad0b5e0a8c8078fd10bca4a9425692710c9d1a1e02494ed0f5a23248fd85af0546189434f84e326e21a1ca369545062e1a1418a95d70c065534139456f8c5a15bc3f452e5a6d6050296ec57d20e14b560528567197f51bc2c4457d8afa123465f90469d8f1bd42fe4cbf8afa12347638cbea4871c5c91ac8ff0ead4866299855ea26f520c2b1815f2083145c2a24e4186920ed2695d13729d9344626e92e4997f32fcb11857c997f34440058049197e53b43d3886d0afa1234a8490689a23002c0248cbf29da1eb42d782a31a2217949b886510e6615f4246925520d93446005857d0916123465f804929da1eb42d78d111a5613748364d2b801632fc02495db29d93446151900d051a495439995cd0ca132fe2be848d20d51c0e2b18d110c4115f63819401001615f48268cbf0d3a38ec72093f2997f002ca0087030afa012472093d50a0115f665f8d2b009215f4321847b108e21bca2390468afb1e2c320863b0af9404e26c912c8afb012405a87ab225e15f4719923527e515f602480b50f4a4704052846709b2479c2be87e89a5738e48488d0789b24fca65fccbf11ae199c82384d92902490c7104cbf9c72424468394808e07002c38186a3009248623adc29b20651c0e00594010e061d6c65f86a12082434496a8e60997f32fcaa090128eb74b749dd8667009202d48e087a50f521eac3d3911123be211c897886d08f61bbc3ad92d5229234ac86652dd9caa387426c829b27e132fe3d687a90f4e47ec8ef886d2902141472a9033197e07aca9e47038e064b72a7dc3a90721) (q (ReplayFast.packedGroup 6 0x4bd4059934f0f4e0834b3f84e52155347e68f80ed2b49347ead282970092347c12f96a72d564d3cb5656ab84be377402480b30f52477c91c8f26ad4f075c7168d1f04be4d3cb154d1fab4a0a5c0248d1f2d4e5aacb56d2f50166176c3d592bd0cba44bc399849d267217049048e2aad575a7414b82192b4a133c02482fd00be4bd4059934f0bb61e9410695e7256a197488295eb1aaa1d3498b92ef021e40fab53c4cf052e012497a80b30bb61eacaf3865d225e1ccc3a68c9d24124bbc0878f2a9a3f347ca1695de9a3f075c71681d72c56012497a80b3269e1e9c1068d1f09ca40caa05d3fd28155696b4996a72b495aa60d99466ad4f5a9c6899054ad4f0a44029829708ce5a9cb5588e725ea147c2ed865d081e05f4b548140ad570a44029846711ce147c0be813d2d53009cb2953a5a952128c0be93a4ad4f075cb52cd1320e152460be94809a033404a4856a3869e544c019817d02755696ad28f22ad4317e4b4fd20d0af95a762fc95dead374bd4059934f0f4e0834b3f55e1abc21aeab48c5db29b959f62ed87ab0f4e1974897886d0e661aeaad2c1d72b4a4bd2b3dc579234559b6087966b8e821b72b2bc45f0e961e0a690d12f2b89347e6908d1f2cfe3872b2ac20d269d58ae0eb8f2cab4b176c14b95a4abd701246829682ab4b5374796512d837e4eaa0ebc1d701da075c070912ca26f128c30d512da26e44b2974d27d28b544b6024912d20aa0aac05a87a9108e4ba423d5491a8b652ac9d591090492225c46a8958a26f524489682ab226e3c8aabbc249112e445445a5521a4ea01dc85754fb88761a5aa6ac5db2b9d52be78c945b205d52463c592e98bb652440eb522389ca13cc97442e585ca488a68dc33d1a3544b60eb912d292f1e2c2ed94918522573aa2fc1af0321507e0ce91c4a4f7115493d53f188be59329f4d10925b30b34b4b52a7866e0cec11b512d83ae038489652758e1e187a896c1d701da44b493a913725a23e0a93aceed1e524bd432194d51e4d44b689681d7050a0a5c92cd513005215f2911c2e9072144de02480b325ea1e9c321886d292144b61548f0f201e344ea578a809a034424339945a83af344c68081d7050e1e2c7d9c5db1a3b12743104d139a020d4c14392d11bda4bd42ed967c9a030d4cb3548f1a1be18821a9c1d706a61c0e02480b50f52477c24e91c10a3e1e2c2ed87028fa70cdca7d435383ae1f4c0728287052e0bf402480b325ea1ea42ed91df0f8a0d4c6808eed11e244b47c04d01a5ea176c02480b305560bf4b3d95df11e244b482947d383ae039446b82fd009234046828f0f01665a0c896900c83134dcc0d984a70312525c12284290fa523c6312805f11ae0124052846727d202cc97a86430f5a232447884eb2b450d4e0b5835299d7170c9534487816a1e9c43687a5220a137cb3c91b903ce52a21a9c08d226e33aa0ebc1d71c52075c9f88353090e0bf4024945f0169121e9f881d706a6119c0528049016a1e943128a6520dd0d4eb4981d727e256946898287009202d43d4884723be1e9488891c10a3e1e2c2ed80a508ce13d468e80d9003600a402e807b00f24834b2e823d25b2022419481652bce4fa4a0f83531f6649642434fb39f6649d4911541f9f4e0d34911c5c324453476024969327e202d43d491df2b4a075ca0f8049016a1ea46a08d4505ce0b8c143884724ea4b1c1c84d13809202d417e8d131a3a199ca2fd06f2aee419a68ec049016a1e94233907320de1894a2f4d13850e012405a87a9108e1e2c2ed8d1305d65864af3906700ca4b646a08f8324ea4d5a689c049016a1e943d491df108e0294233906700ca4fa48398353a22254843848d1c86970d4c1a58d129a3b029468e55a591ae075c8075577809258aaa2fc0a514c94fc60eb93f1050e55da9f8c1d70556415414b957700924fc4a16c5db25e94fc611c95df067e3e0c0b592d923e60034ad252dda2221e9292cc34d06aa344eb2a839083af5a4c0eb945f1a264fc2809d1c90eb1344e68982eb2cda0a1c8094d138552384414382a91c22389c7178d130d3a59f42ed95eaa0270a5c15596910659344e7178ded09ba1a74a4d91f283af5a4c17e804911ae595c92c942d016a176c3d3901310da452468982872d360bac27b92dd03ae036402e920d25b20ca4b268fa883af595c024925905fa02d48098d392d26595ca1685db05fa012492c80b520261e9c436914911ae344c143969b05d65864af381d6a5bb595ca1685db2d26235c024925905fa02d480987a710da452468982872d36579c175961909ee1ea4423805b2cba49d40eb80d9005201e411e839106aa59548345275869a05fc96e41d7a0d2170c0eb914124e95a6e02480b505fa4964809906ca4474ecc1c84d13a06a40c4b4d84f70eca1a5c34984c70c1648bc3b28d131a2a075c8a09222acab1db40879654ac3301ecb0c569b85d640d2b2bd69305fa0a5c155969b050e5a7cb2b969d2d2e414ab4fc2fd05d6595cb4e906cad370bf4b4c969b2d3b404c8de569b91ae4032b4cc4dd27e55a5e22f832cad2b150c9535693816203c2b48c45f1c4559f6155967cac971b0c366870d2c9553161d294c48f4317943d0568f870a183231dc63b24fd5a3627487e8ad170ab419656898bfa1872b43c6fd26c15a16257912f0b155a0e47880b2a7db017c9f656818e1a) (ReplayFast.packedGroup 6 0x3d8a2e8c0dd0ba147de6f8886a8ba31744b1580e11c4a51cca534ea38bb659226b5c5f90c6208ec0ff8d6a91cf12340eb45d181ba1744473849109c64fcc756479780b60ab4143834f0f2d349e8fb861e91cf174482f4797828600cca8945d181ba5a6c021848f00ca138c23480e105fa349c2e8835311ce50ec97a87a50f521bbc88891df29de484404486030c0205c43cb87f49a4f010c247806509c611a417e82051d4618e475888e728764bd43d287a90dde44448ef94ef2422349c0444ea3891e0384758835320e117462e88ea2ad3b0a1cb4e4e779cee50eab59c8e30e255a6e021969a91b7019446d8793260d5ac624684911c495abe3998778ad5b16c42a385b4ad57074c06c52e9a5d21ea2b53c48b050e5a962fc8620a7a315dc0e993d0ad4316fca85569b89c612349ed875580ca1234436886b10de211488891df08f61d54ace569386420362977c8e50cc915c60db93890ae24bbab44c7330b195a0e2e18782acfb124482f482b891e4f623cbc0dd0ba3417c2e8967d2c563ac408b882b00e20294032848f022e013c2718469237a1e943d492f511ce444443091df108e179c2f0852129de497c044808b0e121e5a6d5c5bb2d0520ae0528065091e013c27184691b4e36ac8de92f511ce1e943d485e70bc21484888886123be211ca77925f0112022c3cbc82b274619e40b482070c5a42043c286c10b761e5cb41c1b70b3d59fe2bb81d3032559f682f962b1d62123c9ec8f82acf3074cafb45d18ba2039480745d181ca1742b38c17f104157ae08696508ba357ac06e80e12ce2123c2e856718bca013c31284691b9e029415480b50f5a1e943d485af22ce211c3278581275917460eb8eb083f707ec2e8566d84be187ab2ac0e11c4958ae0708e28abd7039482f55a5874a09baa57c73d0b19529e0708dc68173176c05c5497808e529aa24d00b05523ab2a17c9af041e26faa16d051054a402a10dc34104354f3e9e78e7f00963a7a9e7c047008a3dc287dc34121f602d29d2c7c32cdd338e6728ce307214b5696a912aa69f31bc6358390a5ef015495352ef894a22642cf52b789ce4ada974c84708f94b5e751848d1d4149f638786c30d9e5a2289cc6cd22714916a2580b4850749141415129a4ea42ba890c2e3215d35361a7805b1a99445602f93069f4f4f0c0cb4bc788160502141cbc720b109e61418279072124060d9890128cd353623d84790bb6147cb384cc387e20662084ccc301da330c0848d4d25a20a44689943b25ea1e942ed91110946186c2ff945b1f4d3d0eaf290549a9b3d0c08492d11dea35342df829723ce13647794f5589b250ba6a6cef50b7e50ecb3e92f484af448412b839099874b4488a8f430212330c6f68049016a1ea48ef87a5222244148e080711a99330e0848ded222a5a4ca168f430212133c14b92b500e2330c7c484eb1ea93536b3c8d4d1f01445608492d11dd942ae1968d1f86f2347a7aac0492d353d0e08492d103ae3e1a381c56b0b1106262b587e88213062408494968313062408480492d261c0c97b8f43064e34727a1cd01093a4af402480b50f5644bc267850d0b6e197439985890ace38aa721ce2b225a389a381c1892d261c0c0388109009259e490d87a50f524704882911123be35346808d6980be354698b90689a9b012497d83a300be139489994ef27564424385814b048e10bc1b993172229347e1bb82fa8e070424a4b870299571cdc40f88cd0d4d1c0e0848cab0e063772680c49d29c532ae0848f29009202d43d3886d229232aca238f509957012405a87a710da1ea4423847b0f5644bc9ed94470b7e137435d92711ea90dbe6558caf0db90626084818906de03b46804d058bb649f2680c29103ae012405a91c10f4a1ea43d3851f2222211c436847b0bb64e9425192e92191143e88291111a010dbe0c4810901da075c7ac836f0522012405a87a50f524444423847b0bb6128cb29861b00ba17fc2428f5286df13647a94189821258acb49870303ae012405a87a5220a062472e9317043301ac72a4189893a13b42e0850d096a51ac72a41099a9a347c14b8109052203b4b508291054a012478792f50166176c3d287a7222221b454084a324fa52ba084cd4d052e086468f82a5022e012423382fd1aa2341402d82870bf253ac95395e727fa08ec971966303ee5a4c267912925de143c47380b30a3e1e94a0591110a6652ac713804901661ea48ef87a52206441423380a500be4d3c984878502e205a40c481090fe609bc1b7968320d906269b984eb031134166a68d05099e0a5c68f82a51aa2086417e92f50bb64ad470895eb2029341668f82a5052e35346a88219009202cc3d395e51c22341426f967e9aa301242338d51099e3c3c02d82870bf253ac95392d72bce4b8cb318f2f1bba239c059851f0f4a502c888853324be3c9a6a8cf0f00b60a1c2fc94eb254e579c11d966304023ca46ee91bd0f4e21b48a4966d1e5535366b480ed1a3e0a940eb80492c5602cc3d287a9220a477c7168d4d1aa25124272906a9ad3075cb52962a9a3f569407682971ad20864ad284cf1a3e012423382fd1e46239c97a80b30a3e176c3d292b50cba4444721805b050e4b8c95396632bce502c29994ab20a5390e9e78e232caa57aa6b5c60d0c3135a668f95a503ae3d0c6b480ed1c8535a66b48d6b0092))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc6868c3f0d4609a40208cbfaa3a35ba614c36f05fa13e419d833700b203dc65f823f0bf230a265fc2fd057a309a614c36f05fa13e407b8c27801634ca5a7c19f2785236e24888da954b124498347d9954a079c5a744af819206cc67644879a060a6417e838106ea0a546198269174602f457d436f9a5257141b78c9d09be12bc2438c2718521f64628c0b3000200149984c29852e4bdc6148d029887441ca1d4c298552353a613c487095e137c05b8cf50f491f6624381b3095e1e9488293ab2ada310a243c4af1a7211a40358ce30fb2309c01e8491090d309e6148cbf18a11f666718d3900d612bc26f80b70f4a441406484af1a72338c0358469035e06fc3ec8cbf184e33ec3d3886d19fa1b5436585bf29fa33fcb26925508be1d3a65fc4df014e0ce419e80b70f4a1eac3d39105225e21b406481af197e0662671c4af19c2353c14b82a918664bdc6814ce1816213e403f80f0997f15942df8cbf2a61309e67e941719ce4bdc14b80b68fb30ce419e8cfd2d7a36ca257c7d901ce309c26f84af19c201ac02f8c4299c3441419c833d01924c5c61dc1af033215dc6a444af895e33b2613c7d9095e1f7c435888b19c2309c9e18c2918762a02613ca81184e30a461dc49119f1309e0cd819f0b7e137c6718c3b199e52cc6134c3b8b7e30ecb62910b187d30ee2df87c90a4e52bc61d4ce387020dfc1ba838319c635fc3e48c5099c3039c3ec421b8096086a3ecc4af18be32242df96d50f6e44143f181f1089221ac2df94fd191a1f642b3964d190512be26f81b3095e32242b68cf50fb316fc36d83830fbe21ac44581ef150253f42c3858902ca122c646851f0e66495442744af8366137c0538ce11a3603fc2df856d2662519c00887d9220621c4257888b2d9a54c268dcce101ce346ab69c7b3220a21ac91d84df014e16fc2b6953110325b3631e85889a37346ca2f8c269a3706cc26f80570b7e15b467a87df111607bc2c381650a3e346aa2fc4df036646e4882886b0f6648ec02f80a70b7e15b499895310b12005c31e881899c3039c62893e5092635fa1b7d5c51a520e041bf8375070633841b7934f193a06cca2f96d3052e02dc3d291052d995b4e97b8d03008e4c4469c545f836655b46194cf5a20a440c480436f99c234a4ae2836f28be317cb698cf528e633e2b69d1f30f5644bc0d7811706720cf49e18199035a0ad42b285bf2da6162262fc1af06720cf462c8c5f037e06642bb8c82a8bf517cb6756d5a75631e2b69c7332b715b3e1bf837507060e049a7545f86de517c67693c386fe0e0c19c833d03224f0c35a545f822e06b415a91f30f561f8ca2f56cda75634e2a2fc339066e16fc0f884490e9610521b7d45f06de5b34b678c3f18e65b14ab656cfad9a31ccb6296cf1ade5b469e387a4ad9f02dc0598297008e4bdc68656cd891a34e21b7c36f194d517ea2f8c9d18e6137c540886d10d61e9c88280b300025b14064545f86720dbc26f810918be316c540886b18f2441403593170192320c0d795f686df1b6436a86cb0db63164a39836e99c334a4ae28339067a039c69996cd186632749f28ced0f9245d4a2f8339067a066c6499175035e06fc0cc857719c15b3669980e722d15b1619c833d035e06cc0df8cf52d7a35e297bc28525ed5b0e2df91e2ab8b5b34b628d2901c25714b6496cf2da65b44b6156d398f24b4466b56d181c20e0c1ba818309b20194a398c8318b64c1c3cd8799108a4444a7984831a5f147c69756cfad9230fc6398ccf27b235bab64d169187e12446b75169892645a2ae2d6cd2d8a34a4ae296cf18e603846108c792d924f5ca2356cf81c25b3c61f85bf237a1e9c4368d6f09b2124427f56cfa8e634e2ae2c4f905c2038419c85bf2d9e30fc6bc8c731b0e46f4b3c87ab19ea44bcae287330e7a359422f87650b861dfab67c38106fe0dd41c1934f01c24484a398c42ad9b037469456cb920a220c29d56c59a5203846198d292d8a136c1c0837f06ea0e0c9f980dd269d5b2627c8c7919121744ace8c8d0bfe5b1e17584f70c5e1a52b62d6c30922124c6b756c381c230cab60c48b0db60e0c42751e3808a478ab5fc39522af0f448ab8840ad7b15dc0cc56bb80a605f468d56b58dda1c7c41d8837235e46ac1a283bb022e06140d255db857e291aa53c0ff2661381e09e83ad02850d4e15a82870bf253ac207823885c317441a982e1294e3abc34e84dd0c4a0384aed920b2a6238fc436886b2a221e9c70396b501655ade15494172d3743fcb3750b18ed242c2a53c2e10ba23abc34e862501c20294aed8e532a1221b43d3969b28b9448624981d685c35adc2e8866701c2394476a803d01661eac3f187a9108e477c6c890b3294e122c170851f275a11f481785db2c550b862e184f50ab6158c0b29121035e16a417081ecad6f17448638ed501c2394405286252166119cb5b56b98fbe07bab28c10d07825942b5bd1bd14ca1e92aedc4dd0d3a576c8de56b5801237c2b4dc009016521ee3ca887b0a554df68f987ab0fc64df2b49c85d1039592637e86dca243448402e807b010e097c857512181b25a4c8904353ac9217441a980e11bda1a7426e80e12d4237321a9d6490d3a13742e883531f3a5a84765435381c2124c1a98eaeac93174483342e790420e4417380d8ac570a1c31054a79daa0d4c8594f639032) (q (ReplayFast.packedGroup 6 0x5b962639558adc713b428656b78bca5adab70c5450ac15b7e1ef958a8a1f143c3d256dd8a4e566ab6dc2ef21dd29f626982bf14f95b6627d8981290f521c35456d78e3e1cfca4283baadab1b44369854507161832b67c3ab2af54b0e22292c297e30f8c1ed8bf0ad9b13c428656c5967a0c1c5c251778dce45dc9c84bf387a60f841ee8bf285070a0c7555619a2924f8c98b55c5a62e4f8ca845117808209a488b4bc997925712069c0af01a518c614d863084fb09f4b0c5549893a55229a1c5fb26854e3602d938ca95b0a8ca5641518376054247bc4eb11ed566606f9598a70304349c056c1885a267a6cfc4d31b3d4e5e2799396831f01d40c7565d856253aaac4c3a52b1150de0aa94369b5300ec6d452918bc64a429a8c0af26a14e2e01f938a86a359741a856bd8f4a50eaa3ac5c728e939ce2768e72aa9709a401e954121fa1ea4007954aaca31d7c34851c789b2471c85456038aee074c67354b3821a066c2bb81af03254f9e26f805f27ce52caafcc06b0eca13cc0a2c6970d220b342ff8144a4af13a405391050fd2004498b51f582d6495a688c69d1a21459e234916698a313ac0d991f50f4a3142ae2d15b20b1463e436918f10d5567e02082690115202623d88090b11566606e800aa8f709a4a3d556d8b7e00fc0b593eea61314043c99308a93b21b42bf94fca8db448400553ef89b212449f75461857a197aa10c49f2809504e312946ca82312fc32d54058b8e4ce29fec48f2ab14e6e275939a8eb70a8c3ad53bb85464eea9ccc2a3208d40967ed9087038a3cc280bd01720490be622182f8a5ef109ca1052e99d9601ac73652bf80924ba405a52b185520a8c80c52af80924ac423e48039006032a93bd2b326f2225400092aea4cb15ecb28523d837e16e42b385871116225489791050fca21c406681f10612542208cc03f023148be00580f2a45715dc67351c78d4244144359530a31f12948828900a217012423380a50ada1fa487ac7a501654296312869f24ed41ee0e985b09b6716fc351953110da48ec8ed92649b3f0afc3a594189b2743fc05b4d7f8b8a51d26aac5cd0c7e1c7495f4d49808611ea696c6a109ba140a68dc19f2a5d342e03995f89a0f06cc9d54cff816e1eb43d585af225e48f43274cfd8e12172ca024cfb99f60a7c14d902299f741ec15290188c630a9482145d98c62176267cc30b08a533d602f81b3266200149f64ced8922341a673c4f3245d056e28d815b0229338e02c9410997f00ec6ba4c5fa82656720c3c4a5030d08e615882870bf208e261dd2710b15309e070800a86df16e4acc403b86de0bf401d84f9184e33b205dcc590366317a01dcc3b007602ec3d3886d2a62137426c8d9e9787030c07a40bb86de1a8465f803b1b0e51cc6cf403b807618bc05d84d709b6136434b87651b2502ee3178c3b0f4e21b43d587e317861d2c1b7803b01760bf427c86cb06fe1b6c1c185bf27b6339c67684f719c61a5c0d7876503de077c0b2819d0a625b02676c4f906de0bf405d80f499cf0ce419b8417089207c40d780f519c748ac8774c3b997e30ec05b4cbf81765b3a62dd0ed0c3d00ee1b7838117860bf41bf82f30c5e0bc461d80bb19ce338c43687a7108a02dc3a58cbf18e631e49658c5b0076147cb5d8c210eab010c3aa403b88ee53cc23c85db184200ec32d80732405339e1b782fd1786136c26c874b07020dfc17992551b2532fe65f8c7899c716fc27f8d39091a34ca65fc48d18e52f0e1b78d2d01760bf45e182c106fe0dd423184f919c632fc07a4ce386de02ec17e8cc189f203e265fc36f089e0cec19c833700aa580c4f58a0307b228b432b9398978713e41b780bb18760bf41bf837508c60cec19b833d1a5a113c8e389b3178603e407a80732c0600e468180530682330261dc0bb06de30ecb67829f1a5930ee05d838106fe0dd41c18c3b269d32ee2df804d2b3e149c253944c98770dbc14b833b066e0a6c6818d33009250ec3d48847187611ec2ed823f00b64b2c6604c3b9a660cdc2498c33095f0aec2fc90a4817702ec1b78d331a7212bc06d8c9c895f123426c82fd07020dfc061806b05e212bc3da910510a621aca2d9149296217fc6a490f51aa912be19c833d095d30a6246926a895f4c5c0648c3b095d2ad626c9460890f195c2fe40bb98520dbc17e84f901ee02ec55a8c3f090e002a55ac36f185202ec55a8487857e0bf41bf837508c634b42278486956b0dbc27c8c2905fa03dc6818269293a002c6bf86a3197d034e19c833d03221ad406784c3240102ee1b782fd09f203dc61480ab06760cf467180bb148e2ad401c80d3019e340c614836f19c602ac19d833d148e2ad401c805d18665274b64826901161e6c3cc91df108a44444378d331a721364a1f847b229213fc29985db1a9216dc9fe85ac956b0dd41c0836f05fa30a414a96c918662ad465d8d03053234b265dc6cb0db6067c0d08531197609a44cc8d330a4e330265dccbb1a192ad64c682691a1a2ad40cf81a11977339c6ad8cba956b0bf41bf837508c6342c22789b2817700ec02b80bb18660dbc6148ab504d2340a55ac36f185233b4249838306ea060c1c082fd052a2ad43e48cba956b0cdc55a816b19812ad65598ab5011a084494c4ced87060dd40c1838105fa0a546868c3f199e09a48c74ce386de0bf461484f90016) (ReplayFast.packedGroup 6 0xcac1d683372bea4584361914104b618621aac3ad02523e9a110c941048a24e2017c221284606ac2ac87790aa20eb48b086c3066e450422c86c52bea24ecb9c971f05fa249c86f86190c161dbc0179139098a256c4b289591272196c10682c912790886102973905fa249c4588221050e2562110c3551276056409497392e4e02b44ae83ad066e093caae822103fe579c8a0435592ba24ec0be81ab0aa215644588355040a04a4b9c971f05fa249c1d68337050e256424e9335064624dc127955d044a07fc5b5971d15d60f1475982ab1a96502c83a495d850e2574194920c92bb0c8c1d6939f127605f40d585510ab222c410297392e3e0bf44938b6b12ba0e1421c843b2e4a2bac1e2848b00fa0394307869312c7176c2fc89631dc60b84772495dae72056449d817d035615442ac81292e3e5cec2ed848b093a03c403d971d0fa62bac1e28c8725ea35ea4acc93912a225643729713298a091c4ae4b6b95ea2c5cb948b0e92b3250449c972912a122c649d97392e3e06ac2458159124e0eb42ac855116e22dac5b18b47129e5c745c4859112b21ac43778b77273e08bc5908b092e7a1f4c387956117022df4482866f048e22c4302573d96ee2dc45b58b890b2210e4b9283c51d6617e44b1d2f516b52566b9c81ab0ab22dc42a88b6b129e5c745c4859102b22d1c4938b6312c610e45788959110e2424ab0496382b25ce40d58b47129e5c745c487210ab22dc42a88b6b0b220cc44938b630a221c2c4b2896302520eb43e9870f2ac22df4481890510ee220c2e5895916ee2bc4aae973b819e5c9a4a7c1592e7206ac5a3896512c6249c5b1855116d615645b8812903fe093c03d972715e225642c98887121255845c487730b062e1a49fcb6315fe5c845b24937929e258c49b9729127d5ce64b39737825e069a8e2c3ad23895c7e67183292a5204cc0604967815e06ac0ac83ad066e24ec094812f1446065c21c9727098612d4263857b0ab2259c8a090df00f644e4aae861892cf1b0c38691610ef24ab43a7493b83560eb449d495f83fe08ea4a2c6251d6d175e2eb860c9277128c0c142e38ab206ae191832906560b8c0d582fd02b2249c1d6894f126e24fc49d957b040a5ca44b1493b92be24ec26584b9128a1984b8f8966ae6b0914a625729848a5ca2b99cb1716820f6c5b257318b2e535a171c2e30dfa1b0c19b862108b2437ab97c70d0ef15cae1d296d9829e165c43f50afadb20f6c5a38b29215e2be2b6ccaf5161e2c84857c2452e412d6e155906296ab1a5c8574b5396a62d6c2c18b5485c70eb48b0828724ea11641d6835b025247b48b082fd02b20cdc8a081ff2e560b8c03d824f0976130c4088961129a250449c80d9032e077c2e1876112ca255c4b586752db15cae1d6835b02fa0cdcb959140ae5b26048bf95a4ae5747b41d6835b22c2187c89c84bb0966231c67180f0ae4f10e40c85725878a2bac82b4945928a259ab8ec70d08761f4ab89c4370e1e09643e94a9195222a4c9a341918322076a8e2c12f030545c615590509f4f0d6c364811483233e9c0c8514b96f22d0c1ed8b1aa273095489c4159875a10d40ac971d22c144e612d824e8f430a9c39e87a082b310d48b883ad2e26471441a90db078e44e48a5802b24a60562b90d5a50dc25c9a8a5d72122e20eb421a83c722725c4c362835b04861b3486d88352296093c1d68463066e09e417e8205124e5c9452889a915325ca637294c4ae4f45fc389572592ca1b8438988e111d247243fc95a5131e26948f789aaae4715643105721875a10d41e3913908c6436c41a9713238a0b8c92981e2ae3f191482c5713ae3a47b28e2d71f086a5c4c8e29146ae2712f4261971296d310d41e34aeb95d65c845b4859716e55c862ca859316d92bae5768aeb0b222bcab8fc3ad086a0d6cb8ec6c5078d5c6eb8d908b0d3a4212b8dc6a30d3e42fa58ccb191646160c58b4159886a452c0f1815908c601ec070803900b6060a8a5c1ff229555769a395f4849f04ccaae424b849e092aa42c721053a1cfca4296c085f3093406a82f8ae330ecca69809d2a5543e621190f8ad7306cc6dc96b8ab7706fc2b384df0b7e1ecc4368899019a56eca985717ac1e22543f281eeae2b1f5ca3c5713896a5bd2b88c05f1e815c3e3dd9554ae1b441c98b52f380924bcc98b46698cd253ba0a2c06b09ca0512931d26323795b4e26f81b32662032400b96d2ae1706fc9cd528d84525b3a125c24b007143e618090f9251a114ab84c52728c95c1e1468d1cae0b043c10e478d86660cd43c65127815a13dc89353d38b7e4f4c9ed569bad3602dab81c7d7014559ae3b484430b614dfe373939124634dfc471421d843a4bc43a385f70cb9087632f86610bee17ccb3542158082021a003c21d000e08523d0d12b0f42212425692308f43013c3d057018d8a1b442fe56ff82aa169c0ef5487a90e1c52b7ec7210ead455e1d086e722ad5bee2e387808d5319d43ab86a92df3233c48356f78ce61aa446688b111ca1814358871494fb068453e56f5a28e0f1c086857b26a15bc61c2837705291cbe2bb93f526a6075468d872ea4d3137c8c78a808a1f56cc97a92690f4e143cb7856f3a7564f8c7aa56f190da3d52b77c1af2ddb15dcb75d5f7283e4372a03c845280d5ba66dc96bcadcf46acb6053a5a74a53f29f7c06527dd))) (q (ReplayFast.packedGroup 6 0x10b43379426960323e44728aff8dc21c4a52bcb13168a2d245a58b41168e191438d82df14ae1cfa57ed6c116192be621483b895e71b943894af194fa17f2511c0f7144603ba13dc05504f501f604e807d0529026e017809b075a0cdc22b894a95d7038c6134ae9a2ba0a7474c4ae581f2309c07a4801808a2002094c48f03ad026e017845f0ab200bc1ff8401075a027c04d818302525c7401784030ef104a604f8129093a03e2094c12923ae0304259807d2272186204dc3ad0266026c0c14a2389a203024b3c4df2611132e26593e08993132426180389297252c310495da77645724a5d0f30c2d09ee13d895e924f0144523490781ea024406c411582b6045428c855a916316ecb8b4801a3e64c0409247598a3214c203ec4b90966092a017c3ad005e01f4260c38508c50b8e4ad84c1007105664a5894d007101f601781590eee464403e82e308725c7437c892702fa03e407784f1093a156c36393390a8a1b4c3a746c7878a5b8a356c67528690566b8e81590ef106ae8e4957082b30eb4356939f0d8e01f4abc82e30872107c0d5971d005e0564493875910022cbc5718b3d16722cd437788b115ee205447091c92ae2165c2a78b3090030eb4493841f273e1d644008b7b16be2dd45bb91ef05be45ca400c3ad083e4e7c3ac86e910022e045a28aef170a241c4588b06920f1c7c1988705048a0e9440a88e12356472440b957103860ef2400c3ad083e4e7c3ac890710022d2a483c6e9083e0cc44008b8915e61c144588b0d048a0e9440a88e1102e053c2a78b6c916308a404e96f09003190433a91ef120a241c47288cf0d4a1a9c27c83070cca2c2404e80f88eb32d245c58b3b16f22e0c5c387210cea25743ab46ad8d8e01f4abc81ab2e3a00bc0ac87590bb622c435688010cba259c5918b830c8641324b3c9670c8e2f247604967964a2c7c33a91ef0c825be4353480182b206ac363807d2af200bcb8e875911621ab4400830317060f6c5a248018eb20564363807d2af200bcb8e81ab11621ab45918b2510022c7c8f7895da5de2412458c5db11622c8c5928b132dce23cc4fa8b1e916319743d7d0430f5e41623acc6c700fa55e40d5971d005e05643ac9043124e0eb44588b3516360c0c5ba48b1abea08bc45887af0bf24162458cb23162e2c945898b2115ea1bacb7388e110291d66363807d2af205648a583ad2bea08bc102892702b21b1c03e95792e6606ac16f875890032d1c5c383db16411d663568759170e2c2c1128b228eb342bc3ac8af5060e2c7a3acc3db05fe2be2356cb2916760f6c58742df8dca1bac5c3422585fe5cd205fc3a5294901f61718439083e06acb8e802f02b2249c1d6807d0df2466cabd8205260a1d3c3bb8719017e1ab411282df15d22cbc5b38b6316c22bfc4008245074a0c1caa889048d5b2dcc5998b5d16e22dbc58186e50cea48d440a42df80fa1be48cd83ad2af64c143a787190da61ddc17182050872107c0d5971d005e056411280bf0eb21ab45788b8916722e0458488010cea091418389050d520b7c3fb84f9018609c4448c07f01ed1ab637286ac8eb3163c4ae46ad8e26238447491c90ff2558459e8b0d2d8a0914ad240bf8df2466c1d6957b260a1d3c3698059251a027406084b109a20f1446280f72b3215144178aeb017d08965728b4b168e16543ac890511ca19944c08b43045e2be203ec07d02fa01f409983ad0d8e5cdc0d5971d005e089414a93050452030425884b709a203dcacc87790ab21a5c831971b16ae2e0c39e8354844b0b8c1c4807d02661b1cb9b843903565c7401782252e461de21aad0551c7a12448504225875a11240b295f5273e4c1406084b1096e134407b9599044a15645aa422589a212dc25883c50d2e20bc05f889120a102fe82b88b1217501f61d686c72e6e06ac01781590306027ca94835500fa0eb40c1807f06b61bf436f9305040a249c05f94d3044a2be457f8b0515fa2c2c57a83db08e64142112c22516b22d8c5bb8b8716722c84239864705fe4222112c713074a23a447187f910ce09cc1228b3516522cec3568b0e80fb0eb40c1807f06b61b7ca948059040a02aca6980c1044a024403e894112ca24e41228713074a597a363c2e30872056436384c7032a06648f6812f0dfa54a4a6990e525c5258e14692e28d8f0b8c21c8159124e1b1c8f6812f238a1b2437e952912c6534c251855b21ca4b8c0cc85770a89258e363812f23da1bf42ac940892bb151457548919122418a4acc71311fe5582363c1ab02b20b8c21c8195097a0eb4511835b0dfa1b1c8c8971d0d2e1de42ac894f8c1a185a49fc4d30cb524ee31c82c2926f002c07b48b1a10e36cc86043c5896212d42d842e3875a00bc23141ab805e0eb4067c43708c501f61d6824f007254a402a8182805f00bc25984b9075a259c1aa807d2aba06ac19b832b013e060c12786190e1e09548a040958872077a03ec02f096a06ac2a882e309620564b9c896706aa033cb9385ad0a0e025449382fd06560f141028329064648341d68183096e122c0b2860f0d2a01f44178243129e22c45758773127e1b94a628b031602164c56f48b19fa63cac67a8e2a819f249c17e973903560cac1e2820506520c8c458802f241a141c25b855105c612d4258848b01ba01ec067971d0b5a2bacb92869712c522c65b58b20878b) (q (ReplayFast.packedGroup 6 0x114a90ec65724394ef605e82c4961b063421f8b0ca51b10349464325875e0c9423153bb8846114a9dbc3a907fe118a9bac2ff2b0d4cf6a4d80b68a7b1c2c1b988870a794c263eb84a328f14b4e99e80d8a5330e64ac252679272250c107895aa48b1c241248090a4070524a8251f18e1e09641c851cfa39e58228f6c69104b21a5a8f0c56709be029c2df95bb28ba19b433580cd229f551c2cf4279872209e48a78255046d475e26f918f0a051a4e3b2964d0b86229c349845908c2131c3059695072146c63178690812b055404a5177a52a0b5c2759374a2e71d0432d5135889e44d22f6c5ed0d6217c28aec71f26fd2ba616b906492bb2ba44ae8eb48f5f1ebc5e482a11d512ba64ae8ae8a2ab1894836514b8e2215825b1c5b90ace136c17584f716c6167c0d780d900ba12149eb914896c7226c5b15139809253b2857c4df2489305e60b8bc4a143011c8f24fa7a896550271ed4ed23c251c26cdd4ed220e447a6aac29b2a95352e1bd837703c534e60aa844721e519561d985608ca7194c32a84cc99f30ddc1bd818d03bd2f1e5e3813c99eb0684a974745898a12cc15f87450cc132262fd8810990f12cc25d88c698c70e6c8bb4c59898a11c423784bb0bf6183cb2886dc8e9b1d043a388108e8b1d143a68810986712b43244b9389262e2602193bc970f5bc45704b858df20d6a3d8c26900821ec25c1c0ff0ada149c96588431092440c3e3912f23e12df602b819b16da03da5bdc4d909224f6a404c6610cbe1ccc2ed880896f3091418395a496ef092433f889696eb0cbc0a583a70e0a091425588ed27212dce09795288d7310e40f146b3848a0c1413746af8d72238438a86af0d665b2c3ab46b9a39245443ab86b90a752a0626f80c927c62a025b8d23b10324ffc2c44b6d856e291a5b5c567165d2d9e2bb819296cb16e42b391b096c721c48a44b4589e6210cb728b4496c30a8c88788b911864414920911f000253b22d9c7a70b652d7e2cf82cd0ea21a5a59ac29d04d22cd25aec49125a52d663b2905696ab0e7467c4b4b875e093414a4b4981aa03ba5a3d26728e1061e0c387b2968b1234421884728d621bc2db8f5496871ba46aa4b4180864a6497d4b3d845a185a3d8c05f25f61ec488f4b358d3e54ca598c54303b512be1a784ae965f029cb464907920e03e2594c511023614aa592d719040a45e2591c40b21c924262cb84332e6255c44438908963b063458dc0d503b905860b094989627052c0b94b0d87fa4eda585c13d02820d3c0d44b09817634ca582c48f021102ee01d80bb1a812bfe24794ee817734a4072849d15fe2c145118d2906fe0e0c19b8b0d047234040f180eb01762c2c08440bb80860cdc62c8b0918f202ec63184e517262f2c10791be961b366c247810901d63222582c09b1a5203ac6948b05144630cc585c48f1a712c26610848f18f12c160eb8c6a95ff288c6194af18c4a13ac4344a239a5203b404d4803897a231a2eac51f2a91132e19c833d0aee5342201c5670b7253a2127c5530f0508d62dd95c2844f486c87f910e82b70b5c27588028267024c9014115840a0b0a05fc37f06ea118a04dc03b1a8102462178149102d00be1d6802f080610041ff809b0dfa02fc0488183069e0454b978133144602b422b87590fa601ec12785d515e203e427885fd099e231a08ac45f005d024605f809b005e1004201845f15fe02440ad91550229056e1a786fd006a255426589510b0625a208ac091005e2bfc1a7809b046a089c0ad845708be02fc1ff840107da100c01c822f0dfa0cdc2fc85f509461de493a861f2e3a182c08a8b0501c6309c8318b012e362c7a582c1130dba15ec3b081e303292c068228a5785463ab23acc471098a1d720adc09b0dfa00bc1ff8401075a02ac02880c1012212cc0ad916b14ae2bc20adc02f07fe100402880c109660244055809b0dfa0d3c9a38759005e0d3c1ff840100a2030425b83ed0122026c05584b3268e12d404f80db08ae02fc37e8403066e156c388815b0a3606540f185a90e6258424aac46f0a61132e4ab8955268d132611a82270dfa0cdc9a384cb09922bf257fc09b075a05f48b54afd8e62204257cc5772bd5295e2ea824e8ebb12cc33085fc85bf56241d2918a838719fc34c40bf805e0f3c200845f08ae100c1f683ff0aaa1dd452b80bf17022e145c1871f0386238457f41c3885a1c1419891ab23922be4a1495610eae2cdc0c2858f0cce02541798aef048609340e18b07074a205a05fc02f079e100c1f6840107fe15543ba8a57017e2c845918b250dc21c7c21682df11c247243ab91ef0cde2c3cb898b1c85bf1c4c59040bf817e00bc1e7840307da10041ff85550eea295c57e8b8716ca2e2c16f875d0e4210b48d591c915f21d5c59d866f2e262dfa57ec71f0c8a1cfc16f86e116c502fe01783cf08060fb420083ff0aaa1dd452b88f911e623ec47291ab119e2bf458080bf0e3e562457c8b392e262c1205fc02f0aaa10042018b87017e2d92582c30d2b1219145be8b890cde1a9a580cb212b122c8a57ec8f323920cdc1d6802f079e100c1f6840107fe155422b877514ae2bf45858b8b21e610b439087570cde2dfa57ec8f3235600bc1e7840307da10041ff85550eea295c57e88f323920cdc1d6802f079e100c1f6840107fe155422b877514ae43cc5808b7d1712) (ReplayFast.packedGroup 6 0x27cc371942aaf9f0dfc2315181874a091c8c057c1891e5f02be6c2332ea90b8e1718968af9729c4b9a89d8af931314259865b273e1982be3c4c5096611bc32d85f70a615f1635594870c72199cb80876eaf87091cad257c1891a38d2bdfc6e728555ef688894eeaf772a544fd83df1451554eaa989a8af731decbb487ffac221ffabdbc9a90c822692bd9d7b30c8229fc8bc89f6af6b270c1f189faaf6727ec8bc8a92af6326bc8bc89c485c700dc011802b006a0b8c3208960aeab11c4baa57af898a11c4ba2822f0dfa1d72bd6c437276d5926238846f066e5922b6bc4212dad33e62d38cf8af57436cb08577993660f7c4d75611aef25842bd4c70d0ef53f7e3508fdeaf4f397472693951bf55e960ee81629fbf002cb8d908892e33f7c84c8f35212a0714bd08970af4734e42b057a1a0920b5c794579f919e1a92bcec4fb0d495e6e23896caa8570e6ca155799aae226babcbc46f02be1512bcaca9b0b2229c2bc9c3a70e295e4637686e113f95e3e33f9434ab930934ae4578d887a1cc2bc5c71f08420f541dc552b86f654aabc4cf31091a3cd23bec46f02be15142e1877ca7f728a44f08a931426108c1d083d527f55d16b9e89c72e8a270ab9ed73d0c8a190c54156df88460e84b6f578780fe4632bc2c1bf237d069e0c181a702aa587abc1ca3f140a27b41ec8c628b27164c53157818ce62a3a4efc66f13bd232e46688cb11ca4724ac489e323de2a6a809ca5d15262a5c4c286e1102a1c6c219859720262382bbfc8ed107e5d9abbcc3df07aa27a2b5fca152d7e27f29f0cc6313f545fe1ce977910765d9c9f08a1504ea45fcac45767873a5d9a9f0c39d06da091c9f0977d87aa2842bbdca2b144e462e1d29589048e462abbcc8e50fee562413a824715155d9e21083d527c15ad621083d508a5554e4c883df13291aa621886a8a997081410650fb809643ea57ec43b15f945ce02194ca8c6718cc8b94d39876634e2359c39d0d652d261918b48a35b0ad4aa94399873246b2a8fc4d32a3d51b627c946c97e30f845f85613809211ea8acc3db22b1175e12a85d685f3015cb0942ed86420be213ec2ed04f9355e05d8d56a747129c9d1434b866e0d2ab13c3d92d6957e627295f8ab571a74b1352918c4a4a42670c0c319c143ee15290faa7ab0a349ea546d8c7251b2a17c03f2b5515be273856ea29b11a48a651d1a3a2278a522c50b01f10846a1789a1132208444c643979332274c4db839713dd204ebb38a44872f0e5c4095777848a091c4ef576188de04e4bb05775927a0f6c4a351d1938a27f401b8023134e08dc17f91d0aee70fb42644afd898a130c1c4843515f95dc6528847315055dbe5218a8708e6294abb6c9dd08e6274abb5c98308e625eabb4c3f921b55bfe22396feaecf11cc533576594f611cc526576388de5d8637f8530aebf5cfc298575d860a5cd2badc47f15115d66805906328bf0a748228fcd01ce03ac06e8e2520be517c7925757850e4112106c471041208344ff8a832eab1bf42fe5753861e190c84457478c865d1aba8c11b1f455b1601b80230dea5b12a24d44920c55d3e14395faae9b436cab8574b898a12eca7dc43729f55d2624e8e72ae8f084481657458c8226faba1c4b300460ca40605741a2f60c34549573f804600d409d855502852d6e7568b5b20a15cf653d864715295cee5809062ae731314261846f071210ec21a873123450d9681390290922385a13bc6f70a6109c613b836504e150bea178209041a27dab9bd0db14295cce01b80230bf208f2b92cf2515d32ba48225723898a12cc25d86950c22196ab8fc70d0e4a204274fc58312ad33ee67d8ec31d720a6474f571d95320f845155717934a083c4fd57138522594ab86c4d923c95be60df930eadcf18f494253378a664cdab72c04f08f54a069409453a632079ca29532f804600ac99754ed898653b2b21c4c30976590a901d20312fe07ac4bb533b8d424ceab71c06b25e55b2e128860cad8b1be411e56c1894603e2b4ac30f061628f430a89a4ad1b5b3c1d5939f127d501e3d994070f69597e37f835eac2327ac1ec8a02a6bb4d7450e5609ac120f4c1ea89c6ac1326cc1ed8a2cab7756ec4d983d713d556ee1e983d1135d561e48e83d31231480e0f381e514412dce1ed89ad131a26bc4b7824516e627149018918aaf355c44d789ff07b627a2ab8d57113620f8c50b557187ae0f644e352038e0a0e94ac4920311d955762df91d6aaaf463ca985551861a26caa30c4c5096617e4a30554baab221aa1b5c6a106d554ce04887f304dd530e00a82128a1f123427280a50a1e50eaa04c3a528111ffe51689ff07a2285a217c015001e440c88294c282df019424780432596210c426910522221e8c88493ab28b6022c044842f0292091c0b787fe80fb0ecc03e518382960e9c8c18714aa53211ca82c86f1ea953b601a819307f20662a68c4e100d606fc064931da63a4932a61c1b32aad31769248c5c9a5719ac40c415b8d3e0a8c0ad82d7000234aaa52d70d23e54a6608d9298a93746149dd5499886e0c8c90f544ba08618e435182c701be4152a14c72b0e9d502eb0b803302f55026a618276a7ff0e9c8c194a4a0f703942e84b138aee13d483d47cf8a222c4c3e7852a90271bb4104834310264dd25a5c18507750c7e18f8b4a868f045c1a353e18622)))) (q (q (ReplayFast.packedGroup 6 0x410a935c6fd152a2a6423883a924d60f3c8b0939f040a08bc4e389a90c3e0c34876896913ca45f4b948a50a4d72a5405f84c50966008c25d877514e6143427d9055227f117c1ff84010cc24c4a71cc6fb12a9358e9d6913f2c152dde5038473141d2d064a8847312b5121e12e9366877705542b041598dea5c7a067c9792f2e28ca05fc0bf07761e0406780bf07761e0a067c0cf017e286c1dd8a3f2cee12ec259850d08e211bcb8f874d0e921be44f68e39272223b441f83d11082416482a926b22f1033e05f8a1b147a28fc238833706721b2c05d89ed140a0c2418783d113a226d48769179040a121c30b40bf82b21dcc5bb8159077612cc25d850d286a02fc0ac8a43147a28fc26284bb1682033c4e886970cea0c1c1818997136a5e6c9468a3b13da09249c888e1115a472430286b70d59033e0ac8b7709760eec259850d286a358c1d780cea86b12cc0118409080e1d2c989c0c115c9358e0ac83bb097612cc2868b7708e2008c237802b26252d060ac8a43077628f425d84b30a1a2ddc238802308de00ac5a091591ac64c4e93a874d0e92002ca4c80a301ed456623886670cde43ac51d4d63875e1314238846f0976033c3a4947d1ac52d060ac8a43077628f425d84b30a1a2ddc262847108de274434b86751ac61d343a4800b1e7644f412f979b0c2e176c37a8b410bfa0a3471d513da25213061bc84c096ef056417e8323065628f44e88997048a0fcc50284290ee6290c33a899f8e4250d489e82dc82b329044cf8a3f02b20c8c1959159132e209c472958882b32ddc4cf83bb0e1a11c4237815913a243b498987650ebe23742a283830dba1bec30b5313933e05644e8847121da10ec17991ef849a187a0accb77133e10ec0ac8463075e187c84bc47108de0dec1bc85450eca18320acca41147a12ec1dd84b30a1a28dc26281590cc226d432283030b7e425a5bbca41133e28fc51e84bb077612cc286843b0e1a11c45bb8a3b21da27442b08cf9132e5624183824511c202ec16f91ab00fe456407c80f7243e1d14005515993a20ca422f89b522b238e686d8a0496ef267c1dd84bb0966143421d8b7719f215820acc037004600ac01a815899f30cac26284b3013a487c07b80f900160afc3304b778bfe187a4cfc7790777600c51f83bb14861d641d083a70736286c48f89ed0eee15540178a411462055c0aa8a33121225e23acca3f147a290c01b8023005600d43ac8a1b06561ddc1d78a410dc21c6c38a88e111c6472443391ef13a210dc23183cf0e7e19144da8159880a05623acca3f147a290c238846f08921dec38b88e111da22b48d5883f0eb20f3c4cf8a0506721cac5bb89ed0df21b741c4883496ef267c502872b079e290c26284bb07ba26d4485921d0d2e274451c979b16ee28ea4cfc3d107a627b494689b48eb3109c2298309061e27444da890b133e28121ddd803147e00dc011802b006a1dc43ba8a4114361b841d0871511c223b48d5883f1c721d641bd837707560ecc4f6891f07be07944bc81590b4e33e40ef8a05030a1c7c21083ba9c730bf41938321136a27441f093ba8eb3600c3ac809d147e28f43ba8a1b07421dc452086e108e211bc38a88ed107e4c4c71c85f90bee0a548b2824d140a274418496b49c7328f4c018a3f0ee229043ba8a1b0dc20e8438a88e3101e4c4cc0288e9119e0274bc189b5061e42443558e3930171d54a2358058c7219144da9783845a5f34b8c89ed022e0f7c1a25313947e1b841d0871511d2233cc028a3c8eb328fc51e98030eea286c1d0877114821b8448f875914621c5447488cf300a28fc3b88a410dc21dd450d83a10e2a23b441f88e310ce23848d585b708e211bc37d9165140a1c7c1ea96b508420eec39f81e52d2a4c4c31c89b52f9a5e0a3acc91f1436290451f8a3d0a3e276c47488e3119e203ca1289ed0eb2601651c8641147a11c430b90ed2f36274433383090d4d1d6601180350dfa08bcaaf95f5178e1d62c01ca3f0c4228f44cb980314361ddc3ba8a4114861b84ac4871b11c2238c8e4886723de27442e39804b013191418686aab00b10dc1918a41300a1cfc31c800b300f187c178860b05e9601626284b3006e008c0158035079e487c05180f701f2002c33080bd02b1600e4cb83a5147a0c4405d980114821dc452184270e2e23b441f845324ea1d341e786f5300627b4be69429136a0f4c5025803879e1bd41e883dd140a26d432b9428b003112451e8037004600ac01a87332b125ea43bd88ed107e5d9c502872d2c9227b41ef958d22f610944da815912f20fe41e457ff949e28fc2398a7eaffb247c2398928aff708b42fe57f9845a121abfbc3a107a2562abfac3370df21b72bf0c721085a11c435687572fc2273abf9c3dd136127c6500859113e15fc65098a190d5a2732bf6d7ed13f55bf654396fd141d5fbe37c971f0f015fb650084710d5a1d5c4e586670cde43ac4fc483787a2210482a9059106e1a74ab457eb9216284abf4ca1907a62722bf3c42708422862bf2c9c5139226dc4b789b92fc70e84b6c4139827225525fbca7f150e2fdc4c18a492db22962bf0c6670cde43ac51357df91da1c5a851c023006a428abeec37d0712118abedc6f712a95f6637b971eafaf123c72c57d593f608244e157d3a2a221f2bc0d7d32f022a5abe9c6750cfe2a22be8ca6714e2) (q (ReplayFast.packedGroup 6 0x285420a8417084202f42aa892f0b86589c29881e5127657ac4c38b1b13c520e63be8607079e09d42378c631072045c94f8a50907309d41cb87750c0e0f3c3be8839073611c49c8917918c623b41028117107e46548d785fd12761bec52651af98c6045c8bc820508e246542fe86fb13a643b430f8321049a2c9449081e512f6469e06a91a6a32b11c423786390bee5f1c41e91650e3e281a41cc471143a1bec8bc8c63040a045cbe385fc8efb181c1e78275072e1dd43be8e3f14551df613a86070de60f3c1ca877d15264e44471880f24b91df613a83970eea181c4c483cf0efa38fc1ca86f3079e20e44979195107646bc92ec5270689465649d845313c610944c385a7286d20e61ca86f3067e509408d880f2d7e20e40f2893b12ca261c4f185a716391df613a83970eea181c17e830906220c3c7cc89c513c6269c126822d0efa457604e952c8efb147c49781e5130e1df42af4f99879e38fe2938c6293130f3c54a8a99145a2bcc63188ed022e046c41f893112d2262417e8311164a26a24c4c39b145a0f3c19f958b1082109450b898907f257c4b7f493b86124eea303c0bf04ea0e5c3ba85db0c0e38fc54c8a2d12760f4486d8a169c7f1dd419f915d14560f7c2e382970bb6008c237803520aa12342498e3f1f32293c95f85550df63b1429880bd02753e6601180350a3e149c8ca8f98a2bb0cfc2ed97ab1277318c2e190570a4e4e4c912460784ea0e5c3ba84c509661984303909720b224ec89fca930c8a271284bc33f07c65de249dc275072e1dd430384b3098a198419f8471006e008c82c893b046e187c876832d20863d66a5188ba927712cc262866120b211c48bc8c63040a1d7437d893b0c8a0a74514918520860c844f0493b8a4e26da303ca95153228b44e383a1061e0f748bd958b208626a4211832113c90e5e13a80bf096612ec286878308760e5c54a8a7309f624ec303840512d1181e54c86e72722238c407839b079e0d141a18783097612cc28689c722f626a467c8606927710ec82a974d067e008c01a8329243e234c09d8e390ac5234e194921f004600ac89f43978f0610ec25d84b30a1a09d4011802b072e29c453788d312760ca490f913f12ad24ee53784c5096619844dd864507c64162469c3cf12ae10141f889bb141619148ae439784ea1bb43c1839715260e6c38b88e3101e234c1e78343040a24ec202896092771314238875d0df6160c52648d3872e2a4c05f82750f060cfc26284b311a61234249893b0cc2270cbda905922f645e471f89a5053a0a44821493b88760ca490f8463064a187c84b8560872f12ec259850d04ea176c05f84fb072e24ec82a83d92e6d24ee27d878308be24ec20289649277131425980230cc227140058ae50c8a03040d0819f1ffa3d647d881b324b90e5e13a86ed017e4e44471880f073613ec46983cf068a045c1a182050f0610ec25d84b30a1a181c67c8397080a38e42c18950872f0f3c19f84c508e21d7437d861f21da160c1cb4607840a1e0c1e784c508e224ec20286070eb924ee08b8e3912a20e6448948d38f0610ec25d84b30a1a09d4011802b20aa0f64ba68329243e234c89f894691a711c423791650c0f1bec2b14275817e1314259847108de12ec469827508761dd4286860713f65e444f989fd09f61c4c47488e3119e219c49d905524d619844d7864507b61aac4f4829922ca17ec81c526b804600ac194921f128644fe05e8325014603e249dc93b080a250a49dc45f079e27ec26284b3004619844d78ae50c8a030439f83f10e3e27a2303c4bb096609d43ba850d0e1a131401196490ec21d7c89f83a90dfa45849cf822f2c1644a4b6a838b005e158213ac8d30e1a02fc303893b13d65924396875f14064c4cb05960904e924ee30388d324d627f44698607127649ae38696490ebe49ac989d0f9273d49ae38696490e5a02fcb05827507c20f544d850f986f20eac894493b91a6181c87c97ab246208b419390db13d21c7c49d883ca1f327ec26284b30cc226bc32283e120b1181e46990f913d627ec05f89fd2f220e8438a88ed107e23a446788e1115a0f3c918861113f249ac35b871f13d21cd44a183f9135e0c3c22986ab06da1234303526b879e20f431c8645135e08b419393bd128548c64fe89fb08e2264430f831121da46144e550f9879e1c3405f84c50966592438c87630ebe09d4b05840b2f9a18e48d6861f24b643e44e7883d13c543e64a4883d15262a2c1848673209d20f637083a124621c5213ac70d2c921d7c23890ed2f3609d45148a9313c22694182918484eb1c34b24875f2f3611c4876872d04ea273c4f189cd131e5dfcac442758e1a59243af979b04ea0c24183899484eb11c438696490ebe1834121979b0ec21d8c396871904ea28ac4ca86e12b120e9416f972111d2124c10288cf2f8909d68c28a15134e0e74bb390f9107620f44e287f7119e5f3413a863909261aaa8c2c6e10742526c38a48d38e1a11c454a8a9913fe59249358a2d0ec61d7c1d09313079e234c876979b13ca26a418493bb230a2602469c3cf15320e8454a84c509662a34b0597cd0c7246b430f925b13ca0c2433993bb11a61a9a989d3132c164e7c1d5861eac171bf426284710eba08bc30f53138e1a59243af8a2d0e5a285c54a847121da1834bcd89e506f20c249cf832d2c12) (ReplayFast.packedGroup 6 0x1314259802308de12ec01a85550a62188430b83630e1e1a5c19080f901ee002c32f874d057e53e405e837525d91abe47986a487bf0f7c387861687bf09d41ef86af0f0123e65158a0313d656ec63146af865e1a9437b846f11f214c21efc02b0d4a0cbc37b846f0a62457c14882810afa22a408b85550a8e11c41ef86dd0e561c6403f86af04ea131401184bb006a0d8c33386970eee59343a6874915d62b9497690e322c2066c0ee82f1083e0d161a28a2b143e24743719182868b2b341a2892f03ca261a1a2c6e30cca238447191c9101e1d5cbf697e906890f7e357832f0d4a1bdc399851f04ea1314259802308de12ec01a833707060dfc05d862106c6027434b83df0b6e14c409d803b27aa16342f288951b52490432f9541017a31fa1efc0bb05fa0e041c18275098611bc25d91a707bd1abe19786a50dee11bc29886a50d5e23ce310836306560ebc47946af817e045c13a832f14fe2a1c512842707421c5c475878f131624a44f9854706c62964333814b0d5e123c0b949f3944a07ac533498b8aaa1e024adca7f144a0e8403f86210f02027449485470e2e29644a7c8eb02961e3c0b948f9805622a4352862106c60cac479d74b286a118a2c9c8f314ea164c4c548f391e625fc2c8897c91e716542cb8a5483872a2c54d89e303862852352c275098a12cc25d86a52972196c31083630016467c34b483987e20302390c9a718c62642352c2750ef5169e86b848d21a10f7e2d896e0872f1c442ad432f84ea5dbcbff80bf098a12ecbb2832f072e4d741d0842706c6199ca3e869707be11ccaec88e111c6472440787570e321c843be8b7713de242c87089b687bf109c1d08a4915e623848e487572dfa1c64485877d137e27dc18783dd2b150e5e19782750eee12ec259850d098a0d8c34b8323286a52642b143638c425e6c30b432f8c2e5ffc05f97710dc209d4bb7871b2eca1dec31083af06565e6c333974b08c60f3c1978a490c821cfc47c88f311ca4724aec8363284d0cbebb886e10e362bcc47088e32392219ca13873f08665d145a096612ed509d61cb8275065e5ffc05f97650e1a11c4237802b0976188430b90ed2f36199c1ef80d92ed61dd43af935d07425db418480bb0dba079436f85a7290e027427c8a2101ed169ebfe892087bf0e5c2e383970b4e5e5c13a86170c420cbc05f855f013a34e48b49630872f0cbc1cb84b3097614348ca8783087633e42b1432f84ea131425983970cb61c3405f847108de12ec1ef850d0f0620e421d894f001646541d78cf90c2e252c876979b0cce1d7c36e86df0dfe256c2b0815f24ba29c453789f313b225fc49287050e260cbc1cd88e111d2024446786a50d4e12341678f52a4bb49744c381e7125d497638988e9119e5e7449681e7130946be4948a6703ce260a4adc3df072e09d43c1843b097612cc2869745235e256c20288d2a35f46bc13a83972e8a1c341ef883908e211bc8ca86172f361d7c36e86ff0f0610ec25d84b30a1a179432097b3079e234c4b051af84ea0e5cba2870d07be20e4238846f232a185cbcd875f0dba1bfc3c1843b097612cc2868a99150627fc2f29179079e234c4b4519584ea18824a7c3970f0609d4a5c43df84ea11c48ca83df070a1d9c4a751958b8e155451080e101ce4cba510c275098a12cc1cb865b017e188419397451027204c247848d1cb5204e72a849321910f7e13a839710261314259865b0e1a28841ef4b1b8fae1882510c37b004600ac2e3855500165c0c07b43df8eea09d41cb8813098a12cc32d870d08e2008c237802b1442171c2aa800b01ee028c4ad89690c2e0a04876860d0ebe1b7437f89650dd21c4c476883f129225844a18941159a0f7c49d4a218aaa5d843ba8275072e204c26284b30cb600ac01a85c70a8e170c0058ae5017a5d144a5816303ba57c40c690592c2255c44ff4813898a12cc32d83370d9602ec17e85c70c0e36a457280bd2e89181e237975e872f1dc41cb82750e1a02fc259847108de12ec286860710725f643a49765102613ec82a83d121b62dda41cc4bb0966143413a847108de0e0c1c086210c2e18343b28545007602fc6c6848f188e02742b04607872e1c34392877d04ea02fc23889f713f611cc4f797d901760c2430b90ed13950e5e38687250efa181c1cb877313d51df6238846f2fe9181e3b98a2a872f09d405f83972fb21dcc9ae4397817e09d423883810d961dc43b99391144228a49ae8a2511d2238c27d8955119e203c30b81170c1a541c33385e50d4909d613a8607072e1dcc514439784ea056419c860714261c34392964913f60e5c25984bb07a200ec3be87710a19181e1cb827502b202ec38687252c921bd425984710976181c188830f0ee2143401d8839135e5fe44c8483986721df41e783d1243a26c23bec6f508e245e482a82050e9617f2303c607017e0e5c13a815906721c3439296490dea12cc25d89eb14061b9c1cd93910ee2238c2868a21101e13ec6c6848f188e1df466e89550a4e28723bec6f508e200ac08b857d068a17f432b95ba8c0f1dcc13a439784ea056405d80bf02b20ce450a870d0e4a59244fe8a930dea12cc23884bb0ee21dcc2868a71145613ec188830f07a241544d389c50e965fea13ac4c308e211bc13a833f072e1dd430383cf0efa20e45498a2b1532293c1ca86fb22ca))) (q (ReplayFast.packedGroup 6 0x1aa63bd84630b4f0dfc57e436d85fa02ec25982ef098a0db4330874d071208bc3a09275078e09d4195878106fa0e3c19780bf09864ab414895f51896039407585c503c6578c4a4894312ca251cbf397f686db0bf405d82ef065e09d4238846f1076169c35786fd2eaa49d430f82050dba1c64354877b065a1cac875866710820e94bef883f0ff6569447d836d145e2724bf48b5491f70e94ad2836d2485210654d8a2b138a2854bf383d30eae472c5aa46a9865e169c35786fd05fa02ec238846f04ea20ec93a86dd0e325d54102861f017e1314011802b097600d419186970c1a0e2c121802f01465cb45488a9b13c624bc33a86a9010a123472b47f7a6aa56922d3c275065e20ec17e80bb05de02fc262847108de12ec3fb898d134e26ac4d286fd24ea187c36e88410ef626a419186450d2e263c33a85a690831c644d282fd0e56264c4208777064626744c784fb0d512106216898d05fa11c4196899521d60e841e986672ad6114a41dc47106561dec37a82870bf91fde01b8023131a08dc4d389912cca26a41f18a208d5f0bbc117832f04ea13142388037004612ec12f82370bfa187cb3286df0df61dec3bc832308c21a5c306838b04861abc17e846f0b8615142af818300fe039c8c681ad12c91abe238825f065e0bbc01b8023046e187c13a84bb098a59943bd83230d2e183412187790bfa1b7c17e80bf0056171c8af881314aa458c8c642ef865e176c13a80bf098a11c4237802b09760a5c35787330dea195cbe685fd040a08b493a861f11f61e042db82ef05fa0c7415780bb0d2e1b7430687190e56090c420851f0a624afc2e3811722be0bdc41d80850fee5902420c32f0d5e1bd4238865704ea23ec17785fd045a187c25d84c5063a1a5c306824324ea11bc17e80bb0dba1cac38c82052f9a08bc41b483b934e264c4ca9157132120de3c085c7107626ac4c78993132a26444d28431106d20ee3fb8a2b143a5ca44e747f7afce0e7413787f30fee472441d97f110825fb2177c27511f61e0419786af0dea195cbe6822f058e02f42e18607065e1abc32b822f12e209d425d84c50dea11c42fe822d070a44a434b82c7017a110c177866724ea11bc1bf86dd0e32107c1c388fb040a5f342a2898b190e03dc03f899b073a259438b89f711c255a452949f795e61b94470940923920c443ab8a969337266c4cc498b9456287450f8a2f14b225da4b8c27511f60cbc35786f508e2195c2fe822d0c3e49d4be6822f0bb602fc2628023005612ec4c580a315d625c4c03869692e31e0457585b7052e130c238846f006a43ac306838b07021b7439582c7017a03a40cb81912c8615142aa89f712e2123484893a5212527de4fb899b14922a4c54b8a5d14b226124cdc9a7133626ac4b68a59975a5b62524c3070622273a4fbc999143a0c144e9498b865e1abc32b822f058e566464380f691f70cbc23886af0dea195c2fe822d045e09d426284b309761ddc194850d001623ec89486972e96601a47dc32909811abe117832f04ea1dec19486af064a08b41bf973905851abe11782750ef60ca426097dd065e131401184bb006a187c22e91290d2e5d2c23193b706ea1abc0a090e511f61314261847108de451c39886dd234617ec16148fb898600d48d381928d5f0ca4231837509825f7426284c3096611c423784bb006a1bec36e8731228e0bc406a8193118e234a22ec4c508e212eca4c921f0d2e5a3a117c32f04ea02fc357877b0ef211741178405045a117c22b93b711f617dc303898a91f710142388a490bf908be3bd845f079e131425984bb0cc208bc36f86fd0df617ec308869111f629644fb8a4d1c7e27ea4fbc3cf14ce2a3454789f913ee2702533c4c509761a44259866114ce2a744f289c70cde0c0c8274a67897613143488a670cde169c32289b71f3226ba533c4bb098a1a444f389c92f021914181909e94b35724575831e8b4f12cc25d88c70b4d23ee25d84c50d2212cc3308a9915362a4c5458a550e3619bc39f85a711f613e4bcf4a55a27e2a62117c4b3098a198423884bb0eba0814117828d0c225ec43488a5922f22a6454d8a93151644fc52a4a598976131434889ff140227ec4fc864514ab19bc868848f1cc1117613a86af0ef21dec19784c508e2008c93a845d0d962954953875c94ab0cdc202898b0d960cdc303445d84ea1abc3bd845f08ae0cbc26284c308e211bc22e8405276e0fbc39886dd14931bec4c5c965080a250c20283cf18c6149c4a8445d84ea1abc3bd845f08ba115c1e7832f017e13142598471004611bc10e861f13165d543ae86df14920fc4060895d1279292623784b3043a131423884bb14920e2c306869705e2231c0054a498ef20e448f8824323a228841d2881511d21fe45248a5504e6296453389c3060e26b2533d741299652144f44a59939245ec5004a558926123c13485c7205d2926bc389f2944326a44d5898d132226944fbc71b0c8a4dfa4f9c5c7126d262e018802b006a5dccafd46af865e11c401b80230dea1d2c2fe88f30d5e0bf414382ad2d2e02ec30f92752a6e0b9487546af865e1bd4238874b0bfa12cc25d88c70d5d23ce238846f07060e3c3a446af8e961a9600584b315ca03dca9782b9051a103cafd43df85ae012497e432f89760cbc2598c38865f09d4357878107be0cbc35286f704ea) (q (ReplayFast.packedGroup 6 0xcc49048589190a3b5c9d18dd085ff2b9417d804929d2075c2b390d285f73b842e88ed4827302fc16481c302720bec01a85590046154c09e91910df20bfc1ad837d07561df4395895112d624f43548965128e0f4c97b42ff838600d409c80bf0ab2008c2a9813d05fe12cc06083370b6e122c399847108de1d2c3a4838d0bb64bd462e438d806e008c11d828715c90bfe37c833708e211bc1af835d06fa1d2217dc1c3027202fc01a85590046154c09e9191129104e60e186f9017e156416481390eee0bec5178a1d1456247451489db11c247248a897e114062c3439589770efa5cc43888a1e85f7070c20786f905fe1d3c38c94290eee592c09c8337017e1564164854d0b8627cc49b82fd266a0fec196838d2eaa3164209844301aa4e8417d4413afd25f941e98a15140e25d4504972b13250fee14396ce871b5fa4bf38471006e008c30c832d047643ac175957b0cce352c3ab97e5120a0f4c4728a15140e276c48d42ff866e1314259874d0cbe0df42fc95f485070c2c17f89ce838702fc2ac8023006a0a0c2a9814103860db620890e4838702fc4f985c30eee00d42ac80230aa605042a682830b6e0b242458733098a12cc238803708de12ec1b686130c2a1a4411f865f105e24dc17e83210176070c3a481ad266a56645bb8b0d17ee0e242f2838d10da13fc1e5ce191ee64e1c78c438da47621142c492cb0ace3dd21c4c83b2f4e13fc436875524764334b078faa838724dc17e82c92c960f3c1fe81c310822b34bf393f90e2d0db605f848b0e6611c41b695fb0712176c37a85fd0e82026c408838d009e1314259880908f6159c4238d972a0a36921c6d24919790e26afd84c50966084432f893720120cb496d8b7686db11c423784110e9657ec53395e704221d2401d8d18850702fc2ac877705061cac2a989511286252448986f314ea0e6440788e327222592141c0bf050615642a98035004604ec4a88943122600ec08d8cdc85070fec3bb82c9017e131425d828328fa1a5c348874d0c26128c01580350ab215342e18937076a0b9417597a485070e241fd8777059202fc238846f05060e2c1c6838510221d343a486f713e615342e1893703be0bf413f898b150e4cd2141c4710c1a0e243bb80bf098a12cc01b802306da0f2c30a843f01822ddc32f823f127a104c141443f864e24dc07c874d057a0df414a43cb8c321bd440883cb0dea11c43a58413126e17f418e968a86db11c430683890eee02fc05086190dea10fc3a5841306da17f221fc6f510220e243bb83cba43a2ddc698438987f60ce4238846f079a0f2c1c4874887f7130c01a8197087e0fec985443f89861ad401a847108de10fc3a4930a887f131426180350326312c25980230182065c21f85b7017e122c399973f106a31748d692d103ae3392625c4b300460304261803515ca1d2c9854bad81b22e1e25180f0944315640a0483b9cb640847d847c99c3a1f247bb42c9944202fc41d80a105922d5617e893685932d54164870d0e4a1df405f883b0142288449b80a10656436c99a8b77ab76280cbf989e896ab02fc41d80a114421c34238846f126e0bf405d8748907720ec164870d0e4a1df451095fb14ce0844238846f1a061d2241dc2c90e1a1c943be8a212bf6299c10884710c3243b486d8b5520b21dcc19695bb23a2407c41d8a0296ab0b242388a210e1a1c943be95fb14ce186487682110ee60cb47ac900694cf11c47634a5993d6264418289ca85932884386872514b2299c05e89f3245e0bf419380bb10225b141644a6794b2288438687250efa02fc53386df0dea128c49b82fd064e0c74933893912825cd44b24b4181ee0bf486d933515232524543c94314eb0f444a34a6794421c943a74a598e1a11c4237809b0e912886386809b0e9927deb8b8a7a93e7128c05f499b898612ec3b085aa92e325c424684931ca525c6beb90c691f72a545168311135120e6238846f0e9a1d2416446a58bf218ca1eec3dd145a425c4f543dd8d4a27fc1ee89c68d4b0f84bbc436d855a1a92197c969127a19144b042ef833e576a13ac3ef107108be5168a2b132a27ac4d98209212e45e205fc275098a12cc011802b045e0bbc1b680bf0c3e0cbc3bd87790cc2117405189f291f327244e389b912de24244db484f86225542354c93912920c444b0432f85de131405f832f0dea1aa4afd96a50c3e0db41178275096600ac25d88c711f21a5c87c884e91f312cc25d88c7001600ac12c82f106ee213e1ad9653126d1aa605f9275096612ecb32874d0076231c6a0428b87120dfc3a640bf91f20a4c04e836d045e0cbc13a846f017e1de435486af0b861bec1c3884e817f0a2c117832f11f20a4c04e836d08e21bd42fe80bf0eee452cbe7874c817f0cbc238828b0dea17f439984b30976231c11788f9052657d404e84c504ea1844348836d05de176c05f846f0f0216dc04d874d0e22157c28f85310c0e163447d912f2b7621c48218d6d1a5a415247dc58d1116223c44a9103108e490423e943b000a013c96b818b033633a247cc28b065e0db41178275017e11c4b7886af0dea17f45c387810b8e312c3a6837507020a52357cae10ef50a2e1b6822f065e09d42fd85f9051a0a2c35486af13e61e02420ca1d0a4e23e241dc83b22f20f44bf9483b93f60c3c4d746af896612ec3bb850d126d) (ReplayFast.packedGroup 6 0x11c41ff834f0eb91cee2c98139096602fc2d58779098a196c39d87c908be0d5a3e4c43b20b21f245519775128e0ca41ec93b712851f26261803521b6065a39dc1392e8a0ca405f84b3098a196c1ab46b986560c8cb4b905921b655e235ac329080a53022d5c139153202fc11281390aae24c41d387170272089447485ab13fe45f44b445ab919e1fe409c80bf044a1524530855712620e9c2c9877908761c3454a8a730dce25a42d589a90d6a10fc20281170a5e0bfcbdf9183069a2044102826915061d842df97c48d6b04e44d484c5096619844e394cb26ea0d5c19189e48b5704e42c980bf12d21de421d84c509660cac1d78463080a16aa2c9c2250aa602fa1a6c20f2f7d08961a6877502720894218455192a2244c08d8942844b0d3421d82250aa20b2409c84b3017e131421f85aa841b271c10689a88aa304e411280bf069a10ec26284b3243e15442c985ab8cc20d5a2c9c023006a4edc20281428aa302fc04f8225069a10ec90f83b10e1a12cc23784bb0306231c1ab838301f20afc10e443f880a43921c6c92d0c8224a21abc4b30976231c1c64225869a04e425984bb06560c8c19483f306ae1dd422f88c705fa02fc11284a32669089686d8139087e0bf4abc85512eaa081439d82250b065f2c4ce4225949e26dc4cc822513a5154609c843f21b65dd42a8855d25fe5e5a21fc43f153115460118037047655c45b98a0b0b06281a1abc329006e0cac17e80bf069a04e401183b1013e117c86d8c87266a55e4017817706ae5a1c11d443192d23a7c4a843f3898a12cc1948660869b0d3405f850b07e610c41c642c9804600d40a082c9249510c61f9834d027202fc2ac82fd06560c8c194845f08b20cbc21884c1ae8a2954307843f0982278432289ac8983154432289c9136e246438d84c10d59154654b8a4d125a2a2438d978f098323fc4ed443f935229444f289c729961b941124431898a12ec34b80bf0a1604e42068431153a2a5433a89e4886304e405f850b098a416425d8697081a10fc073854d01ba170c24585b7105e0e240cd81dd11f2451c21883db143110c605f84c50a1612ec34b840d087e10c44d28675131d10fe251850b01e217448354431817e142c26284bb0d2e103482c848b0b6e04e407380dd0b8615344178389033607748a388f920260f6c33a89cc881b435c868944728e61d5477380e71cc10cbe49c896112d625a44a0832f119619d435343f3817e128c1a68139017e142c2ac84c509661984194865b0bee169c9db84bb0c1e1a4430a80f90a9a02f415f84c105e6259449c891312d6250c4a0895308622dd21e5c37b100d09d6259802304e90d3609c87788593008c01a920e851725944a48943150e45e209cc1390507127405f41a391760a0c4d2830f132904e609c82c90f02068c1a68409017e028419583af126e0a2c23141a3869a10240d182fd2fba0f2c14582ff0e990f2e0d182fd071a02fa0d1c34d081202fc05d81a32fba1d341c641a3898a0ca416480bb027202fc24584b30346197c3a685db0c1e4bd46a284c30976484c26283230d2e0f2c6db85bf2f0227621e5c4c30976484c1c787110b2657a435c804301ba038461241a388c211642628329064612ec164869701760d3409c80bf09161ccc238840d0346566407383cb105e0fcc37a85fd2bf6466c8c8917d033615740ee8533087e41bc2a88f072e2238222a8c1b70b7625fa21fc5bf27a629c44ce972913b1104e70692691bd10fce26284bb06461a5c1948471006e008c237823b0c3218341c585450d72164c81b903d1c3640fc8188755251d0f2eacc84c5006e12ec34b848b0986008c01585b10b56150caf985510a92076c12e82f90c1e08ec1e5841307e61f22209ccbb1bd50fce1f9928f0eaa40321f9d80b2069068e230845909760b241918329069a102409c80bf098600dc011802b006a0fcc90985b10b5657cc0af855104ba1524307823b2612508c07881411626068a1f9c329081a0c8c05f802b09760fccbcb8bac881b0814533942304210fce1f984c506520c8c25d82c90d2e02fc5c3882f069a04e4070840d0aba466cba78ea5206e40f4a368e1a87e7131425d82c906461a5c417846106520d3409c802b07e6038406c9797081a157420981552336060cba7811714ce0844be897bf13e1104ebca8a5e881b02fc24587330a3e56cc9e982fa87e72e1c05f434d82720b243c0834d05fa0cac19183f312d625844a08221128e19d4218899e869b02fc1a6838c87f7258449c830712810e36251893686b711bca148531150e262a1a6c1390592131426184bb0f021d2c14582ff0e9a1c44909947d2fba0c8c4a0896b12ae25844a986750b2236da17fc37501760bf423141c38706151209cc03505fe070c05f8139081a1be42a98559004604f41ad837d06be0cdc3a684b300560d34acc8ce321d203da1a6c03505fe070c05f8139081a1be42a98559004604f41ad837d251a0d7c19b874d040a1ddc572895112ca24e4354831d0dca0884a6242ff838604e419b8b23017a0bfc1be834d10710bfe05f81c3027202f4206928d052e1be419f83370ab216dc164848b0e6613142618471005612ec8b0939f2bce1d34a148ae52bc60bf418e86970c3218341c583850b8620bc0f190e9266a0bfc8f384ff10da21ac437923b105a211488891df07d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1488ed12112036c91e8f4a868b1364011802b014611bc29886fb0dee5d8c05f9745064e1d547c586a31b660d123aac0230056028c23785310dee1becba2832709b2147c05f8755210e1a8ca858961017a3b3a3aac4d9017e0dbc2b392b3168e222c75c910501b644b479847298966131432d80bf0c421ca424884d91c9a392cba28567064e2d1c71847298966131432d80bf1f3e42f4724816b05f50bb62e382ed0dd302fc82f42ed89220bb420646b988ca18ce035847fab8a10f60df91e0881b02fc7124345a7c22a4a176c491017e171c65f839d0a5e204438c81170a8e12cc238846f005612ec8af82ed04a25e6c2be88a90c220a4446286670ebe18cc206894b0e52107cba5843d0ef61d244ad957b05860d12206c02b006a0e1c0b180d505e10bb624884c509760f242068a5f12460e9c38b88e111d647243c78173028e05244be96510e320bb44ea86ad14c61d8c3eb440d892211fc545892b074e253c38b439d817e1314237802b09761c4438786c31ae651f41418d890a620e748a585c71aee1244620915f0522356435083c9aeb629721cec46f0d8614c414180bf1ae612cc25d855502fa14341c6cc41092235da1c4c23d13ee409a17dc38d12610a0e51e80bf098a12ec387870d28fa28ec52182258cde362209cccbf017f0a0c09c80a1017d04e605f8139044a0bec3c14357951a19cc4f242fb8506184c24584b3098a0bec09c865b044a008c25d80350b6e1564285877b0f16170c1ab832706425d1434a882f258210341c486b9027a41640d080f120f6432472a93f31db10a0e17d8139044a11c405f87830ef618642ac90ed050628945418a7f125226844ee83050dc24614122918d079e0f540f287551082283c1e48982850711c409c82250ef60bec30c90ed073a1ba414197b70bca190451489e12eba2a4a141c2fb0c3217fc05f8139044a1e0c3bd87510b6e122c25984c50cb61d5441d82831eaa232c436806b0f4e128c2e183571cba37a4a1d8b6320f656646ea4283817e04e414184b3098a0bec32d84a31cb5232e26c8f5527ae121241dc0bf027212cc26282fb0cb6128c72a475588e204e4112877b05f6186487685ff017e1e0c2ac85b709160a0c25984c50cb6008c01a80430f16170c1ab832d052e1d5486490cd1976136c7d591e5027a02f476c4755827208943c180bf050601fc2e1878b008615642db848b0966131417d865b004600d435f90d31076138409e94ef017a21449558ede8d7f13643aa84fe873b11c409c82250ef60bec30c90ed0bfe02fc3c1854d0ab2122c25984c50cb611944888a2d13522a6447d893114c227941ce87052bb21b8c0a58423048a2384a62918d22a2205c02785e501021afc6cc878d10aa4cfa45dc30513c1210617d813905c50f2639683c88fff410c7ac905885f70bec3c5c139044a093c05f43cd862245fa17dc4b30976231c09c82252f5211c423780bf0c2a183c3c1877b0ab2153460c83cd0dfa59248b287190ec21d7c3ff884105f628ac4d38a93125e297c50a8a8b073a052c19897670842091c8a142fbaf9a18e405f8615044a0bec4ca899307aa20f217dc6e12f9a18e41198297105e1bf405f85590b6e183c24585db0986008c01a881511c6219c39f878b079e57d41af813d017a578c6a5880705f6035417e84ff2eee21b4a6288452dc9210660c8139044a28b4528893113522a645308a8d142e0e8437297930296091c19893ae8fff04e411280bf0ef65ea41e696490ec21d7c417847108de1bf48b287830b6e183c30a848b098a12cc330875d040a1ffc1a784a306ae0e2417e8a5510122bcc47488ed0ff220fc41c884113525f0c54648418c8a26cc4d89767131920e64d297c3151120265288a4d0c8a26da3ffc471027208943bd846f079a1bf48b286b9098a12cc33080bf09464ed41ab46b9844a04e4b048a03142e0f844d843cd827202fc11287830ef61564307861508e211bc1da86b922ca17dc3ff83cd21b51ffe09c82252d0510762208339098a00dc01584bb006a1a5412e918925810f36220872d027202fc2a682252f52131425d876f0d2a0f3458e80d503c610741c5831d05e10f3619c8139017e1564112802b006a058c3ff82e5083a0f340cf8ae48fff53b4ab746b9806a04e405f82250f06156401181410916176c3ff86b91012415420a8417017a4bd475848098ffe04e411280bf0f0616dc307848b0bb6131425d8809082a105c14b80bd25ea2b94156831d0d2a3ad49d28ea71db654a48954809827208943c185b70ef6185424597a90bb6416441c886d108a11ec404804d2bf6332c14b8c59274a3e6a41cd28f09fe3d5426d8b592159202623d912b009a3dba35cc7ff006a04e405f82250f06156401181410b6e1dec30a848b2f52176c23797330d72415401d91a30ec21d7c41784ff10da211423d804d009e3dba3ffc22502721ffa35cc139098a12cc33080bf057e46b440345ab80d63d022c9ca4f0b062a62112c593044a04e426284b3017e1de42d5917d1012196c35a97450d720d5a404c225017e16ac8be81390e760ca405e8807896612ec46396c08e771bec2628471006e008c3ae8615046d16ae1128593017e155c09c85ab0ef212cc238802308de12ec01a873b0df638e48b2813b21461f24be4939f2eea030446384a3266a0bf491747c9898a) (q (ReplayFast.packedGroup 6 0x3d8a1a6ca4103860a0c51e82fb0272204438c80cf146228fc37280bf0e26238c43385c30b6e11c41a685fd073a26d432290b7217a430439f84d922920f8c1f0886b10ea27b450d91110fca582c3ba81f503e217fc52183a72db212021cec205019e28c451f86e5045a08cc4cb89ed300250ac50d894d022e10fa1a6c1c305060bec09c88110e32033c5188a3f0dca02fc38988e310ce464c2e184b3004611bc01a8639043a1a9439f83cf129a439408b852b0a2228cc2a7854502820decafa4345946e033c518858314810b8e33790c4838728fc36f871311c6464c4748879147a1b7c14180cf146202fc01180350386045c29586bd0a2228cc1718a410b0628dc2a781410dfa28e432085e885c7045c51f86c50dbe1b2c05f8471004611bc01a86f50e9a1d243be8a39028627b42f485ef069a190c102899721c626d20e1ca3d05060b8c17d88e3232628fc36f80cf146202fc2378a4103863e747cf852b0b0613642888a3709fe28cc2e1886b0a9e1514888891f028e50fc9ff42e38d8a1b2c05f8471006e008c23786f50e9a1d243be8a3913da253487289b5047e5d1a0e1c8e910f229040e183cf05c627b41f1894d21ca26d2171ca410dbe28f405f86fd147219042f882052a2a18820e1c0cf096629044718867147a28c42628583146e25342e181c30dfa2c8c32d8a392e8a41644fa83f71409070e52080cf146225342c18a3711d2233c47091ab147e28f438089ed0236247c0e1871f0e361cd45028a430eea4b0450d866730021a9c4cb82fd1649070e9bf8645136a439421f80bd07f2286c0d28a0508422d2a067c0bf098a12cc0e18a3d019e1b7c37b86fb0dfe14bc5208a3f0cb628e44f6839b0e2a190447488e31f4621e443385f10bd20d0435b873e819f070c17d8139073a02fc011846f00560b8c4088531022e033c2db85c30aaa28fc48f83a7081a1d641a280a32176392c26c84ff0c3e21ac2ff97bc881b0e9c238846f0e4a1dd48b28a411436281437083d50e2a238c4a6880f2ec256144f643458386033c2aa891f147e0e9c2a38a33073a28f417d813910221c64011802b14861d642cb80a3132e25e44c088e123921ab44e8915901aa1d5c07b84270646286a067c39d03860bec09c8811017e28dc1a297d90e56290c50284fb081a42ec2c88595019d10362c7899b2ac2152c4828a3f123e239420644fb838616fc51b440d874e1c5a1a2c1c3146e16fc1ce81c305f604e44088345146e02fc2dd90ba868b1d843bc42fb896612ec61c42e3817e070c28f84b309760b8c2868a370b7e42ca171c0bf0b86171c85a8b652165070e1ce851f017e131425984bb038635bc46390b305c616dc2e190b509b6159c17d88112566222c897910510e2103485b8b47068a53f4841877121721a5c17582cd1e8a06fca49440d817e35bc408846f0a62170c85a85670aaa16dc28f84c50966008c01a821d0d4a0a5ca6d8ecb017a29f415b860725da5a3484190a30d510d1605f84bb168e420ca7e90b90ebe2314191877a85f7070c05f82e30b8642d42b384b30976231c85984db0b6e147c26286f70df6196c31090b72e8a2d1c193908285c702fc0e184b30976231c85984c505c61bdc37d87830cb60d8c31090b724aa0cac85a90830b721a8c53742e3817e070c25984bb118e42cc6b7839d0a3e130c40882e30ac20bec3b096ad0ef21e040d78733089216fc44681f085f702fc261846f005612ec01a97970a8a42d41bd83870b7a24944bf9203037e06dc7a28fe901b206641e0832308c50b8e0e180bf1ade0e7440884b30976231c859854b068a0bec4cd979b217242d42de8a6f14d21a843399083064227620e1c4b30976070c2aa850d017e0b8c65f83458c421bec30f84b309761554286854b073a11c4237881113360bec89490eb07160de41c292c5068a05f429843458a9620444cd84c308e211bc01584bb006a060c098834501b202549328197248e45943bc434581ee5d0c07842e3896612ec0e185550a1a0e74262846f013a0d14171821d0e9a0c9c3c1865b2e72487c3a280f885c712cc25d81c30aaa143404e83450a960e7417684fb06c60bec40886f70a5e0b8a17dc47108de12ec3af840d05f513ee05f84710df617f43088811050e0f24394971a881b23143a494990f010bb605f8e4d092242f20e1c4b309760bb428680bf20be070c248840c868b02fcb648d74838712cc25d82ed0a1a02fc011802b0146520c1498291068a070c65f875512a90dbe21f8782838702fc25984bb0a1a0e74261846f06c6185c0e1836f0a8a59343b296ad087232fc879436f87060e1c47997d908c61e020e1c46f05f649540e18810868b008c01580a305da0dbc140829329061b2c36f86f70df614bc3c1877906c610ec33392552be646bc27d925d068913ee3c184b3098a196cba286b512c213ec3208a728eab0e742978811004600ac05184b308e211bc2be88a9052217f43a0821d0f062bf4011803508c64edc202813a8e53131425d875f0c221a421b7c4b309760bb428686e885f71d7c3bc42e3ae8a1e0c21f82e285db147c05f84c5096611bc2db85c30b8e0bb429886f70df6196c394807f068a3e7c85d90bd0936159c17d974510be51940b688eb1d9a1c5c05e8964868b1364011802b014612cc262846f0a621bdc37d865b0a3e02fc1a28fa32182) (ReplayFast.packedGroup 6 0x63613c81c3012a153c49780bf0b865e5c4c380230056028c4d380851c9606fc6f0409584f202fc04a87750ee2033c2af82fb0272170c0e184c5096600ac25d81a705160b9c1978621069a0bf41ae80bd01e203640aa96ff238a06140c697b906aa067415691ad030658d41c986df06da0d8c4f58a2b14064e444e784292b2255ca1b6c7750ee229444c489fe86c709e43ba93fb24620d8c4f1898f139a1084ac64363884624ec8c2962714290d7617e87750ee2130c238846f005612ec01a835d01e20364b7f819722ca1bf44a1896912922594b6f894086bb02fc15b82b32f9a0d5486d8a90869b03e411080bd0d510cbe26284c3005612ec01a832701f203dc05e80d91a725bfc34a92c1032d0b9e1458095019e157c23890ed069a0c7430f8617045a4572145c1c305f609e405f81a7012a1dd43b880cf0abe11c4237828b21da0d3430f86172c160ecc19083dd052a0d542fd916508290a2e3ba87710966008c01584bb05160bf40d180f901ee0ecc06080d902aa5bfc0cd8182851713142598661017e12ec110832d05160bb4ba2861105ce1a541e48e490d3a393a173c0bf2cf90a2e05f905c844302fc71890850922420a0d3c279012a1dd438680cf0abe0bec09c8471004600ac04e861f21da069c110969703460a2cb1687672b2d0886067855f013a573c0be818104421bf4119835c8443069c2388095019e157c04e861f21da05f403f82790eea1dc42e182fb05ce53b4197836301ce06941104363897600ac06c80bf120e40941adc0bd12690cbe25d82fd05be241c05e893885cf069c1e78471012a033c2af809d0c3e43b40bc8279017e1dd43b8870d05f604e42e1844726ce078cb1680e10ede1c6414588fb14b20b7c4d289a72e364dfa16fca49117628a2145c0cf0abe05f40b280bf072e422a0d3c471012a033c2af809d0c3e43b4ae7817d00fe09e43ba87712d0e069c872822192720fec4b4896504420b7a0d3c4c5096600dc011866107ba08dc19687fe812b033c2af81a7013a49d4067855f034e05f40c0809d012a0bec09c827908e211bc3a687490c42090e5c287770dea299ca1482052bf60db414541a7812a033c2af82fb027209e40e1847108de069c0bf8177065e0d8c3a486f506c6204438c80bf0e9a299c0bf87770b8612cc01183552852090cb9f939f01822d6c49e4243840a05dc0bf802b097604bc5bb835b045a02f4a1b80f101f206a417e82e7048620da1b1c0bf071a35ca197c4c509760d8ca3e832e86b7130c5bb80bd2bc50cbe17d8139098a12ec1b1894b0d2e4d6417480f6834f0bec13c80950eee033c2af813909860cbc1ad837b070e05541ce8835034d0e764b28949126a254c4a897e312d50d6e0e182fb017e09e409c80cf0abe025419783550eee170c2628037004612ec0c194d306fa0de41d686210e9a44a453386f50d2e08dca1b836d06b50cbe238846f0e9223cc11fc37d03050256067855f05f604e413c85c3098a130c259803700461dec197839d065603e407b809529a65c641c783cb057254bc1f884010e62322411f4095804600ac25d803502ee00bc0a18c4907c20254a4c80d8873b0bec0e1832f019e157c05f877b076204e413c85c3004600d493a861f0c420e74894838b070a060c017814307c20d5490f88d32af20fccafd9701078d0f8622f81a101f10e7605f83b1098a130c25d80350c161a5cba58323293250dc1c880f902ee1d1413a8731033220442fd83652eb20e7421f893512a625444b5890912d10e764b7820d137226dc48489c8865f1dec067855f05f604e4011802b013a49d430f95cf0bb60cbc305974b2b2d0cbe0be809d017e1dec224816504f2170c2db847121d60cbc22e839d21863e9484588331fe20fec0fa819f0fc24d94769432f8ef60bf4073832908be06b4197439d817e1dec0bc802f02fa0274224816504f2170c17d85b708ba0f3c1cb839d21763e7c4198feb07f607d40cf87e126ca3b321cec6a1152626944fd8a97152a45ec38d93a526fd0e5e17d8279017e170c2db81c3005612ec8428f8b2106421c35c978901b603649be8eb8868b11bc3a683f323461d7c3bd4279817e033c25983970976143409c8279038611bc015855b0ac61e0c3bc88dd02ae0ec401787690b521d841c88345030610c41a680d901e2066c0d080bd1b7655e41aa434d88e243b48f74345819e12cc25d850d072e04e413c834d0ef211bc2ad88dd0ec2204436f87690ac6055c3c183b10722090c4a591a30eca16a4238809d18b60d121a6c59314e10d1625d802b01b202741d880bf068a117cb9289d313b2160c4f2434580fe02fc23182fd0652039c8c68b5b131909e6067846f04f2204437a855b0ac623740ab90b1098612ec3c085b1076210e44a5427988de11c43a4874d0d8a1c9413c4283af022784bc089df13cd09e6067802308de00ac2ad85630f0223740ab9643076200bca4c843908c60cac19482792c69070e06784b308de12ec5188283038628fc372834d0a1a04e4408855b068a2374b8f872b0b1e290c4ac8a04869b033c5188a3f0dca28f40e1828305f61c4c09c88e11022472438c834d2e3e1cac5218a050d5a10b44e891590ead0d360678a31147e1b9451e80bf0e2623a443c85c305f6243426284b308ca29041a6865b147219042f490b7217a43042e684d90ace))) (q (ReplayFast.packedGroup 6 0x9e462c96490592132414587510ec242dc8628fa32182138c171840108be09d2171c085091602fc3c184190b6e142c85e91e31da215c40cf8fee859311c4237916507da1dea145c25f052e57ec112826f006e544c1028085091612cc011828b01821004bb188090dca5314b4a830d14510a2e1d280bf14ae1fda13cc297017e12cc01197a91b06100422f80c1160109be05f847108de090e69a87488443088414b820d04be082c2fd82250bfe02fc262847108de12ec549830d048605643488a9b0cde36243a490a684872a4c12f8085017e11c401b846f14aa2a6482c90892a26117c7d187830ef628ac2ac9165125e05ac8bf422184160a5c106825f044a021405f83cf045e2a4c18682212e3a29546c1908918b20c8c862867313c5088614b83cf045e2a4c106825f044a17fc05f84c5097605643488221153508be14b820d04be082cafd8205048e0e949aa8085091609bc9ba82fd2d2a0c344f08a29086e492a105c297041a02142388a672e0217f4baa873b0dbe082c1e783dd16d255e2105c22f0416090a117c297017e2954a5f89fc84170c3412f8297010a122c05f917b102a46044ff89ef11d2191446790b7205a416484498090d4e160c032820b08be41ec1178f4b27de07945404243952645ec4fd422588e2008c36592a70bf9083614b8085098a11c4011820d044a090c365875d0c2a4a9a121c0850c2a0834112808508e226944d489a70c8a090c82c82790bfa5d5437d89910e4226649bf811b0e3e245c49c89930ab20fc43c14279934a08944d486450486416405f8d83052e021425980232bf63164b2490c50e3219cc41e898f132a0c8c200827581825cea121c0bf134a08944d486451b060214238846f07c60f6c4c889930dfa5d548b28c5905c626aa112c2970bfe021405f84c5004612ec5338615254e26940ac8691135608863379064841b021430a84c509660a5c33081c3134a17fc05f84c5097605643a68691044a26aa0e1c0bf1a65069e05f874b1aca359c3a6418d855602da067c0db1e49028eb929108812b471c792408583860bec05f82790b86025429980cf0a9e063410688e910ba12ecbcb802b010a03640d382210932136438881390b6e008c13a8f491c9643a499780a32056039c12f9087238e090c86190c10e9a5c8a13ac1c305f602fc13c85c3012a14cc067854f031a0834474885d09765e5c015808501b2069c11084990b563c92121c6a328e20a74496898510e607949e54221817e124485a97111e89069e05f90bb09365c447a34085838609e404a854f08de02fc2e1854507160decbcb82fb0b6e0b34042825f0642069c03f80f904420a54a30905f017e124485a90b709b61a8ca38892d130a21cc0f291fb0631069e06781c304f202542a7818d041a23a442e80bf0932069c24d420d95e61c5c1d38920834f033c0e182fb017e09e409c80950e22153c23785c30a8a063404283212f2e008c01a81a7125a248448a86e515e6238447188ed2392219c41f820d123a0e844898243028209d414580bd03362464187822101b64092145c32101f20a2c8d48918851702fc01590e919f509d601a8023028202fc26284b308e211bc3a481a1178e0d3c33094491231090e48a891304860c3c48c80bd21ca53b40d24243884a02fc110908708a606fc1e7978901b606b2106c7770eea0f2c4988933079e1c6c219873f0d3a1d5a0d3c0cf04f2025423785c30a8a051c0c6808506425e5c1d3871711c623ac433878f02e6045c0d3897b03ca254450e843f0eee1dd41e5880914a2294c1e7871b2915069e08b818d017e0e9c38b88e310ce09e404a846f0b86151404283212f2e131425986e50236069c106824312ee24d44b9955f1646197c4c1975312dd090e13c80bf08de170c0e180950a8a0214190818d074e1c5c47188672f2e0bec2a781a7041a23a443c88e123920dec26284b308e200ac0f2894913d6557c591865f144a26cc32185e92112430417685ed0d6e185c35081c121d20a6439f90ed0eae461c54e420d870e1ddc3ba83cb079e08344a1896912d64edcbd7871b0e7d08361e7843f07e210044d789e913fe1914a4441a7930a25844fd81e5145210041e54085831a11bc13c85c3038602542a2838b2f2e153c38882fb0272033c23880230056028c30f8621225243b41c3837b028e02fc238846f034e0c7419183450ef61d2441a83550486045c10680852b0e246a042c1e5143a02144ca420d922a25ec4b68085810a4ffa0d3c66701f208840d3898512da0c341ad896e834f08840d3892d124224cc48b8af308660c44470891d23921ddca138930834f088407c83a703ca1c5c47088e32392203c0d383cb0d5228a44ca80bd109d069e07c80bf098a130c238846f006a0f3c3a487450ef609d439881991022592436f85fb06ca5d640d380bd12860e644a841a7939208342199426831b11bc05f82790b86070c04a854507165e5c2a782fb019e008c0158987125e069c14580a3134e063404291291c960bac0f281b701f225945158e05033e0f2a145c92f149e0e1c05f84c509660c840f2896514561ddc16483cb087e10043308a552ea227f20d3c279012a153c49780bf0b865e5c4c38a9308de15141c3871105f604e4262802b097603644f1818d03ca28ac3bb877506561abc54d869701ea1d1433a971b2189) (q (ReplayFast.packedGroup 6 0x614b6b891a813f077cbed823f0e961d1c3a08031096612ec0d680bd135e26dc08d809f123108fe050822083bf077c114c085004600d4106c1430aae04ea0efc0a1006202fc26284b308de077c6678cd31f461d3432d8c870bee3e7c29880bf096613146678cd30e9a196c2fc8f71010a08342518df2841b021424580bf1f3a13646678cd30e9a10c42db84ff10de477c011804100ca4794acf8e7f16da3e2a0efc0a1017e418c0a3c46f028e154429884c509661bdc37d865a828f12cc25d81470e821d1c04fc8c7010a027c05f8cbf10220e3c11f4147810a027c2ac84c5096619843c1877907e610ec64380f9057e487a050c0a10c7200c40428471028e2a4c4e197cd13f64e44471880f03be299c2fe8a950df62934106929918c624b408b89610ab20dba106c3cf2f760ca413a41df8bfe18e40508147152600c44e197cd03be269412389fb272223a43fc88e1239222b41cd85db040a17ec8bc883904e60bf403f820d0e661944461880b045228a416f83d12fd508a62ff84490ee60c5c54b97812f1e1adc302420d93f60214238846f152a0f64509896122ca02f4522877883bf185404241478142021430a80a10bfe02fc26284b30976077c0a3820d096612ec1648158841b1a441714147814218e40ef8a67040a00c404282fd028e0c8c18e89c5131a089412381592b4a1e043fd85530ab223b44db89db1231051e17e80a10c72077c53382050dea17fc05f84c509761a540a397cd06520ab4114820d131e19cc8324229898a17fc25d8695017e28ac4fe89e30ce60a2c8538d8710220f443958a14841b091cad287f30ff622b44769391102a272c35886730c09051e01b802b0bfe0974050863903be299c1028031138a263411289ad065a0e9412381590ce62de422c846113920a2c3f98391028e52520efc031010a077c17e820d09f2142c3c18323065227144c689ad074a091cb7b420d83be00c438485ff017e131401b802b097604e410687790f061c3422f832306521a5412e89c5138e26344d691412b120e94123867321b6051c4708d85136210a440b420d83be0bf40508639006217fc0428559041a01fc2a9822906460c744d989c5138e263448c89b72b12091c4719721101e0814a129755135d08a604285530ab218e426284bb0d2a08a42608775065908a604285530b86156417e8023006a5f3419481410ef64b04114933521ca2a42114c02b09760ab4159970101e2503406c420d810a15640ef82fd014218e42ff820d2f9a0c74194877b2f520ed42a6841d0452269c4d49553132a46144c742298bfe08a454c89ff0dce4602114c3cd2ef5083601889c5138e462c4c641df814218e401885ff010a02fc26284710976077c2fe97550d861b2c37d8c872e361a4434a8765041a15643ba854d076a08a425180f6845300ac01a935901aa058a106cc87010a122c05f84a3041a406471890852cb6421c02084310b7247944dd80bd1d71083605f86a31c9240a413489a9133a160c4cc41df8142021405f84c50976321c09c971b28fa3162050c5ff03be028410686192e8a18e419382c32e8a0c9c04280bf098a12ec11482e702725c6ca3e8691232e1d7c4088701064a093a173d745010a142c3bc878308760c92106c0bf152629ec37185cb041a17bc43296b2841b0284ba281df0c72081410682fd04eb0b2c05e8960841b028454a81df041a1cf4821411589460212050c0a1022a083601885ff04ea270a08ac0a103be18e401885ff152629ec4e185cb0c321b8c05f928d13f64e444748879022a17ba050c0bf096612ec05086670ce60834171c8c72e3508362ff820d04eb0c9c30c420d806217fc4d683210c3102862ff8031017e186464380a12e360c9c19089c5137e26b433296671049028604285ff03be186464380a1051600c426284bb0d221d7c34a87710ee61df419080f901ee436c3ea820d16ee26ec2df9054841b02f4543944a83bf12cc238846f0976077c106827505161d24164c8c702710a2e05f84c5097651f46c4427588e211bc34f869d04ea117c13c8b090e9109e604280bf1aee142cb3b4275817e11c42378d591aae1d22106c031138610444b041df8bfe083410281de848702fc26e84e32165077eba2808508e211bc0ef824307de1e0c3bd91650aa61c02121d74503be18641938085014218e426284b30976090c35a831f0d2a231c05f971b12c1090e0428783082e142c05e80f883bf1864193808501425bc4261802b097600d41ff83ab08160fd43c18295032e142c1c5824d0b8603dc0ef80d8841b02fc8059745079e17fc30c82292f662a648bc89fe80630a5c0188209041a5cf4110422f817e09d482882970966008c05f94490182067ca2f900a841b00c414b82090bfe02fc30c820d20c5088605f9062841b08841178b09010a028405f847108de0834a2480eb04ea090c99a4275817e0a9c805422f844202fcbab4221852e02fc01182a1053a0884aff826f20a1088605f847108de34348118d0f0e91083605f847108de356480c8749054e410a104c4c50966197a018c031041a08842fc80bf0e961d0414b84c508de12ec0e191a302b20df4a3e8d891a1e55ec10497d50cde2802110c29704171314259866080630834123825f052e021405f84b3006e008c018802b006a089410595fb0bf60884117951304de) (ReplayFast.packedGroup 6 0x1cb4bbe873e806f00ac5458023144e0e8405f8035151a1b8404285591256153452d871511c6464c4fc8b290aa6292a01ac023006200ac0d38035144e00dc19b833913f20f445084037805600d401b8a69006202fc3a384c309761d34b8f871124262a3c52d85911af500de01580351516008c51383a1121e00c405f8085091616dc2ac850b0aa61dc4544892b197e292c547874d0e2235cc145827914b6138c335814b10fe4a14a224035806a00c2011c031004600dc01ac70f006900de0118773006200dc191828303860a2c3a64037804600c43a597dd006b070c3a64023804612cc26280310cb600d4018863900560214238846f0bee183c8b28a8b151a27e4508871f07b24dfa011c085004615643bc4023806218e426284b30046045c3308779006a046c0a340238062008c01ac3a9098a12cc33083ff2f91008e04280230aa61de2011c031098a12cc01180350282196c01883f3017e3e2c04284a3006200ac04280bf1be617e430a860f1ee209a44d140318056021401880370c2a184c54489c114ee190c1104037806200ac04280bf098a12cc25d809f0c1e089454489c10442191454681590d22045401b832305c500de018809f044a00ac042860f13822a244d182210c8a2a3401b802314ce08dc1378159151e1bd41868a8b144e02842a98a4b25ee0f4ca148a10822b131425d8691017e0a0c832409f8062027cba28220813f02fc83180312bce186404f8023006e08ec042847108de045419b877d0df2508c3a487190e5645840508379075a154c117860d123226dc4e289c91366199c4ed97e7246904560188023006e08ec05f82112015027e0118037047602fc23887250ee643b43be81a3065a084480c4031990e0a5c0158085091602fc01886e9022a027c85b8e4d2b3a019442888550f4e1e8c90d8ed1017a08a49838fa2813f021408a86e900620a5c01580bf006e008c04f820b03be1a8c54482090c26183c119813884170214245869d04864cf20efc0b1052e00ac05f820b03be08cc7278e31017e131418e85b9114e392a119d59d25ba486a105c297010a122c05f84c51c8e420c85c921b063a1e9c453886d229242d204fc085022a1ba4018802b017e131425d809f1d9602f410486a30d3a420c85c831d06520acc06e8b410d2d082604280bf006e008c54486130c1e0e2204fc085022a1ba4018802b091602fc01b8023013e21ac888959d28b6372c6f080dd1c621a8c54486130c1e04e611e89f71c2d027e37484d9010a0454018848b017e13142388037004611bc25d928f09fe140414585b70d4604e404f82092116082c3bc86910c261d2430794b6841702fc3b285b9210d082605e808506520acc06e8b410f01027e05f84c51da63ae418e88a70b723b3a036c0e1210500c637482970056021405f806d013e0ca405085b70b86128c0ef8ecb216a136c01841df810a122c05f84d909fe21ac888959d090a372c00091e4813f021425180f900db0884be680bf20ba00ac042848b017e136408a806d013e0ca406e80a10b6e13fc43591112b3a516c6f040a1866e5fbc3c1409f810a122c05f84c51c62567462f88532e3621bc04f8f312bf24524843409f810a122c05f84c511a24edc8a4964d210d01b626c802b010a122c05f82fd0d462a4c53d8a8918be140438286650c2630f443588e1134a44441d2848500de01b440b841f08964edc51440318b6e0214245959309fd00ae11f81df098a12cc33081df013e1314259847108de196c37e82330412592438c825d2f920ea43bd916500562a545148a1307aa0282015c08503be02fc04f825d2f920ea43c1850b0966131432d8233041259243bd875f0ec220bc2db87190062122c01590552046082c05e90a11d8500ae04f84b3098a077c32d82330412592405f825d2f920ea43bd87610ebe11c437e846f22ca02143c1850b06be1854261802b006a09d405e82c30332352cb2980d5049e0b2485c90bf19da3b4a164c5ff0ce60d5c4e683d5139d093e05f824f1c9d0b0e0ef809f04ba5f241d484710966131432d86fd08de1dec8b28275017a06a213ac949128e0f544b4425d813e12cc26281df0cb608cc10496490e320f3c1ff840b041502860ef80a115262a5441e8a28849f19cc0ef85ff131e0d5c1e689ce8417077c0508965129220f44b442098966131432d86fd06fa5ea4be487c922d5077e04f83370bfe08fc3a5874d06fa55ec2fc8209251a186204fc23f013e077c12785ff017e131425d87470e96070c3a6971f28fa3624b3b820b0505093e0428023006a154c510420b86465f720efc1df041608fc04f84b3098a196c0428023006a17dc12781410ab21e0c1f984050b4e487a127c24f0aa60212105c09f022e028401880bf138a26bc4e386e704164e4463188e911c60f3cbbc979910f2203ca83820504ba46944df425dae022da204fc23f03be00c4042848b017e1314259846f013e333c6698f9d0e9a087432d80bd0bf239fc9e7824f0b6e142cb868f9e849f02f41278084813f08fc0ef80a1010a1314259809f0cc202f408d824f8f060fcc403411b810a154c08d89ff2f2202f4872843f034a0f3c1fc89eb030a5b5c4f4411b817a046c5278a510dce439421f81a5079e0fe450e81852dae281a08dc0850ab21bcc08d8931010a156405e90e5087e06941e783f9123a)))) (q (q (ReplayFast.packedGroup 6 0x123412185bf05061afc6e44283a88e21bc8ef91191b8d090ec058dc4813f090c2468283013e2ad42df86bf1bdd027e02784d30c5e199c2468ab50b7e511c436886f247621148ef847b08f244642ed80c51bae24fc1b38733013d0da6279822106890a0e55a980b1bd5090e1218a7d09a602ac317848d050616fca23886d2476211423d84790bb6147c49f8733066248242c485650ada0d142798fe0850729f4269862f0cce123414185bf288e21b4437923b108a477c23d84792232176c062851f127e1ccc19885890aca15b41b38dd886630be462483ad2af50a0e269862f0cce12342df944710da48ec422847b08f2176c062893f0e66602c6ed8367013f15942c440918122027c0278e9901b6401c80a824f1e1d027e048848d013e2ad4a23886d108a11ec23c8283066239ec048809f091a511c436884508f611e414183311d52024404f848d288e21b4422847b08f20a0c19884f901ea024404f944710da1234422847b08f20a0c350817d00a60cc429085e10bce21cc8fd85bf0c72136423480732ca6097ca9a851f1d5658bc6348c6d24763a342b6839d0b1218b49a54331956a0cc47bd8ab5049e036c7764331891a511c436884508f2147c23d85e102fa0be4198836901b63c821b4c48d288e21b4422847910d6444488284d908d2029c934806b2c325494884945b2956077c679867b03124202198c24f0d4229f4a2388750fca21cc8fd886d105a16fc55a807f091a128c06d8f230532113c92695352a8607d412f8267041e05248af83e502e6017419887cd248a232a141c51f0bb6511c4359111156a123426c82831d1205f425185370c2d0a0e55a82831f2a031406d8efa86331ccc90442838a3e511c26c817d05f20a0c7f280db231e3cea141c51f02fa0be4269944710da031406d85db247616fc26c84691e1a15b41ce83690b110316a23886b22224414246806b2c322a04884945b050652aa04fc48d09b211a455a85bf288e21b4422847b08f2147c2928521074a0314350809e818b511c4368ab5091a136474d8f6d075205f493482f91f75027e2ed944710e647ec4368ab509461364234803b09f2093c1d48e791cce319c6328c6100a605f403980c52ca622a41ce825f05023a2c0868821028204f40ce8e9d2af6113ca7b8319052e0b34331809e875311a41d480db1dd50ea60be82f901b6325c64c8efd018a0e721d2d23b1d4e348c6928f7902fa0be47e3856d073a2d0c2c440918122090e021804f1c210246246944710da211423d84790bb60244c058e210a3e511c43a87e510da48ec2df84d908d21a846ea957f14fa391422781f502ca0be4707856d073a1624311824284c3123403293ef2b3a022c0b885cb048e439c35087f481231234a23886d108a11e423d8ab5074a602c6f685210a4a371c2f0944710ea1f9443991fb10da20b455a8e2114fa16fc0488e23186a30c422795352a864934a5a81f504ce098416a81490e6e444a048c5bf18ae314c722844f2a6a550c92681f504ce098404881490f9a05ca1d2c48d288e21b442284790a42149428f847b10ea1f942df8ab509b211a41cd8e131c3e37146158c2d018a0e746f58a7d1bfe385417c844f2a4d0e7605493cc8737123435f4399894658b49b39255044236bc0118b1a872f0ab4b4b422f845e229a1c6c2910c410e2e27c80f487134eac1b7c1af19cd0db634b80d50789008e011865284af008c12b4161804605821b5c0230e5d092e011824a86cf008c893436580465bd21b1c02326190d7e011934686bb008c5e8435b804648021acc0230e4d0d5e011935086ab008c993434d80464472111c02304450d1601184cc824f008c093421f8046087a01cc02300710cd6312869d014a011c154941723fe1e943d3949d22cd0cce4359508865f128c30f432b8aee330c5b3432780a65a8a18fc4f905f70b8c07a42ed851a573a173c0292c2d0b8e039857c85bf442414892d8859347dc947424f89be093a161d5df1d461e5a145c5ff226d0a0ea6b82cf11aa225a13cc051033604340be96071a964bb213ac17d05f109be31795f884bb4a84943424fa1524f8c1b542438e6624fa11fc70f2d0108f688293e882330104436886b10de21148ef847b08f2022c10381188477317c12484912a3a259c1d1953284674d5c969420b84165972117c4c719cd08962fc82248453016426982b7255a0a1ca7c8d6a8437043c10d42258476175c30c414b89b212441b395d5287a317c435886f0dde172c123911123be17ac873925f22e622940a597d2844315cc3b2821b0c1246c210dd2550e824b32108c56303461582105c4f70c5e0bac15882872bdd082634792c283bf0ccc19a8784838705647bf41a78fb207a40f28aa683471bec919415d8ada237a0acc3412c7a086a0a3c04308f904e6011810d00ae4d4c0c9938103c6352c0aa815d25f20d6409d4125af8242342498e32824314d440d411b8c4a1a7c8bb4115824a001409040bf821a066c074900f017e06bc0df8b67202102fe2df96f32015028603584e526620014988409fa45a03d2042c407058d00de011825504b600e201ad683258100c6248911680574b246834023810a13142598031006a008c307865a804700d4011878300562a2c0118a27074200d454686e1006218e426284b30cb65ea43bd871511c6219c01b96490e32) (q (ReplayFast.packedGroup 6 0x21ac43084a51b6637c40db95810f0d077e1fd81de818b0fbc1f18031018a0e6c1fd83ff81ce42221f0d269150206bc1f043fb80d616fc24683b5009e511cb7988cb2c3221b443581b9108a44148888479221252acb2788248737418c0efc4d92a6221ac88295252212444403595c5014e16fc234848d076a013c4658cf1295617840ef8709049221f484088850ad622cc1cd84fc818b0f8c83191c7091a0ed4027944710da03149e043f780d616fc862848d156a5bccb0c92691f6e06bc86c93f720090f8e03585bf205a123455a96f32c3249a40d783e287df00c406d8f2c82b3039c79c404b80960a640ac42c988b24eca018c2c900620fbc71243f5a25a0fce9bb94f487df01ac2488b7b22ea4f94b0c886f035e477c98383ef1ee23ef49fb902a87df2dec435910522124444ace82490e12124426c943f10de477c436923b22ea06e40de806b2c32029c2df846900824bec0ef826b26650f8e7bb8fc527ee40f21f0cfa31fde4fdc8604031859238948058031208a037479243dd83360d5e086938106ad0f6e28f93ea87ab13cca3f921286b3113c0fa42c989b212342df8ab5288e21b44358845220a444416480c3014e01acb0c926915024424a92945b295606bc0de82490e120f441ea95831bf6104c9fb8e5c8593511c436884506b20b24ac1980b1c590f662e88e608593511c43791df10d6444443688450b7e0bf416486671c220ea6246806500864fbcace808b22a611ea164d44710da211455a85bf09f20b242e89014847701ac947869d10d6506c882823b27550d6624684d90b7e2ad4a23886d10d621bc42291052222477c1ac83a9014e01acb0c926915024424a92945b295606bc0de82490e120f441eacdeb1c364fdc6ff43d188d2010c9f794f303be0f3699194d68753211427c800b091a13642348f111bb63c7464c8c971dd6019402193ef29e65674045847b02ca147c290826525220be41ce8efc86b3511c4359111220a21b442284f90016123426c8469076a013cac185e108f20d64053806b2c324424a92945b2956077c43e870904924204442856b116620641cdc62d0c090d666f480311e710b2624684691e3e376c78e8eeb0592010c9f794f31dfa05c60b283a8812302440b8835907350cae27984a30c5e0a4407393ab221206bc16693bf0d2a0cb43b6860b06564d9c1e4c01f27890cae5b3832b03590e6e0738eac86b3511c55a848d09b20a4407080e70946090c027835900ba01acb298e628487039c74c4171812205c4756944710da21144358ab5091a02440b885bf0076090c02784790a3e0f24317839b1b820f346df806b2c3255642798dd0879b309424682eb09ee5b1c9df85ff0c161d444658b6300ba374487792ff02fe4d5a1e4d44710da2114246804f08f20ed42f0886b2222441426c846909f2602c60f8c231baa17446df80a700d65864884952528b652ac840867b0ad620621dac48d288e013cae94171856e03741da8e2509a616fc26c8469092201945bd886d10d621bc882911123be5674a1f93070e120f2402093ef011605c40b482631e4a029cb0c94ff03be12ac5b888890ad214e21e4c4f91e2a3dc49348b7d1f790ed626984d908d213e42468ab5288e21b44358845220a4444c0583b5009e11ec23c85db0bc2197c311839d0792029c03596192a4a516ca5581df10321c242b590808793375c5be8dd8876b13e46ed8deb24d22df46ff435990da21ac422911108f63414242433189e60d6419843a98a3e0be2051c3410229025630485d881230244051809486d30c1c5db42798406185a051c0a31d5a128c06d82791e6201ac01d8369210e3d04141d31f05064de21b4cd5906d109e66cf8278866313cca3e9123068909e6251862f01b609e42df84d306623c94a6890610c5e00ec279947d06d10d9632692088663136479e8f9700d6529c7f3834d20ae3d0498f923d050714ccb0e42798b7e00ec31780db00a2134c055817d14fa0a0c1d480cf29a20cc41da834d0336043413c892725da04e41bb84bd06c90ed601d8fed19ee0da21d6c6570ef50da626980ab0c5e0da21d4ca7d20a10cc603580a70b7e1364234856d23ae4cc468381b301f6005400287b30f6e48ec3f68b710fc64fac14b81f10a3e0c4497242838b7e18bc6878f15204653441b4902a8147411480580311c49027e2b6839d27d6162431686eb0a2221ea018cb7b0f2600c204ac091013e3ab404a90450b7e34b4832409590d6411488280db012a028c7a6409f812216fc04f8b7b1c6234b4727409fa08a402c43791df00623892048c091013e123427c82831d32013ca23886d10d62114888847b08f203d428f85db0c5e136401d84f728fa128c468962d0c2e4d9c29b42838c5e199c24684d30506013c06d8ab50b7e511c436886b24762114882911108f611e42ed851f127e4ad415f833100d65864540910928b655dca5543318e6602ac1d4834d0662482477b43a98b1215942b6834509e6482478443a5918211e2141c62f091a511c435828301b63c4403596192ab213cc80e4283a88e21ac55a862f091a0a0c00083a501b63bacb0c955909e63dd21d2d44710d6444424684d90002120c299886d108a48ec2df84a30c5e05f41d284770a3e157a1d2c5db08ea5a2449f4283a88e21b44228667091a11ec23c80c501b63c3a04fc091013e) (ReplayFast.packedGroup 6 0xb8c1ac80e72e490d6634e83279c4a236c7bf42e3a7ea3f3211dc5bf29fa21ac88293ab035e029c436914d0aca01ac8e396d3156a08ec171832701ce3dea193d3f501ce3f22171ce0127ea10020bac17120ca2ad47c485bf2de606bc035848d2c325b4c0ba828d05c6039c7f293f721390b8e03596d302ea13646d9905b04523f5a0bac06b02ea393c7f8849116f645d4b0c886f035e430c8ef8577154a4fd47d241758b7e01ac053848d156a511c46596f32c3221b44358709035e06e40de8845220a444488494ab04920f447078dfd27ee397a0b8c03b1e5e05c414680e71e4a2ad477681751e4108a60cd82b9064d05d626c84692b5636cc79182b9034233d495496252816328477f84b502ea07fc0f7d381072105c61008f250d3a189426c85bf29fa21cc46495a310ea1f9443791df10d644444368845247611a4ad58ab51dda12342df82291bb2066c67184b527ea06bc1618ddf295e05c40f742c3850e0b0a114c48d0b7e0194a7994a10a3e05947ec82f9192a3c049d1923e840313e407b409f8062000c04f8eb50062000c04f85f904520b8c1468eb706b20ac41004359a38e3aa2171c4f901e108a62fc8e6d156a398cc058dbf051a0e2c158969e840355d413d820105c5027e1148469013e0d641da90c10c663d2a1dac4d908d2123455a944710d644148888f2d014e01ac9348a812c324424a2d9001035e3ed433d936f27e908a6114809f06b20dac1da8f4b238e0ffa1dac0e7156a12342df8f2d238e5bcc9348fe329663e4a1b5c5bf1bd23934b79848d156a06bc20993f71bf50d661fb8f5e813f13e404f82bd0bf209ec02c80ab051a48349718d1705c7183489b42298b1e081427c807f092201942df8b7b029621bc8ef8aa5013e058e1f08f4a813f08a407b40038062027c001816305c63ab20b1c031013e000cc058eac818b052c7674003818a18e427c800306d6058c1ac436b883a18e427c800b0829000e31c85bf08d213e40328b7b10da21bc91d91df154a0dac34e862502c64184a7a945d00064fbca8e816504be3dfc954905086d72dec43791df10d6444443688450c7216fc102906504c313e41da800a818b107c1f784f904c203141b542618b7e4c142fc835901b6511c436923b07f609840cd840087df13e41f7816320c50fbe26c8b7b00ca21bc8ef8aa510da48ec2df820508d20af498285f907de1084904873329d510860a58fed03363e8220fc4f9083e108406290c4884316fc26c8469260a17e41ac80db156a511c6fe886d03360fbc707441f81ba13e4210806516f621bc8ef8aa50bf2107cc058fa48843002c862441f96f621b42df84d908d24c141f7819b30163fc2206c86d10d6107c437409f881a00c404f863909f210840b18eac884316fc10284f91da6511c0058aeb10da21ac43782fd1baa107e4228419a222477c1d4440d8062027c2068ead0062027c171cab51cf60b8c6e3440d8b7e163c102814b1d59027e04f840d083213e42e8841d81c238ba20cc63909f2002c1ac441581b6393a206c065013e18e410284d909f216fc5bd886d10d621bc91d88452222477c552840d1b6648fc2b684150ba20ea47d294bd1fe110560058f8b297a3f6a206c0dd092213645bd886b222250fc299806510de477c552863908d213e4005840d1f4a56ac20b8f64881b18e427c800b16f621bc8ef886d247616fc24894bd081a3f6428f93eb1f99103626c84691fce56ac85343cd8e7a30cc91f409f881a16fc04f835886d7036c726435981b6389204fc4d908d213e4248806506b2134c27f8d7d1b024314436886b10de17447ef923b2222477c62f943f154a18047d194bd013e3fba1acc0650922163c26c84f906d635f46c090c50ba24f6c8448fdf10da21ac437887518be48ec88891df0fca180ca1f8aa51f4633d4a5e90591fde49341ac93eb036206d41e6436b8922136423482bd045217e41b5865f0c464f6c436886b073a4444a1f8533082a105e2e193d0882b3fc43508fda86d717e4032849109ea02b426c84690a0a21b443791df154a0fbc7e6836b1efd0fbe91d839d0ada0fba206c58f040a13e420684d3018a16fc0a5440d8b7e13e406d84f50b1e02b41028f5510da48ec0a580c50bf20fec130836b08032ad46f643fb895a0fbe311951f07c71ccc2c4426189b211a41ce8e0082973d5443791df10d644444368845091a010c0a594f308f6149413043d98fae59921dac2fd0751093eb2a8f248297010c0a5951c8477093c31284d90d3a123494788731192568c96a80432b6208ea141c24910fa235430241638ba2002a062cc2707b2002a048c6a104d254d2018c091006203140b18e9883bf0a0c2d54163876a3ab2062c09100623ad205fd59726ce1f5c2a1811102c500c6062803107c602fc1f781df01ce41121f7d00b00d65b4c2df848d156a5bccb0c81af07de039c7b693f720390fbe0738fba817f01ac2df805109b200ec8e386a31b6651c4ae2886b220a4eac88481af059a02fc0ef83ef20c241440cf943916ce34d483283bf004e00cc08887d723d6565a1f7c06b2da63f3205fd00b00d65b4c55a8fb9017e3daa1f1c3e307de0ed41fd83b51e490fee0709044876b17941da43ef89f20fbc61380e71e210fbe78a80e120310f8e1f18c29019d0f8e27c8f0f184e402a1cdc46909b216fca38886d0ace))) (q (ReplayFast.packedGroup 6 0x99e35084d92b2905c60d781d302ba3f6a037d04500620b8c0b184d9071601bc27b81710c5e51f401d81e120c105c60b885bf205a4304aa092552c061eac3998d211fdd01be26c85670b7a00ec27b84a3014a199cb1683590c5e2344a3e93672016011caa0829b29d21eb43d294db0e6647ec3f8911110c24a1428f871d069a157c3bd91b10d2e14cc22485ff059a08d42cc8489062606ec0e087070eae01bc12f8267120a573c3e585db2b690d6626c906302e34ac40b8434d894658b43a887670b324d9c90c42e3a08a402c5ae8e2483c313cc11085c32c9a1d940f082e2864f16e42b384d9008a47cca8594e92dce1e9217bc62f114d0b8e31784f30b86229cb35839884c313640ba423b8fae0f22114d13b0071080628f858c836341f445a4175854605c6351959482c702c4001414990864b2a05fc4f3066218249ce409f89e6027a010c4f52d55000e05f8031000600840a494471d5905260a4848d1d5905260a4886b2222516c2ff828d065d05260a4816301c239a20b1c1751cd1052606281488297122cb5241499cea2bac76840c5851a574205fc14900620814001802100d616fc26c84f9018a5b4c05f8dcb05ee370c55a94472de658646e0886b035e3744afb911109e615dc241941f266d02fe03580a70b7e13642488b7b22ea5864436886b10de06bc0dc81bd108a441488891df221250fcace8aa5049214cc38583d11d1e3b3c73f857709e616d405f95f6818b01ac27c80c51b960bdc6e992692c3218bc6e18dd102960d32062c06b0b7e199c2488b7b02e258644358ed1018a18bc91141498062000c010814916f6511c6e541498062000c010814910de477c435911110da21142df8667040a13640d88dbf1cda12440328aa5075256847318db302c6059473594811cc906c643791df10d6444443682051b8e18e442285bf0cce098475641758c7213e40058eac829300c40018021029236fcc058e6c829300c400180210cce08140a4820b1ba605c47684149800600c40108cc0817f507c86d4021817e039c01040cfac9a0c8c3494021817e0bf401080cf00d65b4c102817519c606c40a483f50402066c1148e252ada3dfa114c5bf0cce123455a944708023e14435886f168a1062100c06b2da63f34c058e008363346c67a8fcd156a3d820bac4b1096e052c71284912a962dea0a5c4b709621234aa594468293388cc059050817f008406780bf0291044ea1c8b670782044a05fc06b2da602fc0a5910510d6511c82241598d1e1dea0a5d12d275606bc822904b1f922ad42bb93f51ef502fe146806b2da616fc02c84d900761a8c6d994712b8a21ac882911122124eac16681af029612347e68d3520c241442bb819f032a064c1df8027006647ac05f414b80d657141468635007652aca2d85330bfe052c0ac8ab51f9a34d4830905109e615dc15c819f0b6a06540c9872d0227044cb0692e282b30a3401d8cc51efa3d847c28d1b033e13cc25b943916ce1a6c2518441004e00cc24383c88297063c0a58fcb19de3f4c15c834f034233d4279950f281612dc949869a8293030c10040cf819e039c06e82050cce0bf42df8f251bba1034a2340cf8292123406796b0829300840a4828d019e036c7908ab501b613646d9816302b23bb20b1c4d927b621ac888886d108a129491d85bf08d256dc2b6839d27d60e6c2c486270c5218fc23d8001000a121424194670e1206c484041599e4608a477f41498042052435184d927b616fc333820502b1052601084d927b6058c0a4863909f20c9c55a800b1dd9058e2df8667040a13646d9815990de477c435911110da211471083a92089052631c84f9126e389426c93db10de477c436923b0b7e00ec27c80f7126e09f469a90511fb233d428f84b527d63f34a40967127e90086a7c8021040a05240ac848d29f2418a0acc28d29f201ac26c93db150249a443581af220a4444884945b059a17fc7ea814b1f0e2ad4831414ba7ea08a4b0384bd098e436c34d4149829212342488e4c829301ac061961902920dac72e414989b24f6c43791df0b7e052c5528162813f15d431b83448043027c01d85bf0cce0814a7c8f4b156a511c77c886d247605c46f4828d004241640a48158804306841a782292c4a00841ed8f0a82930a34a2388750fca21ac888886d24762ad477c848d197232dc65a85bf09b211a4926844f035e07d40b28149094615f41e4805d00ea01dc465848302ea3c2c1ce856d27d606dc2e785890e6e42020bac19b2c0e05ec5a68435072105c6a23886f23be21ac888886d108a12342df80650752010ca79959d08f6022c2928c36813f53e406e84f90016418a001c0310076000c04f81711cd205d42df94fd10d644149d581af014e21b48a6856500d65b4c746823b283e3ab455a8e7a847716fca7e886b220a1364a92869d0c4a21cc46495a3014e21b48a6856b2222476c91d887508d201ac23f8ead091a232ca5586011d5652bc1e6908108ea1e320bac06b2da616fc0538c8b1922323c7698e97091a2ad4a2396f311965864744886d10d606bc0dc81bd1dca016c086923b108a441488895f70aee4424a55941f049214cc1e88ec91baa52bc91f828d0a3e15ac28e9081094605f434385c9271a51e41e186dc82e305c4053806b0b7e5b4c0ba94fd10da21ac8a691050aca44249d581af0476) (q (ReplayFast.packedGroup 6 0x417c0018e2904d2123c88c8b890f36176c91d8319127d063e1388003031e3af469484a301b63cd40ef8171212909c600182711a8205c2138c22901b6000c79482290096000c837800314fa09c482a4229831e052a101c37f05fd063e4778003031e41220fbd3172175063e0c780b101e9063e025818f00e6000c2be900e831f012c14d803980a602b4039835b0c5e13dca3e817d0946594c454828100721a549df80d90c12111caf9855f0a5e14b4b3a403980e6128c4548053015a0d6c31784f728fa03549ac8039031e07dc0b04039840a014c05680730c5e13dca3e84a32ca622a412f90fd0bb600e434a93bf01b2080c2238228807301cc4548053015a0d6c9ac810b04f200e2200c0732ca64b1c3eb43ff80e60a3402a827d2b2d0fee3eb959682c7000c824404b809602c45e1816287ef122c9ec416382c623bc02541638006417c025816307ee000c29391f30f5644bc3d487c50f4a440c02292811fa10fde8f987ab225e000c1fb8cb10996583c6d143f7a3e61eac897800302e2583c837423bac3e08ec0cc41718c5e13cc0b7d47d03c1012e025817107ee058c1fd866700060ffc6b08d5f02de38d21ffd4f9000610041ff8e288803000c8074149891e05221fbc00307ee373a0b8c04b0296058c0b8836380d6139400194a71fa105c602884d300060d8c177905502e2421413890ba82e301ac26983630a4e4de4001906e8297000c758404b8296012c0b883fb8006417a0b8c17102c50d960018e2882e3000c1b28e2907fe123c0b8436580064e1470c416380063e0a025c0030096036c794404b80060fec0258e9300063b3429380ff18fe320494b81e11db9012e0a5804b06ca058c00184011bca4e147a3440189a60d8c317800309ee0d9ca3e85790af6417c2698003270a38d46238e191cb2468cb07893f0cbe224c3998297057e20c4b14905487ff123c9c1911882c7000c0b18dce86cb02bc317800319be33747c78ef51d063dcc6fb84f709a60d141b185790af63ebc8d1893f0e663e7c88c879f2411012e0a5862f00060fec1ff8f351ce23c647a384d300a20bbc293836320aa3d5c1a0844f0532583c1b28893111e1ccc3f887c5127e176c02543ff80060ffa1acc4f7035e03541ac859e87ff036c75843fb9dea036c741414b800653e4738814b1b9e000ca7c83f79d06058e9c28ecc8297000ca7c8e830bf20a3476683f71d26052c02686391706415415d816287ef000ca7c8ecd00aa0a3413e814b00e631fc64093951dba074cb6d959687eb011c05943ef800602847e043e180d6000c98b8d071ff50f6e31780031d9a3a0c0a484b123590f067d797851bed0ea60d9825c87330aec1a79198863f0a6c80742dd8da61b1429842718b7653420a4d559029109862708daa848b1d941b0423d8532403a0c6c04314f211ea0b8cf8f204242120b1d4dd1dbd00c61518e208007000c67683c11c4a05c40188285094618840188003075205c447382fd1446058c0c6857d050a0384251823d00ea01dc2ed9171016e5a6c3d29105221244b416685bf19fe091439e8329214e593482b4245a4ea57b211ecf3d055616fc39e95cd19fd06360b1817100620a14156925882c700c40b8828509465734018817100060ea4473823d031a0c7c03594a509b2011498781bd23e61e94882910902c606b41228297059a0bf4511969b07324192122c28500fe45c417e820515ea09c43f987fb0ffa23b412286651641091657a824505fa5a6c16e418d863e08f400183a902e2239c01882851f2e0aac0c6802b0f4a3d9488293ab225a06bc7d0857719ce573c1308fa4847b0c7c0188171055a000c1d488e7050a3dfc8f9823d0f490c7e0b880030752239c0708f2482e300c40b88163063d0f4668b8327806e1832130c5db2d3505c61d4800309b205c4061806b0a1e09847c5804501664c3c3d281af220a44241668003014a0c9c843822f2e4909861d48261000505c61e8848d0752000c052803109b213e401d81752f123e2c6ac8073064e5a8487490872e3605e40c0817126b243ba1e8c3a909b2000c1e894732d863e2a1e8c6a305464cf21d4c3c10752418a1e6c28d2d490f0e14f9050878351cc00143b5853e416a1d4c0c50061061e3b5814480df061c9d54031806251cc037900a87370bac1cd43358916077e03581de849f1c2c24441c3a5161a52037c24f19c201bc17e8b09049e01ac02384d9066a070c14b83a9285a389469a80b326224c3c3d28fcd035e06fc8829061065615dca0f43a980d611a4832942d08fe41841c5c5c32cad070e02380b50f4a441488482cd038644b417e8b090731070e02380b50f4a441488487a710da01ac26c9595225a4f6c2458e250522011c05a87a90f8a1e9488887ad0fe2136483290610ce61224ae785c30a66176cb2b94830ab641440be851f03850cd683182fd161201ac26c86390552505c19a87ad0f4a1e9c2d79105222221b488482cd27b644b4245838b073334d4349906087171364727838b0b860e621cdc6930b860f52147c4f504fe0a3c119424f80de33b412743998522573c19796350bfe1beca2784888717430472590c305225354b37436b8d925332133c46904cd0d663a893be80df00c4a39806e86670294532833284cf1fa4888866880df4114018900b04ce01bc83242678536099a171c5bf2bf9) (ReplayFast.packedGroup 6 0xa3c823856520ba16fc1348b930bb624fc3998589225e21c48a490688393015c0cd8a46812b02541144159809600e47134095812a0466025900c812b00e41d4809501f2011c31c804b0cce0bf40e48119040e01c424985bf016605643d587a7248247e497a912f10da149429085e10d760cac15a92271b2a32ac82b42078096489c85a41c9809604649138e52823318bc27b82eb0d2e1d4417e80470c72012c33384db0b72159c05987a50f5657f4430912f0b3e166495988a32b1e221204ac0390096072408c95410f4e21b43d4884723be1eb43f8829b008e00ec01c804b040e09a41ac8493171253cc968947b22924b8491085db0a3e3bcc6578f51001e0594109833f298e025410d4207aa821e9c43687ab0fc61e94882803b188a378c1038e5309e60bdc11082cd04c2339a103d5090b7209ba08cc03b1cde31f46e684df04d2010408c8e911d96124c0b78bcb1dae06bc279822119cd046608c8eca839300e40258eaf00960d640e48f33024a344a0e4c109009658820e3c05f2df105be0e285b927cd04662498c7b18ee061400c8ed70aee0dbc8ba40198926119c020805f014e16e48a493e710da21bc08c81c7039221148ef94f308f64bec290826b04c6081c00c40398452012c01c900c82b316cca1d403982b2036c0ac8039007613dc317816e83c30384823403982b20d641d483650536012c01c90692a821eac89781e086cb012c0708ebb211e16fc2b397091f1a063c01c4359809641721a6c7e10fbe1294882946884f3137c0df85bd0b3505c614d90ae82b308a40258f270096403401d817102b2367c1a6804b02b2039c82e906920a609e42de81bf009e137c92687e10fbe1f8c3f6910510e2524c6a8850329520c1c007923d08e6085a1a6c04b02b2039c823426f837e5364a494159809640340258f2702b203d20f0d60f1f0105660f082b50522117c3a5832f02b25a5a0f0c3a9009609bc02382912b9e176c26f80b50f4a4414a9287a9108e218488182fd0c7200ec03f804b0cce16fca07959512021a9c46688e50fa2216c44184990c7611f428f852115e614ec0f08bd9174e2f542a78abf074605ca0f0c4a3052249d40f095cf065e012c32c836506b23fd42b3834c8753012c757436586520eb21acc0af0c5e1a343af967b06890cc626f95571fb90cae2ed95e0831f063c75742ff80a20bba147d00d04f3414c14c904684df40340ef8eae84c306bca4942338c623c4c14f8f108453012c83341f784be573a0efc2a520a5063e14d90468297136c26f8f508247149c1a094c30245052637e86208097052c001804b02920374794414b8006417c025814901ba039c0a58b7d0292134c02582b7283202ac95a86f505fa2c2431785f30662176c0738003031e4e141e0418f8096052415b80e70006063c72c414b80060524269804b056e506405592b50dea0bf4584862f0be60cc42ed80e707c21ecc42296371a920d920a4c04b0006052c0ef8149041639c20a4c0030096052c0ef8ecd056218bc2fc92bd03ee5a7474183db0292122c1e68dce83ef077c001814b00960ac414394eb2cc617e490682391d9a063c76e81f71b9e123c13741df8096052c001820b03be03141d441f7a1d2594c9b041df8006012c0a585f9050e417c061926d0211063e2dd81bf09ca159c03593170f6e226c2cf87510f66029c234862f16e2077c258848b0289052e0a58229009618bc0c782b505fa2c24001823304c213cca3e81f707520bac8f483bf08be0a3c19642618006012c13c87ab225e1e9443081f70752012c001906f09ee0bac9df8751056a5b1c2708567256648242dd851f0e6616641ac865d2b7214cc877941f0c22183c2af8079224a0cb2119c0030096063c11482790f4a441417e8b09018608cc13080f084f30fd4a1d902884c318bc279947d0aee0ad49d5936d065508ce03584e50186012c00182610466011c13c96f9217509e603584e501860bfa130c04b0522128c130800303be42ea130cc4300960ad49f44233a0522c1470c4229809618bc0c782b505fa2c24001822904c213cca3e81f707520bacb6393bf0c161db414794df04650986025800304f20ea417584f7277e1d4462682611fd640a485d85bb07ea13840db95bc84c31d4415a8003009202cc3d287a910c2211c130848f2d22584a130cc4d1c12098472c42798096000c0fb423d8a3e4862114c04b0c5e063c15a82fd1612030c272806b07de011c05987a5220a44449d59109059a0f840d7823f09e6556434a93bf091617fc305876d091214cc078829126ce0cb422d947928ee0e420c7c14b0006063c11e804b045209e40fb83a884f30bac0e982788453000c82a95e50006063c114804a87533d1c5828de483ef0384794418f800608f47a1818f0f4a44149d59109035e0b3413c81f685ff0424b7c897084f313cc2bb93bf21b62a120fbc003031e1e94882806b03ee41bc024806b09ca5be211ec0031fa2000c11e8eb084e3139403583a8847b012c11e800304e2489c794427180063d0c015423d80063ac4001804b1e860284114cf292d8e03842ff8003031e1e94888906f1c52417c2708afe831f527c05a80472051012e02594f90451012e00190490c5e08a4269804b015613cc1a2862f09e651f40018d410441012e025818f0452000c53e90550c5e41bc001823d201e))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc49d692250ca2147c39982a704ea3e02153d2551ff10a1604880e701220bf451180e109f213540018421054e0a147378c7d0b7e10fc2668e812ca6043c0be802700ba4e34b698e9129020d54762843b0e7a11fc312869d29fa11cc24344cd8122128c2df80030a4e11fc76284d910da2114242d5cd244911fe048800318fa0bf45118485099910fe001809118fa038473782fd144632ec9348e811d22043c0be810d29024e341aa847f08750a9e210800301220384148843f1cde3a842df85e5054e3b1426c886d10d6463c42291051d2248947409653033a0e6a26cd4fd27e210ea153c0910b7e000c63e82fd14460a9c9d284cd819e10ea21fc4d9087d130e1c395628983024407383f48927411c82982d72a8511fe001905308fe3aba22dd0531a363f3a221c45b24f5082e2b9820a8123024417b44038092029423380b30ace100ca3787a48737009c02e932116cd02460018e27012213e45aa839a869750ec0d984428123000c713839b099a02442498a7d0006130a048c00309f2006483684d30006124c26e86a129620d2c43685db01220af465d84c11f9e07247c044c188ce16fc2604091892652c443991fb0006414c048900c89f7006483644cd8006133475744db849a4b4a266c39b000613e400c906d092658fca5844858b7e12121cdc39b0861132638786c30d9e307225dc00320190e6e1cd80dd097513162e18b128977116417b839b0976000c24984c399763e0225dc05f0006124c25d961920d112ee00184930976137c021849327ee06bca5d91b902ca1eccb1d82f8898348ec2b693b9073912ee9348fce87370bdc24984f9097600641fa91210736000c86684db27e50e6e58484bb05ee0fd4249839b021112ee17b83f5000641b424996988967021c12f8620895b13e411e448da20a123224dc7a7094a5964059448d837e123424044919a3e095a0aec1b302b912368d99492890f1f0c3244485a9fa4944a574483800641b21eec57707b912062b3925688ff189434e920a846b139c0db85bb0152119c28f85250a42157c29992e7046a18ac3168899113e207c91d84a50fca209c90487872f1607c223bd37123ba4e6a206c40d283d02f65db80bd165511d634f90a505ae230c405927888e317949d68471109612b4b0a4471a8a24eb20fbc5bb08e1048e024863b03ee048a21ac435087257da238c1bf263a5c2a216c42d1d7911be2b694632875119614f8dbc88c30bdc82f445d85464afa22cc0031e4d114e15180670169110e883939a80cf1eb403387a488830b5c836443f89be39ba20fc469083d10ee0018eda88675b4405b423d847a058a218c003208d0bae1759048885b000c75d4067a3f623248828066881b4e04ae59480866b128c14685f50c4109e63128d62847b09e411e840c84f341c411ec33505ee24dc19a83a9047a002c351950910da48ecb0780031e4e000cae2805d0afa3e0211ec937066a0ea400586a30ace5424001886d10d648ec42288612c1e40347938f81275a128c13c817d04790cd619a905e884b158c2128560866b24dc19a905e86cb119c1b2970a866b0cd483344298f66033219ac3a900160cd479484e10ace119c035841f07b641542dd81bf262e1ecc3db923b1136583c2cf869904e23e0ca488fd0884f1e0c21d8778866b3ca4035900f262e1ecc42283352255109628b81608843000c765441f86ca42a220ec03d1c49106627481c6882b1e943d58b2f225e104e31f91cc881b000c83541c7807a071a1fac0031d5d0fbe3c182090f010f865de8305179d0f6e0df960487af159c2dd94da8783185cb658620875b551cae143a78d2a05bc8b642618e2e4e4457983a7022900ce0198260875341bc001906883ef176c0fb406785461a7c31282d709d62d840ad911f11ee42a49cd95450d0a091ca81806708664ae21b7c47d0912147ca274367a7360d963dd80f286bf40d476d8fa721250d6627593728697010c24995d4868b49849af963886570124a7442f780064172175c003210505c60238170856309dc2b1416382c6411a10fc4b12821082e2e1916e809702b41208079043d006600c85f905da012c00c820b29f203e2147c4dd2675098600f8260804b1c34012426f82f236ba0d1c711034509ae279834a84c718e43d7415980b62c2a08cc29f226903ce0538af0809700642fc82ed00960064a7c80f28097056400c85f905624af408c8019047217e414395e7056259748c8805b12be1f4cb3186350096098c3a087770dba4c9429685410ab9056600c80c502b1052e0a590c709d23d3a0acc01929f203cc00c94f905620a1c0ac426380763632130c51b02c305842a2422984523d240d98fec845306fc0db8f028443007cb22421b82de44ea103c20716a22c1c1828b36840f081c184830715f5081e57b8311165505be22384430d2d009637b802482b30cb417580f082330ba43b393be817f02fc5e08bf117f20f5c60040bf88922fcc5e0409f86be2e1432e40198452006408c409582d63e7200cc0951b3e006201cc16b00be4c7a00cc159012a00ec00c84d30c5e02ac27983450ae6027c05f4019809600e4793905d20d234dc69d816f003100e604a803b0072134c1b385730156027c27b862f017f51f48d1893f0e8e02fa01cc04b0072389c025820709264172103c62f00960254269836701ba) (q (ReplayFast.packedGroup 6 0x44449d59109035e0b340e14485893e121473985271d664de40358eae890b3abc25b849f00d6149c9bc8eb3090a48949d685db28ae3a62242c843220a152a1b7c32f0bb617fc1b743898b4e12341c4843a88e3113c39e83e687130a9c1c485ab02c6149c048829d24e211c21c4c5b3054e0a341b1857707121ecc42284a3090916ce15385ab80d60ea42d4c52726f1169e0738008882738ac89c87ab225e1e9423385272606104c5b5459b89a251d2234c4e508d2029c3f486232ab11666a3584c727f9165e25b823e8b2b1b2494d4573834e2a7c2b98ae68b2749dc8674591854641e22b9c1eb15d910d60d981bf20050f1602b810d086a066c8e9416f8eda12dc277850902de0f122b8ceb307b63aaa2aed001014243322abc0a11fdd154615180088a9f050c703957a8a9b35fc25b854b8b8a1d9445396230d8d151e2d48778830f18dc0c343dd89e60f722a0d131016d14de0d793ab208d0d962b38364875b13ac0df83ad2e150cc60d9833087fb02ec61f435387fa066204fc2870bf208e4b2e8353241a4b8c04f9191215514d62bb90dd2bed14ae1ce87b327b90e9e31295c6847f08fc1d3436d89ee0db2206c19d081904e60cd8138868b006411e40338ada0d12016c02d006509ae11f826a8423452c1084139815e04e228ec2a30919146e2e286c70ed22c6a0a6c14d0f09144625a850c8a1f4d141de40a38146137a036c109292e4c04036450b89de0062282c44f05320c4a198c1bf0661140e05d8c728a032f9c5d4831117c509e634f827889ff0b5c75440038006313218fc003063d13f600197a089f7000c86b44f9800636b226fc00320a913760018ee089b3000c76f44cd8006363a260c0031b4d12ee0018d8a895b000c6d8449980061aaa24bc0031cb5125600190388927000c864448d800641c2243c00321a5120e001849688ff000c24a44738006426222dc0032179116600190b2887f000c85d443d80063e7a21dc0031f0510c60018fae8843000c85f4403800643521ffc0031a890fd60018fea87b3000c7b3439b80063f421c5c0031e0d0dce0018ffc86bf000c7ff433380063f02198c0031ff50bde0018e0885df000c7f942e3800638a215cc0031a7d0a9e0019066851f000c794428b800641ca142c0031a8509d600190ca8487000c86341f3800639420f0c003205d077e0018ed48357000c8464179800636420bac0031c6905c600190288247000c81b411d80063862048c003201d0146001903a8077000c7ad40099d62000e01d84f90032120c02880030092047426e86a105c5000e028811d00061a8427c80910012038405884dd0b7e5a847d38f9d05f6409a08ec00301220784004405181220fd406d800988b2024400480c500750026004800309f213ec01d400980a21a842188051000604740048467087a41a2004c11d0982002402380b30f4a12348304009823a1304028902b087a123400490f4823b130427c80910076000c061801905ee042424584bb28761eb43d487f10f8a0a441c5912920a6077c03b812322be3e02028c171023a000c26f84f90076006402880b10b7e0d7a028c171023a000c26f84f9007600640488edb206a424c028955d2a623fe443982ef23f642b4220954282e305d408e800309be05e40b895dd204d05e600184df2bba420a0bac1790006137c01d809107ea05d417f85bf0a0621ac882939b03663f3a0bac4bb023a000c26f85bf02ea140a0bcc11d0976000c26f803b01223aec19880512a620bbc0ba417182e2550414d87ad0f4a47ec88281f282eb21cc8fd8492823b0bdc26f811d009e0b8c260411d85ee137caee8243012104560d0805127ee04342bb9381039e510cb8a4113837e22c201dc003007641aa036c3410092045408e8473002a43ea01dc03b012213e4613817508b100ee0ba811300da3c940d5809109f202c417e82fb051a000c6b9807300761a8c7ce91f30f4e21b4a8490b502f242e4b1983fe82f347cc3d685af05460244b3781790bb60a2a0d5c11300da000c0ba8f251ae60244039803b0d46409caa087a710da542485a81ab217258cc04884a304de0f6492a41ab85461a8c26e959482f3189426e800305461a8c048807f008a47cc1478e3d23fe1eb42de88c909323444340885705aa06aa036c175000602440368f4482eb044c0bc84df02e907ce16b939b03d20c5a0c0c85f06e505e62188181022607cc17b81790006527c04887ab0fc641a40df85bd25e601749a490e882f3044c0c081f305ee137c23380030556414c8348d3d04ea100c0bc427580064554836869d066507ce08982f70122288c0018d3d03e6033c83641f38092137c34e82e28303044c06180b109f203d4089818105ee137c024800303e6100c83441f389be0b8a0c0c0910522288c08982f703ae122c93e8181019e120a0c0c0032d6e4032089c113098212b20bcc1bf0b7a024417e8a2305225714a84805d10ea43a43f2816502f206040f982e508925a2a089c4f9050a0bdc00583f50862000c13a8f2701220a342df80030d4600ec26f955d1b6654c44358875220a1f941538fcf1a7a414c836819f057218d41cd811321d206bc9a442a78d46137ca98886b220a21cc4648db32aba000c47b939b0ea206bc22d85c3078909d627c800b08b2024400186a309be5574a98886d23b6211480685e5053a) (ReplayFast.packedGroup 6 0x44c06185b909e615dc2e085d7292215f40148077051a014c27982f1058e14d49539617047d01be09e8113029203ac1aa82b1068a0dcc075856d0366130427c804300be01fc17e80bb021e13cc23386671026124c0c384e504e2341c8df806f055e2f2c29587b5020e125439188530bce33f457f43458562044c07582a700861394247834527564fb43d987b502ca211442984791a5e44ca1a2c0eb09e60d1426f848f030e0bf405d810f035e06cc9cb82af06661e842db81e708d10abe1578635050e1b74b319342868b123c272804300be03ac02b81a10566030425b93fd0f32210c9d4912b1a9a03ec99883328563044c9fb81cf035e04340cd80eb00ae0bf405d84f307e605e41a283dd096e0ac21f9c05f091e501c9d54355829203ac28c434580ae0acca2080c105ca165a161c48f1d5d052609e82fd01761214004414586aa14bc0a48140827b070c2a6813d028a0d1407583a901d6123407584df07e655520a2c113028a0d140d0805700fe03ac1598487018212c425b824312e24ff4421912b0586048a0a2c113028a0d162198344828b068402b80eb0566030425884b72aaa1edc44d81bf09d2159c2dd859f0ea20514153454d827a153475944b3891e139402191b9237e2f2c3da85db04be214c259861a8a9b002427795550f6e226c3da88530f7606fc27480a70ace16ec2b8859f0c4615322b8c467251115363a886910bfe2bfc757413d83861534219854d0bb2371c759813d022605f42dd8e8d1b72222c2ea93ea827b3ad47598113027a15c40df904329ea222c88293ab1d7504f6086817d00a652040ce813d0a3e3acc0df8e99275a210c9e38eae8bb315340768dc68a9b00241a2851981ce0b8a21ec5bb229d0a0e5a192088227044c0e1c019093a070c00c423d9a0200620e1c4ef2809044e11e854d0226146473f803d050610f47ce81c321e9146628c82828a9b08f408982830bb2118401f805f093a153405945d98506176428cc5b50a3117660898eac8a33044c230428382263dfc11e8283016201fc06180ef047a044c2308283007e02cc3d291050f52477c8889103093a13bc02f816b294a470c0438d791af63fb412f90b509ca4eac88481af059a171c28684b70d2e1a542ff8609091214cc68e88c50ece156c94f86fb0a3216548dd8397078d0a0e11e811308c213bc2d980391d9d044e08982830bb208f21d2c4ef118d0a0e24685e90506044c11e80c3074a01fc2dc8109091e3e021d2c1130bd20a0c11e85c100865d2424e84d1074a3a022f4c283087517662e083d500fe030c2dc82fd0176033a2ebc1cf1419173e0618599a2c604221d2c48f038611a4421816507490a0e1418599022608f403f80c30b735d2426880ee8b33044c14182fd017612162e083d5019d0a0e089823d054e163c333848f09ca010c0b5911527da1e6c3cc81b9108a4414888847b08f244248998aff0bba0a0a234c4f3091e45cc2cc8798822712147c28113090a11a411e45a982ca1752234c56709de12747c08043091e11a43cc884325f611ec12f95cc828b123c0a244b38bfe2bfa242c23d090a017c25945a7816203ba259d1f30f52477c968848b2606176c021816b0965121611e81130b4e16a424245b389a2231a2d4c0eb270a3b5a2d3c0390479166e12f8fb2890b01fc24e859b082910ce24e859a882b030c0774113887608f403f811312e24082089c23d02d6044a209c48f0212058a11ec23d1c4a08f4716823d018610cc058841305fa03ba0e1c49d0385104e209823d07fa10547198c45019d105620a841308665d2425a84852d79105611e8413086601240f984e500d64c4498782f7035e48aa209c433047a10542098dec882b10cc11e84151bea169c729441588ce16a46f784151c6d16a603584e50092030c084848b0b525be46fc45a980d647cca5287a9108e149c98193ad0bb658ac70d44338b5210cc2d985b589a25d222d4c23d1c4e08f46f6823d00d616a471545b3847a371a242c5c109de51ac24581c2886708f417142b18eca13cc8f691412c9908f611e9063090a08f42d9846109de127c2198d6f1ae63e748f987a5220a21842e39475096e16e415890b4886701ac21985b5054616f605b854d8f4a44142a645b58b6a3e2a219c06b0b7a0a8c21985cd837e41822dfd4a520c116f67c594a5210d16ce23080e91d59121611e80ed08c10e262998d26847b0e2411e848501da13bc2d98fab19b63e3466b849f22721e9488288610b8e51d425b85b91f520ac60b78765041647b49b382b10ef116e627481bf0b76159c5af93c88b673e1c24f85b90b6650ea2dcc0490b7201ac27296f91f2116e615196e31f0916d68f985b383861e9220ac527260647cc2b38414890b0e2411e848520d647cc2d985c1093e1eac3f19749096a082c92a964d19ce09dc22481af24e516ce8f987ab225e149c981960f282a176cb8390308b57423c2d3c52724ed12161c4823d090a47cc3d2849f038601aca5290748387170427781c31ce512168f987a509de12142e09749038712d425b81c2890b127c03594a50a4e4c0ca0a85db28ae404211ec43b0712123411e852725a24c0ca0a848b0bb6515c0f0423da3e61e948828485275606bc88482cd045e08f2242c0c30212122c148935a87130e240748e7b090a3ad22a5c2772a91070e03584e5220a))) (q (ReplayFast.packedGroup 6 0x4948f987a9108e13ac3d2911126d602c408e8ae4845f1f143c4811f03fa05b43f3411d845e0a44143811c845f011417182a70c42170c1b7412582d6095c8f987a5220a08bc3d491df00be01fc0228089024a017c8f987a923be095c3d29105045e45cc00a911f04e908be117929505d5095e2e78460847f16ec2b381bf090256fc9e4423d802a13ec16b9109092508de08484fc845f00542104229802a413a110c4cf267217e495d4203802a41b20ffc1652a9107ce00a828a838f150c2b041c3988642a20c0c4df091a0aac00440a389be525c98080a282f74294902923e82eb100c2e8824282e31a7c18b95d724dd059e34f90a5089e20120b0c5f912c50566227811902920c4c0a5c67722150526189866d06350516134829b2a7a19b4189413d89d206fc21e9554822b0d0421d411380d60a9a078c5db08b902be05384e92e1e15c203bc18108fd01d6904839f0dd61f3a014c16f09de1d948ea88a6803b139403591b4802b070c00e80292e9205bc25b84b50b820f5424e80150162044c061964d19ce229c0bd81cf06462d2405794cf08c614bc1ba83af115258d40a4805d052e16f2014c075002a02c406180ef002a02c400e807701e206a40618075022605f4029849d0b8e02fcaa4919d084a00b4014813b0afa22a497540f180ea005405880c301de044c00a801d00ea01dc27780b1018605f42e388c7017e552425a852d0a5e15141e5815f2c3e50a43c1407780ea007400a80b10226030c03b83830db6151405fc5c701de05f491b407780ea007424e84ef002a02c408980c300ee171c463919d096a03bca67805302fa520c28f852d084a1514014815f0afa507c05f9277218102fe0618229017e4ac41eb90b4817f4eac3d987a701625cec05b40778162030c077849d09de014c0be85c7118e520caa4919d096a109428f852d005215142be815f283e01dc2ae943b0f4a03c46dc8ff680ef5054a1d87a501e23efcb74903080eb007400a80b102260bf403b80ed0296139405f807501e21e945ad80b6817f0ff40e38d7880eb00742778113018601d408a80be80eb005400e807701da052c2ab80c30452005408980ed029602c40a2813d0a3e01d20a5d0b50832391a0a2c4e527561ecc3d394172546385a03ac49d050e49d403a413d827a49dc85a413d818608a403593ab0f661e9c8de93791c9501de00e801501da030c03b810881e3444488284ef118e12dca3e85c709ca01ac88482cd0d2a1a5c2ff860b0ece12249928533246d01dea1d87a5220a01dc2478d6880ef50ec03b87a4817f127427785c708be231c3c087832cee12dc3b3966504fe4c94aa4852d004a0c8483f4077a20a390a03ac2ad069e016c11b81ff04421a1c0ac8177264a0b9422a968a803b007400a804f81622f0a00ec04f002a007422d817108b2505c03587a5220a4c5c9d59109087e06bc166822e803b013c00a80b10226030c084848b003a03c408782fd1612014c0be82910792132403a84d500ee05140d44077a5f258d203ac2912ca601d4264817d088601dc14482e480ef594c03a807702fa0f24029826b028214bcb1a401d802a030c084804f003a204c4b882e300be123c0f082a925e5007600a80c30212122c02781130522594c014817d003a014c310832f0b2a174c2fe81610a5e157a027c461009e0bf458480150226030c084848b017e458c17140bf850e49d408784f30c6a05f42be83c900ea4e3436e924f0ed61a5c174831d0291013e00a811308c2030c084804f09be02fc409897105c60aac02f92f2817f030c1438109091649d40278049017e18d417e8b0902fa15f41e4805d00ee01d49c6813d261e06bc8dd90db2852553a09ec331261d02fe06184e50295013e14380b1055a544c014857d01e100560e180c3027a02fc00a804f02cd005605f813d002a059c8318175208a41841ed905082eb41142e69061022613440748cf509d23894805826900822f2c245947482cf0054756413d802a02fc0758eac822b043402d819d069e520496f840d041a155428840bf802a1182037c4b50819005609e823d027a030c03780bf002a01fc2dc801500fe24da00ac0c3002a013e07485b8802b044c2798467022a080c00a83730926125c27c8da909ca01ac251852b0c46170cb26826f29f6061a00ac113022a080c0b3817503e6047417b8d0709ca01ac2f2804f053a1ecc99887ed108a0054895821724aa122c12f966482cf128c0be80c3047e170cae08166847f015c06181a124aa59342038457018212d40bd420381860b8c0be84a3051a0f24954938d02cf4954b26874f239e15d4673411582260b8c0cd80c3278605f4251816707fe04520b3c3c52c9902fe037813d017e059c004417b99d62cc467341678226030c2dc817d00a65d240b784b50b820f5424e823f04060a340b383c928f206a40bd423f8706076c673420382fa5d240b785c107aa12740c38543246d059e08980c30b7205f4029974902de1274146857d069e0f24014807700ea440411b84051c824d3a0a4c17d00b6059c8af82e728f102fe0618113027a15dc03784f3001217042dc9749093a0f542eb84b702de052405782cb030e0cdc19c86cb0daa31c4101874f017d061e0be80530fae51e4b009634815f014c2bb810d015e13cc57c819d283e510c19c8257047d0526ba4816f096e) (q (ReplayFast.packedGroup 6 0xa4425195212e2501461558d93019100ae0158256809f15dca0f80c6805703b4000c0b1018603d4015804f0002340402880a128761e9488293ab037e412a050c01518864eac85481bf20ed014600a80b1201a063ca4f87a5220a01440ad90ce80a302c40c7949f0f4a4414823939b037e41a2015c069005610ec027849f079900ae02780a1099e127c0288001035600ac0e1829f293e0f7c3d291052e1639cc83441c38386414a015c015076a527c3d29105002a41b4b71802b275641dc1238fd68357028402880150356413a123c1af018d06ae000804909d6411c988806b1f924c3c0d781bf2096031e27685c10a69028605882fa80cf0a7c0b14051895e013e027824704e201440338fc90142411a033d15b02fa5204a56405184e2091c0338051009e00040248273035650ec84d87a50aee441484893ab018e06bc127901684e709c400080491fc64c448484271848e0144027817d000202c4151846506963f54a40895c848f019c24f8051009e05f400080150186091c16b949f0f5a1e948fd9105223e4e6c02e915f04be0c4c0f281e90b8e0bd45614247a09a01440008067093e13ac027817d293e1e9488880b1018602fcaa485330a3e505495f85db023a185c80d85ff00d61222063c537283d019e028800100ea058ca4f87a5220a0f7c11e84bb099a019a03ac51d02c501460288229002a1642028c075009e05f40008049002a527c3d687a51062441412380511b6e433c86c909d1b6a40fc98893ab0afa400c0d7802729024e3482b8471076e0cd48dd4051800200540278075293e1e948828271212640d42be805d00a23fe40d980c680a3013c03a8001002a09c481a857d00ba424c0588051293e1e94882824f035e031e22080c684e302c400a804f00ea014480a8001293e1e9488293ab035e0124988804f002a3f5c127c17d0b8213b4a40853480a30bec0284247a93e1e9488280152dc6056e9e48441212501d600080750bca005483c4075809e05f40298001002a01d4a4f92bf21fa1eb43d2851f085e1fc4003833f02820434aa4835e80eb097c0278001002a527c3d488472c26122ca90915e809f00040348f7b009201a403a804f009201a40358d9b1f0d01d600a8236809f3eac66a8cd908a500060348f7f208a013c24f807522be0174036800100fe447c3d987b90f4e476c8fd88c9049e056c680906282b70b5c275815b05461a7ca0b9413074e091caa282732a9a05c2127c00120c101d603a9063009e133c24f80011ce6418203ac25f00da056c8224001802a01fc034824f037e422c93b85bb0356032c00087df11163d0498f807503e1093e138806d2e161ecc3d380b70f4e55041e1817d037e402ca40849b1f9908fe06180b101de093c11f80c304ff09fc83042a580d23e1a144c4bf098e0d5a13fcb0520d109c60348f7e84d7030c2d3425780d210ea127c419047f389c11f8c431c4908fe8968e2a846f01a47c441ab8166032c3d241898ad215ac40e4109971a2ec40f48bae808b011496740cb90c24414275823e81931894155911a80db0054832406980d2032c076806d1c4a0324036806b0b7e01a41fb816b00d6139402284ed0b8239cc25a91f325461e943d481af2222477c2d680870a66097c69340cb80da417402280b30f4a4414884801500da2ba2064d05d00db01b405d80450192032c035882b262206ac0c482370186042424594a500d2149c98185db1c5a50546178e1b1bfe13b42e08577045f08bc310423781da01a20c4c1890357005403481170162030c98192d10bb6122c0aecd1d01de185c140809d0c1a5394aa440cb819201b403480b10186032c8488527260650542ed811d2035032e06580c900da02ec8f99241002a01a4293930302ba06240d5906b0bb613b423380f3282a159468a8fbf1a3a171c117c5d70592437a0d5d0d1282a40d20c4d3030bb6030c084848b2c55032e064806d23e61eac89780c30b560424245960f219a149c98194150bb658ac81840c9adba01b406580c925a2122c98185db1056412c1c68e2a81975b7403492d120d2122ca7140c99a0201a2036c52723e601b43d29105002a03242c781bf2756164a064c0c900da005403490771a0241e2064c0cb05a60b3c00a806d1aa647cc3d487a5222244142338045014e0a8c06484e500d65b8ca928527255e50542ee85e302da08bc08081ab091214e444088770c5206220d5c2cf1aa6029c44b8125115e1fa42b5887682db1c2412741258c4e18a4a01411daab63472065d1f30f4a441488480c9802a41b4036d1f30f4a4414b8590a9252a01140368d3b1a6e114c835406d80d2133c7139069093e39ca034c1f300d211840e182a680d30054145806908c2032c061816301225a9c084406982c6118427591f30f4a4414a9287ad1062032c03880c3023a137c152834103560614036816d00d206f40f283e507d61c7c1de8827054e0a1488482d90f9501a6061846123e6032c08e84df00da05b41a082a509d61e9488295250f5a1fc40388125008a4eac06480cd099a003c03482db102e4ca410941ab808a0a9c988839a823b0ad48f987a5220a049417182df054d032e2308125008a02c406191f30f52032c035848d26d606ac08481e105c6122c006805d0f8a030c98d8165259d032ea5283a9091a13ac8f987a5220a032c06182370916) (ReplayFast.packedGroup 6 0x13ac053970b037e1ecc3db88191136167c33585c717d501ae680802a80b3000475b402f80020054017804f1baa3b4c0158d01093a3b940df84b31db5013e076802a805f00040158eaf01da371c0178d011d6500be00084eb0ace555409e87b510a63ab4057867915fd00ae015804f03e600bc0088058805f01bc017806b05ee0fd4055d38505dd023e2e182c880df01bc027c06b009e00be017843a80d7039c035406f80de00bc07a843a80df07cc25180bc809f0b8c01c83a8805f01ac061805700de031c26f81a10566030407384b501ee4fd49c0814703c602ac02b806b01ce068415980c1096a03dc9fa814727020bf458481f3002a030c047813b01e61564017804e8277015c0d082b3018212d49c0810d032e02ac17c813b07da154c027d215021a013c248824b0659051e0e781f3091a0b8c1d484610c4a02ba07bc1f301ee07cc275849706e6016402f848726624c7c9bc80fb274d044e422814681e704340f9820d011d031e0f980f300220e6c06380f300ae04340f98625033e1cf41d483cf00d60bf458480ab03e600540618b670aee07540e7819126160f1c86d86cd0da22e2c2488b3b0cfe0c9c5bf40f780220e6a079c06f0919031e0cd839b00de07cc246801181e6004427580c701e501be03581f309d618e453e82b701ce137c0e482e300be0e6c02c856d03660ea41a6825d0b7607c41e9839b0ada18e40f984eb014e030c0d983590f7601640ee83a908c22e4409e866b0ae101ae0f9816305ae03dc02b84eb00d604340cd811300de4fdc0d780cd0f66476c85284df011e08341a7809108ee1182037c11300d603dc061818109be056c048806f1a35056e1d481630226159c0ad4113891a03dc02c816303e629f426f81f7075101ae035805902260ea2035c1f302c6189416b84eb00d60e6a0c0c18102c5044e1cd818f03e6058cb8587b323b6163c16b80f7002a030c0e281dd0226137c0d082f515c5063e0b181f301ee29f40fb84de81e715b431284eb0a5603cc00687db2d5103de0b1818f0c7207cc07b84df03ee01641d441ab850a143a0cfd4f50902222a0c7c0f709be058c08988b9220a08f40c0c47503e5044e0f990a503ee016424340f78226030c0c0848d05fe03da0c0c11300b207cc0b182d7079e13ac061800306624e6c3d987b7094a226c0c083d908622284a8d85bb02065ae4a8b859f073e112c3a988230f9a22440b94181822601641988003254a0e6a0adc1f309d6029c3f584608227118406180f7022607cc0b1836503e60ea41cd84a3011d044e0b181f30c4a0b5c275806b80d60044063c017266102f61538059011e137c23a802b02c6031c05e843a818f015c9fb810d033611840d783f30a31023e2bb802b0156030c0cf8b4f07fe023c21d805727ee04349c08461035e073ca2082a7009e0fcc12582e302fa51e2047c113054e00ac0cf808f017b039c0ad82e2811f0ae414280590c4a13ac00a80c305ea058c27e869f083e447c2b4856b0f661ee48ed808f1192170c1d38b33167218042bf82610c922384371879480b30164246409f891e11ea02cc059012207cc01580150186027c26f80c701ce0bd40b184fd054e0a642279109017a1ee48fd83130946097c89e40c787fe026c0f984eb0056134c06180f705c60adc02f80c70736529cb82843a818f0b8c061802b16fa031c21d415ba70a118204fc02b14fa10ec04f80f585c6031e2309385054d027e53e843b05fe0d8c153405980b200ac15e810f09a6026c1ff821c80b300ac15e8059002a027c1468224813f00ac15e930501560054061809f01ed0286245857705fa2c2495e865d0e6616342db822e80d706cc1ce8428809f04340ce944103dd00ae0048001809e000411f8d0100020b8c061802b0b321182015c16300564a549a687b280d3104c1534051816e43fca09404f800209ac000805105c600ac05086250002013c6288e00809f0004034804f018d01a60248e24809f01ac0158001047e13ac034930f035e013c6f640c78002389a050c02b09d600047268049014206bc10c930e814300040508e0d0002393402493111ca9028600080691bf6125c027823e80a3014424680a100a200f401580c301ea2c1406380b30f4a44141ac8ff681eb014483140a1854a0146015862500a2028406380f518a23f3207ac02b0c4a13ac061910b160a3f3a063c001047e1704276802b09d65bb40d792a2814301a40618f81160a3dfa028c069087600ac312803d00be13ac000823f01620a1415c91bd18a24a8c3d687a50f520e6c0d781b9037a20c488291df0aee57dc886941f076e0b6426f818100a21cf41f383e9089a079440b80870fe6083c359402b802a02840618001047e07cc06382fd01ea08dc2e0802b09da12746808da1233a5d2425a90d1217250ec3d4884702b6063c0d58177038d06ae86f88f103b644a430f85db021a051c01b851f00b6156cb328546831f36840878a0d0b6216b486f88f10ec244a430f85d30346084436e825b04aa049c2fd86f5206a1e0c15483291631056e0f98001047e170416440f58176361a063c1f3000208fc2e0802b007a4c44272805f09da01a406180a1160a3e947f88577261e06bcb7540a1800209aa015c0011cae00040f980691bfa393ca1d87a5220a012411f85c109da4c449d596ef1c1d000601580150002)))) (q (q (ReplayFast.packedGroup 6 0x55043d5912f0046309c039809b07fe10ec8db960f09160ea401081d30aee53741fc823b088a1312016c4a3008a007c024806d00de309c011817d07320c7c05a87a50f5a47ec0ce839b0ada0a2c02980a500e6457c12f8467054e138c3f4814908921d2ca6e8bc70abe158c3bd85a30059008e02285db260610ec02285db003e01bc97a848b255e309c038819d02fa008c142828b073608d41d4402380de13d461380ad02fa5aec08785f70abe158c38885a50b46168420091a325e2342c011978c808b025c004401f812e0024060806d012e01bc070801f09be0a7c2308045040a10ec1608527162d0116230806f184e0314048401f88c201bc07080c100d601cca1d87a90f561f14897839b08764b44b07848b0752074c01085772cfe065400f80fb077e011492d936880d71184060806b087503062308097001205f409f833f262a03ec87b806d01820d3c1cd856d079e0124052817d00de119c03980ad00a60d6c05987ad0f4a1eac3f89103225e519c0c59341035e06d41ff828b07520c7c0488d0b054e0b3427187e90c5a1004b2983b9086e097c41481a72a32001c47e85b713ea1622060d0f70736137c036829f009201bc07080b50f5a20c40be813f067e4c5407d87a52206113c1f5873328ce4d040d783a90b86342c58c97ad0ae501b6036806e817b074c010857704f6591c0b08198815f0064053cc2708c1025e06d806e812710b42a884d880df0004147406d81c2058a002c0b3000a011c1999341024501ae0268527007f47cc23787a50f52440c3e29452807300fc01c405f800218948b387e908ce3d12028c2a300a101660008f2c805f0004790402b893a187a00ec3890ab500560c194d3025900461c7837d0306452a000c02b000203ac00e80010056005401780111a0203a402f85c700b201ac3d89069091e4182035c02b0022340400a901080b30af402c405f802a00ac0088d011c5500460378011002a0004015805f01d2397202fc0150022017c800802b0002134406188c7097a43340358fb5270a4302035c057033604e4060405f802200ac00a81b32182127425990cc802300bc00a801d005600042688475002201ac02f9295166a046c3da85ff23be01bc82b806d1f8633d47b4816b007e4454043848b2cd901b600e802f08ea0054035806f20ae2cd4015800109a2346c808406b805600042689749002a00ac00080e91c5500e60b5811e805f01bc8258015803a13ac0df8015019a1edc44d85670b76167c3a887e30f6648ec01585c70b7607c422483190efd005600e801500560004074856709d6029c710813d2aaa19f43dd85712089005606181bf003a0b5c2dd802b0b8e005417a89d70ace13ac9cd87b71136167c3d980a71a562faa00ec06b04520054015800109a200e4037801d035e10d440193f4803b00bc036809304ca09a4101848f0086139400a8d53275600748df93ed0f661ed4384889d0b9605a44228853115e22d423c913310ca221c29085250bd614e409280ae8127080c272802f00be010c247818d1796022ca8081b90f361e644229105222211e48848aff2266148416785cb0362181201cc039002a01bc83b4039805e00e400a8f8880df00ac27685b3000100be00a802f1c5d01ae01580eb0001013e680849d0b8e501468e92bd2de20afc19292c4805f0004074802a800300ac2e380bd01da013c01780150002030c7698ed118e631d475c84eb05ae11d4761806b1d9e09bca0092e90fae447c19787b90bfe23241d3406b8d3e159c2dd81bf14da0d9a027c04f00d500de293804d093e05742ed80f7244a059404b809d10920cbc89487c7265a00da027c04f018e01bc05e805302fa00ac24f802f002a030c2e395492296467428f852f019613b41379749096a039cb1a828101260d6c1fd8769280216c43c081d5239d039e14695210af9032e05e817d005e00047718ebf002209e423a8e951d4a520482b406f818e01bc0008e7b017a00ac2e0804f093e0054061804d0a4e032c91288490f8e05748ce80f702ca025c04e811f065e44a407d8036819702f4027802b093e005406185db02b9013e02780bc818f02f401580ed002a000475b85bb005600bc00080c3018e3b041d680cb0a66222cb0780bf1d0d031e0df84e908ce00ac00080a7018618941b28b6b25ce222c299960f017e39f205ec0bd01e601ba05ec0bd00d6189420a802b018e00042b380af033e04f4761875101cd03ce000841505fa140c01780150056030c0798415005612742e08e73242a000417e8503011e13b425a813b21be187c47885d3233a031c01780150186076c36385ad22521d8429f81a306f2096c12a82110dba060c37a81270f062d4c22f83291d5e2c642478b5a8277150c1dd8a0c81e7023c2e0849d1ce6485425a84ed0bae437c47880f301ee060c096c379225103de2e092372a9214fc94f40f3893a17047399215011e13b425a85d721be187c47885d3233a0434193805b2cca58d43bc87832b82117c09690db2e4e5bb2073c45f2df5031e0008dc6817b00bc0008eb480d7000400a8eb6805f0054035802f00df00047594059893a0882017c5bb00b2030c01782f500de000475c80590ace13ac01580012e1607dc0df87b70fc6226c2cf87511d56171c3a595230efd01be017806f00023aa2037c467005e000427f85670056) (q (ReplayFast.packedGroup 6 0x2dc43f0405382c60374017404f809e1ccc017846100760f3c269803f0086007c02b819b01ae043498283570a9e159428f858b111e211c8b18478809f00bc00f819b09a600ec1e780d706ae15e42bd805701a60a241ff91a3127d00ee01780df09be29f400f402f805e013c00c803a809f134c027850b118d013e0a3802f80de03ac029802f0342048c9c28124805f028c0278053034200bc03784d3014e02842ed818104d20a6403940a794fa068a051c04f00de134c2fc80a1a57a231a033cacf180e079c5cb4045891e0112027c06f01d200bc03382bd00de199c027406780ce030413481a1052e176c039cb89091e0492033c2bd0301010603780338c4a00cc033869f053a014c020826902ce028488788b9117a22fc461886323be1fbc897880b23fa001c10b831b001e07e4228844b010e05ac0f581690b5201ca050c5e5034101ce2c685872b0a129c40695a3102d00ce019806781d600ba019c03303461a7c26886250542481cba480f28067019c0c084d119ea00a43128033027a06c40618467256e5d24066403389a233d4019815d0366078cba480ca8067134467a803303724e140d740338086119c268862500e605ac0198527204216dc0f7848b09ae1432039c4d119ea048a033c4d11a360602029c029018101360328043089e1e74045404580ca0632014c0e900dd005e24f80e68027005c009841a80470684a1d850909a201140118028808b0684a1d87ab225e134402292af282a176c08e92b300d9011626880ef0a12147ca674029a8761eac89787e3036a06ec15185bb07ae482428f87332a920594a4740238f521eac423912f2b5e489401185db0239008eb07806c804312dc0144005854600ba001c2e300de036c02982e300de01cc0708023007e137c00180052a22008402282f324b6096402685c327a24a7c2a4861c809b145c20b40458aee074c27a80732afa5ab2002c009009a0b8c03780e102c60b8c011851f063e0112001c009009a0b8c011851f00ce000c00280970b0d001644588952206490400240978b760ea2033c2e30046147c230943b0f5644bc1cd856d27d6162c2db80230a3e4abc39985db2b9e09bc14982812e5e109c04d839080ab539c959404d85c601bc05382e308c2002402980230a3e4abc2ed95b3091600fc26f82bb00aa01bc056807302c20f44026405385c602bc037403f85c601bc07080db007e019c004403f80de036c004803f01221184011851f257e176c176404587ae0ea201fc2e3008a00fc03780e1040a0f3c04b82c0807f01bc06d800900de03840118461184e036c01f80730a3e525c95f91c10f5a176c2f385e109160f5c8fd915f04be014c0b194970f5a20c48fd924100e20294233844f02b2141408c814905aa19dc434865d0ad215ac39981ab07cd014e12f806f08c2309c00c8073015a014c1ad80e108e6100c256850509ea4b1c3eb82cd03b90116171806f01b60f3c0d6806f01c200fc10282c1079e0814011965f022a2c4201fc3cf0c620a64216401f80de007c21d80db01e9007e230843b0a4e007c004959b0751007e00f803f008a10ec23080a128760022050c66703a6118427a8577242e132c3d48847244a176c153800910560b8c0118d0b271e573c3eb84452d590136146861c808b10ec07082e3007e174423080450cce007c293816b02f2077c8de930325a22004acd87ab0bb60cfc0ba912f014208e415a80a303c1011600582e1091900fe21d801f08c20a2c0378019184e002c1719385092600fc06e81de807f4e140b58527237a505498188010f5607842ed833f225e0a1ca6492b32656351c121401f88c2007c037843b008a01342938045184e006406d803f09b9013629380ff252e15b417196391ab61f142478971111e30ec13a4045834e0f641af8019184e02ac171401f873610ec0f982e308c2199c00f851f008a00fe026803e808b07cc02282e283e71184153848f1ab610ea0f7c0a90ada4dec98c41e38b764e240db91f483bb076406c41db8e660142000c001046507560008cb2839f000465141cb8002072a0e4c0011ea5071e0008f4a838b000479c41c3800232a20e0c001194d06fe0008ef8837b000464941bb80023bda0dcc0011dd106d60008eee8367000478141b1800237620d7c0011e09069e000838a8347000479141a180023c920cfc0011935065e0008c9e832b000477941918002378a0c7c0011959062e0008f14830300047874173800239a20aec0011de1056e0008efa828f0004797403b800200ea0a0c0011e7d04fe0008f4c827b00046f0413980023cc2092c0011e4d048e0008eec823700047a840f780023cda079c0011e5503360008de6819700047a440c780023d72062c0011e65030e0008dd6818300046ee40bd80023c7204ec0011e2d01b60008f1a80d70004652402d80023272011c06f015e007e04b806f00e601fc036801f0046137c0d681a902fa014c0868141067e011414f8461009250ec22787ad0f5634248fd88310fc60edc1f596790e6e0ea41db844f053e06a40c281ad022e16ec92681f5035e07040dd95e3077a12f441380d90fa20b340b983a30625008e230806f01c2011400f809700e6309c011802d034a01ac21d943b0f5644bcb07809107520aec05e406b80d6008c04e95ce80d701b4022802d00de025c00f81a50536) (ReplayFast.packedGroup 6 0x1c151869f0f5a067c8fd80710b5e192c3d491df007a47fc39c924108961144020830500b221943de804b00e600342b4853d0a2a14842f740738ad211ac01e80a5010e1e140f5851329b5010623582a30d3e46843d691fb00e218942d7864b119200f48ff87390f4a029418a8073114a17bc29095b3010602a402088af116e1ef404c84aa815311ac48189050f7a1f2c04cc1050f0901ce45691c9008101c616882650629017e0a38031000e05cc00980010546189434f91a10f5a1e940cf85af0c961eac3f187a923be23248fd803d23fe1cd439c8795103e207443b88a5120a22cc02082d505a223d401e80a500b20c6c2f7826d08ce1f040b48061029a07b202cc305009f11443e0804b82d254e2020c69f0c4a05c418b831509c61a0a003c013028e00c40b98001237a05cc3d284e70ace029402f400180de016426788c7006205cc009800103422c1409240018026051c018817300b2010425f84cf000e4af433085f900961d2c000404b800e4af42ed803d24361ea442380710341001e2b3804f093a012c14b921b0f5644bc00383e3043d001e3d5912f0f52211c3d687f123f649043d285670bb617e4003858880e3027c0924007852e139c01e80a50dd606842338071013e15c4290856f031e0274062862b0d8209a40a28d550f225094003404f897e127402584cf007a013c33087330b0a225492091bc809f0a5ca70404b8b6e013c99c404180b203cc680806e8063051c020802f00b1004e0558031016e1eac897807301b6004c71594f51c45004e05580bf0196004c01880b70f4a029402592df018600b406d80a901320b140ce8b1f0c7a4a14713401380e6382c0558031017e02647158e211c5a380406685bb036e5164057849b2aca1e943f088990206041c881801303e21e1cbc58699104e380c2ce888309c214ea066c0991c5a01cc7158e0b015600c439e85bb015d032e7128ded015600c4039927f0f5644bcb078e2a818701cc715404b9c4a012c061851f00e6026405480cb1cc2397c6ea82a307ad032e04c8e2d0156147c0398e2b0ace139c31280a508ce01242b8841b2d0a490442180b50c8e11f2061c0bf1c41012e055851f009600c403980cd1c4a159c06180a5257e527c3d287ab225e162c31f92850321012e28f80ab05c6030c71285c7004213bc0188073017e026405491c1091651d425a84b728fa234495f949f0bb61eb48fd8d1d0c2e094430480f512960a5407380cb009614b404887790f021d241e5404b81ea185c468947d034a012c3c1878107de09dc96985172f45012e12f947d08920c4c166869725a61dcc10d804b2919032e03980bf0195039e304825111a213bca3e85c70042039c16e80eb10420444b0f92d303260fc41f740f586f6410432a40eba28a2b843c140e791a213bca3e85c70042024402b878124ca2b82061c0310185032e1eb8e36818701cc04c83d71cb900c605f8099006238b2039c0a91b8e02fc06d80310006127406d800309da02fc05485c50a1a389405180ef096a01cc90a949f0f5a1e943d488c92222211c0738d291c76189406b8e330276138c8858e0103a62c4c9e880cb0ea214cc2ff80c281cf000c712949f0f5a16bc27680a9017e03bc2e2850d00e6036c073910f1c5d039e00185c509da143425a813b015202fc07780d7004201cc90a8e2501b6176c2f28d1d129609040698e1f03b61e0a06dc0991c59035e27681d90ed20d82069c379075e44a2065c6170c3e176c049847d07661752061c4e3091250c434540c18b8a01cc6bf40bf85c60394060409985c603040728098815f15042c44099893a171c04c40ab9b8e02a606080df05c5029e01980588147012420e409389b60e4203ac0750125026e010809a814319942f288e910ba11fa039c4b700e5026626796cd005e03ba04bc4f10aee074c122409191a21d7c02bd32521e25522016c0b722624822010c02d2e9213441c0837f06ea0e0c9a784cf00ae0244010838106ea127404b861f052a185c25c833d044634cc02e85db04be353c02480571a520084151913908ba1eb43d4851f0b5e477caa4910f02ca021c62a405785fa015a04bc6d907021834048c02d096e00842e085b900e71d941b64021805a1704276838101da127c071850d00e600848944073813204ca016c02d09de024403985b302e501ce04881c10162075436d83830a8a159c03982fd0b765c2405f81bc812300b4277849d00e60bf436d83830a8a037c07185c7280a156c28f8091012e35e4b9d83d6812f037c071849d0b8e1b6c1c185450ab6147c36585310ac2024402480ad06760d7402e816501664abc3d487ab0bb6477c8978d1d04be021c9598c4e8123320c63c8c2118e616ec2b38043091e5132016c02d00e734a402bc0bb01ca0702016c5c706fe1b543b7802d09e2037c24e933900ae353c19b869f00e6320c63984e70ace16ec0bd8a6b17fa1fac8bc8c1a80e75abc028405786fe1b543b78db5191a361c2b385bb2d5e0caa029c0a5287649042b8404f809e13c401f85bb01e5013e01f8096809b0a2c83d82a6807f13d4276806e803f0064027803b00a600fc230828b073602a42b6801f052e0af40488269054e123c88c84e3009a099c3cc401f80a6013c00f803b08c2134c1cd809b00320a2c1ff846700ae5c141d440578ada02a427385bb283a))) (q (ReplayFast.packedGroup 6 0x20200ac01f00660204018807f011e01bc05180bd015a123c46b95b325ea147c2908035002a029a01ad1bd0f5644bc3d280a505064a1200fc01f010100ce0408023009d00c60478033006a123c01840358066023c29380810082008c0264033811e149c08b8043010200cc038816b0b82011c011857700b2038c02691bd0f521f1408f80fb01de066404b81ad04620fc401a4047806601c4040808f0b6a02bc0269639260250ea019d385011d00c69ca808e805f4acc904851f0b8e00ca00fc4cf003300dc46340098012003e009806900050026134807f008e0a6c1028003006e045c01091bd0f5a1ea43d5802f24421fc48ef912f0bb6122cad38215001e084c37880091ae2501485b85df014211fc68e885910ba0354018894b101e06241c9817f075e54ec2278ad2801309a414d8003237a011c910802f0bca41ac24580372809000e230800b003e0024001807f0162031200bc019002d00060488000810b0064042409381260002075c01901d5035e06b8000818303040004097812e000203ac01900e903beb3f800081db00649cc40e980325cea073c01922b9039600c83ca81c72c4c00040e18032496a06fc01912b90376969800080fb006403e40db80325c6206cc0192085035600c96f081a3544400040cf84fa0002066d3590001002e00080190015032e9638000802300441ad40c991a20002063c0110445031600c80f8818743bc00040bf81b2000205ec019199102ee068800080f701ec000407980f2000205bc4f7000102be00c8fdc815b00647c940ab80324242054c011024d029e00c8f9081470064663409d8032118a04cc019058d023e00c9044810300640b140738032424a038c019211d01be00c8f8c80db00646ae406b80320a52034c0e30001017e00c901a80b3074c0004055839a0002029c0d50001013e00c8ea8809b006475d403789e20002018c0192a5500be3d693630f5100a61628019805200c400c802e806300a4246802908c200a40188037054d010601e8054806f00040708129002500c60188029001100c606e8000805f0134000402981ca000200ac001093a170427a9549118e030425a813b0029008e06f8000802f2f241318eb4802302b400040058546089a000c02302e601bc0008005002600a426781c7005e0722002c001004605cc03780110b8e533c28f8005002e34041eb80f2802f005c002801100de171ca67852f0a3e05f424e914b004605cc01081c72c6a012495f80550526176c063861704de43cc28d876908721e0200bc00500de127410283cd0062071a002c01100de171ca67852d0a3e05f424e914b01da008c0b98021052e00dc0e381c5000a012402a8465002e48a40634037899e0872002c1c5053602f2000c011000201bc0768639004605cc2e394cf0a3e0684a0a8005006301bc2e38011299e147c0be849d229603b4011817300424afc2ed811d07ae01b4137851b030e10e4b394001804605cc03780210002028c2778029096e51f42e381a128761eac3f1912f006203bc067811b00aa482428f803383fe53c2018c1a10026008c0b9802f960a03ba014c001074a01ba011c06f09a21274a3a80e900010046011806f002212840d08029024613b42e280ed0a1a12e490a8021005e00da014c029002301bc01180010042170424e85b90022033a017c4ed118e12740b79255041658b49b3854a804706840378041002603cc019802f09de00c40119421037d008e0378041002600cc0b980ed005e127c0119474808303cc019807f02e603bc58296dd032900ce017843300dd00be017806f01da0002017c0f300de00bc020815d02b606fc27380330c4a014c0b94041800201fc2b3806f093e01040e1806b027e04e40e385bb006605cc05282a3005a49fc2e383d70e721cd43d285230836459c2368a352d26120a020c06f2dba05cc0538146805f03cc09181a1005e00c6b6e8172800f0c145d94001802600c40b980410002073c0e18b05031d0006027803101de004c01881730082001c02c800103162c1404e4001802600c40b9803d01661eb42d78001028e0a1c0d081d70916017cae680c880bf00c40b98013160a050401881730082000405d81d709160a1c1cb808f0c3e347c26191f080b309fc07b404f8082004c018817300020684034814702e603bc15485e508ce189405285c7282e4afc3d687a52482149429085af0fe2192c32795b50e661cd42c185810fd219c40fd887711c62bcc3c1832917b101060a380010c4a00c40b98013007a02948d082a30d3e482c8ff87ad0f4a1ea439c87350b5e47ec3f891df0f8a192c038804126e247f4a9e82690bbe0c5416a81c300b2084c0079211010e0e7c025804f102e21dc42b856922ce11fa02cc03d072a012c40b804f101a21dc4de8523020200e2020c001028e1a7c01881730546189400991a10f5a16bc3258197008217740d04041828e00c400381730026000415186250d3e46843d687a5033e47ec03885af0c961eac3f187a9007a47fc92080a500be15a48b3804106360c5c13682d5108e1ce401e80a500b201cc0838513020a1f043e588650fba17bc0e5953f08f101ce2b4846b0f1207f43df87e7115605a42f781ed0a42053c28a40598ad2003403080810a7a498c2c18514808300c40b98001002646843d281470c4a017c052856922ce) (q (ReplayFast.packedGroup 6 0x4c01b87670096534c32a806d02aa0372025c04f29ca1124b7d85c70f06004c01d800d0032001c01c84cf0e4a127403a804b0029013e009803b001a1124b7d8019000e171c3c18039099e1c9424e8075002a55242ad94cd02ae1b5ca69804b805643b403840398e4a006426784b5093a171c0608769007e00742ed86f50e9e00e428f954929a60126096805e80730054247804308fa212442687c72482013c01c91a11d0100e60b5945523e63a4402c932d00cd007624e8021006653941e0400d801a004c046803d011e112c22884490b8e0064b7d849d099e1d443c180b31f4635f439987ad0f521eac0b588c923be44bc02490b72412097c1888305218200ac06085ff218a138c344400d80c6023c04682a3002600f405a87a923be1eac897809108a2113c22587c5010a0124006808904d200747ce80fd285e00e423f86f32ace216200ec06306e2023c04682a3002600f405a87a923be1eac897809108a2113c22587c5010a0124006808909160c14188826904be1f8c3d291110f5a232431c844900a2012c07e81510072018428f85c529e2236400e404b811e3e5c0258fa480c7023c04682a3002600f405a87a923be1eac897809108a2112c3e2808500920994182831104d2097c3d688c90f4a11240318cd11f3a205c02888e11f4a1c5cb2685c700560fbc5f74063811e02341518013007a02d43d491df0f5644bc0488451089e112c3e280850092003404482650622097c3d2911100ee018c0b68d1d095202e2031c013011e0234151803d016a1ea48ef87ab225e0244228844f08961f140428049001a0224132807709160c14188826904be1eb446487a50c72112440b87c100a22384130806300c2171406090a70f062f6c2088b8080c744bc05280410b764a1403f85290102189c43b4061811e430c82b804b8b8e5bec01587830d1e01c2006c08f04ca09a4042800d00ca01840418f9d1ae2205c9c5942f101a14a41a140498096012403180868123112404885c72cd1018e032806300ef35c403b409182ca07ac1009548811b00ec7564085ab5a3332028c08f014a0144002916709c61ce439a856927be0e9a040c7350e0500ee0098015089e00ea03fc5670a46040409040758e9e45141b5407380421e0cb7d849d0ece1d7c3a791450dea00ca038c2070822005c037c06f07c20c441b4406f974a2e841848ba280d739dc0e8404fa37a013a02ec0c3059a005c189405b870a0ddc02b404f9da2123c76c403b8076002a024c08b011a019404a402795a22b641888ab68017008c0054017802e002e0058460802f008c013807501be005c074804f002650ec3d4884723be0a5c02d8f87069e41ac024848f2472543404f405b905641aa027c2a300d5009e75a807501d2037c013801718d631bc009849d0b8e48a402785bb1d65013e0278eaf091e016c1868c1280b7123c02286431825009e03a80e9004e004c2e38eb31d6e16ec027869f093a0b0c60940279d6e25146378c6b00ea03a4233801701be0a5c2e08eaf09c6004c021848f00ca4e1473d805b01a2043c746839d0f36022c018825f2c360d4200dc1650086009c00d805d00f22c54a1994d304be176c0a180870a3e044c3cd406786a6064a014c40f06920d3c02f8572800f00a4284850700ce304c60681e903d62e6c56b8b5700a6001c5f38423182a1e0c586919b18065fdc5fd40678046004c25a85070a1200a4033806b802a004a033c00700a60424033826d062209a41868c07172e2f345a6806b18221dfcbb495e317fe0f3c205842b17ea1bb41a1880d235655cc2c1818523b23012035c90b0822578a008c05b00221114049810b00d501b6222824d0176014c1d980e700de016c008809302a601ae07080c70d1e185a014c0290a121e04b3b806b049a02ec0298507096a004c03380e700da01be1d9805f007e054c10480c70c2d01b612680e7088a02ec02d80112649019e0368067155a07a456a406d82ca019c0f581e5173101ae28487828053142428384cf0026008c0148c0d17ce1e0c0358301002901ae5e9806d16ad00a628487830a0e00a400984cf181e2f8c0358c0b0c2230240378bcd0606190c24c92ef119901be01485070046133c04c8411169901ae3398249002a0c0c5e6928d17ea4e4447088ad104a181460485c9045a3b1a014c507099e004c011806b00de00541878bb9167a00a45dc406f80d6141c0098be90742142426780230f0600541878bb9251a2f74373861117ca5764471880f165a104487181ad040a0d1a036c411013101ae00983090029001e280806b000e3032035c30706122eba034cabd15760c44559405f80fe060a02bc07f00d5004e034801280030084000404d8042015a01fc03f0275011e05b8694806b02dca3e40338ac618841d986170ab6055c8794031807e231c25a80d7093a1d8492987810e86034c04e402f87de1de40728409010a4a0a00fc5db013d005604780430066007c00a8031015646f43d687a90f5616bc42387e3225e00d423e851f010212742e39549005e059403894f1018201cc31280ed0c9d00d60558081011e176c2f2805f006a347403680811612171c0178071019650041204035811e02ac2f2805f0bb601b4040803716120364a7a80710196231c68e84b501ae0902018c08f237a1ea48ef81d104be123c97a85db1a3a) (ReplayFast.packedGroup 6 0x3c001800100463ab2001c003004a013c00a800500024192001c01500020014001801b2185000e00c84b7004a005400891a10f5a47ec05880210c7200d40648003006600f428b854500f20dec0af800d000e097c01586210c121a3c94f802f2539000e00c84b70192008400a80110c72002c00194d300be00ac1d8878300aa0fbc0384003804a006425b80c9001600d400a801123421eac89787ad23f616bc15180210c7201e41bd815502ae0034003855b04be147ca72802b0c4243b42ed87790e6656a2000c021002a004431c8009004a00048d087ad23f60074001807902aa055c003855b04be147c0788620800700240108003003212dc0648011002a00048d087ad23f60074005801f05460094a69805f0c420ec42ed87830c761ccc0168fa8801700d40bb817f008600e430580468003000c0048015002218e4005801700264ec49c284e11d4a00047424017802218e40058eae8003006425b80c9006a008406786350086013400080330da6012c3bc85450e860392004c00308ce008400a80110046002400b8205004e3b5c76d85670b761a7c312817b14d6306c5328ec522f2222c5fe960f069e3a02013c0090046000c00984e309c23b9200bc0090046000c01080150022005c9d880290025005e00a80111dae3b6c75085670b761a7c2738a6b0fd500260018015003e001400d90ce80070054008801700620094027801f000a000c81a8009004e5052018c031004a013a018c017002a008400180cb021e007c00c80050062368425a805300a200dc01d4003802a005c010801f003200147d684b5260601442ed8002802f00840128019009e12d490a8031007e014400b8037005600ec89485d300a60de4020810f00bd005e00c84b500a20094010803f009e004431c80170006165494f803d01b6012200bc0250046013c00a80111d5e4ec424780170053138c7534005802246843d691fb05460012013c51f02ca00f200ec025009e008431c8033007a147c28b845d0a8a176c03c815f0076097c0034013891e0194012801315fe17fc015861704be176c02240058d3e001401385db04be00ea008c01100520062001c01d000501560398002800f001c02e40318062000a029c09b2c3500060008002809b013400140238046000a028c0d70005013e0608002805700ac001404badf6000a021c09b2649010604d8210801b026c00680dc807b5524001403b9a3a000a01cc09b019900de04d8240806748dc00140198032000a014c4cf0005009e003831a804b127400140218b8e000a008c0110042418c00fc003007a01aca1d825f0f523474423801e8043000c04d800720c600446ce801528761eb48fd85c7093a006425a801b219a0304018803f01ae4344010851f255e176c00e8d1d04be0904075875b01a20c6c189814902963fda010c0030136004400c84b50036433406b849d0182171c01880151b3a55242ad803302ca14fc2ed961b1aaa40ca00dc003000e01042dd851f03fe498a00bc00300ca171c00c849d002650fc57f85330bfe15842ad802b0c2e04d4098812b026e01f4116801b018d004e001804310a2215442287a308f6166c04540118006008c75a400d806e000a003c0030b8e001c009811708920054227801102fe1e043c18725002e0c24010800d075600940f58bed18c62f7a012cac718c62b02010c0070026005400b8311061e171c22480110f061e04392817f089e59dc08b8021004a07a401480271542012c03440278756318c013402980a62ac2013c05315550096010800702fe0ddc2278117004a2b6c1d58c63159100861bb844f000e045c0f581e5004a0eac0298b9f18c62e5200bc007002205fc2e38017004207ac0f2803880432b640f48053155d005e2e3844900221e0c3c08725000e05fc0098015089e045c006804f075607ac5658c6315b9004622496fb0892001c01380110076004c00a844f0b8e008c08b8725002e111c0148051061e0c240108bed1776318c9468bde8043001c08b81eb00422efc55c8c63025e2ed2028c007022e00a42278023009e07ac0108051060208ac5628c63025e2f82028c11717b62af4631812f178900860108411243a06a402a849d1295013e2278c1b17d6318c1808bfd251a2f5a014c029251a013c59b8301163d013e1878309161d00a6227802906120142014cb8118c62cfa00bc03b0e4a112400380270022004c00a844f0b8e59dc08b8021006e02fc06e80790ed2016c00c849d040a133c03a80170052013c208805106122cfcbdf8b8080a32ce46318b26809f113c60b8309177e318c5da40118b8e59dc0098037049a5bec24e80570176014c00840278076004c00a84490b8e59dc3c08725001a1114012805303d2013c0038021004e02ec05482532649013e0298aef06222b7a006c013002a1124103800d00de012e208921d1a390036185800c804f07ac0f480268077171c2248782804f2abc1888aa8804b009401383110073014c5ce402780a62e3a012c007004211240f28027264a01ec12980a916060c445b7400d86020c3c5d54007802600ec00684492df6006400385c70f0600e424e8021009e539401285170ac2012c962838706ee017a025c5c7093a013ca7284492df61e0c01080250a2e158400c84b52cee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43680 : (runProg 6 (evenMask 217) (s43680,get4 s43680 0) p43680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  intro h8 h14 h16 h21 h38 h46 h52 h72 h80 h85 h98 h99 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s43680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z7389,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4468,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z5661,Z1538,Z1538⟩,⟨Z2606,(R (R Z6766 u21 21) u85 85),Z2606,Z2606⟩⟩,⟨⟨Z149,Z3718,Z7641,Z149⟩,⟨(R u116 Z1025 116),Z4686,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1786,Z6072,Z1786,Z1786⟩,⟨Z2827,(R Z6908 u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1203,(R Z5080 u14 14),Z1203,Z1203⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6349 u21 21) u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R Z2998 u124 124),Z7057,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4230,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1384 91),(R (R (R Z5187 u14 14) u120 120) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2335 46),(R Z6559 u98 98),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3579,Z7510,(R u65 Z22 65)⟩,⟨Z911,Z4528,Z911,Z911⟩,⟨(R u27 Z1554 27),Z5954,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R Z6806 u21 21) u85 85),(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z186 72),Z3763,(R (R Z7688 u98 98) u99 99),(R u72 Z186 72)⟩,⟨Z1110,(R Z4905 u14 14),Z1110,Z1110⟩,⟨(R u116 Z1863 116),(R (R Z6120 u21 21) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2869,(R Z6950 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R Z482 u14 14),Z4088,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u72 Z1233 72),(R (R Z5099 u14 14) u124 124),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u46 Z2122 46),Z6391,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z3118 57),(R (R Z7095 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z714,Z4292,Z714,Z714⟩,⟨(R u27 Z1401 27),Z5313,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,(R Z6596 u99 99),Z2409,Z2409⟩,⟨Z3357,(R Z7252 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7564,(R u1 Z38 1)⟩,⟨Z935,Z4584,Z935,Z935⟩,⟨(R u91 Z1592 91),(R Z5992 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,Z6834,Z2764,Z2764⟩⟩,⟨⟨Z298,Z3816,(R Z7760 u98 98),Z298⟩,⟨(R Z1142 u85 85),Z4966,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1897 101),(R (R Z6182 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),Z6979,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,(R Z4136 u14 14),Z509,Z509⟩,⟨Z1324,(R Z5129 u14 14),Z1324,Z1324⟩,⟨(R u108 Z2200 108),(R (R Z6418 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u128 Z3186 128),Z7123,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u16 Z734 16),Z4352,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1483,Z5431,Z1483,Z1483⟩,⟨(R u108 Z2466 108),Z6714,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3410,Z7312,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R (R (R Z7592 u21 21) u85 85) u98 98),(R u1 Z90 1)⟩,⟨Z990,Z4644,Z990,Z990⟩,⟨(R u128 Z1650 128),Z6045,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2803 u120 120),Z6881,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3858,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1174 u21 21),(R Z5058 u14 14),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1969 37),Z6214,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),Z7014,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4176 u14 14) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1362 27),(R (R Z5161 u14 14) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6463,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u128 Z3240 128),(R (R Z7175 u21 21) u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4408 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1515,(R Z5517 u120 120),Z1515,Z1515⟩,⟨Z2551,(R Z6738 u98 98),Z2551,Z2551⟩,⟨Z3470,Z7338,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R Z7490 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z894,Z4484,Z894,Z894⟩,⟨Z1542,Z5711,Z1542,Z1542⟩,⟨(R u116 Z2621 116),Z6771,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3724,(R Z7649 u98 98),(R Z163 u8 8)⟩,⟨Z1029,(R Z4696 u120 120),Z1029,Z1029⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,⟨Z2831,Z6915,Z2831,Z2831⟩⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,⟨Z1210,(R (R Z5085 u14 14) u124 124),Z1210,Z1210⟩,⟨(R u72 Z2052 72),Z6353,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7063,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z642 u14 14),Z4248,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1389 91),(R (R Z5191 u14 14) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),(R Z6564 u98 98),(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨Z3321,(R (R Z7225 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7523 u98 98),(R u65 Z26 65)⟩,⟨Z920,(R Z4540 u120 120),Z920,Z920⟩,⟨(R u27 Z1564 27),Z5966,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2708 37),(R (R Z6810 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3780,(R Z7700 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R u37 Z1880 37),(R Z6131 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z6959 u21 21) u85 85),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨(R u72 Z1241 72),(R Z5103 u14 14),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u46 Z2136 46),(R (R Z6402 u21 21) u85 85),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z3137 121),(R (R Z7099 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4308,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1421 91),Z5330,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6618,Z2427,Z2427⟩,⟨Z3375,(R Z7260 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z7570 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z4600,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5999,Z1606,Z1606⟩,⟨(R Z2774 u38 38),(R Z6840 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z7773 u99 99),(R Z322 u8 8)⟩,⟨(R Z1146 u85 85),Z4984,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1902 101),Z6187,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),Z6990,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4148 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,(R Z5136 u14 14),Z1344,Z1344⟩,⟨(R u108 Z2251 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u128 Z3197 128),(R Z7132 u98 98),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z744,Z4368,Z744,Z744⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨Z2488,Z6719,Z2488,Z2488⟩,⟨Z3420,(R (R Z7320 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u1 Z100 1)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6049 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2807,(R (R Z6888 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z392 72),Z3862,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1183,(R Z5064 u14 14),Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6240,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),Z7037,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4184 u14 14),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1368 27),(R Z5165 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6521,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u128 Z3247 128),Z7183,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4424,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1525 u14 14),(R Z5548 u124 124),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2562 u52 52),Z6745,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3483,(R (R Z7353 u98 98) u99 99),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7496 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z901,Z4496,Z901,Z901⟩,⟨Z1546,Z5715,Z1546,Z1546⟩,⟨(R u116 Z2677 116),(R (R Z6793 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z172 72),Z3746,(R Z7657 u99 99),(R u72 Z172 72)⟩,⟨(R u116 Z1034 116),(R (R Z4710 u120 120) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,Z6096,Z1825,Z1825⟩,⟨(R Z2853 u120 120),(R Z6923 u99 99),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3966,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1219,(R Z5089 u14 14),Z1219,Z1219⟩,⟨(R u57 Z2067 57),(R Z6365 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7083,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z665,Z4264,Z665,Z665⟩,⟨(R u91 Z1393 91),(R Z5218 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R Z6572 u99 99),Z2388,Z2388⟩,⟨Z3339,Z7233,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,(R Z7534 u99 99),(R u65 Z30 65)⟩,⟨Z925,Z4556,Z925,Z925⟩,⟨(R u27 Z1571 27),(R (R Z5977 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),(R Z6819 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3787,Z7730,Z247⟩,⟨Z1134,(R Z4934 u124 124),Z1134,Z1134⟩,⟨(R u101 Z1889 101),Z6138,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2916 57),(R (R Z6963 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5107 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6408 u21 21) u85 85),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3155,(R Z7108 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z725 16),Z4324,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1426 91),Z5375,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6624,Z2432,Z2432⟩,⟨Z3382,Z7269,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u16 Z1623 16),Z6018,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2779 u38 38),(R Z6848 u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3830,(R Z7794 u99 99),(R u72 Z332 72)⟩,⟨Z1155,Z5005,Z1155,Z1155⟩,⟨(R u101 Z1935 101),(R Z6195 u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2939 121),(R Z6998 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z534,(R Z4156 u14 14),Z534,Z534⟩,⟨Z1351,(R (R Z5144 u14 14) u120 120),Z1351,Z1351⟩,⟨(R u108 Z2258 108),(R (R Z6439 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3211,(R Z7140 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z764,Z4384,Z764,Z764⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,⟨Z2511,Z6726,Z2511,Z2511⟩,⟨Z3434,(R (R Z7324 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z113,Z3692,(R (R Z7609 u21 21) u85 85),Z113⟩,⟨(R Z1012 u52 52),(R Z4664 u124 124),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6058,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2812,Z6893,Z2812,Z2812⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3868,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1195 u85 85),(R (R Z5070 u14 14) u124 124),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),Z6245,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2955 57),(R Z7043 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4200,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1376 27),(R (R Z5175 u14 14) u124 124),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2291 37),(R (R Z6535 u98 98) u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u128 Z3293 128),(R Z7205 u98 98),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4440,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1529,Z5587,Z1529,Z1529⟩,⟨(R Z2567 u52 52),Z6753,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3495,(R Z7360 u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7502 u98 98),(R u1 Z18 1)⟩,⟨Z907,Z4512,Z907,Z907⟩,⟨Z1550,(R Z5829 u124 124),Z1550,Z1550⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6798,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z179 72),Z3752,Z7665,(R u72 Z179 72)⟩,⟨Z1106,(R Z4724 u124 124),Z1106,Z1106⟩,⟨(R (R Z1842 u44 44) u52 52),Z6115,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2857 u120 120),(R (R Z6946 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z463,Z4064,Z463,Z463⟩,⟨(R Z1226 u8 8),(R Z5095 u14 14),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2100 121),Z6370,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3105,Z7087,Z3105,Z3105⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u27 Z1397 27),Z5270,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2403,(R Z6589 u99 99),Z2403,Z2403⟩,⟨Z3351,(R Z7239 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7543,(R u65 Z34 65)⟩,⟨Z931,Z4568,Z931,Z931⟩,⟨(R u91 Z1585 91),Z5981,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,Z6826,Z2753,Z2753⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3810,(R (R Z7739 u98 98) u99 99),(R (R Z272 u14 14) u38 38)⟩,⟨Z1138,Z4952,Z1138,Z1138⟩,⟨(R u101 Z1893 101),Z6160,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2924 57),(R Z6972 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z504,(R Z4128 u14 14),Z504,Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5112 u14 14) u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u46 Z3175 46),Z7115,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u16 Z729 16),Z4340,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1469 u21 21),Z5421,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u46 Z2437 46),Z6701,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3388,(R (R Z7307 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R (R Z7585 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1641 128),Z6030,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2798,Z6858,Z2798,Z2798⟩⟩,⟨⟨Z352,Z3837,Z7846,Z352⟩,⟨Z1167,(R Z5038 u120 120),Z1167,Z1167⟩,⟨(R u37 Z1959 37),(R Z6199 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),(R Z7006 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4166 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,(R (R Z5154 u14 14) u124 124),Z1355,Z1355⟩,⟨(R u108 Z2267 108),(R Z6456 u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3234 u64 64),Z7149,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z770,Z4396,Z770,Z770⟩,⟨Z1507,(R Z5491 u124 124),Z1507,Z1507⟩,⟨Z2537,Z6732,Z2537,Z2537⟩,⟨Z3446,Z7332,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3706,(R (R Z7630 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1016,(R Z4678 u120 120),Z1016,Z1016⟩,⟨(R Z1734 u38 38),(R Z6066 u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2817,Z6903,Z2817,Z2817⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3876,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1199,(R Z5076 u14 14),Z1199,Z1199⟩,⟨Z2011,(R Z6258 u99 99),Z2011,Z2011⟩,⟨(R u121 Z2979 121),Z7050,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4216,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),(R Z5181 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z6550 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7213,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u1 Z833 1),Z4452,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1534,Z5606,Z1534,Z1534⟩,⟨(R u116 Z2580 116),Z6759,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3512,(R Z7368 u99 99),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7390,(R u1 Z4 1)⟩,⟨(R Z878 u85 85),Z4472,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1539,(R Z5668 u120 120),Z1539,Z1539⟩,⟨Z2613,Z6768,Z2613,Z2613⟩⟩,⟨⟨Z151,Z3719,(R (R Z7643 u98 98) u99 99),Z151⟩,⟨Z1026,Z4688,Z1026,Z1026⟩,⟨Z1787,Z6082,Z1787,Z1787⟩,⟨Z2828,Z6909,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z417 1),Z3882,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1205,(R Z5081 u14 14),Z1205,Z1205⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6350 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2999,(R Z7058 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),Z4232,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1385 91),(R (R Z5188 u14 14) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2341 46),(R Z6560 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7219 u21 21) u85 85),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7512 u98 98),(R u65 Z23 65)⟩,⟨Z913,Z4530,Z913,Z913⟩,⟨(R u27 Z1558 27),Z5955,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2700,(R (R Z6807 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z191,Z3774,(R Z7692 u98 98),Z191⟩,⟨Z1111,(R Z4906 u14 14),Z1111,Z1111⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6123,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2875,Z6951,Z2875,Z2875⟩⟩,⟨⟨(R Z484 u14 14),Z4092,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u72 Z1235 72),(R Z5100 u14 14),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u46 Z2124 46),Z6393,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 Z3123 57),(R (R Z7096 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4296,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1402 27),Z5316,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z6610,Z2414,Z2414⟩,⟨Z3359,(R Z7254 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7567 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨(R u91 Z1596 91),(R Z5994 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2766,Z6836,Z2766,Z2766⟩⟩,⟨⟨Z300,Z3817,(R Z7761 u98 98),Z300⟩,⟨(R Z1143 u85 85),Z4972,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6183 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R Z6982 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,(R Z4140 u14 14),Z510,Z510⟩,⟨Z1329,(R Z5132 u14 14),Z1329,Z1329⟩,⟨(R u108 Z2203 108),(R (R Z6419 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u128 Z3188 128),Z7125,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z737,(R Z4356 u120 120),Z737,Z737⟩,⟨Z1489,Z5432,Z1489,Z1489⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6715,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3413,Z7315,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u1 Z91 1)⟩,⟨Z992,Z4648,Z992,Z992⟩,⟨(R Z1653 u80 80),Z6046,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2804,Z6884,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z386 72),Z3859,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1180,(R Z5059 u14 14),Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z6222,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),Z7028,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z560,(R (R Z4178 u14 14) u124 124),Z560,Z560⟩,⟨(R u27 Z1363 27),(R (R Z5162 u14 14) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6488,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨(R u128 Z3241 128),Z7176,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4412 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1518,Z5532,Z1518,Z1518⟩,⟨Z2558,(R Z6739 u99 99),Z2558,Z2558⟩,⟨Z3472,Z7340,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R (R (R Z7491 u21 21) u85 85) u98 98),(R u1 Z8 1)⟩,⟨Z895,Z4488,Z895,Z895⟩,⟨Z1543,Z5712,Z1543,Z1543⟩,⟨(R u116 Z2627 116),Z6774,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3742,(R Z7650 u98 98),(R Z164 u8 8)⟩,⟨(R u116 Z1030 116),(R Z4700 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z6093,Z1818,Z1818⟩,⟨Z2832,Z6918,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,(R Z5086 u14 14),Z1212,Z1212⟩,⟨(R u72 Z2055 72),Z6358,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7065,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z643 u14 14),Z4252,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1390 91),(R Z5192 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),(R Z6569 u99 99),(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨Z3322,(R Z7228 u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3598,(R Z7526 u98 98),(R u65 Z27 65)⟩,⟨Z921,(R Z4544 u124 124),Z921,Z921⟩,⟨(R u27 Z1565 27),Z5973,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2712 37),(R (R Z6813 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3783,(R Z7702 u99 99),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1115,Z4924,Z1115,Z1115⟩,⟨(R u37 Z1881 37),(R Z6134 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z6960 u21 21) u85 85),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,⟨(R u72 Z1244 72),(R Z5104 u14 14),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2141 u44 44),(R (R Z6405 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3138 121),(R (R Z7102 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4312,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1422 91),(R Z5336 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6619,Z2429,Z2429⟩,⟨Z3376,(R Z7262 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R (R Z7573 u21 21) u85 85),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4604,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u16 Z1614 16),Z6000,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2776 u38 38),(R Z6843 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3826,(R Z7774 u99 99),(R Z323 u8 8)⟩,⟨Z1147,(R Z4987 u120 120),Z1147,Z1147⟩,⟨(R u101 Z1903 101),Z6190,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),(R (R Z6992 u98 98) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4150 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,(R Z5137 u14 14),Z1345,Z1345⟩,⟨(R u108 Z2253 108),(R (R Z6432 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 Z3199 128),(R Z7134 u98 98),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z750,Z4372,Z750,Z750⟩,⟨(R Z1498 u85 85),Z5452,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6721 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3425,(R (R Z7321 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u1 Z101 1)⟩,⟨Z1003,(R Z4657 u120 120),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6050 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2808,Z6890,Z2808,Z2808⟩⟩,⟨⟨(R u72 Z395 72),Z3863,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1184,(R Z5065 u14 14),Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R (R Z6241 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z7039,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4188 u14 14),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1369 27),(R (R Z5169 u14 14) u124 124),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6523,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3251,(R (R Z7202 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z796 16),Z4428,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1526 u14 14),(R Z5568 u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2563 u52 52),Z6750,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3486,(R Z7354 u98 98),Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R (R Z7498 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z904,(R Z4500 u120 120),Z904,Z904⟩,⟨Z1547,(R Z5770 u120 120),Z1547,Z1547⟩,⟨(R u116 Z2683 116),Z6794,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u72 Z173 72),Z3747,(R Z7658 u99 99),(R u72 Z173 72)⟩,⟨(R u116 Z1035 116),(R (R Z4712 u120 120) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨(R Z2854 u120 120),Z6924,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4052 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1222 u8 8),(R Z5090 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2074 57),(R Z6366 u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7084,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z666,Z4268,Z666,Z666⟩,⟨Z1394,Z5237,Z1394,Z1394⟩,⟨Z2389,(R Z6582 u99 99),Z2389,Z2389⟩,⟨Z3340,Z7235,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,(R Z7536 u99 99),(R u65 Z31 65)⟩,⟨Z927,Z4560,Z927,Z927⟩,⟨(R u27 Z1572 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2734 101),(R Z6820 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3789,(R (R Z7733 u98 98) u99 99),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1135,Z4937,Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z6150,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2917 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5108 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2170,Z2170⟩,⟨Z3158,(R Z7109 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z726 16),Z4328,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1428 91),(R Z5378 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z6678,Z2433,Z2433⟩,⟨Z3384,Z7270,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1628 u64 64),Z6021,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2784,(R Z6851 u99 99),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z333 72),Z3832,Z7809,(R u72 Z333 72)⟩,⟨Z1156,(R Z5009 u124 124),Z1156,Z1156⟩,⟨(R u101 Z1941 101),(R Z6196 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2940 121),(R Z6999 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4160 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1352,(R Z5148 u14 14),Z1352,Z1352⟩,⟨(R u108 Z2260 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3225,(R Z7142 u99 99),Z3225,Z3225⟩⟩,⟨⟨Z765,Z4388,Z765,Z765⟩,⟨Z1502,(R Z5469 u120 120),Z1502,Z1502⟩,⟨(R u121 Z2516 121),Z6728,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3437,(R (R Z7327 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R (R Z7610 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R Z1013 u52 52),Z4668,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1726,(R Z6062 u98 98),Z1726,Z1726⟩,⟨Z2813,Z6896,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z402 72),Z3873,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1196 u85 85),(R Z5072 u14 14),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z6247,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2956 57),(R Z7044 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4204,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1377 27),(R Z5177 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),(R (R Z6536 u98 98) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u128 Z3294 128),Z7207,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4444,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1530,Z5596,Z1530,Z1530⟩,⟨(R u116 Z2568 116),(R Z6754 u98 98),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3508,(R Z7362 u99 99),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7503 u99 99),(R u65 Z19 65)⟩,⟨Z908,Z4516,Z908,Z908⟩,⟨Z1551,(R (R Z5847 u120 120) u124 124),Z1551,Z1551⟩,⟨(R (R u116 Z2696 116) u120 120),Z6801,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z182,Z3754,Z7679,Z182⟩,⟨Z1107,(R Z4728 u124 124),Z1107,Z1107⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6117 u21 21) u85 85),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2858,Z6947,Z2858,Z2858⟩⟩,⟨⟨Z475,Z4076,Z475,Z475⟩,⟨(R Z1227 u8 8),(R Z5096 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2106 121),Z6371,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),Z7090,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z702,Z4284,Z702,Z702⟩,⟨(R u27 Z1398 27),(R Z5273 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,(R Z6590 u99 99),Z2404,Z2404⟩,⟨Z3352,Z7246,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7544,Z35⟩,⟨Z932,Z4572,Z932,Z932⟩,⟨(R u91 Z1586 91),Z5986,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2754,Z6827,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z284 72),Z3811,(R Z7743 u98 98),(R u72 Z284 72)⟩,⟨Z1139,Z4955,Z1139,Z1139⟩,⟨(R u101 Z1894 101),Z6178,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2925 57),(R Z6973 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z506,(R Z4130 u14 14),Z506,Z506⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5113 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),(R (R (R Z6415 u21 21) u85 85) u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u46 Z3177 46),Z7116,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u16 Z731 16),Z4344,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1470,Z5424,Z1470,Z1470⟩,⟨(R u46 (R u16 Z2439 16) 46),Z6703,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3390,Z7308,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R Z7586 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1643,Z6034,Z1643,Z1643⟩,⟨(R Z2800 u120 120),Z6860,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3839,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1168,(R Z5039 u124 124),Z1168,Z1168⟩,⟨(R u37 Z1960 37),(R Z6200 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2944 121),(R Z7007 u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4168 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1356,(R Z5155 u14 14),Z1356,Z1356⟩,⟨(R (R u108 Z2270 108) u124 124),(R Z6458 u99 99),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R Z3236 u64 64),Z7150,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4398,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1509,(R (R Z5503 u120 120) u124 124),Z1509,Z1509⟩,⟨Z2541,Z6734,Z2541,Z2541⟩,⟨Z3449,(R Z7333 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R Z7633 u98 98),(R u65 Z126 65)⟩,⟨Z1018,(R Z4680 u120 120),Z1018,Z1018⟩,⟨(R Z1735 u38 38),(R Z6067 u99 99),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2819,(R (R Z6904 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨(R Z1200 u85 85),(R Z5077 u14 14),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z6274,Z2028,Z2028⟩,⟨(R u121 Z2980 121),Z7051,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨(R u91 Z1381 91),(R Z5182 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z6552 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z7215 u21 21) u85 85),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4456 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1535,(R Z5613 u120 120),Z1535,Z1535⟩,⟨(R u116 Z2582 116),Z6761,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3515,Z7372,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z7395,(R u1 Z5 1)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨Z1540,Z5708,Z1540,Z1540⟩,⟨(R Z2616 u52 52),(R Z6769 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z161,Z3721,(R Z7644 u98 98),Z161⟩,⟨Z1027,Z4690,Z1027,Z1027⟩,⟨Z1788,Z6083,Z1788,Z1788⟩,⟨Z2829,Z6912,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1206,(R Z5082 u14 14),Z1206,Z1206⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6351 u21 21) u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7059 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,(R Z4240 u120 120),Z618,Z618⟩,⟨(R u91 Z1387 91),(R (R Z5189 u14 14) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6561 u98 98),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3317,(R (R Z7222 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,Z7519,(R u65 Z24 65)⟩,⟨Z914,Z4532,Z914,Z914⟩,⟨(R u27 Z1559 27),Z5956,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),(R (R (R Z6808 u21 21) u85 85) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3775,(R Z7694 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,(R Z4910 u14 14),Z1112,Z1112⟩,⟨(R u37 Z1878 37),(R Z6129 u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6954,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R Z485 u14 14),Z4096,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1238,(R Z5101 u14 14),Z1238,Z1238⟩,⟨(R u46 Z2134 46),Z6395,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3132 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4300 u120 120),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1403 27),(R Z5323 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z6612,Z2415,Z2415⟩,⟨Z3372,(R Z7255 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),(R Z5996 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2768,Z6837,Z2768,Z2768⟩⟩,⟨⟨Z320,Z3818,(R Z7766 u98 98),Z320⟩,⟨(R Z1144 u85 85),(R Z4975 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z6184 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R Z6983 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,(R Z4142 u14 14),Z511,Z511⟩,⟨Z1330,(R (R Z5134 u14 14) u120 120),Z1330,Z1330⟩,⟨(R Z2222 u99 99),(R (R Z6420 u21 21) u85 85),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3193,(R (R Z7128 u98 98) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z739,(R Z4360 u124 124),Z739,Z739⟩,⟨(R Z1494 u85 85),(R Z5439 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u128 Z2469 128),Z6717,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3415,Z7317,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u1 Z92 1)⟩,⟨Z995,Z4650,Z995,Z995⟩,⟨Z1659,Z6047,Z1659,Z1659⟩,⟨(R Z2805 u120 120),Z6885,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u72 Z389 72),Z3860,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1181,(R Z5061 u14 14),Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z6224,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z7029,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,(R (R Z4180 u14 14) u124 124),Z565,Z565⟩,⟨(R u27 Z1364 27),(R Z5163 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2276,(R Z6494 u98 98),Z2276,Z2276⟩,⟨(R u128 Z3245 128),(R Z7178 u98 98),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u16 Z783 16),Z4416,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1521 u14 14),Z5545,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3475,Z7341,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u1 Z9 1)⟩,⟨Z896,Z4490,Z896,Z896⟩,⟨Z1544,(R Z5713 u120 120),Z1544,Z1544⟩,⟨(R Z2646 u99 99),Z6776,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z166 u8 8),Z3743,(R Z7652 u99 99),(R Z166 u8 8)⟩,⟨(R u116 Z1031 116),Z4704,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,Z6094,Z1819,Z1819⟩,⟨Z2849,(R (R Z6919 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z437 65),Z3934,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1214,(R Z5087 u14 14),Z1214,Z1214⟩,⟨(R Z2058 u120 120),(R Z6362 u98 98),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7066,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5198,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z6570 u99 99),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨Z3327,(R Z7229 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,(R Z7528 u98 98),(R u65 Z28 65)⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨(R u27 Z1566 27),Z5975,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2714 37),(R (R Z6815 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3784,(R Z7703 u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,Z4927,Z1132,Z1132⟩,⟨(R u37 Z1885 37),(R Z6135 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2914 57),(R (R (R Z6961 u21 21) u85 85) u98 98),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z496,(R Z4108 u120 120),Z496,Z496⟩,⟨(R Z1249 u120 120),(R Z5105 u14 14),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2147 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3144 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4316,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1423 91),Z5341,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6620,Z2430,Z2430⟩,⟨Z3378,(R Z7263 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R (R Z7575 u21 21) u85 85),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),(R Z4608 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u16 Z1618 16),Z6009,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2777 u38 38),(R Z6845 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3828,(R Z7788 u99 99),(R Z324 u8 8)⟩,⟨Z1148,(R Z4988 u124 124),Z1148,Z1148⟩,⟨(R u101 Z1904 101),(R Z6193 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2935 121),(R Z6993 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4152 u14 14),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1347,(R Z5138 u14 14),Z1347,Z1347⟩,⟨(R u108 Z2254 108),(R (R Z6437 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3202,(R Z7135 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z761,Z4376,Z761,Z761⟩,⟨(R Z1499 u85 85),Z5454,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2493 57),(R Z6722 u99 99),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3432,(R (R (R Z7322 u21 21) u85 85) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u1 Z103 1)⟩,⟨Z1006,(R Z4659 u120 120),Z1006,Z1006⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6051 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2810,(R Z6891 u98 98),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z398 72),Z3864,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1193,(R Z5066 u14 14),Z1193,Z1193⟩,⟨(R u101 Z1986 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2953 57),(R (R Z7040 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4192,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1371 27),(R Z5171 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6528,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3257,Z7203,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4432,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1527,(R Z5569 u124 124),Z1527,Z1527⟩,⟨(R Z2564 u52 52),(R (R Z6751 u21 21) u85 85),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3489,(R Z7357 u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7499 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z905,(R Z4504 u124 124),Z905,Z905⟩,⟨Z1548,(R (R Z5783 u120 120) u124 124),Z1548,Z1548⟩,⟨(R u116 Z2689 116),Z6795,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z176,Z3749,Z7662,Z176⟩,⟨Z1036,(R Z4716 u120 120),Z1036,Z1036⟩,⟨(R (R Z1839 u44 44) u52 52),Z6105,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2855 u120 120),Z6927,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,⟨(R Z1224 u8 8),(R Z5091 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2086,(R Z6368 u99 99),Z2086,Z2086⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7085 u98 98),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u27 Z1395 27),Z5240,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R Z6583 u99 99),Z2392,Z2392⟩,⟨Z3341,Z7236,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7537 u99 99),(R u65 Z32 65)⟩,⟨Z929,Z4563,Z929,Z929⟩,⟨(R u91 Z1580 91),(R (R Z5979 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),Z6821,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3791,(R (R Z7736 u98 98) u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨Z1136,Z4939,Z1136,Z1136⟩,⟨(R u101 Z1891 101),Z6157,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2918 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z500,(R Z4124 u14 14),Z500,Z500⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5109 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2181,Z2181⟩,⟨(R u46 Z3166 46),Z7110,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u16 Z727 16),Z4332,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1446 u124 124),Z5418,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2434,Z6682,Z2434,Z2434⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7580 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4624,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,Z6022,Z1634,Z1634⟩,⟨Z2796,(R Z6853 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z334 72),Z3833,Z7810,(R u72 Z334 72)⟩,⟨Z1157,Z5014,Z1157,Z1157⟩,⟨(R (R Z1957 u98 98) u110 110),(R Z6197 u99 99),(R (R Z1957 u98 98) u110 110),(R (R Z1957 u98 98) u110 110)⟩,⟨(R u121 Z2941 121),(R Z7001 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4162 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1353,(R Z5150 u14 14),Z1353,Z1353⟩,⟨(R u108 Z2262 108),(R (R Z6442 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3227,(R Z7143 u99 99),Z3227,Z3227⟩⟩,⟨⟨Z766,Z4392,Z766,Z766⟩,⟨Z1504,(R Z5485 u124 124),Z1504,Z1504⟩,⟨(R u121 Z2523 121),Z6729,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3441,(R (R Z7329 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R (R Z7624 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),Z4672,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1732,(R Z6064 u98 98),Z1732,Z1732⟩,⟨Z2815,Z6898,Z2815,Z2815⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3874,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R Z1197 u85 85),(R Z5073 u14 14),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R Z6254 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),Z7045,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z593,Z4208,Z593,Z593⟩,⟨(R u91 Z1378 91),(R (R Z5179 u14 14) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),(R Z6538 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u128 Z3300 128),Z7210,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4446,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1531,Z5598,Z1531,Z1531⟩,⟨(R u116 Z2571 116),(R Z6755 u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3509,(R Z7365 u99 99),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7507,(R u65 Z20 65)⟩,⟨Z909,Z4520,Z909,Z909⟩,⟨Z1552,Z5942,Z1552,Z1552⟩,⟨(R (R u116 Z2697 116) u124 124),Z6803,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u72 Z184 72),Z3756,Z7680,(R u72 Z184 72)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6118 u21 21) u85 85),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2862,Z6948,Z2862,Z2862⟩⟩,⟨⟨(R Z480 u14 14),Z4080,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u72 Z1230 72),(R Z5097 u14 14),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2112,Z6372,Z2112,Z2112⟩,⟨(R u57 Z3110 57),Z7092,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z703,Z4288,Z703,Z703⟩,⟨(R u27 Z1399 27),(R Z5294 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2405,(R Z6592 u99 99),Z2405,Z2405⟩,⟨Z3353,(R (R Z7248 u98 98) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7558,(R u1 Z36 1)⟩,⟨Z933,(R Z4576 u120 120),Z933,Z933⟩,⟨(R u91 Z1590 91),(R Z5989 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2755,(R Z6829 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u72 Z287 72),Z3813,(R Z7745 u98 98),(R u72 Z287 72)⟩,⟨Z1140,(R Z4962 u120 120),Z1140,Z1140⟩,⟨(R u101 Z1895 101),Z6180,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2926 57),Z6974,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z507,(R Z4132 u14 14),Z507,Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5114 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2195 u44 44),(R (R (R Z6416 u21 21) u85 85) u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u46 Z3178 46),(R Z7118 u98 98),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 Z732 16),Z4346,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1473 u21 21),(R Z5427 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u16 Z2444 16),Z6704,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3401,(R Z7310 u98 98),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R (R (R (R Z7588 u21 21) u85 85) u98 98) u99 99),Z88⟩,⟨Z985,(R Z4636 u120 120),Z985,Z985⟩,⟨(R u128 Z1645 128),Z6036,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2801 u120 120),Z6875,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u72 Z382 72),Z3841,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1170 u21 21),(R (R Z5051 u120 120) u124 124),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),Z6202,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),Z7011,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4172 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1357,(R Z5158 u14 14),Z1357,Z1357⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z6460 u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨Z3237,Z7164,Z3237,Z3237⟩⟩,⟨⟨(R Z772 u80 80),Z4400,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1511,Z5511,Z1511,Z1511⟩,⟨Z2547,(R (R Z6735 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3463,(R Z7334 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3708,(R Z7634 u99 99),(R Z139 u99 99)⟩,⟨(R u116 Z1019 116),(R Z4682 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1737 u38 38),(R Z6068 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2821,Z6905,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,(R Z5078 u14 14),Z1201,Z1201⟩,⟨(R Z2032 u38 38),Z6282,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2981 121),Z7054,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4224,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1382 91),(R (R Z5184 u14 14) u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2330 46),(R Z6557 u98 98),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R Z7216 u21 21) u85 85),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R Z852 u21 21),(R Z4460 u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1536,(R Z5634 u120 120),Z1536,Z1536⟩,⟨(R Z2592 u98 98),Z6762,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3536,Z7374,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R (R Z7489 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z887,Z4480,Z887,Z887⟩,⟨Z1541,Z5710,Z1541,Z1541⟩,⟨(R Z2618 u52 52),(R Z6770 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z162 u8 8),Z3722,(R Z7647 u98 98),(R Z162 u8 8)⟩,⟨(R u116 Z1028 116),Z4692,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1789,Z6084,Z1789,Z1789⟩,⟨Z2830,Z6914,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z424 1),Z3884,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,(R (R Z5084 u14 14) u120 120),Z1208,Z1208⟩,⟨(R u72 Z2050 72),(R (R Z6352 u21 21) u85 85),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7060,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4244 u124 124),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1388 91),(R (R Z5190 u14 14) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),(R Z6562 u98 98),(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨Z3319,(R (R Z7224 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7522 u98 98) u99 99),(R u65 Z25 65)⟩,⟨Z918,Z4536,Z918,Z918⟩,⟨(R u27 Z1560 27),Z5962,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2706 37),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3776,(R Z7695 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,(R Z4914 u14 14),Z1113,Z1113⟩,⟨(R u37 Z1879 37),(R Z6130 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6957,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z486,Z4098,Z486,Z486⟩,⟨(R u72 Z1239 72),(R Z5102 u14 14),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u46 Z2135 46),(R (R Z6401 u21 21) u85 85),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3136 121),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4304 u124 124),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u27 Z1404 27),(R Z5324 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6617,Z2418,Z2418⟩,⟨Z3373,(R Z7257 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4598,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5998,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R Z6839 u98 98) u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z7771 u99 99),(R Z321 u8 8)⟩,⟨(R Z1145 u85 85),(R Z4976 u124 124),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z6185,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z6987,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,(R Z4144 u14 14),Z512,Z512⟩,⟨Z1331,(R (R Z5135 u14 14) u124 124),Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R (R Z6429 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u128 Z3195 128),(R Z7129 u98 98),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z742,Z4364,Z742,Z742⟩,⟨(R Z1495 u85 85),Z5441,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z6718 u21 21) u85 85),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨Z3417,Z7318,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R (R (R Z7597 u21 21) u85 85) u99 99),(R u1 Z99 1)⟩,⟨Z1000,Z4652,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6048,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2806,Z6887,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z391 72),Z3861,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1182,(R Z5062 u14 14),Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6238,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),Z7034,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4182 u14 14),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u27 Z1367 27),(R Z5164 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6496 u98 98),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u128 Z3246 128),Z7180,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4420,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1524 u14 14),(R Z5547 u120 120),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2561,Z6743,Z2561,Z2561⟩,⟨Z3479,(R Z7343 u98 98),Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R (R Z7493 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z898,Z4492,Z898,Z898⟩,⟨Z1545,(R Z5714 u124 124),Z1545,Z1545⟩,⟨(R u116 Z2676 116),Z6777,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3745,(R Z7655 u99 99),(R Z167 u8 8)⟩,⟨(R u116 Z1033 116),Z4708,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,Z6095,Z1822,Z1822⟩,⟨Z2850,(R Z6922 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z441 65),Z3954,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1216,(R Z5088 u14 14),Z1216,Z1216⟩,⟨Z2064,(R Z6364 u98 98),Z2064,Z2064⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7082 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z656,Z4260,Z656,Z656⟩,⟨(R u91 Z1392 91),Z5201,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R Z6571 u99 99),Z2382,Z2382⟩,⟨Z3337,Z7230,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R Z7531 u99 99),(R u65 Z29 65)⟩,⟨Z924,Z4552,Z924,Z924⟩,⟨(R u27 Z1570 27),Z5976,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2729 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3786,Z7724,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1133,(R Z4933 u120 120),Z1133,Z1133⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6136 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2915 57),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z497,(R Z4112 u124 124),Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5106 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2159 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3149 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨(R u91 Z1425 91),Z5363,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6622,Z2431,Z2431⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7576 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),(R Z4612 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u16 Z1620 16),Z6010,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2778 u38 38),(R Z6846 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u72 Z331 72),Z3829,(R Z7789 u99 99),(R u72 Z331 72)⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨(R u101 Z1934 101),(R Z6194 u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2936 121),(R Z6996 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4154 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1350,(R Z5141 u14 14),Z1350,Z1350⟩,⟨(R u108 Z2256 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3209 u110 110),(R Z7137 u99 99),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z763,Z4380,Z763,Z763⟩,⟨Z1500,(R Z5460 u120 120),Z1500,Z1500⟩,⟨(R u57 Z2499 57),Z6723,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3433,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R (R Z7607 u21 21) u85 85),(R u1 Z104 1)⟩,⟨(R Z1011 u52 52),(R Z4660 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6052 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2811,(R Z6892 u99 99),Z2811,Z2811⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3866,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1194,(R (R Z5069 u14 14) u120 120),Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R (R Z6244 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2954 57),Z7041,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z579,Z4196,Z579,Z579⟩,⟨(R u27 Z1375 27),(R (R Z5174 u14 14) u120 120),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2290 37),(R (R Z6534 u98 98) u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3263,Z7204,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4436,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1528,(R (R Z5581 u120 120) u124 124),Z1528,Z1528⟩,⟨(R Z2565 u52 52),Z6752,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3491,(R Z7359 u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7501,(R u1 Z16 1)⟩,⟨Z906,Z4508,Z906,Z906⟩,⟨Z1549,(R Z5784 u120 120),Z1549,Z1549⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),(R Z6796 u98 98),(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z178 72),Z3750,Z7664,(R u72 Z178 72)⟩,⟨Z1095,(R Z4720 u120 120),Z1095,Z1095⟩,⟨(R Z1840 u44 44),Z6113,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2856 u120 120),Z6930,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,⟨(R Z1225 u8 8),(R Z5093 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2093 121),Z6369,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7086 u99 99),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z669,Z4276,Z669,Z669⟩,⟨(R u27 Z1396 27),Z5258,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R Z6584 u99 99),Z2401,Z2401⟩,⟨Z3343,(R Z7238 u98 98),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z7541,(R u65 Z33 65)⟩,⟨Z930,Z4564,Z930,Z930⟩,⟨(R u91 Z1584 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),Z6824,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3792,(R (R Z7738 u98 98) u99 99),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1137,Z4945,Z1137,Z1137⟩,⟨(R u101 Z1892 101),Z6159,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2923 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z501,(R Z4126 u14 14),Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5111 u14 14) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2188,Z2188⟩,⟨(R u46 Z3168 46),Z7113,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u16 Z728 16),Z4336,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨Z2435,Z6684,Z2435,Z2435⟩,⟨Z3386,Z7290,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R (R Z7583 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4626,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1636 128),Z6023,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2797,(R Z6854 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z335 72),Z3835,Z7815,(R u72 Z335 72)⟩,⟨Z1158,(R Z5017 u120 120),Z1158,Z1158⟩,⟨Z1958,(R Z6198 u99 99),Z1958,Z1958⟩,⟨(R u121 Z2942 121),(R Z7004 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4164 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1354,(R (R Z5153 u14 14) u120 120),Z1354,Z1354⟩,⟨(R u108 Z2264 108),(R Z6454 u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3233 u64 64),Z7147,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z768,Z4395,Z768,Z768⟩,⟨Z1505,(R Z5490 u120 120),Z1505,Z1505⟩,⟨(R u121 Z2529 121),Z6731,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3443,(R (R Z7330 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7625 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R Z1015 u52 52),Z4676,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1733 u38 38),(R Z6065 u99 99),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2816,Z6899,Z2816,Z2816⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3875,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1198 u85 85),(R Z5074 u14 14),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R Z6256 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),Z7048,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4212,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1379 91),(R (R Z5180 u14 14) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),(R Z6540 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u128 Z3306 128),Z7212,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z830,Z4448,Z830,Z830⟩,⟨Z1532,Z5602,Z1532,Z1532⟩,⟨(R u116 Z2578 116),Z6756,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3510,(R Z7367 u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7509,(R u65 Z21 65)⟩,⟨Z910,Z4524,Z910,Z910⟩,⟨Z1553,Z5953,Z1553,Z1553⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z6804,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z185 72),Z3757,Z7685,(R u72 Z185 72)⟩,⟨Z1109,(R Z4904 u14 14),Z1109,Z1109⟩,⟨(R u108 Z1862 108),(R (R Z6119 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2863,(R Z6949 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R Z481 u14 14),Z4084,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1232,(R (R Z5098 u14 14) u120 120),Z1232,Z1232⟩,⟨Z2117,Z6389,Z2117,Z2117⟩,⟨(R u57 Z3112 57),Z7093,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z4290,Z705,Z705⟩,⟨(R u27 Z1400 27),(R Z5295 u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R Z6594 u99 99),Z2406,Z2406⟩,⟨Z3355,(R Z7249 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7559,(R u1 Z37 1)⟩,⟨Z934,(R Z4580 u124 124),Z934,Z934⟩,⟨(R u91 Z1591 91),(R Z5990 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2758,(R Z6830 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z289 72),Z3814,(R Z7746 u98 98),(R u72 Z289 72)⟩,⟨Z1141,(R Z4963 u124 124),Z1141,Z1141⟩,⟨(R u101 Z1896 101),(R (R Z6181 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2928 57),Z6977,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z508,(R Z4134 u14 14),Z508,Z508⟩,⟨Z1307,(R (R Z5123 u14 14) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2197 108),(R (R Z6417 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3180 u64 64),(R Z7119 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z733 16),Z4348,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1476,(R Z5428 u124 124),Z1476,Z1476⟩,⟨(R u46 (R u16 Z2450 16) 46),Z6713,(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3403,(R Z7311 u99 99),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R (R (R Z7589 u21 21) u85 85) u98 98),(R u1 Z89 1)⟩,⟨Z989,(R Z4640 u124 124),Z989,Z989⟩,⟨(R u128 Z1647 128),Z6038,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2802 u120 120),Z6876,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3854,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1173,(R Z5057 u14 14),Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z6204,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,Z7013,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4174 u14 14) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1358,(R Z5159 u14 14),Z1358,Z1358⟩,⟨(R (R u108 Z2273 108) u124 124),Z6461,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u128 Z3239 128),Z7170,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4404,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,Z5514,Z1513,Z1513⟩,⟨Z2548,Z6737,Z2548,Z2548⟩,⟨Z3469,Z7335,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7640,Z141⟩,⟨(R u116 Z1022 116),(R Z4684 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1773,Z6070,Z1773,Z1773⟩,⟨Z2824,(R Z6907 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1202,(R Z5079 u14 14),Z1202,Z1202⟩,⟨(R (R Z2033 u8 8) u38 38),Z6286,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4228,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),(R Z5185 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2332 46),(R Z6558 u98 98),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R (R Z7217 u21 21) u85 85) u98 98),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u65 Z859 65),Z4464,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z5653,Z1537,Z1537⟩,⟨Z2594,Z6765,Z2594,Z2594⟩,⟨Z3539,Z7375,Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43680 ok43680)
