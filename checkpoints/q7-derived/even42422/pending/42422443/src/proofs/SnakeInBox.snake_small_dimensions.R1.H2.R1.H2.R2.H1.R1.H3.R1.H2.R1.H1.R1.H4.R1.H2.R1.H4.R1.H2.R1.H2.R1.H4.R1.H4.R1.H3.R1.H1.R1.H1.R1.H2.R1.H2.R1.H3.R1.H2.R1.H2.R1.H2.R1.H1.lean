import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s43558 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473689) (lf 891809487940616206) (lf 155655)) (node (lf 95119098552483) (lf 1134999474403246120) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567481) (lf 7379508363183486566428) (lf 70922862567481) (lf 70922862567481)) (node (lf 125909316706469) (lf 936847139790258212) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 8707863083279293595668) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 1144021520219095098) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1080962874132398132) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441600868458) (lf 999907975236206643) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 117110136348821) (lf 3416479) (lf 7231970450385677025328) (lf 117110136348821)) (node (lf 33538661720085) (lf 1144040762276560998) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 74775381041160) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 6936714436824497684488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537361557) (lf 1080947482781679640) (lf 10537361557) (lf 10537361557)) (node (lf 138001394393243) (lf 102264245846074) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 114357195898894) (lf 8255135771) (lf 8255135771)) (node (lf 2089087) (lf 6493992581253686394892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3309861) (lf 936857579513495566) (lf 1597579)) (node (lf 3154452519) (lf 125355869429860) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 963856088607408156) (lf 1614019) (lf 1614019)) (node (lf 1892579) (lf 891811144321777712) (lf 1892579) (lf 1892579))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 7231970438291049119770) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 1135012668542779456) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 9372062987713613070400) (lf 1695939) (lf 1695939)) (node (lf 17114734827) (lf 1112518864292118608) (lf 17114734827) (lf 17114734827))) (node (node (lf 14429642899) (lf 92368641548328) (lf 8707800048277673082928) (lf 14429642899)) (node (lf 516147) (lf 94568470151196) (lf 516147) (lf 516147)) (node (lf 1531287650685304852) (lf 806241099718197260) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549845) (lf 7674692286165279014920) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684861589) (lf 837755301926486044) (lf 12684861589) (lf 12684861589)) (node (lf 11658630518499585720348) (lf 117657408634966) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1135026967093543068) (lf 891811142442729492) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70926889590897) (lf 7305757406889440149516) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 693635715065659412) (lf 1006706695)) (node (lf 26940786647049) (lf 107214061436974) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 837761896110571560) (lf 1630279) (lf 1630279)) (node (lf 16175112393) (lf 882808893070671932) (lf 16175112393) (lf 16175112393))) (node (node (lf 11879456909) (lf 3457381) (lf 8707800036183045177370) (lf 11879456909)) (node (lf 1369155863667154984) (lf 116561319559252) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 13758931085) (lf 74770213355528) (lf 13758931085) (lf 13758931085)) (node (lf 70926084186193) (lf 630578723212591112) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268876937) (lf 116561319952468) (lf 936852085176664124) (lf 10268876937)) (node (lf 1368215) (lf 1026907586123563038) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 1112503466565697548) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583224) (lf 8707863076682223829000) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10671595665) (lf 94568604327966) (lf 10671595665) (lf 10671595665)) (node (lf 139101174472877) (lf 7379400274593406222360) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144036915530023070) (lf 792718200235491354) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3318163) (lf 936825696897597452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666164743) (lf 3506491) (lf 7305757411287486660628) (lf 22541666164743)) (node (lf 11342749833) (lf 1116999922052169780) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 1135009372222488634) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742819) (lf 103366106546236) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 3375473) (lf 846766898489557028) (lf 14161240211)) (node (lf 132504104607889) (lf 131950724382816) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827023) (lf 846775145363636232) (lf 1827023) (lf 1827023)) (node (lf 958547) (lf 7231790284410349322248) (lf 958547) (lf 958547))) (node (node (lf 10404224882845128286226) (lf 139651064135806) (lf 936857582734803014) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 11543904352) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 98416625664014) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 6936642381429482881036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2617548835) (lf 1144021518340046878) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 7895918118056491204636) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 1112511164086730778) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 846761396367736846) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1161964990027153414) (lf 3195163) (lf 96765613572110) (lf 1161964990027153414)) (node (lf 125905692598437) (lf 95669055479854) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705568816) (lf 9150395794262824747036) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 98417297588260) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155211) (lf 3424585) (lf 7231862351899992031258) (lf 1155211)) (node (lf 103915460010125) (lf 954870336271843392) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 900822186498523194) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639725) (lf 1062958375723958342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 83572212391960) (lf 8707709976285125509168) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1135039060579942512) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 76969236611084) (lf 5839151123) (lf 5839151123)) (node (lf 8121131093) (lf 8191093033839028895752) (lf 8121131093) (lf 8121131093))) (node (node (lf 86322065875085) (lf 1134990678310223896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 1135009370343440442) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794203) (lf 129754385448974) (lf 1794203) (lf 1794203)) (node (lf 17114587327) (lf 7674584201973245181964) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 999913472794427406) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 131954482970736) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 1116978477548699676) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 936845487502917680) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 8707709964190497603610) (lf 7527046286980775231620)) (node (lf 11142112670088899641358) (lf 109960491696200) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794243) (lf 1144050653250650208) (lf 1794243) (lf 1794243)) (node (lf 17114734767) (lf 135804585246814) (lf 17114734767) (lf 17114734767))) (node (node (lf 7895918115861830975622) (lf 13087637648) (lf 1062946277673500720) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 900805697045331996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916693) (lf 846775145632071692) (lf 14295916693) (lf 14295916693)) (node (lf 16443416757) (lf 7305793433487435923464) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636696870927) (lf 900827138327379996) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696718364) (lf 125353990062176) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332690034719) (lf 1112503467102568468) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889525313) (lf 846753704350023692) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 10920724715757726105608) (lf 1135014320159031342) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217785703672605851654) (lf 810743601981456430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369576617) (lf 891816092325429308) (lf 15369576617) (lf 15369576617))) (node (node (lf 114910844559497) (lf 3408231) (lf 6936768495413189017636) (lf 114910844559497)) (node (lf 106114751783081) (lf 1144030866671910996) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 806225706286743560) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706608) (lf 792708304429236232) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10268876937) (lf 13087408224) (lf 7674737355146901635140) (lf 10268876937)) (node (lf 3825639465) (lf 783718703803252776) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 1112511163147206668) (lf 14967038163) (lf 14967038163)) (node (lf 2039993) (lf 693631310173945868) (lf 2039993) (lf 2039993))) (node (node (lf 12953313425) (lf 864777999202385950) (lf 12953313425) (lf 12953313425)) (node (lf 139100905971869) (lf 9150287705672744402968) (lf 139100905971869) (lf 139100905971869)) (node (lf 193522637217886) (lf 846761396367941658) (lf 193522637217886) (lf 193522637217886)) (node (lf 3449251) (lf 693635708220506126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728839174) (lf 3309885) (lf 846758102396534804) (lf 1188989886728839174)) (node (lf 12416524425) (lf 864793392365174842) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 136350985551968) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 1112497972765573188) (lf 1007723) (lf 1007723))) (node (node (lf 46730922074131) (lf 3391859) (lf 8707745998485074772004) (lf 46730922074131)) (node (lf 8855301943827363070096) (lf 138547794247776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12396716473473078771784) (lf 1112496869227397128) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 811091) (lf 8707529810309797806088) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148690) (lf 878294296514854936) (lf 8707863116264642429008) (lf 10404369013426501148690)) (node (lf 12416524441) (lf 139649520631934) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 96760446189582) (lf 16711852185) (lf 16711852185)) (node (lf 70926889558125) (lf 8191020978444014092300) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11208532131) (lf 878300894658461736) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 774711505353768988) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 135800021843994) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 1062934181702746126) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 999902477677985806) (lf 1335429)) (node (lf 6641602578041397330052) (lf 102266125246522) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 8855274910680699322396) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079461) (lf 846775148047990832) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 17985404941) (lf 3260747) (lf 738675009874329626) (lf 17985404941)) (node (lf 846773498580074636) (lf 107215269396544) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 8855392024062220468288) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 108863664685126) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677910035) (lf 105562444947520) (lf 8191237171017337569328) (lf 1677910035)) (node (lf 134702322458773) (lf 1135043458626453624) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 806225706555179020) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 7231916385199915925512) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537312397) (lf 711654512359882780) (lf 10537312397) (lf 10537312397)) (node (lf 35738222026781) (lf 1080969473349779520) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 16576937998) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841377) (lf 6936768482219049484300) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 122054381387790) (lf 13221568645)) (node (lf 15503515811) (lf 138551552737404) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259681833026) (lf 9372026939125384740892) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15504023721) (lf 999895882286219312) (lf 15504023721) (lf 15504023721))) (node (node (lf 1215997190170861574) (lf 3162463) (lf 8191237158922709663770) (lf 1215997190170861574)) (node (lf 1450033) (lf 1080973874818842696) (lf 1450033) (lf 1450033)) (node (lf 1925259) (lf 98416223772692) (lf 1925259) (lf 1925259)) (node (lf 17114456239) (lf 6051162634893771505672) (lf 17114456239) (lf 17114456239))) (node (node (lf 1261021641035644936) (lf 107214464483380) (lf 8707746011679214305340) (lf 1261021641035644936)) (node (lf 1515671) (lf 1080949682140479516) (lf 1515671) (lf 1515671)) (node (lf 2007253) (lf 882782500765073420) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 882780302345797640) (lf 974935) (lf 974935))) (node (node (lf 10551960982613777399830) (lf 1026927927893983260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399665325) (lf 139647641436256) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938719) (lf 1112518860265586708) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926620958785) (lf 8707745985290935238668) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 6936768486617095995412) (lf 79187223900077411688054791)) (node (lf 97318121824393) (lf 878307492533633076) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 837768498280611892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711753897) (lf 936852088599216188) (lf 16711753897) (lf 16711753897))) (node (node (lf 1812111379) (lf 3539303) (lf 8191147092427720228900) (lf 1812111379)) (node (lf 106114751766697) (lf 1117010368419266646) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 738665109102297096) (lf 6375989319) (lf 6375989319)) (node (lf 1974481) (lf 936823494652575752) (lf 1974481) (lf 1974481))) (node (node (lf 1269787) (lf 126456924602470) (lf 8191291225207982391364) (lf 1269787)) (node (lf 4362543129) (lf 954855489643642920) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 76974404296716) (lf 14430036119) (lf 14430036119)) (node (lf 8255266875) (lf 882782497342078988) (lf 8255266875) (lf 8255266875))) (node (node (lf 12953264273) (lf 954870333990141982) (lf 12953264273) (lf 12953264273)) (node (lf 9298023808194401632412) (lf 7379508360984463310872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 882803943590625306) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 882786895388639246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 3473729) (lf 8707745989688981749780) (lf 110512261111943)) (node (lf 7181131811) (lf 107214866743354) (lf 7181131811) (lf 7181131811)) (node (lf 114912455614601) (lf 1144046258291196016) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925347) (lf 1062957276212330564) (lf 1925347) (lf 1925347))) (node (node (lf 46731190542357) (lf 3408249) (lf 8707755005684329529380) (lf 46731190542357)) (node (lf 417827) (lf 1080989264223535204) (lf 417827) (lf 417827)) (node (lf 1513271053890756680) (lf 936847137911209992) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056437) (lf 6936669400828223897608) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 878297595049787416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228358203) (lf 1026916382216585262) (lf 4228358203) (lf 4228358203)) (node (lf 136353804877976) (lf 103366105989134) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599021) (lf 6493947545257412608012) (lf 16980599021) (lf 16980599021))) (node (node (lf 29139809902627) (lf 878307491728326696) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 837764099160358940) (lf 12819325103) (lf 12819325103)) (node (lf 13134568224772871192612) (lf 846775147242684452) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293455) (lf 882795691481792526) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 936856480001851406) (lf 1335431)) (node (lf 8412526040113556504708) (lf 109964250415176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8855301932278463594524) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 882803945067020336) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3211601) (lf 7674638252865355120666) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 1080969473014235200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679555) (lf 1144019866924875840) (lf 1679555) (lf 1679555)) (node (lf 8855504637150434525356) (lf 1112511167710609488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563219) (lf 85771571191836) (lf 8191246178216592326704) (lf 2080563219)) (node (lf 9002839869819446395028) (lf 702645114417414168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 806234502648332300) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 8707655911099364409352) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286285) (lf 107213927710748) (lf 1286285) (lf 1286285)) (node (lf 68723570860061) (lf 109960827240520) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553096569036) (lf 846758097833058324) (lf 138553096569036) (lf 138553096569036)) (node (lf 70927023808577) (lf 8191147079233580695564) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 6936669407425293664276) (lf 11074183301)) (node (lf 26940786663461) (lf 864786795295408174) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 1080958479844114472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999689) (lf 98418102894640) (lf 16711999689) (lf 16711999689))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 8191246166121964421146) (lf 9961593105864873598982)) (node (lf 62126769446953) (lf 1135017070347386952) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 129754385539180) (lf 15906513101) (lf 15906513101)) (node (lf 1144046262452601006) (lf 7305541231908302716936) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 10268893333) (lf 107215269789760) (lf 8707755018878469062716) (lf 10268893333)) (node (lf 1466519) (lf 864777999537930270) (lf 1466519) (lf 1466519)) (node (lf 16443416725) (lf 891789700019830796) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 891787501600555016) (lf 2023639) (lf 2023639))) (node (node (lf 14966579351) (lf 1116999920441557020) (lf 14966579351) (lf 14966579351)) (node (lf 106115557138605) (lf 1144050654458658936) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 135799619190804) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 8191147083631627206676) (lf 13355901063)) (node (lf 97318121808009) (lf 107214464090164) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 1135006073687605300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117019166727536808) (lf 999902483382517820) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10134659219) (lf 3260781) (lf 7305757420083579682852) (lf 10134659219)) (node (lf 132504104607917) (lf 125353654517856) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966989007) (lf 806241099449761800) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 5682263782215928414216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673615379) (lf 136352529252472) (lf 999906878006476868) (lf 32437673615379)) (node (lf 8120639513) (lf 95669055520814) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 81367283171342) (lf 14430150857) (lf 14430150857)) (node (lf 16980598971) (lf 1062926485121253388) (lf 16980598971) (lf 16980598971))) (node (node (lf 105563720745104) (lf 1026927928028200990) (lf 105563720745104) (lf 105563720745104)) (node (lf 4362592315) (lf 6198817663272125448220) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 891811142845382682) (lf 15369789603) (lf 15369789603)) (node (lf 3227913) (lf 1062930883167813646) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 891794098670321684) (lf 110511187435657)) (node (lf 163834346553378) (lf 1116999922454822970) (lf 163834346553378) (lf 163834346553378)) (node (lf 14027399365) (lf 864790090944610356) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478821) (lf 936857579513495603) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10182981046451145187346) (lf 3506553) (lf 936838891037130788) (lf 10182981046451145187346)) (node (lf 1466531) (lf 1144039662764933220) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 1062924286098300936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056439) (lf 8191047997842755108872) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 954870333587488792) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341787) (lf 98965710962740) (lf 4228341787) (lf 4228341787)) (node (lf 6376087635) (lf 108863664209934) (lf 6376087635) (lf 6376087635)) (node (lf 139104664527037) (lf 7674539165976971395084) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1315079681179164706) (lf 1080956278874701864) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 17114325167) (lf 1135001674567352348) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 1112496871106445348) (lf 15369789637) (lf 15369789637)) (node (lf 3227925) (lf 1062939679260966926) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 936845484885409806) (lf 286727)) (node (lf 99517145063587) (lf 1135014319756378152) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 7822230220953321111580) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 1112503468176310308) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 1062930884510711828) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 900825487919087680) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 1116991671688233012) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 999907980940656710) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 7305757426680649449520) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 1117024658312331376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 98415418540040) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 1080971123154092056) (lf 10537361549) (lf 10537361549)) (node (lf 855787295844221082) (lf 1026922979286351930) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827035) (lf 135803645329422) (lf 1827035) (lf 1827035)) (node (lf 70927023595583) (lf 6936714439023520940044) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1335443) (lf 3326245) (lf 999907975236206606) (lf 1335443)) (node (lf 6912548903) (lf 125357413204068) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 15504007367) (lf 1112497971423395888) (lf 15504007367) (lf 15504007367))) (node (node (lf 7526974222789667537028) (lf 3473749) (lf 7305757414586021543962) (lf 7526974222789667537028)) (node (lf 34637904994319) (lf 1135014321366990912) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794255) (lf 1080973869248675912) (lf 1794255) (lf 1794255)) (node (lf 17114734823) (lf 114361222824016) (lf 17114734823) (lf 17114734823))) (node (node (lf 10671546503) (lf 107213659177000) (lf 936845488106897456) (lf 10671546503)) (node (lf 417831) (lf 810733704497758236) (lf 417831) (lf 417831)) (node (lf 1531287650685190164) (lf 792710508217499660) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549813) (lf 8191201120230085984264) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 864776899690758172) (lf 12684861581) (lf 12684861581)) (node (lf 11658900736126696767540) (lf 1117010364996714582) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138552693850268) (lf 936830091722645524) (lf 138552693850268) (lf 138552693850268)) (node (lf 70926889590881) (lf 7674692288364302270476) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 6493992585651732906004) (lf 1543577607)) (node (lf 31338833158153) (lf 1080959577409585198) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 864783493874843688) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112361) (lf 882808889044140092) (lf 16175112361) (lf 16175112361))) (node (node (lf 14026940557) (lf 3506533) (lf 936833393478991898) (lf 14026940557)) (node (lf 97318524526761) (lf 1080980471888609364) (lf 97318524526761) (lf 97318524526761)) (node (lf 1941709) (lf 98415417606152) (lf 1941709) (lf 1941709)) (node (lf 70926084186161) (lf 666607512983814152) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12416393365) (lf 117657408987222) (lf 8707863105269526151228) (lf 12416393365)) (node (lf 2023591) (lf 1116979578671136798) (lf 2023591) (lf 2023591)) (node (lf 52232641470535) (lf 999876089398845452) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693423836756623416) (lf 999873892657643528) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12953313437) (lf 107213927727134) (lf 12953313437) (lf 12953313437)) (node (lf 139101174472861) (lf 7822122132363240767512) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144036915261587614) (lf 806241100657721370) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326211) (lf 8707863078881247084556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 7674692292762348781588) (lf 40134926082057)) (node (lf 101716705222793) (lf 1135014320561684532) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 105564659777600) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255283307) (lf 103362683920444) (lf 8255283307) (lf 8255283307))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 8855301943827497320616) (lf 131954482479200) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1712209) (lf 846751504722788360) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 7305577260705321746440) (lf 958515) (lf 958515))) (node (node (lf 10404368998033204142098) (lf 702645114081869848) (lf 8707863110767084290118) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 125355869470820) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 135800021008398) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 94569275416616) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 711654509474201628) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 1062947928685772826) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260685) (lf 882790193923571726) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 882808885621522446) (lf 1106053)) (node (lf 99517145063557) (lf 107214062059566) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575613) (lf 9371756723147742019612) (lf 12953575613) (lf 12953575613)) (node (lf 16443547813) (lf 90168544387108) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269899) (lf 3162443) (lf 7305649328194964455450) (lf 1269899)) (node (lf 130304812884133) (lf 963875882702389312) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646729) (lf 8855473085556978401338) (lf 1646729) (lf 1646729)) (node (lf 139104396091621) (lf 1062958371697426502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 85771235647516) (lf 846773495559323696) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1144046256076603504) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 98415686041612) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 8707601867903835865096) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537361557) (lf 1135014318682636312) (lf 10537361557) (lf 10537361557)) (node (lf 1126004372998078618) (lf 900825488254632000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070931) (lf 135805524606990) (lf 14967070931) (lf 14967070931)) (node (lf 1148555360443547838) (lf 8191093036038052151308) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 1062963868517138446) (lf 9463472261)) (node (lf 11745435815) (lf 136350985707640) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 1144000075715575836) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 1112503468981616688) (lf 15504007367) (lf 15504007367))) (node (node (lf 25840603750407) (lf 3424599) (lf 846761400931418138) (lf 25840603750407)) (node (lf 11879702695) (lf 109964249792584) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 9372063014101892137072) (lf 1925315) (lf 1925315)) (node (lf 17114685671) (lf 630578715562180616) (lf 17114685671) (lf 17114685671))) (node (node (lf 1253401) (lf 95667176431662) (lf 7305793462074738245692) (lf 1253401)) (node (lf 1515699) (lf 954848892573876252) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 846753703746043916) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 7674728314962298044424) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 963856091493089308) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 131951059927136) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 1062930883168067604) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 7305793435686459179020) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 8191093040436098662420) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 1144021519413788718) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217821732469624815622) (lf 837765199745728558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081609) (lf 891816088298897468) (lf 16712081609) (lf 16712081609))) (node (node (lf 14027202705) (lf 3424615) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 97318524493969) (lf 117657073090646) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465223) (lf 693629112828510216) (lf 5436465223) (lf 5436465223)) (node (lf 1974509) (lf 846751500762988552) (lf 1974509) (lf 1974509))) (node (node (lf 12416393353) (lf 125353990381668) (lf 8191246189211708604484) (lf 12416393353)) (node (lf 3825639449) (lf 810740301567524904) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 1062926485121556492) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 738667307118739468) (lf 2056315) (lf 2056315))) (node (node (lf 10537345169) (lf 878307491057238046) (lf 10537345169) (lf 10537345169)) (node (lf 139100905906333) (lf 864785696656195608) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088922192) (lf 846775146571595802) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3482023) (lf 738671705165299726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989886728962057) (lf 3350935) (lf 7305793440084505690132) (lf 1188989886728962057)) (node (lf 6789194545579406164104) (lf 878307492936286266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 139649520484448) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 936856486645727300) (lf 1941739) (lf 1941739))) (node (node (lf 46731190509587) (lf 3506547) (lf 882795695508586532) (lf 46731190509587)) (node (lf 1466419) (lf 138551552344160) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076936) (lf 891787497708085256) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 811059) (lf 666607520231620616) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 94568201674776) (lf 999913475076243536) (lf 102815008792731)) (node (lf 16711622825) (lf 810743600102408238) (lf 16711622825) (lf 16711622825)) (node (lf 16711753881) (lf 98418102239246) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 8707529812508821061644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15235063971) (lf 837761898996252712) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 7379454319987958022172) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 792723697793630244) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211535) (lf 84670985486350) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1062952873400696846) (lf 1597573)) (node (lf 8412526040113757855906) (lf 107214867365946) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559217) (lf 7379562406379015110684) (lf 12953559217) (lf 12953559217)) (node (lf 130307497435301) (lf 846773494955343920) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2195469) (lf 3293515) (lf 6936768489915630878746) (lf 2195469)) (node (lf 1062952877965025444) (lf 1026926277485690944) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 1026926274868412480) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 108860242059334) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 83572548526104) (lf 8707746005082144538672) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 1144050654123114616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 806229005090111500) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7305703361494888349704) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861589) (lf 756690508633669660) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311931) (lf 1116998270368809024) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 806229005626982420) (lf 16846119067) (lf 16846119067)) (node (lf 70927023841345) (lf 7231916387398939181068) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 129750962896910) (lf 10000375941)) (node (lf 15503581351) (lf 139649520590974) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487139394) (lf 1080958479173025822) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712081639) (lf 1062947930162167856) (lf 16712081639) (lf 16712081639))) (node (node (lf 1216014782356905990) (lf 3318163) (lf 8707745992987516633114) (lf 1216014782356905990)) (node (lf 35737416622121) (lf 1117002668079775816) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 98417297514532) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144046262452797646) (lf 6493884492663606050824) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1261038683667218452) (lf 102264246198330) (lf 882808889648119868) (lf 1261038683667218452)) (node (lf 2023609) (lf 1116978479159509020) (lf 2023609) (lf 2023609)) (node (lf 1745045) (lf 1112496869495832588) (lf 1745045) (lf 1745045)) (node (lf 2040055) (lf 7674737322161552801800) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 1080949681804935196) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021045) (lf 1144039659342381156) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 81372450807828) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926084087873) (lf 882782501369053196) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 7231916391796985692180) (lf 10134560903)) (node (lf 11879653543) (lf 900818890849321012) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 900818893063913524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664420122824) (lf 936852084572684348) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1812127763) (lf 3178861) (lf 8707655926492527198244) (lf 1812127763)) (node (lf 97318390276241) (lf 1135024766928781398) (lf 97318390276241) (lf 97318390276241)) (node (lf 5302181903) (lf 806234502379896840) (lf 5302181903) (lf 5302181903)) (node (lf 1974449) (lf 999873890375286792) (lf 1974449) (lf 1974449))) (node (node (lf 17044376608787) (lf 131951060148336) (lf 8707800059272789360708) (lf 17044376608787)) (node (lf 8120705081) (lf 963862688898400296) (lf 8120705081) (lf 8120705081)) (node (lf 122609976631495) (lf 98415686975500) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114833147) (lf 891789696731037708) (lf 17114833147) (lf 17114833147))) (node (node (lf 864778000343957648) (lf 963877533244899358) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 9298010295745849426076) (lf 8855301930079440338968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181475939) (lf 882790197346467866) (lf 7181475939) (lf 7181475939)) (node (lf 3490055) (lf 891794094777597966) (lf 3490055) (lf 3490055)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 7674737328758622568468) (lf 92918464454789)) (node (lf 163831125229602) (lf 1080966174479351866) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646791) (lf 1144050656337707128) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 1112518863486812228) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 3424633) (lf 891802894763343908) (lf 46732801155093)) (node (lf 417811) (lf 1080989267981631588) (lf 417811) (lf 417811)) (node (lf 132505178546321) (lf 936823497270362120) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007267) (lf 7231817306008113594376) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 837753102903230488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638710399003) (lf 837768496401563700) (lf 34638710399003) (lf 34638710399003)) (node (lf 136353804779672) (lf 107764152565774) (lf 136353804779672) (lf 136353804779672)) (node (lf 139105067180221) (lf 6936669403027247153164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528088969251) (lf 963877533915988008) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 864785696924631068) (lf 12819325087) (lf 12819325087)) (node (lf 13134604253569890156580) (lf 882795691481915428) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326223) (lf 891802890870751246) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 999906875724562446) (lf 1597575)) (node (lf 8412526040113757855876) (lf 116561320181844) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 9150449837458353291292) (lf 565315) (lf 565315)) (node (lf 1612353544697692198) (lf 882802291974373424) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 95117487743109) (lf 3244369) (lf 8191147086930162090010) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 1080971125838446656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794253) (lf 9150666030031676768320) (lf 1794253) (lf 1794253)) (node (lf 9298240007368015970476) (lf 1062963868517138483) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838725143) (lf 107212853870620) (lf 8707755012281399296048) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 810731505474502680) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 738667312688955404) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 792708309798223880) (lf 16712114389) (lf 16712114389))) (node (node (lf 1548445) (lf 783712106397941788) (lf 1548445) (lf 1548445)) (node (lf 35738221977629) (lf 1080973871396290632) (lf 35738221977629) (lf 35738221977629)) (node (lf 119860996178076) (lf 846758101792555028) (lf 119860996178076) (lf 119860996178076)) (node (lf 70927023743073) (lf 8707655913298387664908) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 7231817312605183361044) (lf 13221666949)) (node (lf 22542605918217) (lf 878307492130979886) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 7084333443002902364200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999657) (lf 96765614153776) (lf 16711999657) (lf 16711999657))) (node (node (lf 9731940489) (lf 3539297) (lf 8707755000186771390490) (lf 9731940489)) (node (lf 1369129474381430824) (lf 1144024265844047944) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14027432077) (lf 806221308240166920) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262184165550) (lf 7674476113383164837896) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 84122774184073) (lf 109960827592776) (lf 891816088902877244) (lf 84122774184073)) (node (lf 1564839) (lf 900806796556959774) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 1112497969007476748) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 1144000076588236828) (lf 14966841503) (lf 14966841503)) (node (lf 106115557138589) (lf 6198808653873847435288) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144036915530088654) (lf 738675004706947098) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227907) (lf 891789700623810572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 8707655917696434176020) (lf 13356032135)) (node (lf 11879653541) (lf 1080962875944468532) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 864793394579767354) (lf 1646665) (lf 1646665)) (node (lf 1117024664419893416) (lf 1112511166368432188) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10403094675) (lf 3309933) (lf 7674692301558441803812) (lf 10403094675)) (node (lf 132503030833297) (lf 125357412614240) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712335) (lf 792708309194244104) (lf 1712335) (lf 1712335)) (node (lf 16174948529) (lf 6051198663690790535176) (lf 16174948529) (lf 16174948529))) (node (node (lf 50029859659795) (lf 138548129915004) (lf 1062957272789778500) (lf 50029859659795)) (node (lf 12953526453) (lf 98967590404148) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 98416222961678) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 76974403993612) (lf 17114816731) (lf 17114816731))) (node (node (lf 105563720712336) (lf 1080971123556745246) (lf 105563720712336) (lf 105563720712336)) (node (lf 4362592303) (lf 774706007795548188) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 1112497969947000858) (lf 15772475619) (lf 15772475619)) (node (lf 3326217) (lf 81372450553870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 8191291198819703324692) (lf 110512261177481)) (node (lf 1342130966965370914) (lf 1135009370007896122) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399365) (lf 8855301945472603127860) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930661) (lf 936857586157355078) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645553156114) (lf 3187075) (lf 8707863092075386617892) (lf 10182981059645553156114)) (node (lf 1466515) (lf 1080990367493259366) (lf 1466515) (lf 1466515)) (node (lf 1080978823360118928) (lf 1062947927477813256) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056403) (lf 8707556831907562078216) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 83572212629528) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254873627) (lf 1080962876280012852) (lf 8254873627) (lf 8254873627)) (node (lf 8255168603) (lf 135802974158862) (lf 8255168603) (lf 8255168603)) (node (lf 16980549821) (lf 8191048000041778364428) (lf 16980549821) (lf 16980549821))) (node (node (lf 1315106069458231330) (lf 1080971124227833896) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 17114325151) (lf 7379481341585722294300) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 891802890870874148) (lf 15369789605) (lf 15369789605)) (node (lf 3375385) (lf 90168543707150) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 999895880608120846) (lf 286739)) (node (lf 99517413531813) (lf 1144006673658003496) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 810733701276532764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1062947929356861476) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3227975) (lf 6493992588950267789338) (lf 7379454317793767399558)) (node (lf 130304812916909) (lf 900827140743299136) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712329) (lf 1144013269855109172) (lf 1712329) (lf 1712329)) (node (lf 1639378441600868452) (lf 999907976914124870) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7822122132367603810436) (lf 3309953) (lf 7674692308155511570480) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 1117024662070427760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 74775381598216) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 7305649318299359805448) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 1116976279800709144) (lf 12684861595) (lf 12684861595)) (node (lf 1126004373065261234) (lf 1080966174814896186) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794259) (lf 122052099334158) (lf 1794259) (lf 1794259)) (node (lf 17114816735) (lf 7231862344203410636812) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1597587) (lf 3375401) (lf 1062958370958917646) (lf 1597587)) (node (lf 3154436131) (lf 126456924831846) (lf 3154436131) (lf 3154436131)) (node (lf 1728707) (lf 9371909845535072895004) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 936845484885434416) (lf 1892551) (lf 1892551))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7674692296060883664922) (lf 7527046280383705464964)) (node (lf 3154436111) (lf 1144019867797536832) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 1117024657037197408) (lf 1925327) (lf 1925327)) (node (lf 16175128751) (lf 135803645722704) (lf 16175128751) (lf 16175128751))) (node (node (lf 14429708439) (lf 11543904395) (lf 8707863098672456384560) (lf 14429708439)) (node (lf 417815) (lf 837755302262030364) (lf 417815) (lf 417815)) (node (lf 1745107) (lf 1112485874379390988) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 8707709954294892953608) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 878307490923020316) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767516) (lf 1135024763506229334) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1826911) (lf 936847138716516372) (lf 1826911) (lf 1826911)) (node (lf 70926889590849) (lf 8191201122429109239820) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 6936714443421567451156) (lf 2617319431)) (node (lf 31339370061833) (lf 1080971124630487086) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848834) (lf 1080956277062631464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711983305) (lf 1112496872717058108) (lf 16711983305) (lf 16711983305))) (node (node (lf 11879456905) (lf 3539301) (lf 8707863086577828479002) (lf 11879456905)) (node (lf 106114751783085) (lf 1117009268907638868) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679501) (lf 135798812950536) (lf 1679501) (lf 1679501)) (node (lf 62129722499121) (lf 693629111150690312) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253525) (lf 117660831580246) (lf 999902479959965756) (lf 1253525)) (node (lf 9076653869361316282518) (lf 1134993977180651550) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232641372183) (lf 999897532962947084) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 1062924287440945160) (lf 2040053) (lf 2040053))) (node (node (lf 10671562897) (lf 878297595452440606) (lf 10671562897) (lf 10671562897)) (node (lf 103915996946589) (lf 8412417942723020161048) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 792718204798894106) (lf 70925010329681) (lf 70925010329681)) (node (lf 3350935) (lf 999876091680899084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972293469052934) (lf 3244349) (lf 8191201126827155750932) (lf 1188972293469052934)) (node (lf 12416589993) (lf 1144013270727770164) (lf 12416589993) (lf 12416589993)) (node (lf 1477220814650114056) (lf 1080969475228827712) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 893035) (lf 135802303545404) (lf 893035) (lf 893035))) (node (node (lf 1220629) (lf 3539313) (lf 7674728330355460833316) (lf 1220629)) (node (lf 8855234388183685070992) (lf 136348770959456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192783) (lf 1112492471180820488) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931))) (node (node (lf 10404369013426501156891) (lf 702645109250031640) (lf 999907977518104646) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 131952939237488) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 90163376324622) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607277) (lf 7305577262904345001996) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 319523) (lf 107213927809064) (lf 319523) (lf 319523)) (node (lf 8523341883) (lf 8855148809891132719132) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 1112518860668239898) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293453) (lf 891797393312530446) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 891816085010481166) (lf 1138821)) (node (lf 125906229469349) (lf 98967590363188) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 7822257242551085383708) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 135800692932644) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3195211) (lf 7674584209669826576410) (lf 1155085)) (node (lf 130303739076749) (lf 963877535526600768) (lf 130303739076749) (lf 130303739076749)) (node (lf 647235) (lf 8855337980866691924032) (lf 647235) (lf 647235)) (node (lf 132507057823917) (lf 1112518863621029958) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309060) (lf 86870747275294) (lf 7305793455477668479024) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 1144046259834699888) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 76973800013836) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 738665114269679624) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361549) (lf 1143997877564981272) (lf 10537361549) (lf 10537361549)) (node (lf 1548349) (lf 963875883037933632) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 8590352398) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841401) (lf 8707601870102859120652) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 114357799878670) (lf 10000343173)) (node (lf 11342766215) (lf 136352529481848) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266882) (lf 9150666010240467468316) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175128805) (lf 999895880608145456) (lf 16175128805) (lf 16175128805))) (node (node (lf 43432789794823) (lf 3473751) (lf 7305793443383040573466) (lf 43432789794823)) (node (lf 12819243183) (lf 1026930675532202056) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 98415418466312) (lf 1925339) (lf 1925339)) (node (lf 17114652879) (lf 5460866824533992112136) (lf 17114652879) (lf 17114652879))) (node (node (lf 13745439023113) (lf 107214061830190) (lf 7674728343549600366652) (lf 13745439023113)) (node (lf 1564857) (lf 85771571429404) (lf 1564857) (lf 1564857)) (node (lf 14295916693) (lf 882782497342382092) (lf 14295916693) (lf 14295916693)) (node (lf 1040503) (lf 8191237149027105013768) (lf 1040503) (lf 1040503))) (node (node (lf 52228882882575) (lf 85771235885084) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187757) (lf 136349106503776) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690001951) (lf 1062947928283119636) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089889) (lf 7674728317161321299980) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 8707601874500905631764) (lf 4764852231)) (node (lf 92919941079177) (lf 878304193998700596) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 900815594529030190) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081577) (lf 1112497972228702268) (lf 16712081577) (lf 16712081577))) (node (node (lf 936845489248239752) (lf 3457383) (lf 7305703376888051138596) (lf 936845489248239752)) (node (lf 106114751783057) (lf 117660831187030) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376005711) (lf 806229004821676040) (lf 6376005711) (lf 6376005711)) (node (lf 16175177937) (lf 882780298318823432) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253513) (lf 125357412974692) (lf 8707755023276515573828) (lf 1253513)) (node (lf 8120639541) (lf 837761899331797032) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 1062947927746248716) (lf 14967038151) (lf 14967038151)) (node (lf 8389615707) (lf 792710503452491788) (lf 8389615707) (lf 8389615707))) (node (node (lf 12953297049) (lf 900806796221415454) (lf 12953297049) (lf 12953297049)) (node (lf 7084401006900703232156) (lf 900814493675225112) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 193522637217872) (lf 1112492472388780058) (lf 193522637217872) (lf 193522637217872)) (node (lf 3514795) (lf 792714901499052046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 7674728321559367811092) (lf 92918464454791)) (node (lf 3959808035) (lf 900827140340645946) (lf 3959808035) (lf 3959808035)) (node (lf 14027399367) (lf 1117024660526923888) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 1112503470323793988) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801122323) (lf 3252619) (lf 7674737337554715590692) (lf 46732801122323)) (node (lf 434227) (lf 139647305891936) (lf 434227) (lf 434227)) (node (lf 1513271052884099144) (lf 891811141637423112) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 679987) (lf 6051225685288554807304) (lf 679987) (lf 679987))) (node (node (lf 6862900449933387776138) (lf 107213927677976) (lf 1062963869859545168) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 900815592649981998) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136353804878024) (lf 135801497583630) (lf 136353804878024) (lf 136353804878024)) (node (lf 14020102025499227553852) (lf 666609719254876172) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1017911383462019235) (lf 878304193193394216) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 7822176177757792567324) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 806241101328810020) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244303) (lf 792723697592205326) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 103362683437070) (lf 1138823)) (node (lf 8412490009117514285188) (lf 105564660129856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 7822284264148849655836) (lf 12953526449) (lf 12953526449)) (node (lf 134705543946405) (lf 1112492473865175088) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 17985404941) (lf 3342667) (lf 7231916395095520575514) (lf 17985404941)) (node (lf 1062946280693858444) (lf 1026927930309902400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1486246157188972610) (lf 1080969471202164800) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298240007368016167116) (lf 135802974634054) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677910023) (lf 107212585435160) (lf 882802292578353200) (lf 1677910023)) (node (lf 9002857885867424759972) (lf 1144050657881211000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 1112473779751305228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 7674638242969750470664) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286293) (lf 878294296783290396) (lf 1286293) (lf 1286293)) (node (lf 33539064504349) (lf 1144019868133081152) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980287693) (lf 806234503185203220) (lf 16980287693) (lf 16980287693)) (node (lf 70927023808625) (lf 7305703363693911605260) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 6051225691885624573972) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 139651064365182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 837764099965665320) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128777) (lf 1112518862144634928) (lf 16175128777) (lf 16175128777))) (node (node (lf 1216014783430647814) (lf 3440993) (lf 882790197950447642) (lf 1216014783430647814)) (node (lf 62125695688745) (lf 1117002671837872200) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432133) (lf 107764152983620) (lf 14027432133) (lf 14027432133)) (node (lf 1144046262452797614) (lf 6936606350433440595976) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1261038683667218440) (lf 107214867136570) (lf 7674737350748855124028) (lf 1261038683667218440)) (node (lf 1564851) (lf 1134992877669023772) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 891789696731340812) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 8191246156226359771144) (lf 2089207) (lf 2089207))) (node (node (lf 12819095707) (lf 1080971123422527516) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021037) (lf 1117024658647875696) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 98416223846420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 116061638510497148122693696) (lf 7674737324360576057356) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 7305703368091958116372) (lf 11208302727)) (node (lf 11342766217) (lf 954870335466537012) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 1026919682630516788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664420122792) (lf 1112503469786923068) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5570256915) (lf 3195245) (lf 792723702961012772) (lf 5570256915)) (node (lf 132503030833321) (lf 1144031962425442390) (lf 132503030833321) (lf 132503030833321)) (node (lf 6375989263) (lf 1112479277041090568) (lf 6375989263) (lf 6375989263)) (node (lf 16175177937) (lf 1062924286097997832) (lf 16175177937) (lf 16175177937))) (node (node (lf 32437673631771) (lf 131954482741360) (lf 936856483223175236) (lf 32437673631771)) (node (lf 3825541145) (lf 92368641196072) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 76974404853772) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599019) (lf 936825693675831308) (lf 16980599019) (lf 16980599019))) (node (node (lf 86871888822416) (lf 86870747512862) (lf 86871888822416) (lf 86871888822416)) (node (lf 9298023808193998979228) (lf 1080947480969609240) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 1112496870435356698) (lf 6778806307) (lf 6778806307)) (node (lf 3178761) (lf 936830091722391566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 8191246162823429537812) (lf 110510650499205)) (node (lf 163834346455074) (lf 1080971125435793466) (lf 163834346455074) (lf 163834346455074)) (node (lf 13490512009) (lf 1080959575597514798) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 107764153057348) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3449251) (lf 8191291207615796346916) (lf 46732801187861)) (node (lf 1482931) (lf 1117018065000661092) (lf 1482931) (lf 1482931)) (node (lf 1080978823360118984) (lf 1112503466297262088) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 864774700667502616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124059) (lf 900818891184865332) (lf 4094124059) (lf 4094124059)) (node (lf 136353670561944) (lf 135802839924750) (lf 136353670561944) (lf 136353670561944)) (node (lf 16980598973) (lf 7231817308207136849932) (lf 16980598973) (lf 16980598973))) (node (node (lf 55528894275619) (lf 92368305651752) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 900814493943660572) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382180388) (lf 882803944261713956) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3358995) (lf 936838887815544846) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1062957271447273486) (lf 1204363)) (node (lf 1368103) (lf 11543863392) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 13208400238163494748198) (lf 1112496871911751728) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 3293521) (lf 8707655920994969059354) (lf 95118293082253)) (node (lf 1433647) (lf 1116998270033264704) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 9298239982621621616704) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 1062963873282097232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429659287) (lf 86871083409438) (lf 891809491833110576) (lf 14429659287)) (node (lf 466995) (lf 1080947483117223960) (lf 466995) (lf 466995)) (node (lf 1531287650685304900) (lf 1112479277309526028) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114357) (lf 7231970428395444469768) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386137229) (lf 878297595318222876) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 1144024266179592264) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553096568988) (lf 882803943187972116) (lf 138553096568988) (lf 138553096568988)) (node (lf 70927023743041) (lf 792710508821479436) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221798021) (lf 3440943) (lf 7674539170375017906196) (lf 13221798021)) (node (lf 26940786663433) (lf 900815592314437678) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 783718700582027304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503794345) (lf 135801498239024) (lf 15503794345) (lf 15503794345))) (node (node (lf 97316510998665) (lf 3375461) (lf 891797397205205018) (lf 97316510998665)) (node (lf 1369155862660497448) (lf 1144024269602144328) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1679557) (lf 630578722608611336) (lf 1679557) (lf 1679557)) (node (lf 1144042963649282222) (lf 8190984947447971807240) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 10268893321) (lf 109964250185800) (lf 8191291220809935880252) (lf 10268893321)) (node (lf 1564823) (lf 963857191340261406) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 936847138179645452) (lf 14295802005) (lf 14295802005)) (node (lf 1693423836756623476) (lf 8707800026287440527368) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 999903581552459926) (lf 1144021518205829148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 6641530511643681980440) (lf 139101174472885) (lf 139101174472885)) (node (lf 1004422578034032798) (lf 806234503587856410) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3252619) (lf 8191291194421656813580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 891803995751907463) (lf 3391803) (lf 792714906867990548) (lf 891803995751907463)) (node (lf 101716168319113) (lf 1080971125033140276) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 1026922981165400122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664285675688) (lf 1062952878165819452) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14161191059) (lf 3342701) (lf 8191201135623248773156) (lf 14161191059)) (node (lf 106114751733905) (lf 126453166162016) (lf 106114751733905) (lf 106114751733905)) (node (lf 14966972615) (lf 1112485874110955528) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 6493920521460625080328) (lf 1007733) (lf 1007733))) (node (node (lf 50031738740763) (lf 138551552508028) (lf 8191291226307494019142) (lf 50031738740763)) (node (lf 12416622761) (lf 102266125287482) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 135799618306062) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 6051198665889813790732) (lf 17114816699) (lf 17114816699))) (node (node (lf 105563586494608) (lf 1116979578335592478) (lf 105563586494608) (lf 105563586494608)) (node (lf 4362592287) (lf 6641539521041959993372) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 936847139119169562) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 738675003700232206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 6198790635083801870468) (lf 3293509) (lf 8707800032884510294036) (lf 6198790635083801870468)) (node (lf 103915728511141) (lf 1135014320964337722) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 9150449850652492824628) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314408036) (lf 936857582130823238) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 99516339658901) (lf 3219847) (lf 999889285820432420) (lf 99516339658901)) (node (lf 1482805) (lf 1135033563021803622) (lf 1482805) (lf 1482805)) (node (lf 1080978823360086160) (lf 1062924286836965384) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056371) (lf 693629117995892744) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 107212585041944) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 864793392700719162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 114354578415630) (lf 6376087579) (lf 6376087579)) (node (lf 16980484285) (lf 8707556834106585333772) (lf 16980484285) (lf 16980484285))) (node (node (lf 1315106070263537698) (lf 1116985075893731368) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1581121) (lf 6862999529118679597084) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 891811143516471332) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408153) (lf 846773490995822606) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 1062946276330831886) (lf 548899)) (node (lf 95119098552453) (lf 1144021519011135528) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705601592) (lf 8855247889082935050268) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676901) (lf 90168543830052) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 3342663) (lf 6936714446720102334490) (lf 7379454317793767399556)) (node (lf 130304007577741) (lf 954868683447631936) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 9298239976024551850036) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091627) (lf 1062958370958917683) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309074) (lf 9664815171) (lf 8191201142220318539824) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 1135039056821846128) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 135798813884424) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 7674584199774221926408) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286299) (lf 1116999920173121560) (lf 1286299) (lf 1286299)) (node (lf 9224227824150620029082) (lf 1116994971833925690) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056411) (lf 122057803939854) (lf 2056411) (lf 2056411)) (node (lf 140204578693311) (lf 7305649320498383061004) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1597603) (lf 3408169) (lf 108860241657870) (lf 1597603)) (node (lf 6912598055) (lf 131952939196528) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1080949679992864796) (lf 1859779) (lf 1859779)) (node (lf 1892519) (lf 936847140595564592) (lf 1892519) (lf 1892519))) (node (node (lf 7527046286980976582794) (lf 3359063) (lf 8191201130125690634266) (lf 7527046286980976582794)) (node (lf 4228243471) (lf 1144021520621748288) (lf 4228243471) (lf 4228243471)) (node (lf 1695883) (lf 1144046255204073568) (lf 1695883) (lf 1695883)) (node (lf 17114734799) (lf 1062971569863491678) (lf 17114734799) (lf 17114734799))) (node (node (lf 14429642887) (lf 11543904323) (lf 999895882890199088) (lf 14429642887)) (node (lf 974871) (lf 864776900026302492) (lf 974871) (lf 974871)) (node (lf 14295916741) (lf 846753699786547212) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 846751505326768136) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 900805696709787676) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658900734477227950108) (lf 1144031962760986710) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690034775) (lf 936830094340128788) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889525345) (lf 8707709956493916209164) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 7231862348601457147924) (lf 4764803079)) (node (lf 10920724719606218145828) (lf 1116999921649516590) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98530627489893313900199942) (lf 1144006672785342504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983273) (lf 891816085010481203) (lf 16711983273) (lf 16711983273))) (node (node (lf 14026940553) (lf 3359079) (lf 1062934183045595162) (lf 14026940553)) (node (lf 97318524526737) (lf 1135023667417153620) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906480269) (lf 666607515064238088) (lf 15906480269) (lf 15906480269)) (node (lf 70926083956785) (lf 738665108095483912) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715094446217) (lf 9664815200) (lf 1062952874743267388) (lf 101715094446217)) (node (lf 4362543157) (lf 1144001176435408926) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672278) (lf 999876091076919308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 666609712007069708) (lf 16712114361) (lf 16712114361))) (node (node (lf 12953313433) (lf 837756401438113822) (lf 12953313433) (lf 12953313433)) (node (lf 139100905971885) (lf 8855139800492854706200) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818512) (lf 1112485875318915098) (lf 193520556818512) (lf 193520556818512)) (node (lf 3416479) (lf 1062926486464200716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989885655097350) (lf 3277117) (lf 8707709960891962720276) (lf 1188989885655097350)) (node (lf 11879653513) (lf 1144021519816441908) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614661) (lf 131952938975328) (lf 114912455614661) (lf 114912455614661)) (node (lf 876643) (lf 891820490371940420) (lf 876643) (lf 876643))) (node (node (lf 29138736029715) (lf 3359091) (lf 8191237164420267802660) (lf 29138736029715)) (node (lf 8855301943827497287824) (lf 136352529055840) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 62128917192777) (lf 882803942382665736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007699) (lf 8191020976244990836744) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426366930962) (lf 878287699444989976) (lf 1062958372301406278) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 138550009004156) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 98417296834574) (lf 14295834777) (lf 14295834777)) (node (lf 68727732019261) (lf 7674512144379207122956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 811043) (lf 878297596123529256) (lf 811043) (lf 811043)) (node (lf 4228243487) (lf 9371657643955939688476) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 84670985691162) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326221) (lf 936833390257324046) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 936852081955274766) (lf 1204357)) (node (lf 125906229502117) (lf 107214464712756) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 837755299040804892) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 846773490995847216) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 17985404941) (lf 3244363) (lf 8707601877799440515098) (lf 17985404941)) (node (lf 130304812884109) (lf 105562445185088) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 954868680561950784) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 108860241657907) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 102263910064186) (lf 7674728336952530599984) (lf 1237015)) (node (lf 134702859460757) (lf 1135043454868357240) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698586323) (lf 135799081385996) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 6936768480020026228744) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 1144021517937393688) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026805) (lf 105562780729408) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 12013535246) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841393) (lf 738667313292935180) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3522857) (lf 1062971565098647566) (lf 11074084997)) (node (lf 15503532199) (lf 138550008963196) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463588810818) (lf 9298239962830412316700) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16711999717) (lf 999897535378866224) (lf 16711999717) (lf 16711999717))) (node (node (lf 43433863667727) (lf 3490135) (lf 7674728324857902694426) (lf 43433863667727)) (node (lf 104465417232550) (lf 1080973871060746312) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794187) (lf 16576307214) (lf 1794187) (lf 1794187)) (node (lf 17114652847) (lf 5682227753418909384712) (lf 17114652847) (lf 17114652847))) (node (node (lf 31337759285257) (lf 98965711314996) (lf 8191237177614407335996) (lf 31337759285257)) (node (lf 1515687) (lf 1026906486611935260) (lf 1515687) (lf 1515687)) (node (lf 1745093) (lf 882803942651101196) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 8707745983091911983112) (lf 974951) (lf 974951))) (node (node (lf 52231030431759) (lf 107212853477404) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 138548129792096) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 1062930883906732052) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621089857) (lf 8191237151226128269324) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 738671711339446292) (lf 4765048839)) (node (lf 11342766245) (lf 864790093830291508) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1026916384095633454) (lf 127008023060679) (lf 127008023060679)) (node (lf 16174882985) (lf 936852081955274803) (lf 16174882985) (lf 16174882985))) (node (node (lf 1204243) (lf 3506535) (lf 7674638258362913259556) (lf 1204243)) (node (lf 132504104607919) (lf 1080981567642140758) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 1112473779482869768) (lf 5436465167) (lf 5436465167)) (node (lf 16175177905) (lf 891787497707782152) (lf 16175177905) (lf 16175177905))) (node (node (lf 1515673) (lf 126453502009446) (lf 891820486949388356) (lf 1515673)) (node (lf 4362543145) (lf 900812294115098664) (lf 4362543145) (lf 4362543145)) (node (lf 14967038103) (lf 1062926485860220940) (lf 14967038103) (lf 14967038103)) (node (lf 8389615675) (lf 846753699786244108) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953297041) (lf 900827138461597726) (lf 12953297041) (lf 12953297041)) (node (lf 9298023808194401697948) (lf 1080958478770372632) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859683) (lf 882790193923776538) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 846758097832804366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 8191237155624174780436) (lf 110510650499207)) (node (lf 7181131823) (lf 102263910301754) (lf 7181131823) (lf 7181131823)) (node (lf 14027399367) (lf 1135039059036438640) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 999906881429028932) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3375481) (lf 8191246171619522560036) (lf 29139004497941)) (node (lf 483379) (lf 139651063988320) (lf 483379) (lf 483379)) (node (lf 1513271053890756686) (lf 1112497968739041288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111830139851395718072385586) (lf 6493947543058389352456) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043492070650799079562) (lf 783709907374686232) (lf 1062971566440939614) (lf 8043492070650799079562)) (node (lf 1531963) (lf 954858788178526254) (lf 1531963) (lf 1531963)) (node (lf 117661972889752) (lf 103358119960590) (lf 117661972889752) (lf 117661972889752)) (node (lf 14020102025498824900668) (lf 6051225687487578062860) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1351717) (lf 864783496760524840) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 810742501396086812) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 1112485875990003748) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260687) (lf 846766893925957646) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 891820483057057806) (lf 1204359)) (node (lf 8412526037914533249156) (lf 107215270019136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 8412580074508629049372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074083391570215076) (lf 882802288551682096) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 17985404941) (lf 3178833) (lf 7305703371390492999706) (lf 17985404941)) (node (lf 1062952877965025420) (lf 1035935129564659776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695949) (lf 1116998268757999680) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167084) (lf 999913478498795600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838675991) (lf 85771571781660) (lf 7674737344151785357360) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 1144052856904466556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 738667308125552652) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 8191147077034557440008) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 94568470110236) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860085) (lf 954873081829687368) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980287645) (lf 806241100255068180) (lf 16980287645) (lf 16980287645)) (node (lf 70927023808609) (lf 7674638245168773726220) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 6493947549655459119124) (lf 13221601413)) (node (lf 1384489) (lf 878304193596047406) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 864785697729937448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128745) (lf 96765613596720) (lf 16175128745) (lf 16175128745))) (node (node (lf 1216014783430770703) (lf 3490145) (lf 7674737332057157451802) (lf 1216014783430770703)) (node (lf 62126769446959) (lf 1135017066589290568) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712333) (lf 135802974158899) (lf 1712333) (lf 1712333)) (node (lf 1080992568866095278) (lf 7231754255613330292744) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1261038683667202056) (lf 105562781081664) (lf 8191246184813662093372) (lf 1261038683667202056)) (node (lf 1466535) (lf 94568604368926) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 891811141905858572) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 8707754990291166740488) (lf 2023655) (lf 2023655))) (node (node (lf 14966579355) (lf 1116978478823964700) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021021) (lf 1144046256412147824) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 81372451364884) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162371) (lf 8191246158425383026700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 7674638249566820237332) (lf 13355786375)) (node (lf 101716705222821) (lf 98965375418420) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 1080962878159061044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080990369708572840) (lf 999902477677985843) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 7231970443788607258660) (lf 82814444134824463330082835)) (node (lf 106114751766673) (lf 1144031966183538774) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 792708304630841352) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 74775380738056) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029859676187) (lf 136349106659448) (lf 8707863109667572662340) (lf 50029859676187)) (node (lf 8120639529) (lf 1080956279210246184) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 135799082319884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 999876089398542348) (lf 16980599003) (lf 16980599003))) (node (node (lf 105563720745112) (lf 107212987695134) (lf 105563720745112) (lf 105563720745112)) (node (lf 1564735) (lf 9298239960631389061144) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 891797393312735258) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 999880487445102606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 8707754996888236507156) (lf 92919001391241)) (node (lf 163834346553390) (lf 1116994971498381370) (lf 163834346553390) (lf 163834346553390)) (node (lf 13490512009) (lf 8412553066105004310580) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712165) (lf 135802840416324) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10182836931263069331474) (lf 3473785) (lf 8707800041680603316260) (lf 10182836931263069331474)) (node (lf 1532083) (lf 1135032463510175844) (lf 1532083) (lf 1532083)) (node (lf 941365585509941392) (lf 999897532694511624) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 7674539163777948139528) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 8254890043) (lf 954862086713409588) (lf 8254890043) (lf 8254890043)) (node (lf 1794139) (lf 108856349188110) (lf 1794139) (lf 1794139)) (node (lf 16980549869) (lf 7305604284502109274124) (lf 16980549869) (lf 16980549869))) (node (node (lf 55528894308389) (lf 107213658783784) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 1080958479038808092) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 882795694904606756) (lf 15906676963) (lf 15906676963)) (node (lf 3195157) (lf 999889283538255886) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 107760730013710) (lf 1335435)) (node (lf 2751782947) (lf 13087637600) (lf 2751782947) (lf 2751782947)) (node (lf 680003) (lf 9371810766343270563868) (lf 680003) (lf 680003)) (node (lf 1612353544697462822) (lf 891809487940640816) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 112711552868493) (lf 3342673) (lf 792718205402873882) (lf 112711552868493)) (node (lf 3288719375) (lf 1116999922857476160) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 9372026958916594040896) (lf 1679499) (lf 1679499)) (node (lf 9298240007367613317292) (lf 1062963869255565392) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 107212988088350) (lf 8191291214212866113584) (lf 10671546515)) (node (lf 466967) (lf 756690508969213980) (lf 466967) (lf 466967)) (node (lf 1531270608053633044) (lf 792710503654096908) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549861) (lf 7305757404690416893960) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312397) (lf 878300893853155356) (lf 10537312397) (lf 10537312397)) (node (lf 68723570810909) (lf 1080980468466057300) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553096503452) (lf 891794094777851924) (lf 138553096503452) (lf 138553096503452)) (node (lf 70927023611969) (lf 7231970430594467725324) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8707556838504631844884) (lf 1105927)) (node (lf 31339370061861) (lf 95666840535086) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 8855247895680004816936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 882808885621522483) (lf 16712081637) (lf 16712081637))) (node (node (lf 114908697043081) (lf 3391845) (lf 8191291202118238208026) (lf 114908697043081)) (node (lf 1369155863667154990) (lf 116557561462868) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15906480325) (lf 1112466082901360648) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 8707493781512778776584) (lf 1974385) (lf 1974385))) (node (node (lf 1253527) (lf 116557897359444) (lf 8707800054874742849596) (lf 1253527)) (node (lf 2023615) (lf 86871083057182) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 936825696293617676) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 936823497874341896) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671595673) (lf 878294296917508126) (lf 10671595673) (lf 10671595673)) (node (lf 106115557073053) (lf 6862891440528599253016) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530088606) (lf 738675009270349850) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293443) (lf 8707800028486463782924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7231970434992514236436) (lf 1122313)) (node (lf 12416524453) (lf 1116991672963498036) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 1080966176693944378) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 103362683437107) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3285391) (lf 8707709969688055742500) (lf 10403111059)) (node (lf 132504104607913) (lf 126456924258400) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695943) (lf 846751500763291656) (lf 1695943) (lf 1695943)) (node (lf 958563) (lf 6936642379230459625480) (lf 958563) (lf 958563))) (node (node (lf 50031738707987) (lf 139647641542782) (lf 8707800060372300988486) (lf 50031738707987)) (node (lf 12416622745) (lf 109962706681928) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 84665818103822) (lf 16711868617) (lf 16711868617)) (node (lf 16846250171) (lf 6493920523659648335884) (lf 16846250171) (lf 16846250171))) (node (node (lf 1335331) (lf 1116999920575774750) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 7084261378811794538524) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 1112503467505221658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195149) (lf 792718200033984526) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 936830094944108564) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 1144016569262653498) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 900818887963639860) (lf 1646789) (lf 1646789)) (node (lf 1639371844329750628) (lf 1112503470458011718) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 117110136316053) (lf 3391869) (lf 1062939680603734052) (lf 117110136316053)) (node (lf 33538930286613) (lf 1144040758518464614) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823225868432) (lf 1112518859460280328) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763))) (node (node (lf 33537050976269) (lf 1026927927625547800) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 900822189719748666) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 114361222430734) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703804) (lf 693631317019148300) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1315106070263562277) (lf 1116999921246863400) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 70922862583869) (lf 7084360458003596869660) (lf 70922862583869) (lf 70922862583869)) (node (lf 130307497681061) (lf 1112497970618089508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424537) (lf 882802288551657486) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p43558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ac700845f0482288449d82d71c4d294e17a86bf0962127c04486c109ce24ec5568a53019a07dc16b86991c0947f617a849f001a008421d8ce719da334c678845d14421b1c49d82d719b12c3e00e80150e020d142a48ab3837204a24c2caaf0e6a1afc5728573130a15d432d865d15661e9c392850d0bae139c0318b0f19e22b663a98700955f00540069218955325d40e883ef0e6a0c544ab8563150e1e2c3a989470f4e256a54ec7a709ce2ada549cacb15ba110c5544a87895e129c0e385bc9487189c1a24975948625d2541c73507f21e2c37e8a4f85560d12521c015001a27e6245921292eb0c544fc8753127e1d143a4873510061afc25884af094e127c010801d001a2a7452182e305ce293c3c583350d6e188431c862f0e0210ec29285150b36158c1e581950efe0c5c1408aaf0f6625d45438a93150610ac27380631e552abe24f800d004210ec4bd8abf15b2295c554842b03ee47f2527caaf0f1227e43a987450e921cd435f84b1094e007c00686b70c4218e431786272452149438082f5042e48ac3d98a93149e2a0c0fb84e71c0148ae17a897b15b2295c55481f700c6334a914c49f001a008421d856f0a9e0d1491587b312f62afc56c9229155148ae24f800d004210ec4ba8a8715262a0c914c42b00c6339a521ca43058e489e50a87b314392bc622e8cec955f12bc25381c50ac616f254ec089019a290e49b87b3128d27e64fc87b30f4e2a824fcca8f0f522ba249fca9d0f662b92401c3150d7e1f2e253849f0d4b121427a4315927e0ac435284b1094e290c36989f916061adc11087490e8a18e43178a2710062a641a787cb15e22abc0fb8a5b05ea0c541e38b070f562b82557c3db069e0884258849f0116022412388290f9221bc202838d05321a548f98a73071e0dd452d8dbd06291f2e55789f90562007c00681ef04fa085c12382f510560c5c3e580e5100205144c08063026d200e16b89528f9b1f3440152259e0e11747814a43948624ac16d8a08a44716e40de52218a5e10e290fc2f70e6a1d743804a21944207dc506521d85ea0c5218cc2f50631482e0e5859a927f1a9490586d1127d486e2ae859aa42f022400f800d042e08541e38296a42b24ec0318912a41312bc24f859e92970a541dc8216927f022400a800d127e18d43198957019a484404149438916020249fd2090112005400692152436129c24f8021002a003403e892b12ae253c31f864b0876252c22a893b242e110c4a1855b127e10ac766829f1e21485e767829f1e254856253849f00420054006921112ae18fc32585630ad210ec22a9214a413129c24f808900420054006805f019a255c490892b0c7e18cc325843b1296253c22a893b00c6244c2b18569128624fc221842b202e0a7c88646a58112482490586cb0d4a1aa4368921700be0334490921d12ae244c325806312754876044805f019a253c4af84af094e127c0108015001a487422a89570c7e158c2b4843b0b7624ec4a58943127e251c2d584430856452a90ec08900be03343258956a42f485c90e921112ad48760448015001a255c90dc0cd2433122c041521781120054006863f0c96485c04180cd1242252c4a7872f011203341119173118e1f44412921906aa244a90cc089019a09240f782951249485e00a84a708aa127c00680210876158c2b49211242b020449d894b129e250c49f842b08863ca2908c089029a0332905c015001a482c9089213829a020a908c4a7093e02244a9920f89ea0332905c0890916482a906c8c712061fea905c485019a254a904c6d312a60b1c5135207918e240c41252058f3e2a62901c6650d01480641288a79206229a8ffcebb1d6e117475c51fd80c63c0a8fdc145032a07728fcc1e9046947de2c4816ea3eb06d40d9817305ee0e1437c834486270bd418951f385ee1d641c451f185ee0e0a436c3db08120ca48cf886ca33346644454ca79932329c3d78ca8a3df065429e859aa3db066401b80a2a3d70fbc3c551e98322479e0448033014547962a68452a3c7022414684c7006a02928f0c8d723bf23b443d51dd8676105a8edc4c50066067c0515179806e45e241ec2a9065220f48ecc8f510a911562118454a3af022401b84c1014947565898ae50f3e2a728e9c27f014920fe471883ea3a3024c15e91cf8fbe23f4422436986d208ba8c0c0892301473647d88308f8b1f1444347bd81261f843de887b0861472e20d85e90861472638f87008f831f0441c51c78282040a8e2c6d909f5470e20d8431238307f48dfc87d104322cc41051bd8b161c02419c8fd106546ee05a9185a30a20ca8dcc58f096545fe8bf8092a36f136c36884f8a36b09048d9c45f2363011c03451af84ce02028d6c5470dde22a48d5c90111d146a647d8880a34f207447e87d6a34b199433f51a3860646861948849233f240c428519d804e00648cdc62508a9466647d87dca32f013405a519589721b3426d84f8a32702d48c8c49104e9463e3ee918d91f61fa28c5c13d0689462647d8806a30f20248c2c8fd0fd5460e46d88b30fc9460625d80a4a2ff07ec40fc7e109ff23b440f44fd89fa125c27f48b7917222da8bec5010a8d08be39b822f068945ee1fa875d070d45e6260843aa2ef155c08e8574a2eb17442f7425384ca094c1a251738ba2186a8b8c201040e00a239ec72b0e79) (q (ReplayFast.packedGroup 6 0x1f261f7841705ba255a39dc7350c9a18ec32385df0d321c0419a83370d6e0b0c15743d7862a12bc253801d001a0f5c8ea85650ad2156c08185bb0c9a18ec3e4873b151e21be3ce8ae087af0c5425784a70042005491483d70aca15a42ad84530b76193431d87c90e7629bc52b89ad12f62a4c1ca80ef20c11f2625380150042114c53f8a6513762b5455d898d15fe0e54077844320c11cee3cd8981159e296c4d98a7301de16ac1ca906487af0d8c25784a701162b9453b8a5f136e2c4c1ca879b16060b7c20b83ed13ba17042d78155214d0e4618a872107ae02241c887530ee21cec576879515c20b7c14b8a1c8e7702243d6879716160b7c14b8a3287231c841eb83150efe1cec1c887ad0f2e2c2c16f923887232bb43ca83908e770c541b184b1094e127c1f7841705921b3c16886b70c621a621ebcaa50ea61dfc5508a8f0f5e0e46570868f14390c56916873b062a1cac0a78145130a2a941eb89f5151e0d5c3d78ae1139228e41c886e30e061c2438589ef157e295c0e2855d0632275456581ef07ba046c202c2470652467c412439194720d5c395808b0e8223cc4a387c90396071443789ad13aa0f74202838d072247cc5374a3985661aa451f49ef87ae251a4e4c2230d462b721ebc315130a1ec449b83150f62261439d922d154a0f5c2ae84af093e482a1ebc9ef06ae1d4c39a872b095e129c5458937039607144d189c90b7a16b408d878b07ae0fd41fc8a6914720bbc0aa822123b306c419491d9102d2a969208aa4930b1cec0e8922d062a486c4c2922f928e1e5c4af521b8e760734257849f243548b618a922f0e7612bc24f88a1839a167a427c3f524591f3e3e7884e860b0bb418247c78f8e2284290524391e248f648088a0a4770bd41de835b0e460c5a919c2db052941163959044945f0d5c3958a2e9057238c415522d8116214617b875d07151f4619488510fa241164778740960f0d6c20b4aa5954a1ec45764ae991ea23ca425cae10f2a2bb239dc4af093e212c2cd8195062a1cec4258571093e12bc2cc859b245a2c1c0e78ae90f5a24940449045052e1ddc91b923a95d3127c257859b0b3248b40448a1d15d248f43bb8296960f02249209233143a2bb454792190f5e2c1c0ed52338112007c00687b115422854391871f0eee085c14c522d87860f2c9195217826a278e3e688f886370bd418d484b862a14cc29889e3033648b43be884b03ae077490b92418f2e1e645475217862a1cec0449241143a2a3c57687af24322b842b982db052a190490b5241862a1cec04487ad0f62285454c8aa505b6486414a92170c8215ca425c38d062a1cac1de83c1132e28344b580ef05da0d34385884aa47f1d4c3bf49e38112278c50e8ae9245e2a3c2cb87af03ba2c1e57082db160d2ba6044801f001a48dc91e8291052e085c91d868d15d21e84570523d85ae251a517c24b0e82288641588e311ed278e257849f0f5a1e8c3cb8aa1246e28bc0bb859f13c6288416b904585b2254a510ca2705c224924f1c08b23e6007c00692390ea61dfc91d89e312d628445138a0d042203bc1ca868b1442411291dc089003e00341488693042d48e60448b0b160e28ca517d239145d48de17a835b062d2a8691b8aa0945f022451785971366265c583c68f052d28be044801f001a28bc5838291052e1a3410b5239a472165c51782d9160d48e64d982d9132d48de3d687970f622a9450a8a990ea61a3c3bf52358d161dfa425c30510961f1c4788740a46728543d88a1ca45b12bc24f859f245e0efc9165231950e23c2917caa115d21e945474aa18f461ec4550522d943a1e8c517522b900a171c3e788baa453007400692238a66042a4c2c735130948661fd92188f971f2c09a47ff91ea1ffa90cc08b024a488a90ac8ad119b238c4664aad955a04ca473c7d111ce1bba556c7fd150f24044254a058eba1e2a500c7d110a20ca24fec86f105323d441448c79206231a4bac13310070ca48cf87fa8f971ffc47a886e862b0c5440189fd12ea28043e5892094031ccc2b189f50f661e9c4f78a01130b0fbc3a98a870f151f2e35f89750f961d14258849f01122abc06689f50f661e9c4f78a01059a0b5c2098753155a1dfc317869892eb28143cd89f490070c544018975130a2aa4587caed0f3a2a3a554c7b30f362a924c2caa903a22612554caaf1552261416b8a330f362872554c089019a26164af879b128d25d64018315095e127c044897507de2aa45578985161e03344ab89470e9215943d3841712b60f0c2cd4b0f930a2aa44ba8315161e255c16b8a2a961f1afc3a486390aca157c58751fd8f0a1c02587c4af094e007400a8aad156e070c2de812915052ade257849f0b352ab625884a70d6d2a7637e834494a70d541258135131320ac4718800930b2aa4557897510060c544c2898914a6251c16b8a1c94a70224066894693131d2455783ef01161e9c529875d0ea6262455b8a9d14f6018c5878ef706ea104c7904a538f4e1d2455783ef0e6a1afc25884a701121e2c52986b7155a139c49d82cd01992ab625884a70d7e1adc5568b0f05562acc1a24b0f8112105c066895b07822492559c01d002a153c5594aad866e33c415782cd2429294e00a84a700421cd41f7878b23ca1d143a48aaf093e007c006862f0c42189c21d8b0f05ea085c8fe8a531cf6) (ReplayFast.packedGroup 6 0x1f943ee88b311f620e440382770926059a0abc913094e12bc045909f201201e40d591270b82213c0448f9d093e167c436815502fa055c487910b0efa44a433280930fca1f9c459886b1072225413b80af092921b671e84af1226129c045909f201201e40d591270b7a127c2cd850d1c7217042cf87530e421c043b1884f01123e742588021003e268404883750fca442c459877d11b644a4332868310da178435785de921b03440b1407980f2244c486819b132101e627980791226022c84f8e3922160dd44e383f107052436489893708b62434045909f01123e74257849f02ee05e42cd905d0a2e14f44d591149217264c04944f389e6244c48e49098fd6241e47e887889e7241c045909f201206ac89381a501123e74257849f094e27742e085bd109e24cc04887e70fba21ac47d88950fd213cc49586a909f6448c2679197139113ce057890a84df4024045909f034e38ec0448f9d1c6e0a94057895f04de2444279890892bf25cc2798a68921705744e0486d9216266c4d080af04df09bc0ae849523320252279c35110d901e6489900901123e74486893708b613cc063807908ea448c88e84cf009a02cc3f588fd0fbe21e40488177143913ce22d90090962022425380cd1e3613cc23680410d6e447430c84d313e924de48989cd126e448c4b1895f2229258e0108015094e11748cd911c92bf127c010800d244124de24f84a7122f1b4427a491392c627740d290091c76022c84f80891f3a38dc48b81bf038624dc489835114723c6c4af8475223a01345064a3992c6245c0df8913038624dc1a889dd034a402471d808b213e02247ce8e370082283650688fb14671f740484a0d8fd2201c50680b1091e0a940b180d310d928ae0b191890fb9268e4d18090922f245c4eec08b213e02247ce84af093e05dc0bc905d13ab14cc2cd49ab8126268e21789938fce21ac43f49638116427c0448f9d001a00744b1817702f241740e285330209258e0d290091c7638dc0e481c1038a258c4d1835113ba23f43f58a0d099e448c4c989d51336486415289ab022e21b2506c0b3016e012c024886c93bb02247ce87df0121264e0e281c113ba069480484b10042003400a84a7053a0fdc157821d046608ac5068f1b018e020c891845b099e02dc3f587e90fe623f447d886b10f2225c44384ed0d7e1acc90c8459223a10740268447143a258c4c9811714a52876045909f01123e74257849f001a00740bc905d23de041488a8517085d2836804808b213e02247ce84af093e003400e804101621fac47e87df10f202440be8179221641748f7810502061df488a8517061a44a420d84330bd243524fac449016627be44288ed0fd927760e0920893ab12c425386d10d7127262a6911c938309bc24a49bb8336167a4dbc7f1016d26ce45888fb112d216e481885a8e871cac3a149ad87ee0aba1d9c3b323e5265e1fb83d6931b0074006814502090b261f582c8927f17dc38048f3a4620c12437caad06090dae31d86b286830d041b5886f094e0c541a0836b127e18ec25886b707f208ac15782c30596489c4a942c984560b24157436b86d60f041a08a2706d60f044798a2b0f5a2872479c31506d60d0424f84b10782129c04486510c7613d4479840b124a033412a896b855e1ada4afc015001a255e0a6807e91e7129c31d84b105921ada425c54d0b791f260a681d68e77149438043d784560aba1a0c36b0ef60c54326834106c60d7439d895e86830c54327864d06821cd439c895f0ae607444794341802a129c18a864f0c6e1154321864d06d612bc00f800d07ae1f244af82df07820864425826b068223cc0e881c90aea15cc2e0850d0aad23ce917895690970b7c31b82550962129c20582af0d791f261eb80210962007c18a86430c6e177c327836b095e127c00a800d0ea61b4c39d83af07820f0c10c92290b361494380833704d6053403f81c9011625ac5068a11132e270407781551b251cee18a80210962007c32186370bbe193c326836b01121b4c36586d10e76165c292921f079a0a5413080cd13191cee257849f0aea166c90883cb128e24dc3d88a2a87af0084258801f062a190c31b85df0c9a0dac257849f05ea0ef41e4895f0ea61c04292859a86d70c541b582f506ba1c8c18b84af093e14cc1c8c1950b350dae18a84b1095e129c24f8021003e00741c887c906d61c5c328864d0c8e13d439d884b15c223cc1eb8a269097129c24f84f510960f5c4798b0e8e771c5c399863b0c9a1d4c3bf873b0a2a15243c5897b87f21ada1ebc08905a20a4420b83ef07ad212e24f84b10d321dfc50e87530f3628ca3e4c31512f624fc1b189ad10962b943cd87c91625212e18a897b127e0d8c42549ad862a25ec49f83631606212e42583ef082e0b444d9493f927e2b8458187b1153124fe49f89ad0f5a2a3a4d9c97b145628743d68a26935b1ebc3d88ae093031c7c91a497b872212bc24f859b13020c544c2839112f6072c4c6c957128e1ec449b498586c60fbc16f841693030e4418a895f156e07344bdc64f0ae9257e55291d48723165c1c8484b90961eb43cb8b0a90df23cc547886f15d923ce554920516150f5e044826104b603344a3895f0f36254a1c8c721011647cc18a84b1094e127c010801f07220f5c3a9877f0a4a1cec479868f145523ce581893f06c6))) (q (ReplayFast.packedGroup 6 0x10e294ec6c3228146ae19486ef2356214a10dc25f0689084e10d801104254a6e1ad8102a53316143805297800a059a94ac26906894a4e18080fa90b30ca443a8858901323f44045291806a085a1b4c5750cba0da4329528f8e2e1dfa946c421097a120c910c03124414a2e21084b508714a263eb928791fa1f7a942c42509654a0e28b8574a2f70bdc8bd528195222a9c3cb8a9ea4ff160c2cd527786c6077292fc75b0f1520c692f8830a39f473c15f5249a4ae167a1c3c2f707e60e1a8ccc09d12712b2e17b838691bf1c0458984270965211e47e8763249102b605684d30996211c80748d98c1a085a423c0ad09a613442659029205646640db8fe7108e05dc0be817b1eaa3f5426288678b062752423c4cb09a613448148acb011206dc7f381a5092213140cc925b0ec61a0446988d911f6237c4038867121a3f548ed902d0392100c4234acb836e3f9c0d28acb1ea9466605684d30996134481484c924ee49fc0bb817d02fe3f9c8cc8fd4a4ef02b426984cb2056134481484c924ee49fe9048f54a4fb06440a281d4a4f7100c1d25277892249dc81648cb91ea232a565c48f159549e60ec81d506ca105a93bc76b157549d6286870091d323a4377527382ce001413c51a38066062406d810a9c970dd48614b0b8032085240cc8b91031211e26884cb09a640a42c18d7f1b06131404484c9074a0dbc1ba8fe7031a30744d281730b3612cc070848d8e422c4a0b2c59b096602be39086730efd02b69398b0b227205943b184b722761da40568fa10332496c89b84d5201902b625b8e471c961244246900d09aa44dc2c1925b0b3205dc0ca81870a2e025483090a30fca1f743f08a5f01a222cc47d88ed108e1edc40387f9121a03e407d80af015a06a40d3834b057a00240fb821f2345235646a88fd113149ce5859135099e4032938c5170b41499e25e92668fef23f43fb526f91da1f64035526d88f24842933c42124ce1662935c53b0a562c4a585cb0b096e1b4426486a4a4d300ec21f52678a7614ac91a488991ea2222932c8ed0ff1498e0688166a4c32ba445a525f91f621da92ec8b5115723d4455438585ee0e1292dc5830b3d48d62598b138ce619c43804481884200c4240843a961705945858b13099e05943b590269617457c3b5916082cb0ac40b28b0b227244d457f8fa10976030c91a525191a61a02927c583247e170291ac0892469484625b84f696172c2c90880c3097602241589235833248d2908cb0b02ca12448af90210d02135446b915d11da21ec9088089091a13140cc858323da166c05191490a2e00d421985e921d94846248816522be1a0446988fb10621fa48108b0b01763ccc0209210a43700942595211a04213548ae80890922493c9088277016242dc1b781a50306163c0b847898f1217028cdc4b724a12c2e58588fd108a486c15f829f2335496614b8bf6a337466c81251ef897a47ba92bc759070949562599253884e1c02928c48709ed493e14f9020a49b1b44352524b853e0afa924c8d50d01491e17e81fea48b0d8c20b521189224842920d1cd11a52436247890ca473050403f521b8806486a91ac0a3014e00d4149523191be219a917c3750749467e43587e682cb1244267919f204a403434088db11661f9446b88ed10f6234c47d8807099e1334811848d036e3f949148f53011205940bb817b1fa6160c26291db23de166c05d90170a2e3b3c231842e82cb133c2669023036e3f940d2848f02c948b60a08104a45305f404a52278a5e166a90dd16715fe3eea908c37504ed482e2c185c0a33f133426784c9233e408c904c4c50332160c2e0859b0b3e1e14902c7210efd475621084c1006e183421d519f9626133c8cdcaff1ea5466604580db23ed2c4e2679024961f06640514b0b8fbe2354248868101263ee2581c4f1058229fc44e4aff89222aa2572c49b092e2b8639c87350b752b7624e84970c4a1b4c35b4a938932125c5494acf897a2b7426184cd09ca133c248848f15c2406c24d849715ca40742a685bd034a06dc7f1849b01261f943ee88b311f6236c40386810ec61dac8058acf1fa22bb60bc890c95cb13147a84ae1899e407a3a3c7470e012b7626584cf097a405a56ac1cb0ae9203646f880c959f14cc0d0859c959702543ee88fb100e05961ba8164957f07bc14a4aa99552024a55dc68123060252556c2fb05f200a2554d1830d012a9612081f8954318942358454952711cc8cd4a8f846e0b02545c7630d0129fe459884694f7007400784c7015129de01d84bd0a7a10e2532c22322e5297e04b8a3fa30619fa51cc8b311b5170e26080a88b7f170c25185be8d4f129425685bc8d431a9c35084b2940b1cd41fa8a048f171cd43c54a1d876a28363ac877e93eb00c4240843c93bb0bd407e835f062d0e0e17b8382939b078c8bf49c980ce27063f488fb0fa926ae198832d03792686313823493231b2c34a4895912a12524b9c9071131258e049895f89d624de3f3886b113d0e0e1f9838292570d9c1f7841692270104488c0930fc201a4487c8ed0fb121b63f5883991fa2352279c64d0ae50df6177815506f909be177837c82af15f40d58162811f1ecc3d58a730d1e29ea03cc4af011602242538f9d213e4024279891300f206ac89385c1109e055c0bb81cb039e066c0ca826f221641741ba80d1011e) (q (ReplayFast.packedGroup 6 0x4aec587912d006a106c86d85e90cca19fc46988d711f623b4445887b092a10cc2bb87e98a2e166a3ecc17901a228ac04b41f18fb244d48828e551ca2403c0f881770fd24abc83181790ff24292957c0c500ae0504016847500fd1fa688287d9226a403c3f492ae95270d140a1830b0205236e48387d68fd344fc0f881771e421624045804101261f943ee88b311f6236c3f480b3034a47dc00b86650d021d8c549859ea573106c95c842ea5b71624913453b807a12f429d8615087d4abe80791050fb244d40f892af21494b6626f84b2a533161c94c52af82f2418c0a285331e42010404987dd11f611cc3f4856f0166153495752a5884611a453b4a5fa4021faa0f8d13f25b64a940f847f9818a11d40a6808503aa098c12887df836a06cc1a241f19e42010404887dd0fbe1f8447d88fd11da1edc3f487d70ff202cc0d292d9214a022c8fb800f0046033c06d906325be07c404591f701b6418c0678589244e44b496e81d7025603e42158a5ea44f12f491341f1834a2cc448c800903aa076409582df05b2019407b81f105fa084486d52d99e42010404887dd11f61fa405981a503564b6296fcf21008202443ee88fb0fd202cc0d287df11fa1f5c51780670256075c96ec2d705c22fda96dc807254b031423a92a4900f06548318187214a0344790809100821f7447d87e9100e02cc0ab81a525b344f496bc58325ab137442547d98fb2403a969c4970946166a968c7630b394b3e2fc86090e014b36210852f087d4b2e0f880f68f8b002422387c50f85297e3328a5ea57303c403347d9883a441489f87d9225a4ae47d18b0f255200d49658f20a5731f648969105258a4ae258fc141163d4b2620a8b2ea58b0314961c48b25494ae689f841d1c9e394c790845f24424a8c900c8fd24014aae01c8214a547013420e87d70fd6220c0338069016602d4223811724d30f9c11092c0a44317a43de4a2f8fae1fac03380b3025606940ea47d9a27e1f6488292bb145e3e8a900c7df01252cbe0299200945f12f421081770a5e168c2cd85890b0e42943bf81790e3e49a48314881881a0ab417347e7809a107479080910fce1f743ef886b11f623f443f88870fd21f5c0598881225a4b3422f843100d211242f082370c32195a440c1a5084212f423f852f0872003c0068881227a06ac95c4881884212f42978439001a160c27092a290f314bc2b747d9883a1f647fe900f10f23d3c95d8b0f2552402c01a92c325923fba43cd00f25563b2c43c80c5254921e680792ab09163b2a3ecc41d009a488422d847f145e441488092b71f2213140cc92a91e1e4acc44c8897113623f447d88ed10f222043ec84470a822cba954c0bb25892cbe880845b1e1e019c217812b0a2e15c42cd85a30e8a161c3bf4a2fa44211fc59792cf145d480602a8344963f4aa40824a2f88b6013420e84ed1132225c44d88fd11f623b443c87e911021f648cb80b3088e112411383e7091628ba587c089018213145874a2f8e62046c0d2845b25a210c421785e70bd214049008a2f0182349c9608eb4945f116c59881d50c9e192c0958b1f1666019c51752018e62046c0cc8187032a3ad47b98f6100ce01a40d5812f048e48042a352d19f3e3c74060819900ce04ac0ea52cf88b64ac2597d22108fe44b49668fa301120304262819901462cc401a864121b617a459752cd9c9e394c22d804d083a02443f387dd0fbe21ac47d88fd10fe221c3f487d70862111c2249197016617a411383e702364b042458f20a58301a4033840586aa101295ec7630bc21a1295dc4bd011203048f652ad89c2160c2de52a9802e01f2910d2ad220a488488092b71f22066495b8f9108ba384c026841d165213b405d8899112e226c78788fd11f623b443c87e911021f6421891970892019c03485e9044e29941aa9207a40e091a910c04d257a108425e922125514ab602692ad25824aea965c45f21b64b262f4866508624b1e8f0867ea58b022426281990056028a95dc41d258a03140608f9f1f463ad422e92b31132225c95d889aa58b4b147d1912d011213140cc80a3165200ac22f8f20a58b4a9420e92c3165213b40cc8899112e226c7cf8eb5257723f447d88ed10f222043ec92bb085d4b0e230845d1e394b0696080c5258a44b49618f20a58b4aac95b8f1ca5834b0489692c3254a3c82961c0910fbe23f43eb87e710d6221c026841d08be268c95dc44700ce145c95d52c1a5564adc9528f1ca56f1174958d2b709d94ab602692ad018a4aa495e47db90d61f6a954d2a922823c9c955d2b725654aa621084bd009a14bc21b85e101224aa43f387dd0ec621ac47d8599113e1fa42c4858301664aac95992b0a55b4ab402692bca57f12f404491eca57b12f4210841d0a5e10e401b80311f463ad423092b3112e226c47d88ed11021f64223806725771504095856ea55b4ab48a080910fce21ac44f92b3254a3c9a95cd0a5030e47da95bc899256b4a1c04852b388c213b2956c4bd0842013429784370bc2024495487e70fba1d8c43588fb0b32227c3f485890b06161c05992ad09de4ac685292af835644f2956c7ab0f221b4c5c88bb7081a1e2a955cf211e46171427752a981221f94953c8b311b61a12952c14d010f099c042c0850016021a951c4bd0a5e12cc2cc84370eaa4a8638f877ea53f108425e852f007a) (ReplayFast.packedGroup 6 0x23060578fa3227e4aa40cc8f21241244f480780411182030488291f726370a7c98c87eb01694c664198665053e21540038274918302bc7d192a91e42403c0209209227a06642628089227e21ec46080a320c644b40078035083645e486d90a50afa034498bc66503c61f0c44a53158cca21528fbc04123ed4c4e46d8430a3ef15dc2be90a502e20dbc8ddc29f237647da904c4e124114c4622f842ea61f0534042530ba61609d2986c1e30bd209d4920867ea61720ec44a5309898200dc051530788e6195a982c29905d14b860f592e0a607122c2ba53019126232297fc18104c54bf63a28b12a5f7031413382e6a5f3186497bc54108994bd60f48028a55f060495746158c02185438052f3835a2162964c47f086d04f609e8250952700e454952218906021247fc02f04b201f2131c0db02dd07c620692c8815f44fc91092f3201e024c0f884d5227a160c47f81a509a644d491086bf0992098c3ee918d258a3c8402080b1053a189456e86b724b602bc2cd52f3a53a441294dc5e10cad4886910900ea49312f401d853d087d488647f81a503e21324248848f04c644fc0468e511caa134c26a9135227a06dc0dd81b9214a1f6483192210126492400b800b00ae016c06692e3068a4a6c0ee5221a27e07c447f84d5227a06e40dd84d3226a12441319221012523fe47f900ea493160c3f287e11472477c340876324b6167425e8517249244b247fc8ff03e148862c18e511caa1f943f08a3923be19fc34085e10ec6496c2ce84bd0a2e44b4217845b0da61894129865683e3024c0f887dd231a488480752f18cca1fd2910c1a525d24b149109104a5df137c976c6250d6d4bae2be87d8a5d33c84973c041016507c60f88092a5cb4b2403e52e38272050c1a2448d89be114a0f8c1f1227e4a7424652e18bf6283631085de891b403c13181f1220a394472a848d214a45e400b802301be283406281d503b2052c206834504a20aac4d04a0da27e098c0f8848d214a45e42c4817106de005c3ee918d1e42010405992df227a06b450687dd231a010405a80b307ce16243f0890f0fca1f047278e530cca0a9413c81e3244e44b4960845b08be1f9c89a4a0d892e166c2cf872114194b7e2c481710f1213842e087850709123688287dd091a0314927c14d03a912368d4918d0d7e394472a8f21008202cc05a81ab053a44f42c184e10b7a493c89a86250aa62b7435b925b091a166a0fac1f50f6d4b7602080b483e307c480752b38b621fd2927c5830b7a1504223845f244e44b20f8c093249e06940f887dd231a4882957c0db0209493e52f924ea4af16142c386010e01493e049925703e2098c3f28a7f249e0afc1fe87c8a4af07c45328f20a49f0a7c0f85249885e116c3f34847908e1faa910c29f016d47de33291f5853e09da8f6d17722691d76130808287eb1d741fa8384920306ac0ab80010165201e2c184e10b81098e1318187214a06548318177201e132426984d5226a44f404885830fba462448681a51095098e480913f253a098a3f3c62508a9098e88292c50fcd0946128826306891f9e8078177227e240440391350d7e1f9a481c0410fba463405a490182ee025c480900f120644140bb913f012e1f748c687e50f8247ae332829f23cb02d48e9c00304e945f68c69177853e465a8b9c225043e0af2550d18d14cb0104482c29f0169240e0bb8097056207c4480d00f02ee1f748c4819520c6061c852890d034a23fe26484d309aa44d489e8583109523f617b924891f7022c8fa48f589c2493a476c73922ed23ae26592b291d3106c910478989c21e22471c72f14c9230626291ec917f13748f248b98112474a459c72f22e51876397861c8c3f1cbc30f461b8e5e186a217c41b085d10ce20d8432885b106c2164431883610c22a3c7310a8d1cfe398917c8e571cac39f47418e561d02226c41d0899111620e8444889710742254449883a1122181c2ed0605111e20e844690eb0bdc92b486b89be2a82420c875108120be43a882e900b21d440247d391ea1f4a3e1c86b0f8520ee435883a904721ac411481190d620423f9c86b0fe5215647e8854801323f4004481d91fa2072028c8b900a122be45c88ae914b22e445248b191c62302449c90111d1224648088fe911f240445f485d9202217206bc90301ad204e4818812911b22cc4824869916621a23ddc8ed0f75221647688848feb23ec3fa47b791f61eda445c8fb11611bbe47586ee892b224424a4857911e125242ac88d0929214e44984948feb222c24a432990ae0ca23e9c85506511ee6429832881af1fd406b40518fa60142004c7b900111f0e3e180088f7f1efc00447bb8f7600223dbc7b70011465e2699196a3b700c421d49f5884227d22e1c0890b852ace09f8ab2a33b1cd48f55179811647da0b8c08b02e105b6045816c82e7022c0b94175811605d222cc42308b11146211845087170bdc1c5438985ee0e220b7c08b02dd14562128514814f022405340a9811202a2050c089014110e6210843881c70bec071431785ea0c5a22bc42308ad114e21184528bbf109c2ef4437884210da21fc421087d10f6210843c8877108421d41ed85f207b253bc4df2339029604480a48147022405145578e72155a29dc4210a7528ae2108a7690f702248ed47f9884245e20f8d105227e07c47d184c50332)))) (q (q (ReplayFast.packedGroup 6 0x20c00b81050206145c3948433243a17841b086cb0cb947b67d1810d2742021c88280930fba46349d4805723d94ea608693a1010e441483180830026003c7d180930fba46248c69177226a02bc26193a11f46212c45f913d271642949d3c589266a45e29d2c1ab0fb1476e25f91daa74700bc14f808300ae4dfc89a4087818a021a9d0c48b02194e7e36b860705021954109871d062d4e7626a81ab016d4e6e081872902094e661f58416a72f024c9cac99308614e4e33793918cda1c029c7c103020a1ca490e538b81a205e40ab538988920a7430c86b6a70f145c2159247020d4dde94c87010cde12ca93cc6cb0cd64dda481c5e1086104367d1900f021a3c84057890324f24e24066938b01261f748c69387271b0a74976c66b09be1b2c976538b85222d7a9c4c0af09863c84020884b1ca2395436b936b01261f748c693830b36167c29285310ee21c0433686230d32195c32982d305a215a40ee53838b06162489e90a526bb13549ae5279920602bc807810d1f46394472a9383019a49e29c3d2dd265b132426a8625265a44f293cce551ca202bc9c192791e414e160f586230bbd4e0e30384c30dae0a0412d93370d3e197410984ad0cde19b43bb83610e020c5c292854b01ba1452481cfa3201e0434481938322094cfe120933f23614e0e89a9381853e4dfe52f91969207240c89a537d8986117c9be912c92070ac49bf890322594dfe05784c326fb18142978436a5574aac18b517da2fa1f529bdc449100b27bc8cb410d88e62012083c10d001e041a93cd1050082212c057829f14be02c405a81a5099219ac36586250d661adc1fc9278a6d3130c30885ff26d14de61ee82ba900b201480753778c0e4b849b95375808e1f743f091a9121e477c22491b1086210bc2e882230c361c44464888f0bdd4dce261869526e31ddc942c77125324a14380536f8502096c01c8215004604129b6c61908914dae26186030bee4da694c859f0b361dc439d534987e221d28c5c66b05024d22402d13508b63c847d1847f225a20148c5910526cf46d499fd2890125462e158890394be024c3ee87e1250e46a448791df2315201605790db100a19ac14f910505024cfa402c4d31e42011c057867525ba240c3f587ed120e243c4428431085e019c8d8844708921744388811701e20d542f78133100a23129aec1ab01654d3601e934ca5cb015c23b895690970664425900e80fb094403e484b90964b9489a805709be1f9c23a884aa3cb1f943ee87c1231a47928edc60523b54b967d1884b02ee02bc7288e5526ca44149ae828125c94d969af9176a6bb436c0f1804d083a05dc0ca818720c6429406893538f6e28ca974c6052651212e0cc884a9ca7030414391d69c9f1d8c34a484ba5d24d4c7908fa302ee02bc8078041012e1f943ee87e109be1f048c6890f26ba4414066829f25ba02c424884d5034a09dc13a913d07c6079c0f2884b09be01042208e4f1ca6022c85281a70c4a4cb44a7806900ce18741aa9354a6c711ac21d535d8cd60a0436790db03c64d7497752e9a26a4ba48075361807a184c21f52e9815e19ac7d1817709a6025c3ee87e1250e46348d4890f23be465c8bb92e923160a74882912d0d9e12fc302869526c2134c79080471ca2395435b86b90c321d4c224845b0c42149c21b536189c244f40d5818721494d7e8c78096a6a74d4c807493f8c0624fa9a3c4310d7e4d1a9acc473117d4d4e7908fa326a644b49ac910526be44d40bb80970fba4634020829f019a4b74058892509be13540d2913d10974d8424d884aa6c3137c057866b0846160c259535f82ee025c3f091df015e117c21885e126b719ac36584c30d314d668079359226a05dc79080970fba46343f287c1015e19ac36784df26b6436c0f186250d6e4d7614e9191a3224b729adc0af0cd64cfa9acc2b102ee025c3f091df121e1f748d4918d250e462c8075357892e129434c518b9e42117c21880471c9e394c2699197054e462c8d8806708924ba4152824311c6044c9aac8cd06514d4e0579351897e18149a1534f89fe1f8404b534d897e184c966534b8cd64d263678698a68f178434c53458836011c22f87c310fe10ba9a1c66b0d961a629a0c8db085d4cbe2be88951022058a29ad32f0cde19b4293c5270a6a1c02972c02f0d9e031412c82e511020ba4155814b25c94cfe2619336a317134c22f92a28297052c8c5533d90fe467c048533b88b6255a99cc60704294cde36b86070d31240e790890301214cbe25f86d70c0a1a62996c45b23ed230601a827f014105963e1887e815f230426480af1f4602242628199201e134c26a9135227a108c2c1816524b52306460900e90af17a4068841b0cca078c24a889510ae203441191df02c607f407a8432823f047c0918028a53b463405948c1815e3e8c9548f21227e01040cc84c511820694332932d018202cc88287eb263220e42bb859f0ec64a74340532da27e02bc7d192a91e424cb489680410332131446081a510f6028c831803521b617a40f1932f0fd602ca99ac1b5266723f40b953318ec61a0a997c41b103a241c00481fd01da10ca996c0af1f46066426292bb006e02a4149932b8c1a4ca601b84c525994c9e3928616a64b005c03f532383c609d2990c62508a146e627091b8a63f178421d531d80ae00a28fbc54d08a1) (q (ReplayFast.packedGroup 6 0x220c0338069089204bc30c9457289e03c4a2dc90b085d51668cf8092a8af3e9c7d486bf0b8a3e9433584e11e9e515635b829d232d513e111841b0122268c3f0851b01d2477ca1e8431048e45d4695c88f104d349e023841b0cca513c44c889711364ae448388552352243c6938d2b239610c421785770892019c03485e30bce145c28c812f0446166c1238187104a3dcc2c088e6a89f23ac360944f28a74a1ca28c0931f51513e02387d71106019c0348449025e3ea4903c223083623a490387bca89b12b42cd544b8caa16242b2859aa573226444d9287120e243c95c8090a8930624131543fa85213aa8ecd1d9287d50e60cc88faa86f16240b951d9a3b250dc23f942d220150dea1c91d9015e506c23f9101286e417aa23c14f027e0d12a22c7630b3d50de023845b288a226444b889b107246a4487844900ce01a41aa812d0446511c2498577033223ec2cf9437151644c2a23d18d1c7e390c20e87f50cce186c468900b10b20a9c05a544591d650de0cc88fb22621b04899529da53a1f528ecd43f287250dc8ec847f1f3d4766057941b08b611fc8ec8e3f1c8603941bc8092a6df181c9b74379808e1f943ee87e10f8246a44878447089246c41bc8066a8871ccc32a53918d3e1a643aa939086f3045c111835502661fec40088c7140220ac1bc824703c609e4333861aa88318149245437a86e50fe23f8f1ca87b078c9a9543b8f761f82a1bd437287311fc8955437815e506c22d847f20be3e7ca1b91d99c7e390c0499287113213ac8ec900aa86f38fc7218047083a05e406880910fba4a1c3db81e32546402a8ecc0470fba1f848c691a9121e4b74059844700ce01a415282a7023616b41aa91d8a86b14ac3805433a53a225aa18c7f3113d50be3fa8896a85b03048f4542b83f6208e41188dca8531f6c44f5427819e0022a0dc4cf283507ee0f181faa84b01347655423910a226aa10c89d09d9460e8c18092a83f24dc049541d89c216f2997c0d1265d506e265900c90874634421541980ae1f9aa0bc00327cd48d62119234906320c48e55415802e020aa09c20f020d048e091805ca823134c8dd540f8cd61ae2a06c7f31129502e3028292a81303641a25407886221f443f88210fb607eca02c00300d14ff622f93fc95971d6456554038a6e0422a00c5e10ff146fe8df81faa7ff08dc17253fda36a17a498953fb806613049da53f98b1a12ca9fbc5e908654fd602684d301654fce2a88452a7e3122c04253ef8b06067c4ea53ed8906476a9dac47f27694fae23f8a2aa7a314dc9e8523589be48d29f4c29f04e54f9e33282749cab05cc72a816ea7cb098410b53e380ae108c23a88bea79f015c9e753e1898a063405153df83c600229eec59f0b361c843aa8700a7b711cc3f3535988464d629ecc517085d4f5e1fe82e6a7ab0a1c05253d38a5e4f4623484388bbb00dc260852f08fe10e2118c2310bba07b29e7c4770fcd4f3628b91df085d4a5612a9294a4ab160c261859b0b3e14c42928771272649529e5c7632793199434153c786be0c5a9e2c42b15294f0e0c580db02e54f062c18598a56b4ad43eb4527887210ec2fc8526a5974b2c3db53bf8892112c2688546914b15fc2c085210ddf229437753bd9162228a9ddc223240f481c47148a98a02151c290923d11514ee638e874924394ede0f187b6a76b14dc21c53b38032085a9d8ca01104a092a9d7cb131f4518b635c862d0d794eb604585891ca3108c72853ab834a02ca9d1c05b06894e5626e854d26414df648680b2a65b036c016922d8a6648b28dcc3f3070944d604584c30cd61b2c2708fa3225b109c9b951058a92145286dc7450cb1418e9af80b2a01f19ac7d1c08b23713c862d081731cab0fcc43a484b8082019a086d395012102be807884b021a02bc26393a1214a23ec86d91051e4209047d18041265a116c9be8033006e44d4831912d1caa106c3f587ed103a243c8be80648fcf137c3f3532d88b64e8c896841b015e212c08688fb220a131c9d08f210082429486d8241053e078c99687eb0fda2074004890f03f2033c03282fd025645f40819062a65b212c08680af098e4e847908041275644d499680b4a74702bc425810d214a436c47d9105098e4e8479082410ff217840f181fb103646348e693a2a757116c425810d015e131c9d08f2108be44b49d4c6050ff14e8e057884b021a23ec88284c727423c8402090a521b6464e14f81e323254e8601580bb01454e0e3e087bea3db0de41bd91aaa2fb078c0fc80e70f7544f631286569f4702bc425810d11f644149548f210082429486d82411f454296263828d006a02a27d1cfa300d245f489a4fa3821a4aa479080411caa27040344e55884602bc08692a91e42010426380892706394633592d891f7131c0608287014d0436086814d11f5115e314845691f7403c08688fb00ae4e8c89a48fb821a23ec7d191ed04c2024c3ee918d0fca208413482370a6602bc26190db1096041c17e921d03f21ddc00193830b4123ee08691ed04aa09a483193a3226a3e8c04987dd231202bc261842327423e8c4258e511caa22fc89e936b271642942c4859b0b3e14c429287710e024e4c31185df004623ec8bc53a3821a4e84043910527023e8a0fac1f501f547b608693a1010e44147d180af23b644b442593a301261f848ef91ed005a) (ReplayFast.packedGroup 6 0x529e0ca853d0076042aa52c46300cd528e26780b49393133c02089c90169528602080471af1527e44b84eca93b225c2774901a312463426a8900a93717dc94c535fa6be4e72a3bd47720e2034485954999e9203447a35497a3be10c2090c1210051525640687e3012d524e3948318a9230104058475787b60acc11087568137026c14d802f019902e602684d30171523e26784eca91b25cc276544ba89613b2a45c4cb09d9522625684a3290f1cdc39a86b2a52703449495485808201a2a41c05908a9520601c8102a8ef51dc859547f883605fc4d144af895212bc19c805d155951f646d91b4a8f724248cb5479808e4e42a10c2bf015a29fca105477a0e244c48ab901d02f64e74a3ad18702ad51ce6c491971d11502601c8107020a0bd4a045471965e020aa37c00f001604a2a36c7dd0125113e2ab844f0ae951ae36284eea8d306942de5467805602ec03f54658fc2477c21785170b39168e02684488b3b167424d85a282d71d640b55179830e45e2a31c04d088d51862c781b70b79517628b93108287050c20a81dca8b30504016840d082610549c78b2f01b201f28f3c4c723cd515e49b84ee828f051c184810280fb031403e54558cca09e2968c093250e22643f091df093610bc276851725a22bfaa27c047088d512e4b9842ea88b002c00b8589031a05cc8bc80a90b3e0fcc1da88748eaf0d3c3ab54258cea0a52a11c223049127f631f82148d3f1c1c39e46978d2e127434f4757849627f420447558eaa1d5c259540d88ba13aa830c4c520c11ef620d84630f79101e385874087bf0f7c203438787ba101a0b5c16b070d4eee248889b09d94e7e36288eaa723133c276943101694db6335869aa4bb1d4c3c552078daa12e427a51d9835615f4a0680b29ee71f8494391df23963dcc2184ce58b0613842594cdf892219fa06bd42311d5035622d80af23b2035478f8f0f19be035a671c27f0151337e78784cb083603040cc88b911f63c049038f248a1314549c840d788b63ad44858f1f1d6a035c79280af086210bc38885170bc23c9c36b84cb19c6337c20d8ce524ba197c33386690d320a04a1280931e023b2c3ee81e3231a46a43db91970892111c28482a52602186a92ed459112933966708ce50aee16642cd8341030e3bc42be8f2309c23d8206bc0af0996035c05752518ec6166206bc093250e226427686c11e4d035606b941b08b6035488180c11172436420d819911f644e4903c665239617a443e887714721fd4341912d8aee5112465c59b0b4615dc3b187f524a122e601a88b8904f232c455861b0dd2151a2e7c1e5044e09d206ac0470836116c4138e111c2a066406a887710fe477c8d487db11361124223806700d213ac4758619022e08dc35f912d22124dac32a910b0aca17142cd8583220d03567098e151c22383c023841b086210bc38885170b36168c2bb85890b06424c883920722121ddc85292992192442c2e781e30b8a13ac44c88971136215400491a9121e19a406a844900d2224c11188c90c35481e218841b0cca472c42a8f72904f106c22d9207285a209a903c04708b621dc43f91df120e46a43ed889b088e019c27588eb022e44b4023845b033223ec0608a2f202544b633286c10fea141c2d385c924ba151a413c047083610c4217912d1132225c44d91a9121e1124223806700d21cbc2e88223104e4e7ca25482786aa045c217850108621c4420d8665239621541238825104e229c91e873f0a4215ec074889305e20022896c42f0a2e10c42f08047083613ac47586bf225a481ca25939f0faa46348d4936d2775512ea1c9066a7774eec1439342a77706642cd9013094612b4a2a539f8e22019c034835501d2002492ac1e3241b079c0f286eca40f011c3eb888300ce01a42248447022e238c46788c7115e238439f85c50d9144b621785170862106c33291cb1ee621542bb90618332166a7b9c0470fae220c033806908920d549dd4f618cd644b42594e4da602238a695c8c711c5349e415884c8ddb091c69585ee81af506c37691031f22116c6cc804701ae414495c88eb24021afc88480471c2a384422d87d7110646c40338449046e04bc30c944f02ee05e49b5944b21251bb6a0d845b0dda3e846939061032a14cc2cd900d0b12160c02090a3226e06ac6cdca5f0165349e69392b900824032693d00d008248043eb84ed09d6106c7248e4d00ce01a411b8d27227244ec18a85c5226e138492a927902ee43644d180e92879349e360913a8ddb116c693853301ca011c06b81950b363d3c2c485831ee63e940d580b30fd61fb4483890f110a10c403380690892111c08b83550266483447140d781ca4804023841b0fae220c03380690892111c08b835502661cbc3fe80d7247a0bc437182f30dda14849a24d99808e024c3ee87e12352243c224806700d20d549034d278836116c6938d9b1ec2366490080d686f312b434c40d7808e1f5c441806700d21124223811706aa04cc11187fb100220ac12381e301261f741bc87b70a12035a693c0470836349ca2b8899112e226c95c89072352243c7d38431085e112403380690dae178430c80e9046e1954004874903c64e7c7c154579a4e011c20d9457120e10c42178517240251747b9945f830e16242cd545d9f4e1784068800903c6462c7c1545791d613ac02387d70fd6))) (q (ReplayFast.packedGroup 6 0x4c0c9af907d287f12dc926c4db24994c0e0a69302a6bf3f646d58daf1dd24c8604992d988c6010426787dd0fc2463448780b5016601a4a52811307ce0884964c35512e9486e39087232435490e0be8900a45f48bc90dc195243548be8388c0d897a4b2221fc037087d302e3bb8c0b00e61c8c3908c0d2437051408351b98082133ca1f8066982f40bc2e2902a982b243ca524c0d9ed64aa483080c301823ba42c1858920fa3f6482d9081207e133c02086c70b8a06ac059943109dd302e0ca81991ed5300e26b84d911da15b25ffc04708be019a5f6c247144328843a04bdf8a0214825eec4eb099a133c817495f92be02425ecc6c709e12f2621192d8978b010426792e7138252925cbcbc517fe306c60b830105fe101c5cb85f4978b2ffc60d8c15069a101c92185229787137c9904bbf982630542158c16977b085c1494bbb94fe492a5cbc88f11e12d2e0fb83a892cb486c0b947c58056028a21ec469086d03b623184ea80e703b409580730ef61ddc8a387230e421c7c21e8f450f8a2d2c8b68b97098a25925cbcb9712cb3f1c4b29032972f21ec0cc90612106028c2c48035218e43fc0bd830116452dde00593b296971ddc38b877b0e3e1c8403980ed087a1f1437a848529792cae26c84f68f8b3d143e28fc7228e04ac0e581d1038a40cc4b2916d096e032c2cd91290b0616248b790c702fa06ac5ef8bd905664d7a4b2c04101261f8448794a500ce456c22d94be8f8b3d14095914701864184819916d0b06162402084cf22de431c0d592e70fd61fb4943890f298a52948ad4561897a10fa21ec14d01db1dec3bb91470e421c5c0768177032a06640c390831f8e431c21e85750ac211fc8ad456188b6025c3f288690ec6516c0798375074d10f60768177087a1ddc0ca908303323f1c38f87230ef6451c03980970fc249944878187218e0344390871701ee0c0487f82130aea15847a280c5052d158622d94c300cd03b63bd8777228e1c8c3908107210653343bb87210e46041c84180730e3e1dec38b86f10e0615845dd8bbd17862f145e4896506ae07dc5a580ed0e5643fc7a288f70a7622c48ad85ef085617545e08473090a15c48b3916d0a82011c26587c48ac31ddc3908723020e420c039877b228e1c7c378856106022d2c07990ff1e8a2fb429d806322b6516c7e390610b122caa2b0c43d0e461c8438b86f10dea300c6048359296e23e445b8c050ae215d42e484730b4a15842ab81c9067a2f743c585af18152d2e8a3810721060c0487f802f042e008c595858902e646e40b74b2ba28e431c1c48375181a03cc5df4b1b80720424486c023042d10f63bd8777228e1c8c390843d1f8e131443d8b1b210510f6039877b0eee451c39187210ec6536c5bb9083087a025c3f287dd10d246348c48b2b030e431c068922f07fa076c0d28161121a0e3c5a58757016e40ca595c7210eee1c8c3bd914729b6025c3ee91a90e2e15d42398b2b008e459a5bbc7210e4649ba595c5750ae211cc22d84850a82459c8b684cb088d01ce3bd87770e461c8438f8717172e2cac039887b210613148a38b1b8332028c21e803521fe0c045bb80f116352cae38b877b0e421ddc3918b971f8e2cac7a2914729b608dc04887e1121e5342595c721172e1c5c9814b1989a6518a21ecb19164603cc5954073a28e531c7a2807b00e610f48ad92a91f8e534ca6dc17702fe041c84154d39f8e08dc04887e514fe031c062916d225240cca6984cf01221f748c694db056e4adca6b54dba32e535e9e79166a9a744a414f82baa98f451ca6987d7250e2024a63908329823f1c0cc9147098a40cca6b859aa9b3133c27554d78b0616248b790c702f653560688156a9a708dca68c57508b6530c03454c7820e05dc0cf80911f8d530e023847322cd49be0ca8106972f08dc3bd8777228e1c8438f812b029a3d145cb94c322b612f4a6284370fc2116c93754c39e8a04ac8a394c30faa4634a6394d11f8e05fc0be9083218e071497fc58925fd534683080c30b061624819916d22de431c26794cf83564b9aa63c12b1e8a530c3ea87d7250e02447e390610b061624819916f1202431aa61c23700d6019422d846308be00fc8b69167096e135c22a863709e92e5e3bb814d1e8a04ac11b877b228e1c8c390871f0e2e1bd45cb845b00d61f5c94387f7299e420ca6384c52985533e3bb814d1e8a1c7c390823702561bd438b8723172e116c03587d7250e21ec0498fc6a98f04ac8a394c7299b05ec0bf90c71f8e532e2c49060a98f451c0488fc7298e0c0487f80352993066405154c7964603dc0c680d1218d531625e9249087e420c01b94c39f8e53060bf8096972f2e5c8ad94bf897a10da5cbcb97297a45b25cbcf45025608dc2318b75172e01ac3eb9287028a420c07a8b29012206647e354bd896e15b427b84d909ae23b2a5dc4c50332029aa5cc1a1020d52de384872aa96b13140d180a8a9671b14360910aa9632d842738b5e8c2b1854a584b8596f62e441c78b84a96300f421f54af85024db2a4ac041253a01a2630c2f505f6488a62cc0d1292a059a5fcc2f518c22fe462c839917dd52b6312896a97f331841cb839517f152ae6cb83011bd9318617b82f518c231441cf8bf087a3066c1e8456191da155c2b0812503ad21c62178fb0907f20fc43854a9a6265292a49c0ff2925) (q (ReplayFast.packedGroup 6 0x454c26789052a0a4074a7e9152aa0b454c27b90b3030602247388e7308c24534a8284c50b3e166c39085252469541627b85892165540e26780410da6444c35f9501a72a2412a7ec4cf0d7e4e568c6949e89ef407435f84f7226253f483880d102f61b448a984cf2a021fac8c68809112e055c8ab84ed22a6116c23093952299540680e86d122a6133c3698a652225533e26a94cea9ff133c48254fd8066067c27b901d008253d48a984cf29fa02cc0d281ab2412455aa7ec4f722621b4c889901d0d7e1fc453f829f057e100c8ad44f7a03a010436991130d7e13140d194ef21d253ac12084f729f70a7ca7cc90510860af2a7bd25b0eea1deca7b44f7898a13242679153018613daa77c03529dd53de2c1859b0a4a1c04589842719c953d625d80c3014553ce25d80c323d153c625586bca9df0a2405454d1808e1184a6854eba1d2116c24294eaa9a3534447554ed8d7e534aa75c6d32226454c12086bf29a64072a74c35f062518a63148454a3ef13748fb54e78506539606094baa9c700cc58752c9a5ba088402080b300ce044c1f392c8a9c312ac014542fa85e13a24eec71d13b94a7694e8066a9bf17148ad54dd834a04ac0eb4b0b80162c2aa6dc05708a9534e267804109da5346a148068a30300ac8c054cd8f8209e2a63c1970506028206fc0df036605baa62c35d0625530e1868210959f13b456784f086f3126c1bc54bd85de0f8c42c54b7844618762e8861c92cb022c2c9838112c9323e2698c8ea8d31b5425c84f8a74712e43be819b0d3a167c30885ff25314e2633584c319ca497c259535f8c0e131c1469342a59701348c691a9271202d224ac66506ea1254429880d0f82059c95cc00528a946e68e5887d0f8228e42f481e30cca470ca2a868305fa0dbc3b183d2a357131c14780a68dc3135c370513f91aa19fa74fc463085d3a6e23f852f297d198e2e88663260222ca647d1a9231a0134a3180b30a8251a22e7c5cf1165320e25b84f498fb130c25686870b4111b626b846d09ed30a60238448982f1d8c33e4c0da5321662605c1770fd130263b19270980705dc0484bdd8a2e516a5cbc6070d2d22fe25a846708711b8625d8471017e13da291c42308d222fa28fc423117d0c7e29186e10a3d04de08d873e826304dc18f813093eb12ec3e2445780b6115a476c059274521c6260843886ef024449b948a86d30fec0ba432992021f7210fd3cf2235047660580730eee1c8438f877b0e2e047410f832906d230341bb45d58b06489a1bbc37701823ec21bbd13102fe0244943889906ee45342ea87d1899e40722eac4eb0b8a305c8ab43778fc2243c3ee91a90996011c22380670a8204ac2b84369981a032c8a9432986520da47978f3d08f252fa1b4c0c913ea454a194c0c51e4a3cbc25e843f297e11a475f8f3702fe02442658376843f047460580730eee1c843bd8717043e0da419480c50baa133c76a45d586ee53040608ebe86ef1f7494391a9113213ac2e28f410b06138476a8c090a821534a318f3686530314792421f9816106c08e80730eee1d8c3818b970652032c9af8e9f1d3640ac0bf94c11346043402087e50fba1f8428c8869121e019c034812f025a03cc07487b70baa087c1d483a707fe0ddc8d54329972e302c214811d00e61c8c3bb87210e2e1c0c06088ed1eb2133c02087d10b8a3f0c2c18c0309da1ecc3d684e10652019c3ea918d235202cc0d28bdd0b790ca609585710a8215347dc84471106241c43880f10651300e44b889b2352243c033812b0ae22f762a0854d088e3ee23e8c041099e352c6a78429237213ac097812d1132225c44d8907231a243c43880b3016a01a407983e704421f4464148ed981601cc39187770e421c5c0bf94c1250e226460188ed09d62f742659025182f1534239856c91db300c2718c170b0623b427688eb099240942a68c098ae207142de48ed89c6305c3d987ad11da00fc02393592049300e267804109d613b43d987ad11d92e5e08e8c0b00e61c8c3bb877b0e2e1bc4065913f01823e9c80984cf00824ae427584ed0b8a1ecc3d691430b0623b40bb8179215206dc0b88789070923b620d89a301221f844878067065303cc63e81cf1811047660580730e461ddc390871f0ef61c5c381845b297e2e5c08e80c51e4a118c06580ae823b302c38187170ef61c7c39087770e4601cc22d94bf172e0ca408e836908ba0da406080c51d7e3b5479b817f2982133c2ba856d250e072c2a6889918523d021b4c0cb018a3cf208ec6f50e2e1c8460187170ef61c7c39087770e4601cc605870308b652fc5cb8329023a0da41708c8f018a3cf42b685c50a9a3d021b4c45b0cba0b7412d8267191e3cf478584e7060231ea08ec7170e3e1c8422d86f70dea15d42b6811d11da160c3698369192706ec3c4432988b6118c22f8328991f324c2158c8e9807116c25b86db180613d2194c41b0562032c9af8e9f1d3640ac8af817f298215d42b680410a9a1f743f0812b039607140e89169231a243c9328bbf09aa240405a80b300ca10041ff90c1044206b48bc8329019e20ac9658246972f116c89885750ada031479780c10196072c0e88fb1203a454c0bf84cf08c22e5c048914d250e153444c91571853171461487af09dd4d7e06080cb1f7d48be16e924498171c8c3bb87210e3e1c5c605922f2436) (ReplayFast.packedGroup 6 0x4506026943aa2770bbc17893e8a267011ca524f27899611846144251830a0dfc0da816c827b094403f813d0101094602a805302960944042446d896e11b2493c02d24711b864938f270dc24504885c4892aa141a630c92f70b793ea64938f270dc2450424480c929bd39960a4922c8dc31b844938f271cca3ea280ad41f09dd399649393cf1e4d265e0188483235d1b8637087dd132e4052730c2912685265e4cb88992612220c3f589271e4e133c9e7913b009a55bca3180b30b5a4512370c6e128a12db6a0f948e967717849a549978dc2514a3e8c6770fe91b86370892709163c9a370c997228250644938f27017e405437087d1029a021427e82d520d1265ea0c91eb124e3c9c0158e651cc240544cb81a5029a076c042807f06c607c4597910b07d60a7c5b64997924e3c9c01594192aa644ec4cb92c32215265e15884cf23d62cec4938f27009a02cc3f587ed231a241c4428897089213b430c86bf2966451c8ed913308620a7c2f08b6d132e195aa0cc92701763c9a8f5d1eb015e249c793955b22661174a0c913aa3d7249c35d8f269f5344ec22e928d2265398e22e91ca93eb225c8c68899106647aa05fc0bf13e9249e80a8927226650fc05784631cc63ea40cc9560ab0f13acac2d3151131398e49391331cc6116c22f84632276450426b901501261f748c686d12b02245c3129145093a1adc26a829d25b9471625c91c4aac7024c8c794ceaa5b4a2403550ab808228ba731cc15287e450260ad41f1829397e261859a982b558c49391331cbe398c60a90ab202a133c275952d01261f743f0918d121e4b7405994a500d20f9c11081a706aa560e3e988b50b9154b62d28a5f2a59305660a9015124e44cc72f8e632641305649391331cbe398c0c38589202a133ca47809328b630543ee87e10a2e4ad48c6890f0b364b7405994a509860f9c15a82210226451c47492c0982b024ca2d87e101e23052ac0c54d08e62f0aabfc4851905553e242954ea89312cc929c42524a53c86262819f01b61624790944897a303d45e85579851a1a72984d57f09d5249e49380372af202bc984846127a644eaabfc4cf20294c264938199261144fe89f88eaaafb0904a68557baa3a1f52abcc92708f6130448bc4db122d55de01e93d2924f249c89d957590d64ffe00593d2924f3ea40238927015e46de23084cb012621e63ee87e12352243ca2780670a8204ac23f8878924f46dc88580cb124d46deab591471f52024c9438899273e4d248a0492788fe249a870c29d27fd249eab591471f5246dc057929f21c2024c3ee918d0fca1f0414c866503c6249c13c836f202a133c02080b30fea1edc0d2815d0aee033c0ba90aaa36f12d423c91b6aae711ac06a55718b12061c913556f8b0655b62708c8eaad7181474d5569897e116c302843aa6134c2480a54bb818652eaab3c605297d4d8625f9360a7a712f49e9556590ee21fc8ef918d0fb6226c05a8069056a13b2ab1c03f008e4f6c89d51a7a34e07e28dfd1bf0861554e02b8956a61355848a080c32612554c8995561899e55848859563228e131c85293a121c255547935563853e133ca5984ed27222264001883327cd558606088fb11824c248a390e1226619942f491cb083621f443b8a390fea1a0c2bb87632abf13142cf555d88be518aaadc0370a5e21c2aacc54d0add54b68a2952d2aaf13540595555848201048c980689207240c34c51938faa46343eb88332325554e24286bb1e4e030c0cc921109fa53d426b86db0daa00d489d910b228e4ff487055518da2553e25b84db09e955360bb9226a9bf1b6c27e534989b612d4368847b09e941a68858177097644eca79818320d242ac0688b2b228a0a7ca6f46bb817e122425d91b68d6b0ed49a444a58d76129435a52f58846016c97a554b8a9e16f209bc5ad026d4f1e39480ff278d5526383954786ae1caaaa2c533062d550e1d791f28f970fb409281bc870f044c1a887cb070d55063f28092aa7f15a4081553d822e04caa9dc06304950e2e1c583f105c554e641087beaa6f1c3c18255358e160c0aa99c35b2a631c8c90e552f8116022475783751d6954b680a81ab228954ae1f886b8aa5306e40dd807ca52f47348c4827704e6124c94b49938126264c9fb481f903e07f2a1dd43b01254ad602092b500d152be36794aeaa4f0d74393820d0631549614e86bf05c5548e23787e6aa27544c0b151918fba46343f287c1232154864018134aa3f0d8418b54fd822a53f2a8ec4d32595546e1e385a0aa3305f41ba8097074e48c691887e2aa2f078c0fc55158f161acaa7ec11329fa544e24780b2aa232354340550f921e0192a86c77d0d3546063328aba928f25244a380288fa302fc8c044f78fa2136c3e884f71e5e466e063919aa9bf06ac0ab918701711f463e8950d1f62407427b8f2f0da6444c9f19381229948b6016941524591f468ab91532a1a3ec43e886bf01264a1c44c94df09dd543627b92a91e5d542e15e834f057d540e0d194ee89ef1afc27b8fb10da2454ca81914d2a13507c4755503a03a1b448a986d322261afc267915b2a06116c5e1854d22ae1714a8484eeaa071b44a819152aa132a8444b55078ef61c02a82c58309b21702a7ec0d30226058aa75d18d120913de27b90b3030653f425d80c329ea00d4a7591b6a9fb407402086d32226))))) (q (q (q (ReplayFast.packedGroup 6 0x35da190c0ab00fa014417780930fca1f041788273152612441918d65051635bc4348177064233046c2846328c90c8e049928711321f944108aa5228a330415a93cf04c635da190c17d02fe357c4338d5884c71174276405180fa02ac6b482851ade01446be84b904c605dc0be817f1abe3564065858901b64fa4999431d90ea05ca131c0ab1ad201446be86d9097201f41408d65050a35bc17782f105da025c13187e50bc21f044348279074e197c7274051815601f46b482811aca0a146b78675064a0c74179832306421b8c37582ef05e20bb420d809324721f943ee92870f8221a43db889904f209cc0288491055210ac27584ed1082239436487a70f660e8a308c5e126e5092e22e948a80a3024c3f091df0fca2084a2d8e9f08661174028882d1186092c0fc85ee80fb302405584b900fa35a48e08d6f195e0bac66380930fca1f8443491df1b0a1a742f092390866359428b86110bfe30326c2c2ef05da1d8c1d184031b19302603e80ab1ad247046b782f305de35f466380930fca1f744349189098630246af8de702fa1a7434d816702c2178435f85770afa06940648d8525aa35da604cd7d01261f848ef92650fca21a4046808b030e16246048d5910ce033466089291d3e12cc28b92d298130bcc17782ed02fe30228e0c0ab195e0bac17882ed09861df40cd94a91afa167c2ce84ad0a2e4e8c34e8d650bc24702a54c0ab0efa066ca548cc108c6519404954a981561df4261819b24b6361497a8d5f0afa133417982ef05e2106c0498c590fba51946ac87b70fea116c0a0802d007e197c041827b0c861a7297ac19b29bd48c604b9231074147068e084329bcf0bbc1768763074e0e8c0be84031bcd46be24d84ad0d3901f636b80ab198e01f46be84b929521a62663c65f152746bc663407d8156531c6b7807d198232bc17982eb05e2106c231934b0bc210c4086923910ee05dc0bf817d1aca1edc6ac8d5f0072011c2c480db25fe022c06f8d77036a4bd4549534b89864d2aa63c0ab292652a62f0860724723592a49c6d71bf50ece39183b325fe0c5aa2bd4570121511623184eca887004c0138210a8770c1c10954118e7204941a253ef8e6e510a9e8c90b08654ed6261877d0336496a9d6c17902c1103e20782e880fb1b5c05593b5015632bc9e88d6f05e60bac178841b24724eb404985e102ee05f40bf87dd06f2357c6ac87b7007e01f29e8c6d727a1032622e80c929154f463be84c326d94ed672b8d64a75b02443f2886905de0bb491c83a70bc21d8c34b53a5861a084a09ec0c50279476626a91d88a4f11fc2935353898a511299bc46329514cb62be93a498b305e462c52e1809a5042963c4d32ab9051e0168146895f0cdc25752ab85024cda938c34d2a69450606094c68b47134c2d1510580764ed2203c34d080d162e2c59104a27713149f7513580764f42740d2c70861387e26295029bd70ef4a994871806e21c221fc4c1087d33461af94928fc719c497040ab8156106c17982f119a21f8c14280931bd61f7402087b69bd744ec66b47e381561f8c3be8cd11bd61a5c35f86d52276387a3f1ccd10fc537ee3be869699a3106c17982f11bf6024c3ee87b7009a4f3c6684deb8bc2181c91c913b1bd537ee05582850dae3a0424e84ad0efa395c34b85e1226a013491c8dfaa26b106c17982f10f6e4d4c43b817724e210ca740c6d70156391e142827a9c3f335c44f8e249baf461c0b44dc9819213b213dc4c32a1902ae89d80ab22823344261827b275a3702668d13b1c3d332e3db87d500d12f26955821292e716245e440c992e610c2055c27b08360bcc17891410156024c06487dd0f6e01046658cb789864eb23f1c4c31b921f8c303934a8fc7106c17982f128763342064c41b05e60bc4a1d8cea8157450436b82671c8e0a0405587e3091203248ca47e3a79e39e2055c7e304f6106c17982f1012637ec3f287dd250e48e43e0886911161edc44c85e11bae11dc65b80aa9baf106c17982f101261f743db87e31bf648e42f092871132222c3f288690f8209ec32b8737279e02ae26784c305d60bbc17882ed1bae09cc13c80ab0926197c34a91350ec63a041d18e8f0b8a16dc3ce84ee9c8f391c72bc4c30c0e462a723d1411c8e37ee9e78dfa9c8f130c6e4cb3b2471331e17782f104f11f8e13d8dc90986022c2c491410fc5219e0c5932c8fc73944723427b85e60bbc13d817d10ce395c0d5857d02d220343f1809290cf09ec2618179198e05dc43351c58196471213dc41b05e60bbc178935301221f943ee87c1231205840b380ab092609eaab0ca5303f1537e2c4859ea9871d8c2d054b38b121fa2604c3a7181203ea89dd1af227511c60638470a283106c17982f12281367e3e09454998f52cc663841b05e60bc404987dd0f6e01346cf523981261f944109238a967106c17982f128770104a1d546384c20212a29c1a502e951463dd87eca833031c4934d9fa79e367a9a9c2f305e24d4a4bdc97b0d654fa60da934f881a0762238c4d708e24842131d34f247101f606d817304c60fcc016814101be01f2984c03929854bde3b18684a4730bc417681fca45b10bc60580909347106c4d1489f899e106c17982f10082118c27687c3113d170e01b85c2a3d700cc0cf91db898a02a28d7c7c12a812a9617882ed1549451617882ed03f1) (q (ReplayFast.packedGroup 6 0x28cc1ba829d27ae0e9263ec881030e16242ce92d30b3607540ee8c7d093a06dc1629629a4ba1ae2021c17f012e1f848ef842f121e1f9443487dd083658b4021530f84b60ac4b1d86c1261e58a2b1dced70f7a024c2f095e1227a409a58dc6d3163558e63b58aa8963700e40a2825b05d22c6c81680af0ed64f3443f919f012e05f47f3963581b656ca9e6c039085e4c0428b82fd255e54647f3513d88e644f258dc25b05d200e40a28b1b0d8258a45cd84732c6e1dac36093ccac531bac5cd847328354f36b148681279a58d2b1bc4910dd558d6aeb8fe49637051412d92c505623b5c6c78d910f7a516c04985e12bc2145c58d902727b6220418588ecac6723a487c53339fea58747fa867526660b9c172c2e508260a62b18ced71ff617a43de53cda55e4f3446b4f7389a63dcab17c0932512212ab16d55d025a03cc1d381e507520f64960562b81261f9451c9202a74b09f49d256298ed605f455d42e988260ba2987c6eb0ed62bfa8e9c45b149f031412c930e907b22045274045812601043ee87e1231a243c0338069025608dcb0d404382fe024c3f09265121e1f943e0866500ce000c0008043008a474c13c80f707c20bfc41e51e5a3ca024ab13c5e10d0558962f08432ac47133cb10c0930fca1f743e0918d282f505c05a561f893a189c15586b685d309f4174561d846e07ea3e8c4cf0fa2523a2ebc65d0cb6175c30b561b83b60b9c0d2829d292158660d281d6ac2f061c0b95297a04240a42688f7294670dd40be92971465585694389072459584e2cc873b8a621ceab08c5990b3e145c0bb89a2ac1f12dc9e0560d82f20242980c431085e1784980560b91d23c1ab04c7632bbd54b6120952d0125581e1ba9296ac0b145cacf8682ac0714cc0835601830e3592affc5330b3957f61f483af10e91ff628081170f8f04cc3e387fcabf706542ce55f9828a06542ce81d71bd6041aafbc0172b6557d63a4836cab67051429995b2abe715f462c55cd83365734aef55f18782075aaaed55d00cd0c8e2688322abdf09a40a695a6abdb0bd408455eba53205d2af4c7e514724692af3c71f0c2d57960a491c0abc705242998574809f106c9cb809328b6258c2f385e30cee1f743fa91a90a0615ec2d38893088e1114464804f0c3557862658f72abbf066c2ce55dd86b60d12aedc5e1272d57663a48572abaf507ca4555d58b061e22ae9c87727b157460a295cf8322040aae6d23b03ad572e3a4865aab9305ec24a55c78d521abc32a55c590ee472a050c1910141570e09594a4ab83159c0ee55bf83220412adec30b020d56ee39c87350b7d56e60c881dcab6f4a540a58084ab6b4f3c7dc55b3832a0412224c04708911cfe589897a889301a4a2784492266045c39f55b1ab0a13b2ad7c41b262956b62e28ec0ab5756342ce55a9a78e0c5c391859cab4f09542459295282256963998572ab4754c408355a1886247868f08682ab3f1d8c2ce559d8d86480aacdc023290150168e585e9048221fc8df87db280955be0338069025608dc58d45298a5255ba8e0c5332381566614e93e6ab2f231c459548da91a472aa61c4c5031a1624a6186809e4319947905595853a1292ac9c5490e011d7e3af8388aadf03742c5473f8e7e485447145b7834a16da545ca8b2add564611b94d0ab1f167c28b87631d3e4784901558d8ec6480a980c51716352f7e11e91748a0f141c98046ef8a021bbc5ef558bab023b9aac4c7e30e0155be262819f0b41557607487b6aa6b22c42f755338c162c4aa8dc8cd11ed47e636291f8a08b231c822550d846e0852a81c517120e3a7aa6fc71122eb45d445988c71179531e2be8494a95337ec43e4831906248e2a1dc7810d7950ae0f48216a7870f1410b475d805e122c3ae52a7a54e21f29ddd1cd27cd4e8e2f491bea6ef0bd417c821698a70c04629413b805a04ec06c810484bb193435c424d84ba09341a25333853a48e2986c8af0e7d48e63329322a3f3472c2f491df27763a028e0c30d2971468e2f49145a85646926fdca390cca37ec8d24fa9851202ba790c76b0d0137ee3e0882103f60ad4991482390461a0a432d26510c9379e8d18189098a16248f5951b1e41361617e80fa9aef19949864d6f898a160c0d1859a8437093c10d4d698c4e47e26b2c58902e135669ee84b292e713144b94cc79982166c3bd92989983167c2ce8531253132be2c493c298fb084c91d82e8981b3ce42e28f3487ab104c1ea4c09893612b434d4aa589861a5c63e869c952705f40bf8ed891cb104c7d448c38996133479a4841850a37ea375d41f09d91b8e2dc85708db3130c9bb43a389861a542568598864b1334191c57d0fe90c8636b8b9684af095ca1d40ab85ea0bdc1e9407d85f60bdc0b9405181560c8c6b783211afa12e4028807d05de0bc41768093198e1f943e08869064a359413986cd07460e9c1d0876305660adc34a820f041230fa1d1c4b902ee05f46af8d8529bd0c9604987e5104202ac1908d7d00a22a9466086d50912031c27e4323815601f41458d65064235f425c805105de0bc40498a9324721f9432f85e110421f043658aa5228a09cc34a8cc105660f041da80c716f90c86028807d01560bcc17782f105da106c04987e50fba4a1c3e088690f6e226401f8a9304e612441918d65051635bc19083a1056e13b4131845b0fce) (ReplayFast.packedGroup 6 0x118c22e86d304b6382c89e85e1147d382e3608ecf0126588c3f2829d1472480c3b58f1f1b6f104c6d9c27d05c523fe6d980430cea10a49628db711fe3a3c79f845f012645843f288211c153a3e0218db3258a36dc47f80930fca1f848ef93f70a2e28e474780af0ed64f221b6c749029e19742eb872706d93a3e33296090d05382e369845b2c3a2f0c39c84df27b6189489e865b0e921d1430b86ff0ce2381e4bd88ec91ff4b146d9804308363c1c47f845f0082024c87687dd2b024f6c8c690f5002e199426a91d9016642340d291789b6f1b4c22d85e10bd23c1c7018e0108be43b431284df178644f4a4186530a96094c3a2873e9b67010c231845d08b64b146d980930fca1f743f08a39104246348ef8db71e723c1436085e927ee1a1428b87630ed6577c78f4db7899e1b4c312958127b6137c5e1803f0e72152c05a829d0d6e129432f86730f160cd458987450ca6196c2f082370cfe1b040fd8f0c9b674b14021846308ba106c47f8ecf2c6217a4ac086c11da61994266867f11a6235c8e6832523be48e47628433053a061c28b8add119536668e98ed09a0b46440494a3f8cca024c3608a3e9a031a0c3d4867e991b032c9994c7d8fa202ba58dc1bb0b791dee3ba877b25321c04292854b25a61454489c01708a523fe7fa8463258a3b1a41ec5172c111556476855508b11f46065962c83e307c447f4415896e167a1ffc76b0d090ba6020929c85bb1cd4252404f9fce05e47ea4045861a20f2021c04511d2032c9cb80930bc24a1c44c804f00863fd47fd86c12c3e1bac27886d308e644f457f87ab05ba3232021c04f008a516c28b93970bc20314158825b00860ba4369963a85d3096c36086eb15fe1d8c3b595df28361b4c89e404384b6013c02280930fca28e4a2d8517272e178406280cb056235fc6c186651da2010c057841304fa4e9412b82132bbe1d8c34086bf05c60ab4155913d288e0d1494b81b92b99010e0278045018a032c7688665205a36046be825b01261f848ef890f0fca28e49cb85e111d20ac43b586810d7e44f481080470086019c7ea812b2799013e02280930fc2243c9cb85e111d2031406582b1009e1054b1e8f07008201a411b86d3227a3dcc876404f808a4e5c2f080c50196096c027841304fa4e9410982e90fa21b4c1ff47d184b6024c3ee918d0fca1f0479f84cf16da1afc171829d282d0ba612d93970bc209f410993a528b6145c17483ff0d7e5824b1543ffac5e04ac20980930fba4634a2d851705c60a74a4881a52b990ba6b1e93970bc2096c13e841301261f748c687e51472516c28b86652bbe1d8c34086bf05c60a7489e91971e65013e02280cb018a1b4c02782e92c5e010412d80930fc2243c9cb85e111d20ac489e8f731d263a3c8b09623054a4b64153812d25810ba602280cb018a1b4c027963d015e1dacb1e962f0256010412d804501261f8448787e510d21f74a2d8517272e178447480c501960ac420d913d1ee639f473c82e91b3200e4ab792af05fa5464b1b42e982fe04b4079955d075207941ff92c0809f024c369825b250e22643ee93970bc2516c20d82e91e7e341468084cf16da1f442bb913d1e72013cab68f4285d3096c04987dd235246343f287c10bc258f4332913d1e66134c9fa85a316321fd42e7811b0b624c344674045ac5a0ba458d8045082b0ac496296330126133c3ee87e111d246344878f0d1c16381c020962f00d24b7496c80b3025a49a2022cb1b2c7a0ba436992c5008a051420a80af0826064c0e981a518fa08dc489960a98fb0b9c14e8c7d0126463ca484c7dac7a582a20ac38d23f61054452c145032a14ccad195fe808b4b14369963d18fa22940578413008a582a452d63d0cea02341c6876b02fe229404b83fd0fc24c148ef823723964ad47834c7d91d24122452c17f012e1f943f0886923be0ea421791cb01e658bc78342e9ac5a1b4c174483dab364c22174c25b11024b141748b1b0cea106c41e95a90dc2590c04984cf16da1f749cb945b0cee178428b87f527de44f42bb88a5030e037c63e942b00fa053ca23800b2c7d229620d84cf01261f749cb8b6d0cee1fd42f185e70cf6516c15888a502fe4f5c77e95e1217922966db8db3114a4102b21c2e90dc241fc79f817f012658bc022939728b61f9409580f307fa178428b8869074231f472555a98cea096c41e95a92bb644f241ec88105d2051401c819523f657fc29995b3020e07546308415255e4b4c06c8311037a1dfc37c87850ce620f435c55a984b60ba458d963d015e1dac44092c5056256a40c385891b3205fc04b87e123be10c421785e10a2e4fbca15859d063b003c18e4d99a0e63b942698d98ab530ac4ad4817f012e4f5cb1b56418b06323ab1bcef71ee642daad4d637207950ae44082e9030e162463e807d029e56a4a159446963f065458f563f907a35a2b1ec6c116d958de0be93d696372c6cb16c6db2667121427e40878282021a58dcb1b011a58b47fa85e9239621f441087c10da64ccab16c6d3258a2c6cb1886c12c5a17a4b1b8e80ac5b587c2398b9aa54f17a495391caac3f575c7f94b1b8da62c6a987c76b02fe2aea58dcb1b04b64b14174930f1afe360c81686651faa02bc0bf876b012e56843f085e123be10bc440851727ae3f9c0c3858918fa4b4c2cd961f288d4f5e04b87e510d2))) (q (ReplayFast.packedGroup 6 0x243ca529133007e4f6c812526992c61bac04987e510d2516c07983a90f6640ca604c0430826066c8198c0918271334265902f2b024092604c0930fc2477c218890f0fba46a4a2d86eb12c61ecc2e28c1308924a5a035c17702fe03c4809913300d6302481282370c464c1a906c12f241932be020887710fe46343ed92689907241c078842e9813362c6c4851701e21674899902508e61dea5f9c4d92c812fa6a4284d3258e1cc41b642c3a27a0b0c977436d86aa010496e80b304420db2372c04125ba02cc11083e714010fce2399558864f516c04987e123be10c4388890f2c5e52149908355064e1b943e34265abb6099436b83f3032a2fa4261945b0a2e0e442cd84ad255622944d595f897d3130c36b828503421df46048bdd0b41123e247849124e52f362e289628723160c1c84b1f890a136490348a3897249321f9c4c3195e4bfc1f988a28bdf05bc0b981b50bdd228e42085ef870a21d4337869484eb12b42d0426584ea09920f8c14103e2516213ac27528b5174e04987e123be10c494388990fba46a48c6945b026e536213ac2670a2e09d2290d18d235204da13ac02d018a2c7a132c265179a09d412d804301261f84a2d91df086217849d28f250a2e00e40a292af2bf64c0477d876305fa546213ac043056258bca2d841b01261f7402081ef0fc2243ca4291df08620d54388920d0f6e14143f287c101ca14841aa920d114622c441585ef048e174c1108274979b010c132825b01261f848ef84310bc24e9480980930fc2477ca2d8517007206540a295ff26024abc3b182fd2a323fa2132c7d104c90db608983e712e90996132804317e63cf4158804306da516c28b80930fba46343f288211e1606540a295f9020e069417e8be927ea000c02580491e6e07e4529847317810db6a2d851701261f748c687e510422db435f8f0b085205dca3281452bf2041c0d282fd17d237ac9fa80030096012479b81f914a611cc11b836d179a0f1c4524bf3808658bc04980410fc2516c48794850fc2477c218871106aa145c3ee812b01ca106c0ca810717d243dc0f987b70a0a04443e34be98fba46345f44bef899e58640594be9899e51940598deb2c3109963e88c83012e1f848ef842f0a2e02340ca826525f60a62132c0431ff2078c8158c83012e3b5436987e123be10c43ee91a90fca1f040ca826517ee104c9718bf3046e40cc17187b3053a258c248932284cb06545fa8be904ca22925f4c5e11ff22fa40fb8bef2772195430c8f27252d320e96586db19054b2e04692cb0532024ca2d851702ee4beea3283c7028a52e2965c043012605dc7fc92cb202605f47f48caf25fe0fcc43a9464a597078c021902b0da64b8c11b841325960b8a971ced501261f8448787e51042516c28b806b03f204ac17e94b8a597104c0f180930fca1f040bb80431b16362414e932304e612441b78963079a0ab4155830925c6075c1a281b9206617148174c8382ee1426242853325a6320a1bcc3790a114a762458e64a52f11cc81250e1a91e1afc87052699096133c90ad4dd016547363be84c30d394386a4290e125b9311e36b9356988b0a7411b82e298873114623879d1885460e30c9594826f168c58c93f5232e089c4599215026d3dce1f786b89d27024c943889912c653642658ff29d1f359c8cb8dfc9c17134c27092ca98830aac6204e0785f657b26ccc7370e66196a680c2f505f20842631c1a527e931061568344987b03843804c3b8db655fa5f6c2f52bb920fe3608ed6881310248b0845f1e7d102622e84631e710b9617292fa85530f6c110834f055220fc2044a3f999a28cc670425784fa095a47fce7b08be33c23efc35717d913a62f495a0874b171427440438fa2010a07cd1830d09010e021845b11fe28fc07c8ea31d4a293c79f845f22c21b4c12d81de81f3010c22d88ff149e28fc20d86d304b603e46cc866519ea33c41d287df015e1dac0ef8f3301261f943ee8a39231a46a43fa9627009a0e9436986570c3211349fa85410aee06942d8941d1e751f7e209827d05c60a748f243a589a6135479995811e7503e651f8c63015e1dac07c866523061a0a0efc62527b6137c5e1913d0cb6152c30587491626381a07cca3f18c602bc3b5804308be23fc3f1825b0da6116c2f0842b27de44f432b865d0126408473d86270e921d143f2866514721f04434868103be1f7c839831702fe085c00780f917920ff420682d7074a0d149eb836f216e06ccaf540f984b61f8c22f80af0da64fbc89e845b0cae189c32e87490e8a1f943e081df0fbe0c5c10b800f20e605fc3f092650fba463443480411cf6106c68080f9058e0ab4a23961a81f339ec05792991c16001407c8063187609b41d2879d0f66311c1fa8c40987730ec3d98c3c9c171edc13c80d106de585c85b47df8072085c17e95192c6a42da0efce7b0046077c13c836f06ea42dc3ef95ea9a032f2417181df053a4642631c04308be23fc12d86d3147e104c13e82e3053a199404987e50fba28e43e0918d27ce077c70585e10cfe340434187a718c5382e12d84130da609f417182ad05560a749f7913d042a095c8108e7b25ba52441a2944709aa0694a37854f22b928fe47f804308b611742318a3f149e3b5c6818d071e721b4c12d96230c4a137c5e1913d053a1adc2a59532947f010c22d88ff149e) (q (ReplayFast.packedGroup 6 0x4f3c67d561b8d962a6ab0bc907085d582e9e78e90a8cb0434049817728c9582619a82aeabdb12fc30286949087210c15d4bdf97be3c9aaf0c45d2bae577636386e0ab9b11748fc55a388ba0134ad155a9891624f26bbc29f1aed568e362829f2721566e23191f8ab2b1b1c681558b86ea3742ab7c4cf13ea4e7aab3d185247154ce36294d0aa0f33b41208dfca9bb116c8ea549b999a33241ba830118ed4e0e9c194548057022401554978112108401b8aaca92714dc438546f8d82363aa2cd3cf1ccd50ae22e8060a7ff4ffc291414985ee0bec6f181491d4d311e0f18c46805700ac98e4d0184fe00d4680541da51a35caa0dd3cf1a6d505e33a86ff0dee0bd40f783010bd2185c62a5403806e4f4a46cc2f905ea2362870c4cf0fba1f84943918d121e226487053d788c60182552c25915494f563608d52a79b2bc467384611ccd2bc62318af0a75b0bd417d9402a74b0c049c9c37516e54c7617c82fb08464c729bac18d00f9381e231896280eb14cc03a41498b1e05d203ac02d0292381a037c06f00ea2ab29abd3cf1c414cc641c920296f32e045bc838f171d2c9e17b82f5164a2c8c1c78b2680fb162403e40ab83461df414780aaa61b17849988598982f12f429793c1182e52fa984c7270e0117be2a585eea60f180ca4d4d0184b63402982c51729954c0622d955aa5f7131445c45ef81c217ba971c45b253d15ee2bd8546a4a3226444d9287120e243c0488e9f01e244ca33ec4bd0a7600f42b085e10c0219f494c92508c1b183474d52cb808e117444c88971136241c8d4890f08623c9c03485e10c3208dc32a529789862fa21d1c5e10745305e2f08c168a6b14d47e7527388fe195a934c0d1287948b6007858aa41b178474d4fcf88fe559a749c4c727a936c61ba90ae9b5f0d5c1234dab8e460c6a5fec30106ea2ff26aec42100622ab268aca0f03ee288a679c6fb0efd311e18081fc881f0a142074c1383c6207e0bf8301103e025a604cdb11b5a0d125fdcd151a260d12552c02f1a012a7654e8aa497eb1ce42b84beb81a24eb25f4c77d25e92efe3ba9506967752c45b24b29875e05ca54ec6f915392a96251849725a648142cf4a938a5a03740824a0d95263bc40bc8ede9227064c3be95fe9147124c13c47d18a2e0e423abc3c502111a2625b8bf30fba21dc91645ef8a4a1452272c1ab21010dfe0da837f2c0110060a291c086f30c04a8c4327886210bc2f0851715490996265940c80c34b14030406b8836024ca2d87e10eae525a030c06b114601ac36b805104ca024c3f287dd0fc22084434918d2352477c21885e100c20c9c1bc8ee519e6130c42080af02fe19ac9a1918b0d2a0b0c78387631e660c040f18f3f0b462c648cb93f5074e0ea40fc82231166046c1f0840126a90de6193806101261f848ef84310bc2243c3ee91a9231a516c035805104ca010c20d82b12c5e1d5c5f490730986024c36b866b23164bbc824829d03c64642193c06101261f848ef84310bc2499448787e51042516c28b87dd00d61b5c132804308360ac47ea8ed11b0635fc42080af02fe0de4810832705022efc7fa432789861b5c62386970eee0c9a1bcc711008e46c4aae806703c64832193c699272611cc2a5891306f10186035805104ca010c15887d100c2174c1938093250e2264a6c8b6d0fc2477c21885e10fca21a4a2d85170dae0e8c3b184e526960a0434485ef02fe283418083a90f660b0c79c4a0d85863c122f7c2c31e3d13967718eeb0b8a562a193c0930fc2477c218945b08361d5c19340618bde1f4404987e123be10c42f087e5104201ac36b84c300c23b2c0bf934b05023b1c18081e303f208dc76b80930fc2477c21885e10fca21a4335913d0d2a3b3c3b184cb2bae0ea43d9896280c301ac506806b28b6024c3f0890f23be10c42f087d10bde2ca493287e510421f7420d8b3b09ca0c04030800303e62442272c06b0cd60a0404987e123be10c42f086d700860b0c749961f1fe613949ba4bbf83c60c04030d55d000307e4000806101ed2cee14086d71fde19ac0f182c32aba011c8064b29898605e40bf80f11fc244cc04585891ca24032506c4c301261f848ef8b3b086117be3e8806b04ca3b0c36b80930fc2477c21885e126963f3ca2d85170bde3f6c04987e123be10c42f086d709864d2c1408fcb0cd61a543b18a0d05863f4a506c0930fc2477c218890f0fca21a426595d72362258c3d98b4a8bdf130c7e78d5d1ab605dc0be8fc90b1217bc2d0802301c21ddc3b88689141a1c023e8c0930fc2477c21885e100d60a14a4947578e22024c3f0890f0eae1f720dfd3e322cd01ae96287d104ca01ac021841b0562024ca2d87dd0fc2243c8ef84310e2206fc79e907d0eaf58bc020948506aa304a0dfc0930fc2477c21885e1250e2264a2d851700860ac45b685d329b230247748f3708e636ac3ab81871df64cb47a0858325aa06fcaac475797ea2ca416b82c705a62efc5fd8beb0f661d5a6d5c47319f633fc0bb817f0b3a3c943bd8f450c4617148fb8f409813024ca2d87e123be10c4388890f0fba106cb178041290a0d546048c13a4aa5572604cdab1b5e4b62035c26500863f6476a902b0da6024ca2d87e1121e477c21885e100d630248098c1328b6024c3f0890f23be10c42f0806b0dd6258c93992690f4e40ca939c0930fc2) (ReplayFast.packedGroup 6 0x272626786eb1392133c4b189eb0d8e174cb0549eb9c5e171471c49c993924f8c2e98e2093931b1c2e993e31d2125be954896f12e125d633584c319c925be954896f279e348414f897480df4aa403789719ad6342c9e78d7908ba575c15dc6c71b1d01be037814105f60bd40ca810280df4aa419b833500de0abc15d8d21053e27244b7c45d28350aee19b8335055e0e3426792a901261f943ee8a7f231a27ac22d845d26ae0a7c05a80b7007e053402f8083046e474415d86c7070e25bc4b88aac93d70cdc19a82af0ba64d5c14f89c992ea11dc51e931c80df023c037899b85f20bd430393e492eb25d469b962716d925d68cb87eb0fda241c442842f1632145c2a0892f829a12be245856e80df4aa419b833505ea0a44157892f01164c74257845d12ea37b47088d972956314c5ad8a0f00dd25d622e8974895f0cdc19a82af05220bd47108dfd1c9212bc6d0492f866e0cd415792a90522266c497897508ba0a7c17b82f51892312c5048a69263a39224cdc29105ee0bd47088dc329560dd46284975853e2d645058a0900de3132497cdf11b7a346414f8a32895f0a7c1808c48811f023c67d84af25523532257c08f19f64b146c484cf1c660a7c04987dd231a5872047c08f1a9a00ac73893d71c6612bc6c487dd099e2a8225fc2f705ea104c13e83cc811f023c6c4414985ee0bd41418b48811f023c71980c1005639c4267804102920aa643b887f231a1f6c05994a5034a04ac0cc81d482930104267808f1c6603046808e05005639c42318cb91d3e10c428b8149055202cc0d2816d1bc606ac75383e18332131493f416d85ee0bec0c1816c85530104231841b05d60bdc17a87ed121e5294a42822106aa07dc0f98b730f760f8408880e912e905260158e7108c610c474f8041099e023c71980c11a02381420d8337066a0cac19c82f5139202d409587ed121e52140fb81f316b62dac3dd82c52b7203a4604408f805639c423182f905ea36242678041053e02d43f587ed120e243c21894850bc208dc12092911c0900ae19b8339011e133c15484bf1c660a7c0158dad029233ec02080b50fd64a1c2579497098244d402e44af812635320a4c2a900562e2c6d6402b811e0aa425f8e33053e133c0a48337067212f40158cfb008202d43f593d30a5e4a1c02e84af0b36525c0bb80911a9900ae04782a9097e38cc14f8149255200ac6a68a5f28e500ae7198337066a00ac98e8d4d01160abc6f1829f141205e414b819b133512fe25f814927a512fe15484bf1bc601f60c3807c897f05244f582f5097e0bdc5b982a9125e35348a08b7e925f0aa44f582f505ee12fc5b983370672023c0a4842105f20bec497802900ba2a947028e89009a1074267946d231a02cc0aa815928792a96552827d16ff0dd472e49eb811e0aa4744804d018a03044f58cfa897f023c1548e89009a1074267814908420cdc17c833905ee0bec25f802900ba2dfc656914104fa353470281e301261f748c687b7016606946588de301a205640a98dad03262c92658c2f705f658b2656c2a91cba052419b833506560ce45c58c090602381412c88d8971705240a093ac96ff0aa404782f505f6475c5528d4d1c0a2dfc72e8301294e36b25bfc04d083a0cdc19a832b06720bdc17a8413079a05dc0c98185181249a46f144bf85523a2415480891a9a0054047804d236e265c67d42a9897e05241544b4f96fe2dd41c78b8a811f05240478d89169e4fb46614b4f80be32b46858b4f292d32b6ab48cad06e312fc1b84cad80be52844888237195a32c4659d5071c4132c623082370126575c3ee86bf23523c9c30c961e995b0be417a8613042d29a618083751b2527ae8db8d4c85531814966408f829236247298d0b08420be417d8b711ae2023c01493ed169d023e15882f7011635841ba8a33142224cc16982d713d629a4537808f05512d3e25f8337067201741b8c60526c505260058037006200f41b881491b122d3c5b8c28507a52d3e6b38cc309c60cdc195826b019a35ac120886b08fe35e42308b4e9693104c1e6414980620dc46568b4919f6010419b8339066a0cac01d8c09007a3814267800b03c6024c3ee9287231a46a444c80b3034a21ac744841d08c22c643db84eb0b5a03440a44b49806200dc00584bf16920a7c3028b71050a4d0a5b8c605097e133c27180cd19b2024c335886b0d964d0c02092872bda38841e58461145d2d2625f803d006200dc00584e3066e0cd419582f50c0a21ac9a18285012609ac06682af0fba2d245b58b71231a07dc7474cad806e32b21b8c03706e232b6ab58d4c86e30dc401d803d05d632b46b38cb31b2a37c4267817f01221f74943918d25ba0a7c6588461254532c601e800b10d637f2656ccad2ad63622000c003000132b61b884cf01261f748c687e1121e00ec00582eb195a32c44358da108c252141b6962e995b32b4ab58e5c995b078c906881e86e300ec01e8031006e002c21084e305d632ec67d8cc319a632b46648ce1097e0c040bf80930fca1f744108869231a19acb1882b10d9e078c40f81f90bc21a543b19519074e2d2c6668371069e3e8c67b886b19da465c9fa8221035a4ec2b18c2f5019a0a445ad562d830a05b21e9c2f705ea1df40cd83d2a74b0bdc17a93a4ac4f1b1c748561f8c0a49ca466c8cd109958766c4947325ba)))) (q (q (ReplayFast.packedGroup 6 0x2646b9408f811e00ac02182bb16da00ac3608e09013239d215dc02b00860bd417d8d730cca363c6b386c1015635c43b582bb02fe529c6ad42bb957600aa055c19b097d026601e825b11b1023e015808f0d7e1b0404c802b01261f943e081ef011a19d437e86f724720a740558d030576104c47282990efe43840e78bf8857700ac04987e50f821f748c69239053a19d404681ef0156340cb1780410fc2243ca42823702562fbc171816383360a62055c0c504ce0b9204cc02b28de023e015804316da35cc04986eb2bae1f949438d7914722264235886b19be2b3c005931e810f06540a2960280d720240b1402b8056023c03580870132386496280991c3202ac6978ce7279a024c3ee918d057502666b980991a5e0af49e793811ccd0af615882bc81330ac404c80bb057b25bc9e64099898e478c4e491e91bea39046ce93a500fa3742043c06b011e00ac0438d2f098e02ac70c809919ce02ec9d091e3139247a40c18df51c8236749d28dd081570bdc47d82870182065c0c18b5d2b16390204cc0991bea55546b940998c0e0262043c06b011e00ac0438ce71ae62db435f8093250e2264a6c84cf0fba19aca2c91a9231a0134a8e844727ea13842d68e6e810f00ac047806b010e35cc5b686bf01264a1c44c94d9099e02ac6fa87e1121e1f748c68cb505d65214b178241048604b470c86e511c21b2433582bb0b8a399c7058e6e815702ac673802f133502ae0f7808701261f8448787dd231246343f287c1196a0bac03e8dd102f20f4c72083751466123c62c8beb07ce124c13c800303ca35cc48281a72581021e6ce808700720becad940879bea367405580871c310aee33586d725de35cc14e8159899e4b72055c2f505f606540558153805a471a055c2f519ce54b40959602810f36741958b71114901ae015808f00d602ac030808681572dc42318087258a4f3403e938d147d021e17b82f505760af40438413050a0f32043c5e1015601f4a1c8d191a260af40a98d2902b24e9422d84631a22021c65d415983c6178417b8d2906ea470c5ae8b250d260e7c5c4415383c6106c17b80c51976342c23184cf008210c443b8caf231a1edc16b80b302b2054c5f842bd8156178403e94391a32078c6898195033634446948301274a470c062846319750aee19b833506560ce49a58287057601f45fd42bb857602ac1438d19050a34a417b82f5274a0dd46888b73170607dc5a682d116fa0e6c0ca8b2685770a1c36b80ab050a031416382d305ae32ec68584630dfa0cd433584c31aa60aec3c58d45094a1ae42e2861909be536469b88972352168a15dcd5309c2160c6948d1906560bd445283151a2212cc1808a5d14b21ecc52840ab85ea01be140825b0c0e084a035c08f00de0af4055806b0d8e0aec534409985f20bd404c4a69a6be354a15dc2bd00d61b1c0378d03011e01bc15e86bf015601ac36381ef14d20aec7484a6988c6516c04987e123be10c4388890f0fba46a451ecbdf236501ae047806f057a02ac51e8a691a42336423186071542365c0358d6a947b336417c82f50c0e28f46908099a3c60a348528099043128f611b8463122200fc02393db1c4102ae5a480ab16b21b1c0a28a09147a354a2a2c4730a8928f60a2846305ea28f25acc463028a282417a8d21147b28f4a2d40ab81561afc15dc6fd066a19ac26f86252b025452055cb4906560cdc13580ab2c4e3882055c0470996118c05580690fae1f544878907231a46a444d8e9f0862503409b82bb1ad502ae5bf866b08c609045b58d971c72145c2618315085e2d6443f80ab233e2e2e0498d2096ff37b43638e0896d719ac1208d971c72130c18a8b5916b71df4aef4b599c721bf419a832b05ea105c708830116b2296463c8ce50f3a1e2c6424b5985ea17143d98e2f14a233925a4d59519b1282617a82fb0066573a2a2c6250cb50af6037808f00560bd42a282bd0bc228245528cbb012605143f091df086628f628b926e941328f415e85e108c62a942188a091216346251ec607057b0be417a8a3d00722a8410c8237051a2d2466c8cbb01261f9453f82bd053a4bb457895d719d92d2623194d129a625bc6bc4a3d947a334c2318aa51a322db46b34a3d954a28249e6846319b232ec04987e514fe4e3415f891319c2100c6814a0994121bacaeb809309221f943e09323053a4bb451e4a0992de2822552c2f505f600ccae84aa185f20bd401c821694d30be417a8035051a08421e9c28b07a527260cb91aa8a8b023c4b7854492e3133c02095008a8b01bc0478971139228240558544947b33b465994d31af11516037808f13920cac19b826b15e20bd42a28dfd1b4232cc72486cb060230fa2a2c06f0996098c44b918d0a8a33648bb8cc28a8b132c1318899120e10bc21887111136243c44b91a90836011ca688f27289e44cc1aa844911c6088c2a288cf22ea1f340f9955d0265282665d8d211a6e55f468c49c980de2bc4047897103de27241468cbb1a42344469b94d111d608f444c8897120e46a474f84311e4e27ae28d917493930bd4303935f042632ecac88d3692e325bc5788b6d2bae35e24b7c4df0cd60cdc19a86cb295901be04792a900de00340098971099e25bc0499287113227244f584ef08ba4f3c33584c319ca3a0c2e2960a93d74aa44b8896f139211749ab86c72c15) (q (ReplayFast.packedGroup 6 0x198e2f386629c17130c7b04e0985de47b248bc4ad27b90aa615480af090a0aa405784b7122d381612094fa9a9b060ca7a49178552245c05745358482024c8bf87e10006543a154c535055244c46a693ff042535366a68e05202535366a68fa70fba38224cbc0c5132d38261549131097a14d489a852f20ce517cb0690a89c0b35347d382a9226212f429a9189226a14bc833945f271642a26a6c5350552500c8984535855244c429a85dd1f4d14d629a913909960aa48988d4d1e4a1184023887990f202426a6c2a9251a44c229ac2a9226214d48548179097a4414833453582ee4b6a154c4e31a9a3c942318535055201847d34a2f8b8a1b82154d0131a9a3c942318a2f055210c2517ce531a9a3c9402084cf08c6138c29a8e051b5a437c51790a908360aa474f85171cb238243f6890f1096521409581f31c160022704c0411c1202ca72cc5170fae1fac441884b299e04dc09582132ab244e2729cd4d1e4a0aa474f85171ca50aa66a68f250082133c271853501820aa2729cd4d1e4a010423184e30a6a38146d690df145e42a420d8e9f086211cc89c85210faa212ca42812b03e6382c0048e4d8fd6220c09b4e0b819e034483380332b7d38166a68f25145e42a47028897231a404c6f18e09a99e069490482129c0b3534792846329b2404a517cd4d1e4a404c02084cf0306138c29a80c108c628bc48393051d3d353670492a91f4e01846a68e049c131174702d3cf227135366a690129bc7133c020943301d936b601a8b0e9a9b35348844d938b5a084a6c2c6b90d660a7430c937a9a9b117402684cf120a463444b84ed0d8e451a29ad109015e404c26784630a6a577427645358082133ca7588968427084c6a685351f4a084ca1f80af279e44dc22e80612bc2441a6adc45d0ba53536946912e8ff31174aeb47f781760534372c48b28c518ae24191d48a6b4aa410943d3848201a20f5c1eb05a718ac3364213a0221b948a187f91e4650fc057821307a63e9429a82d3058e0b6c04987dd235219ac977913708c23c9c2e986192c3e44ba29ac7f91e46084c37291430a6a50fc05783d31f4a1fdc2678177039e024495a87dd250e08dc8c6889925ba549427647f78dca450c2618e5b1cb2184e9b5934287a7364c109d107287e02bc2678f2300821fe448287ed121e1fac40e87f71a9a44bc06686e52286356c86e828d0c264d8485294dd07a6145c0bb818300d24194853823701a236141094d5baaaa090422d940103f53536791943f015e118c3fc9107019a1b948a1955526be4372372d0111e46356c89786e51a9a441a372c6e51f4a364e06087f89b130904a424d5b8dca17747d2497189da50a442546e5a87e02bc372943f015e3c8c049928711321f748c688eb226e25c4021912f287e02bc7918e5b1cb240442678041016a0a7443586d315ba002c9778cb58ce6149a4b8c08d0ff250fc06647f99e461fe44b890110986450c65a84c51f493536a1f80af1a4f118c671c4cf0d8a32e64fa84ec996b50fc05784630086441c3628b6c92e312f48974535a87e02bc72d8e5908c614d489747f992e21fe4791943f015e32d47d28cb908c2118c89b8371225d32e688380612ad644ba65acf230ff2441c4b88e93006e44bca1f80af08c60a1c5af847301a925c6a1f80af22861b948a18f230ff2441c4b8912f287e02bc65a84612aea44da65acf230ff2441c4b8912f287e1b4cab98b9a92e350fc057846300863e9445c90dd2396477c44d84ed099e40423fccf23287e02bc3fc912f08c632d48a186c512e2404265acf230ff244bca1f80af2bba50fc0578463196a3e945b69010996b50fc05791e321ba0904a6990108ff33c8c3fc8fa5196a50fc05780930fba4a1c8c6889911d644dc435803f29fe404265ad43f015e1afc36291430c0a024c3ee87e12352243c1b89137008e118479380690c3208dc939437190d6002c1b847f9a3ae0ac423f87f923aa502a659c2412a6532b64bd82ae99531acc4bd925e9943117cabd4c99890e465264bc45f2a392a3e1fe8a8e85971f9c31292ef00b20b2cae58c40990b145c46548bf8a7a00ec45f4c798082314e04994eb0fb911be237891698a311bcaa845db8a6248d226bc4d7096e022c21185890966005c07084550bb64f72626c4b70846135c2378755240e1dfa279c55709e5312e22e842e989342f483c92eb22c930fe007932496cf2d945b3867b16c530b60a0819303a527be4f78b18981346a458c4bf9a12a44440d58ffe97e34f0c10a4bef801e005c0404be9a67a10ca5c1c6d109f92dfe0a684c32c0245e40c38be9001e1f240ea808316fb0fa49174843853e210c4824b738b12062c2cd4b7183064e825b5d1fb032a021c6f595fe96b30a7cb104b4d851e52d25a4c53d07212c9e2bb9452959f06dc8bc4abb8ec6499a534c00b087128fe93586c884930c0c693824893931cbc2e88e4c933705f40bf8fc892df30c46168797184d2386470896f192e1e74654496f8f361ecc65048e18f5e1eb43ca8c988cdb19b42ef46e58d821b82364c421097a339225fc02f2766020a1e9c1910b850f3601a8ce2863b06342c484c5161e03042cf93e906390bae020955681af035c79342bd87d21d8215dc08f0576297c04c802b0086474c9e68ce7099e1bf419a92dd053a1b4c31295810f16129215dc02b0086) (ReplayFast.packedGroup 6 0x4dc7fe4fa588be3e94804c42f1f4f145c1f04fa58b06117c43b956d1ff93e764bd925c9b0b01342698d849ec3133c4fa946a88af115c4768f23a88e576278dc4cf10ee477c8c691a9113639969fa8b190b5a13aa71eca05094938ee102876c845308a40144be98bd22fa271cd3cf200138de36080789bcf0c040ff4d4da8720aa2600c00f002e0fa494a8082963705342998195010e15d473282612771287624e944c8bb3435c1ba908883db17640f648438cca078c341924104f10cb619d832d04d51b6648288430fd6207441981f9071e09ca138c1ab292901e636c8271224e01e489d905c87e7153426e81450a5211cc9ac83f323ee15cc29c86230e921c04476858d16351b6613891271802448c36c9115214e3e7450e90091e36174c8094a1d9802448c7ce86d9143932d69fa943104c91a1e3b886870eee5122600c07920ba12dc1389127072314cc1c84bd1837206ec12646d984e2449c03c8b4920b914de0ca86d884e301e482e8271223a14dc0ca8bd10db24f3c0664bd184e2314488e453784e2447403c905d0a6e01e482e92a91e36402402094f3224613345e880b3231a225c3f5890704e24474231949509da10c411b86bf0bc244f25e8c07920ba06940d58bd08a6f4a9488a42718a6e3e7403c905d04e215f484f8b7f8a66379a138c5371f3a01e482e94f304e2226444187eb22462dfc78d853725523e725bfc4d108c2513c27585ad05d64022138c07920ba14dc7ce803309a21074404890716fe44540c894f3224640240268855180202ec78d8e9f028a145c9578105213e033c0d5816904e20022600c07920ba10746004bd1a5fe427a5bfc47f0a6e3e7403c905d16fe524c88a4b7f920e2f445bf4c01a3ce3c8a5e8c5371f3a01e482e8bd129e6448a5e8c07920ba14dc7ce8033088216940c8814501763c6c74f85171783041406e80d90aae15ba5bfc5371f3a01e443d905c8a6f14dc8918b7f1e3601e482e8533096e2dcc84f956320112dfe03c905d005a121cafb94188a6f11042d2807920ba051429b8f1b005a12be299819502762a4c2ab84ae8a6f14dc50ed115011a4024271807920ba38ec71b805f25b2024406681770db305140438e5d23f607541de835b0d930fb420b453780f241748048145007614dc957909f0356297c9fa40a7a716461ca674079a0121b647ce80a7222a55c484f960d0fba12f4364852f0872003c0bc94bf1c7201e471e8901224e162c30486ba93471afca8e495f806e32d426084e11f491b6605385dd22291b26053847f22291aee58986c888db323c112c4ad2a3902fe26c84f4814f02fc78d89a31f3a1314112912312be089489189a31f3a02fc78d90090082029c84f80d10332030ca7a803521aa1aec85584d308da447235dc41b27bd029e112912313463e742628589031a353483080c3082a4ccc0078721014e1b5450e8172844b268c7ce80bf1e36118c112909f0d764c1421746bb93463e74112909f031a162405f8f1b2012010426784c510ee21fc8c687db016652940d2812b2c0207540eb859f075e0fa436c4225817e3c6c804804108c6133c20d8e3b1c6e03445bf8e9f0d7621dc8ef812d025e46343db889b299e02cca5194d903520894ac14b7f817e3c6c231900901a2133c4d18f9d0a2e0f8489381ab299e0ba43f580f11012055a4d1c0bf1e36402402089a3213e03440bc80910fba46348c489012a26449c0d2858325aa447422f8689021a448a4d1c08d017e3c6c80481871346145ca2f84b7019a448c23184cf1653480485549a3811a061c05f8f1b2012268c89180cd08c610bc26789072155268e05f8f1b28b612dc4afc45f08de447246dc0672c2a1f5a35dc463085e236ca524471822e46b2169c2d301e22f42169cbc101e6300205fd009017e448c83284708023015c2c8814d0b12061c06f84c316fe4daca2f859f036a57bc298877101061c0400882d288e34aa47ce8471213e1aec88e8057029a257c89484c3252e517c370851728fd257e474875d21a91aee05f91232552174c7ce410d899e02444d1810d20ce257a238d2a91f3a02fc89181792012133c04887dd250e240444c91271ec24f8c4d1810d09d6419c88e40bf88e202fc89384d9233513ce24385ee817f02fc35d91890b4a402427994d5213d13ce24384b70b12031c0c3814d28be13f406f80850a4a13ca05fc4b702ee02fc7ce817f02f2031c370909f25ea1624243814d03ba30fc59446bb896e38e471e88770d7605dc05f8f9d02fe05e406386e1213e517c94b837f0b12145c89480df085e4fdc22d90d5252a00bc7d346bb8fba1aec04b8f9ca14f118c7b08f1a965712ec5954f6188ba3d82833c5210fb9419622e9013a79e4472808c53127813f2624d8fa49f4f0214040805502953e9621093f90a4d32d624e8cb49ec34f8c88e4f2583fe018c07b450f8a22143c0b94f23a62a44a23b7ca3927911db61ae95308dbb1db436e876e9d4f0d84aa248fd840a4ee236cc1c9039e23f40b845fd884217f436c4ccb883a011c2308cca9d3b09048d84b49897a2d2218ed4e706390c8e20e83229ad314ccafc4973849e35a22ffc08b12e507ae2ff81ea8293065c0a448d9807a2362747c4c5299117be25b8b2a8b2316442f74e898376575272ec1952bfd0c8614083209cb700ac74e4e5989a64a8a729c4e32841))) (q (ReplayFast.packedGroup 6 0x4c54004815f82be5152105c46301fd080e0209336817f082c05f85ef07720eec1d583bd071a1674668855d03a2071cb00859d0a4a083439382f5045e17ec380874b166e2d74590815506fa217c5748203175a2ebc5aa83570e0a1d02101c3e304062d4c5d18ba506ae1e8c3a1451da13605e482c44b18932167a1afc76124a508be39a8b2c845b0d5c3a042298e121cf2105c5ef07760ef42b4859c8407046c2d681b1102e2054455885d0a8e1b9c1be41e991ee23c4458923d0be61ba428e40ff899e25c2071c4b129c102fe2f783bb07560ef41af82f50b3a334407f85250ad2159c2ae81d1038e102cb0080e303d2080c105822f04520d0c54e80bf0bbe33020f4c3ab2c02102c1dd83bd03d208a61168bed0b7e2c6a0f4c3b9161607a44d082290cb12cb6add8b1b8e661ce42338de11d522c6c5998b3d02aa2cb43d18b34967b2e243d18b8096672cfc3d18b4496372ccc5c3815516851a7624c84ab0d39127e23186ea817f127c24c80be953b12c425580be9443255449682b512450df61f1837c93531cf493085c8934f269c4d4802892af1284a7845ef8bde051491d493b815e3c74230912a924f131c34a490b80064c2a45dc4d516b11f4e2e28f6088cf119c3e98b470b562cf23efc6e10426171405747d38b5a16bc5d345ef839a17ba3e1d01f00c23d6a32ec4990952166a2f7d3c70b3913ce11087de88f708846d783570e12288213ac49d04e9119e5d88ba10b662cfa119c6070cb908b639a83ef17d908a61f5873704662fb209bc137045230842d98c2a845316bc2d68c24826f2f8c5f085ab17cd02fe1168228802302fc2339101257e11ec828846722023e4409b821300223c3cab89093014e3ff223dc467220228ac279847b015d13ce23388bb2201119e2338f91017e3a3c005801112164f6c88144679ffa00447878467015e04dc1098e131c1e13cc84980a7264113ce0088f0f08ce02bc23181370426133405f81871651119e04680110fa63c3a136c7e1121e1f748c692c8826f09b40088e151c22119c88081372206121e2c1847308ad119e70a8e1108ce440c29184690016115c24d858d0a4d119e0088f0f04da02bc23080bf08fe119c297860d1f9e0a6c5af446780223c3c13680af08c202fc23f893b1c2a38444af426d817e13647d28011017e09b46289103121617bc7c8426d802209b47874011a51a004405f846709e602ba233d2a91f22440400893e32206117458d41b3829a4882008c011017e01c60a693f0802309842458071017e00440188956802306cc057846722063ff488090c9255202fc00882a9053617a459d864316c5119e88080bf00e2249ca62905125523e440d980af042611747fe810d1e362dd407a842e836701c4243941920a209a412a8ffd25523e442438213017e05342338c3f265a424c9089179030e06d40d98a9c89af171480a4071a51a440403890c9017e135c5c180ae89af3ff400592a91f22135c47487c305512fce044895e945f078ca9c81fa91bb053402b847528cd135e05f845b08ba554c8814467993202fe05f8f9109ae440401b8a2f09ae440405f8f912ab6110405f8f9108ce131406a80bf01763e42343c5830332489a26bc0bf1f2202ec23380af017e3e447878ffd09ae0f84a658c030425135e78780bf1f223ff40cc8467026e440c05784631912145c74f91df195e226c0e480ed25ae312a233c0bf01863e42136c45f17e502fe05f928d189902fe787905d202644047fe8467220655c48498479096e38547088a2b20a2029c109826d0b06136405f88dd0d7e14bc945960f297e00343b186870bc21a141544467a0ba3ff480991011e1e38547088467117e41448328213014e424c2c48187082a135c72a5065a0ba404c9ff9100a0bb023406650139e1e02343e94c4da216440405793cf220611746264c89899e3ff2626c5d31ff92c6e7fe85d3220122ee946803b117628be9e991029177138c51584bd0882035228fc6bf0c21115e2a6851f08ae4b523e1c7c30916440c9548b1b1f2222ec82847c38f8611cc2618a2f0426147c2c180151ca128be2318c4d0a2e3a7c8ef889b145e5362626c4c328be300e84981ab145e378a008d3e3042611cc70a8e1125522c6c7c8905100224cb484948bb91764fb488048bb9c2a384422e84c3117605dc0bc90930b12167cb0a87770ee22264370925304ca17148078212917711740868ffc8d4b12e436a86a48fa7300c3e988bb2125300e0498f9091773ff43ee918d299e084c45d8bf398a2440a45dc45f17e51f4e25b81870fc2477c045945f0b12105428b8721085e117c626910288af06ec22b47c3a79e3c3a344c28d042917be3448ffc84db084c2c184b704da116c22f85ef017e44049138e9b0a5e072c31f857484db084c25b839120a2160c26c87f327ea06942de9505232e0f9c3ed919f083a138c0208e131c1e212c034812d025e088442c87d31176205c2e381b102a203448bd87c3180615641368c889807160c25b83e10b36300c7c846898b061a227d2d26d2201242e09b84bb09b613ec3688137815e132c787845f121613ac09b8f91015e3e94625ca2f0425242e78781371f22131405784cb08be011c2208899112e226c48391a9121e10bca2780670a2e150409580d50add04dea0f80af0996117c27592010fd6220c4858c4b0862) (q (ReplayFast.packedGroup 6 0x34f2106c47909f900ee95d803b2aea34da071c00b27b500ee0718037007601f4689403b81c600dc68580311976011c01d8d11007a3464265841d005606ce068816d83c64c5c10687bb0fd620d4059815d28a9038e22083370672038ca4b805d04ce06ca071c441066e0ce407192c500b9038e685804d01323464265841d0056108419b833506560ce4556808b17f6265c65d80e308c213b4106889881c74f54015406d9ad62cfc71384891c4211f466c806d1bda038c01a803d1a4212e470c40e389120cdc19c847d00ba2cfc7138cd91c4211840238329005601b46f685bf05f20bec07184b51c3212e4690816d0cca325c3ea8877290a10c411b867b0e0912e623085d2896b122419b833908fa017459f8e2719b23884230804700da37b4a4b84b51a41122623e8cd9167e389c0368ded1ad6122423195771c3112262448b3f08fa389c2678cd90082348452f80b3034a01f46e194cf25ae38ba25ac8d9046e2442244c423167e389c015806d1bda022401a8aad007e38dc0b6cb3f1c4e35ac267847d19b213b444b8971231a38bca6780b31b8606940b6447d865211f4244847729b51226710806d1bda2cfc7138261164223642f08e1908ba10c443f919f25522e2a23ecb3f1c4e35ac0368ded0c3218947108261164223642f08e1908ba168c441890708610ca6194847d09be388223eccd909c238bc22084a7094201b46f68337067235ac02e8aad006a00e46908d97014e01f46e1432989c2129c0368ded005e4c7471084a1155a00fc59f8e270056125c7178665167e389c0368ded04c2236470c845d083a35ac8ec85d31b862dc469040c78652024a036c7bd0b7e12240368e2709b612d423e80c680db21c403681ef284a00aa244c8710f7a38642448e27171600ac3f091df1cc64d5a244c7bd0b7e136c55f84b90912031e06384f8891312243de4abf90e22afc0364871a5521ef60f78337065633641358b3f1c4e00ac3de8d2110e238642f48463239635ac8ef84cf1136199407684ed2b421e9c03c48718b7e0cdc19c949700ba11ac3128bc310e2156c32d47bd967e389c015867500da07bc04682948bdf010458d406d80da19d40158e270b7e1bf419b8335055e136c33586b9163e1e2a036c5ef00da34840cc85c280db38cc59f8e270b7e0bd404987e514721ef403681f71c6e315a036ce33167e389c04987e514721ef42f781ef00da38dc901406d8bc216fc19b832b0ec619ec5b38a27187209ac0368d5c8f7b199471b867e8bdf2cfc7138e3303de1bfc37b86171c3217a45a18d210f7a23a466c93cf0bdd2d0e2f482f518aa0bdc62e8b4308c62d8c05d8cd89687199427483970022065c8dc4b3f89b62cf62df957e96672ccc0494b3784460922599d28923652cb6347878d15452c9e23194d2964300bc9bb4a9d88060afa0d9c0bb0365054e17a82fb02a51c1601588d90e0a38642f084632b4127d62f089b3a34a21b4482486b90664c8a39ec1491c811c1601a93768b7f1afc36986cb0da21c1439e8e5b0b7e21ac4b889b308522c844fa91f90dfa1bdc6b384c50332387c3bf925a93671afc36986cb0da2396c382873d0b7e21ac54e89b3164356049e649b3866e0ce44d94b1ba31a528a54ec6bf0da625c419b8339153a26cc6b94a9d8d961b4472d86bf13eb133c65c4971866e0ce46b58cd912e238644d9d4972b0201724b8c4cf08c613b444c950307c121ae4358971153a13344fa85c5136527d66c789f51a052a766c38cf7099e27d64fa944493672a74231866513652a767b08cc2936747e4278889910721a043b58f611ace387c6b8497188360bdc17d80791ad6336471784cf0082118c33285c523b250bc6f18b271b8521ae2ee886a9157133ca7c45b5899a171427789b30b6921ae70c8d731cea1f4c73745bf8e0a1b446788ea30da6389c35f86cb0e7a0be417a8d7f0b7e010443580b529f21fc411b824114fe380415f803508063ea4108486b8da235fc26984d51cf6560474b473d9cb6033439e8e271a7a3a8c6788d7f01261f943ee8a7f231a2d6457f876b015e16fc15f949107fa069442fc19b03b11cf639e8d531a42342c65d84cf008253fc8c6889709de17146a2939f2b0234da39ec85f19b21cf443595751c31217e42f88ab01264a1c44c939f102a35e242fc9712aea217a4b8c86b11572054661486b88c61bac5b684cd2b02361a42fcd73102b133c5ac47f7a41a469239ece212a123362382c6cb0da2396c36986bf0e0a1fdc017826126ee178446c93cf0e7a20542df829f1af203246b94815902a34f473d8d7f10bb134c5ac4815902a34dcb118d78902b132c40a87f904c627d468548159ae6465c43691a48e7b388471380c91c311c1695487048e4f4cc444c4705a79e1b2c3688e5b0da61afc3828e271cf6380437d8d7e8e0b1c1472d80930fca1f749438a390f82463444c87271af21fe4a0e4727899e523c277845b0e4e01e471085c50ff219947178c171c311c9e8bb8dfd053e48e2382ce5b1a4234dc68c8d0b0df70a7cab391768dcf1f949e88a390a2e567c34245ef9cb60cdc19a845d0bd20abc7108d79053e313a2dfc29f1afd16e633285e908ba3a022aec5b907f604943c586fb0aad0eae435800b08d62f0c24e8673087210ec28692ce86af0f9c0898a00845f0104267809304da2442106c83303c6) (ReplayFast.packedGroup 6 0x29a694c8d588ef71ce439b84508aa3010c1544453a4a223aa1c5c17902fe05dc1c5855108a642842318b6d1fc1154622990a108c6154484986c71829154622993d72141114e6e58dcd089f489c2c2858708a90e2e0bc81770716113c913852f0b0616142c395df08a6154404786c5005515463be8551218a431c2668bcc8aa31b046f48455a59e3a6a229c179071614bcaef877d0ec605dc9138583089e1bac2668aff2189113e1c5845b08c205e40bb92270946160c2c2852f297e05dc2ce85f9089e37646ed8bbe889f14bca5f85f90bc212f421c800b253e05dc22984550e7215443178cc7089e023c6de812b0a690e2e0bc817707161dec22d846308c237446ea9095215a188c8598093250e226422b8a692161115e2c1845694d31334534946a8c47130c3be936b1982167c31184a30cda006422a477b82f21dec9da8841216213344b18a698b8a42d2420c77d17ba577a3bdc38b02f205dc271805f011a0334049928714d235847ef8fe31ac63fa4a2d86c52b36145c9688fdd0fc6331a1c5c17901ca05dc1588413011e0e2c3bd827d01261f943e08841164201847f14b2181261f748c684cf00824854b17484188b6118c2308dd5216642248569239053a1b4c9778add178619c450e850d122d1dee3698b210716104c420845b08c611846ea90b3216a42b4360877b0c4647dc85885c518cd2c861c5841307a21b4c590846308c2375485695df0a621494ac084df0c4a2c4c50286b29643104c420c0611fc642cc4208b1b8d8242d2420c04127223114a69466f9356075a1c5c413050a1df4182c3d507a21b5c1428e47108219bca93838a81eb03d418247578eae04120cec19d29dd2b2e1ad8363042d2afe1ce8a5c954b491c0844aa1a08a22ca3bcc4ab09521d8455392530f1a1c7454f47738ee61de4929486188c623649a394d290331d5490243e38efa576c34a40fd81fa53a2137c3e304de06c440c886094d3133c8554a5398fa3fbc26792bb018250e40cc92a921ae0aa4780841b08c61994020831d210e42ac8ec89072012084a517c58f02dd265e0688a2e844b138443b82250e7925c63698267018a220403f447780ae11dc041496f88c24cfa46cc041099e118cab2437d8e9e0df2438c1ab299e15f46eb4831a8ea533a3ded4cf035615f4068806b80d61faa39ec45d191e21da382c18f286d1bfe98994848c53016c31446f78d9a1ae227ec6c50ff113a6104865289733284a42447989064a7a1eec66b0d9e391a176c2ed07ba468423c44b587de497a244c7090a02224a23ec14b00724ee223cc70f073a0c0a1dbc3610e3a2f249dc42c38b1a16ea12ac1170269052e38e951e824f1c741b083188243049c09040cb876e2b2a03fc07f00aa014cadb407f80fe020412a814a811f026405582f508f202ac04c806d011e34bc39e82c3018211f41808df4811f026415d80ab19ce35cc02080cb1cd6133c03e8dd100da023cb0680a7279a1f74737918d27564b5a23ec0ab013201f46e882f705ea4e4a23cc0871b390bee2f093d085cf4634175418388be01820a4c45f185102ae59f80ab005601b40a48e5b05ce060c69e42e79afe0bd40378e0103c6018422f809323224e3473d4183967e02ac03694391cb50526055802b057616fcaa78cf0815702ac065c06d0b7e3232055c0ab030602bc03681490195060e055867501321bfc37b82f705ea060c16186171c0217a45528da5060231dc1ba93751bb90b0e680806c8307032c055c06d0086060c1618d19015634a4173876b1aa50b9e0368043057632ec2318665058634640558d2906560cd419c833700fa2fec1ba825b083616fcad085e1154234440bd8d0b099e010424a91d90aee351489e84e11a6e323c3ea886310ee212c1d380f31d3d0b0e03680430cca0aec65d84630bd24f54740418380da030455281491a020bdc0c18df11b2a4dd46de837502f60664592418380da052433282bb018216fc2f481e3030633842318e8110624e8c360829d046e239417341838bd201b468080990dfe1bdc33a861701822a9415d85bf0652116c23193cd19920beca0b87e70586060c005849d01450ca60f185e90cca472c27491c310fa0e5c6cf42fb85ee0bd4a4d42bba58a01b2065c09900da39ac0218d3c81334a3404c806d0b7e032a04cc07d013107868c782ea813301b401d82f505f6026404781e1294e55d415d84611bb205e46d042bb999a05e466441e1aaea01b401d82bb011e02443ee83290fc249948c687e510420bd417d94a708f2330c6668cd319c233b4664841d009a4fd406883010f6e069c07b81e11d36294c2f081fe88f311847248dfd1bb2368474d80d1060217847924329807602443f28a390fba023c23c8461065235e46ec852f097a066c480859b0b063a0a23cc41300560bdc17a819b1a060f3c360958c865300ec04887dd0076023c209845b005616fc37e833506724ffc0de83291b0e066c23c8d8e8653463426792dd053a0ca223cc78b03ae04dc360856312dd0ca629787e715ba29a217cc1cf193902666bf8ddd01323804678803b05ea0beca538da502f2029c0688e970b0602443f092652ad60be40cd922685f30bd417d94a71b4a12f437e86f7015e0c0407d85170efe1662106c1e31a09032e065820c807700ec95d8d3d08f200ec95d8d3d019600ec95d85bf09fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c09784538812453c2308f30825f043c211812f08a641e4aeb810f167e108c09785cb08a641e44b7904f1b6a36e401084a10d8a49e48414453967e043c49e85cb0b9a25342e989550c9618d4327895912a2248caa487070ba2090447788f7118e22c4a5b84530be5174e25584270042128435f86c50056174ca4393728ba71b14210842322b6459c2e990328b9b24f4210802109421784320864912aa248c362824100564e5c73b90eb24f2456a2e5c4ab095212642138421004212842118f311e72341c68196151132522c35f86c51e8a576c9b9412f80260094ad9410f967e292421080270026006c012842322aa458479f840926ce24f487c88db025e172c08789468b9708dc599410f81ca24542128423124609142e689590e8623e43e688b72a7a04cc2e58945021e16942ab45cd92460ac40138013004a1d242b286450c9604144aa8a2117e20ae49cc8938825f24f446d8915084629248b0842122aa12a424c80270026006c012907f025e58544a387d70b9a46cc45a823715d21d0c4ac85650c8a166c10b8bf10295236e2118a4922c2011c21091550952126409588da967f56a459bc01300364cea524c4992499278e2699062873326945358399154510f625e852f08791bd637a8cf293ab2bac52c839714e11bde33584db0ded26c626187710b3d10ce3f58907086526562cc81010b3d0e9626683a4926f1cec2c548f391e624dc635879518d120167ad8fbb1d822014963456d8e6615b249bc79b0f5a31ca479cc6d18e21e5c63344f998be30d415c8c5a80ef13e403b865a8eaf04243ab93b8912b106c44a48df8ea64a3a437ca490f4a291a348c34b01de1c3c1cf886e8c1f0f1c71d449b8a5e167209bc1cf039204da04fc60f013e12d41df83c10936496a20ac2410082133ca7d409f85c2183c1df83c10962027c348841501991a4605d860f05c207441f783c108221cd42df8b2f077e1d742cf8691052922fe0aa826e8d434a542459470813f022404f86a0908307dc0318b368fef1f3409947cb869654da3c5c995133e07dc4d8475b8e5e089c1ab4697822652f2307c6970ea61d6c17081cf0c1e167a385d2170e811b7e20389e302651a5e36582e107de1e2c0e49209052d183e04f8691052d17f61ca81398e1603bc4798406817f04e405f43db87b608841a793b08beb19ac36586b28a7f15d42b787452b2507d679b8e8b1d0e08dc13090f103ea045402581350ff628041519379016d14b6296853f11bd17c625b89d48a1317c436f85f487ab1ce4ad241eb850a05dc76c83d503d63bda26bc28b0d2d07ae6678ccd096e142435f81eb1de614f445f8b4909ae3bd477c8efb083a134433288ca83d7142435f81eb1dda14ccafd87630daa3bec2f480f889af492429e91ef0c1e2adc96985850bf907ae0f58401096e14cc55b95fb25a6197426b921b0efd161e3b58efc83d7161c7778ccd199e12dc76280930fba463429995fb0b361ddc94c917703d63bd22c3cccd199e14ec77980431df6471429992d28a7749248f7853b24ad135e2c387550b41120e267901488af0dbc17e83ce87ab0a1476c83d51dfa115c77786c709860e4477c84cd09ad115e1ea84c3050a3b640bb8145010e3974489853307221c8c9b7921d135635a21eac2851db205dc77d83d51dde010c9f58ef287ab3bec2718ccf199a023415886c527d63bcc3fc80cd1d8a3bd45b6845b028a47ec1f9853303aa1f2c2b7428582ee03940bc83d5287e115c5068ef7050a3bbc04992871132120c77d88151d89120e9da8ef91dfa13342e286c709dd120636287f6850b0a143b1877d1dfa3bec360962a850b0a1477d80431de60c1629795de850b104c142830488af50fc0bc817f02ee098c05792c51bbe377422b84c30efa4dac2cf84ad1321115e94690af029a426486080930fca1f743f08fe7147246348ef90c30d861804846802f04c211dc8bb90b684c74b140bc84570906098c240466f899e512a131c2630d8a1fe49e788151fc918062f493f7107a1a12131d0c71fd21b1c2678093250e226413184ef217617149f190c48903120c22b817902fe05dc240928d102a3f8a240c02b0552379424090b28a5713342e2851d812624dca35448382f2115c84e84830d82427a241c179011e05dc0bf80110906425404992871132427c0bc80e51fbe133c13184ef212e17149f1851c8907371c240c4bd0062120c24084390bf218242959299177e167a03fc14d0916493c0ee83ed00fd115e0bb817f02f2115c300928d0cdd1bce365936c8cdf05e404987dd231a4f3c85691771fc518060bc817702fe115c946909485f7145c17d445788ae05342458601279e428a300c45d28b60b4e072851705a6052c2ba44578cea00ac261877d091621042cf845d095a115c6ed936b1321115e261877d0b3e128c3bd862287ab50fc1ea838b01ca013a1eac38b02f205fc0728177287e02bc1ea90990c02430404987e51472115caef87632b3a430a22bc0930fc2477c6ef8ddd0a2e14bc857842f08b6117c85b8457117642fa300c041276a42fc26a8c5287ab377c6ee84130c022cfc86084c30efa0a149da8b212bbe0f54379831919a219ba59fcddf1bba010c22790ae8c03377c6ee827d167e430402190af097a00f42978b210c02158259fc4c30efa4da48d7859e964333046638525177d) (q (ReplayFast.packedGroup 6 0x8a408a807900e612a401084a10176098c144867500560e1c46c84310bc2112470686cb1c1511262558499004e004c146950d10c10e1e9af8f0c851301cc05d8229022a01e41448ce31e890a261448263025e08a408a8079095612841c3948529a6268c3ea438791b210bc2188711009a133c11e82a322ea3c9c44387f312090a8e11e824511b210bc218804d099e1b149cf889f01ae4e4444b889b0e5e238c151918d2352243c22488d125e64b9a144c2630452045403c842321e64d7c671916684c7045403c80e704c655542e54263822a01e40398229025e47e405d84ab0942098c7a2824129da12e2131c229022a01e409791f9005604bc255842700421284365951d290e21dc30884308453045403c80e7025e01cc52484ab0942108c8b08fc101763cfc11490f927fa09048b686cb097108a60978a4900e6039c7e080bb1e7e108c8b0811500f24d7c8b691770fd61fb4483890f086252142f082371492039c7e0842322c2045403c80730952009c0098025042a027414492e10dc20dbc0b98e4a83eb009c00986070d11045603980c101ce04bc5248fc108463eec0628ec11eb6102423d84310bc235446aa82b10956009c00984a10da654743ea9133290a0d5411b81151f8e472c7c78215058e1adc30c8f27110e1fcc8cb93f5044204fe1ab8825048d045609780e700e603040628ec1084629242048f5b1f8211ec3698e9f0a2e0ac4047848881cf04bc0398a490846039c062840900c1039e114807901ce04540bb9364822b08a4073807926ca292408a8ea31d4a1264213813f164202ba09fc1151492004c012817f027d04560738229025e12a424c810d18161174a2d410d88ba0432073c08d00e62924066814d01ce02340398a49019a006c3ae40e7884629240468073019a017c0978013003643cc04987e50fc2208493291df09fa116c0a68083046e09a428f907901ce07040e78115063207d42ba864704c610ac0ff80f312fd098e4bc8a5513a22a24180838683eb01cc0e08177084641e40128517033645e4370929321790456255849908461d142ba85170e4a1c849fb899122cd039e211851f20f2023411480731492033400984fd08b6006c8b0814d0106133c74a8e9100be12a401280e724a61c0c3a2811502fe098c370825101be4a5208ac96713720d6439588f90f9a04d4089811520c5039e211851f20f202341148073149203348b08079025e133c879801309fa116c00d814d010609a404987e123be49943ee918d0fca29fc02f84190de20c643838967133e03cc1a580e727ee4f442e981f48e0f12ac24c84a102fe098c4b286e08a9f25b44cc80ef141d147e046822900e629240668423025e43cc00984fd08b6006c0a68083046e024c3f288210fba3a54748851f0e0e14e4929873d00e612a4250842302ee07040c090bd120245942a785bc8e7b004c012810305fa545a2a7c4231d2a3a4403984a9094205dc0e08181217a24048b2854f0b821e1c94a47078026009450d87570ae9147e00980250a2e10ac55244fd884629248b08079025e08a48798e951d2212ac2138021094247e45b693970a3e459a114c12f011a01cc5248421084608a406284090f8508a609784ab084e0084250842309fa363c8138d910996117437582290a3e4e5a27eca49205908a603c902709fa40ca097c421203e2924210915504523ecc09780790846453c2e6c4cb009a314a114c229025e01e4524842122aa108c8a780730176407c798846119c64d7c8ad4229825e01e42118421229e29248aa807321d608a47d980bb203e3cc423095548453108409780790846453c04987dd231a45dc80f412f884610848a78a4922aa01cc25584a1018203147d98f31203e118404987dd0da65472087d2011cb101ce524842100e6455409785cd1f66108c8a7810f00f212ac25080930fba1b4ca8e901e80e701cc097810f00f2004c03082291d263d6c383847b085d1c1e0878079011e08a436b8073025e01840098e930a2e12266ab84ab09521264213802109424dcc30192850b3108a60098e8f021e01e4039812f00c2023c7e392c5084601e40308fbb1eb601346ab8027002624f423d842f1cc610c41148f8f0bc21d2c12d821724a61c1c491447b88463eec25484a11e361cf47e2422980f217a47c7825b1246179c2f18d51084608a44ac855f0c7225144a88501139108a66a88d55045211ec478848910091c1e39187290e3a25744a089590cf611ec9c8469fa88e57d209fd5b320fd01ce524810f00f217347e0804322da023c0398771084612a424c813f2c2101ce5248ea509521264213925300e6584a2e9c4a9136104fe9628408821f2924009810f027e3a3c7e0413f821e04fc2e68ec1025e56a22e6c0131d1d172e2118fbb25523ce209fc10f0026108c09f8e8f1f7504fe2e5812f127a132c09f89551b92534406b944b0c961c444ac95471a5623ba09fc6c50056043c0098021094204fc7478d5724f23f1a09fc5cb025e043c009813f1d1e3e3a09fc6c50056132c49e805f056209048da89230fae1f5448786490ca218f419689072352226c4a6895912a210bca2782650bd61a7c4d485170a8223bc2d58571118e258409f814f11661cd410e83448b97043c21080131d1e3eca229c1e30482332a097ca490842108c59b8452821f29242108423167e) (ReplayFast.packedGroup 6 0x97654f851f154e2cb454d416b8f4a1e6458b868f1619046603b807302d6097451d825f02ea046212fc07304be292c39a84ab09421dcc2df8a450d6e1ebc31d8a4684bf1e743cc8a450c9a291a12ec16b00ee01cc25584a10d3a098c12e825e84c7020421087350ee6386414f8d7284bf147cb0d82118a3e08443cc8b050d1e28b2108cb0d0d1e28d20b5c16b0d3905d625584990c9a191c34a416b80e6020403b816b042212640ba887523e62dc4196417582d601cc040807704221264009817504be02940e080a884bf020403984ab0932109c210802109421a3c12f870704c5097e2109101050e097c51d428788420a1c12f8a44850f01cc3d982b7148105d63b684a9084200940ba82870d1e0ecc880900b21420a7c51b89c502aa267404e892c8767128401284a902ea12ac13183b30c761ada1d9c421080642541ba8a790f5e29d2143c4211416284c097910104bf0a7c80542118522201450b8a2d0f62287a0b5c07701020a1c1fa86f70c0e097c0b5826100e612ac24c83b304221a521d9c2f7095612642138021094221d419f937082d712ac24c802700260a340549579043205ac1d9428784be181c03b808100e6009c009828707ae0a3410c872323d60c5a1ebc28704c2181c25584990d961a6471d83d70956126413084a10d6e18f490794688e0f100c70c86119c3a4dc21ebc421019a24e44aa892d126a24c415b838f22010a1e130860709561264abc86950daa084632680cd050d01de0408073095612a424c8421084a108c383836300ee18441eb8417067e0cd41f783e90ec224fc34a86d50c9e193410887c304c255e410280cd1276257449a839712611f0e24c801b05220cb49d081cd28cd1a76255849909421b2c35b86310d290f5e3838077010212ac24c84a108161b2c34a863107ae1ada321c7370e6a17d2308c4ab09321a6c321869c80ef1c1c1b1808100e61f0c20b83c3077a0f0436588050cea12ac24c84210026128434c86070c9218c43088773066e31846ce87f304d601dc2a746118e6a1842402c4ab0932193432386988f8712841f583ef0d96503a383c7070e861f0c503807313f61e6c4fb47f3805639aa3e1c7c30e0e02041f78417078227923e1c70700e60d9c4ff874313f61eb44fb47438d1e2792383c0730d96280c4fd87a713ed174e3d287ab15cd122619791dc88f71cd420cc75324a50a1e4ae89590f4a24e2108cab515721e3455e411990de28ea073c647042103565428ab50f4a2ae2040c4ab0dae391c36b84ab0942521c21082b108f6023c36b84ab0932109c01084a101aa02047d6828701cd020606a86d7095612649558073084204641438f9f0e0e1a54040841905ae255220ccb0909722a6c9dc8abe810310842118fab0956004c00d84a1083212e4322862f0c8e1adc16380811d6e118449e44198956128416282d70d6e18bc24441198562023c25584990dae1a6c2128699127e1d4c25085f50c5e1d5a06ac47b00e6174c25584990562023c213802109424dc421084230956126495590d70dae0ac434a85e1023224ec06a872a8233078c21084232256390c71f82b10832017c805804d012645fc3f287dd104246343db81fd232e4fd408c8349054a0a9c9d845d3856211ec04786d70956126495585d30b961a6c34a8421056243946fb8df30846438c7f887870e863c0a3c3c461021d172e25584990b951d5e2558499084a1a643088753127d1d3625484990e991d0e03984a90932004c00d82670e8612e432280830e9b15a42cc474384ce004c00d82d7128512e625c8b09160a1e9454d473d8e7a2b9c57587a115c5174e158847b011e1b5c2558499255601cc21287070d2a180c49f85d3258a17842108013004a1d0c0f1881f2b663b823a1c5e10e86108424c842700260094ad98cc1030e1d34857906d06ea0c0418d8a4c8e9b10842118461182641aa3a1c449032a0c6c395864513aa1cf639e8b090f5a2c4239ec7a70f462c12395caab15721e9c55845d38dae0fd425085d3030e47c41f8940e8e0f128424c82b1011e109c255802126e11bc628f8b0d0f322c12344ca590f3e299a308ca3514521e5451645cb884e008425093708a3f147c3ce87af1629147e5538795153d13f6031898a897312e455187a1153d12e63d787a9162112264ac87a112b911ee36b8398889312a42584399894255fa1c3c6c525610a26391821681cf039c34c4263a33229ac4d28399072a38ec52842298e520c6a0fad3c5151104be50b838f141d045624c8013014a0efc05140e7a6da180c9424073895200842508423149201cc09780e7022a01e41318229051202ec8168d8f1b223b5c0fa83870d8a40cc9af8ffb0482501c2f08e0a870f01cc1448423149204bc07382630452409c81684cb0952512c28b906083eb01cc1448423149204bc07382630452409c08a8079205a02ec76b84cb1b1a106435f94d109da035ca258dc9046e090444c88970e223fec41c91a903ea513c8198501262a480c3a689c88513108c5248073025e039c13182291eb5098e20480bb1f8211747dd4229822a01e4073812f00e6292425584990942108c11482631aa6355c7dd80cd08f60a247c791f9086210bc7e385e10a2e1b2c6c286950ea6494c38b93028513039c13181151aae354c11480790512338c7e342898042128493c4263825e))) (q (ReplayFast.packedGroup 6 0x12a424c8427084210941de859b023215a4399854f1b3a2efa1dec3d7076d035604083bd07760bd40398499084e03543998cc087af01cc51887a7143d0ede04083b114510eb60398013004a040c08585690e790a2601380130e3e0a221acc4990026028c16b80a8822b12ac25083eb1ee503565188a2d0f4228a2052c427084a2efa040c0a506ce18cc06a82d906b2020408a83d68103029406a82d90c660d9c39985bf095612a4250809f0d7a4e641d683c10ec202021acc0d500ee029416c8297004e18fc009864d12950356052864d0c7e192c39985bf004e004c4fe8359076e122436d840d027a279450c8d1501a91226052873306b218cc1b383d792560efe9cc895686b316fc24c84271252073c59040a58b7e0efc0528073084e10945168a1f0f2e1e8c51a8a310e6a2efa052c3bf014a0b8449440a5877e029403b8073145a1b4449481c903a203344e1896d143e017c1ac81130f2e1e8c3858a3514621c0c91f40a58932004c05243bf85b201dc1d883bf0392074404f880705260b64212842307ae0cf41f5855712ae18d42b943d7891212ac01380130942105c157862d15950efe16c80770762004c747829687630efc25483c109610af668a89e480ef1b2c03b426384c60af4577878d15d50af63cb87a3162d098e5888b150f222b9a06ac4210846438c87284611e0502063a2925280ef19d425584990842128403b869504c6191404092070fe50206255849900ee1a54301826301aa1ccc34d8081084e494c15e83bf19810af61b384ab095224ac15e841684c701dc107c73d00e501de107807704b9029605481cf014909765148073023328b43d68a1e80ef12ac24c820f0d3201dc11b83d701aa0464040801300360d9c3228a29056a282c494939903a2020c131420f810203541e08077046e1a4c9f784ab0932109c01084a104ba503c107939884bb01dc11b869327de03541e0808109561264213802109420fbc20b820f86564dc206ac11901aa01dc11b807309fa083c12e86cb153612e415a86932b8e28ea107c20f09fa0a2c1c680d500ee19d403984230e66174c2df868f0d1a1b54325863315462a545428a9704461744307870d0bda294445e83b1078a1de4463885b14d62694a5b837d0886272c2ae8a8c8c1f108421183490e1e07dc87190e508c209222e9c733041e046406a807701022a6c15a8a3b0ba61dcc19a8337055d174e06a841889fb035450b420f81aa083c50b43d7804e004c99c420f810213f414880d507ae2a8c039820f0a3f2a7c284c7a31521083e25583d70932147c10786950c66035428f820f152a01dc0f786750a1222f446388e3152d08b61168a9e87af147c08c80d500ee19d403986930d1e2a5454d82b507ae28ec0f78509117a231c4718a970d5e2a9c3cd8a908a3f01dc11b825f09fa020414844fd8232035403b828d0d962a6c15a8a3b127202741eb8a51083212a421080250d261ad472a8a9514d607dc2ec43d780e612ac213802109420bd49dc84b90a3e1a4c39a9372850f36c405741198956126408c89910842020470e8e190b95046621080811c3a386403b823700e6046434586930eae19141eb8a1882330a1c08c4419954601cc196ca9b0f4e2a42143c08100ee08dc1eb411982320a1c3468a18850f01cc395811980e61914320873c81ab01dc11b808100e60ff408c8287065a0f5c06a83f909721ea43228ab887af1084250845b07ae481c88743d78842108c886846107ad0fe606a84b90c8a2ac206ac6410c7e03521ebc2b71e210cb608c832c876713f455c432d895612644c842b985722c5c3cf8aea85731eac3c98aee850f01dc15c811900e61b2c58487ab15c508462e9817596221ec45754119810201cc210811902ea0bd43918287065a494c3a983fd04210cb670e84031c890a1e17a84a10c861dca0bac077046e020412f817504c608dc15b426388420a1c3b98e1d19d209046fc417580ee08dc12f808100e61084196817504c60ade009801b13f105d6040807309561264213842100421284201861082331ccc2558499084e0084250811905ea4dc208cc7170e6601dc11b80810cea01cc2108013004a046412f81750ad6122c24281090fe61dcc92982630ea6100c34490530602432a143ce1919ce09046fa4263a2023c7412090d684bf009c0098607042d05d633a84210942097a08cc6750842128415b4077810201cc08c8175050e098c03b42b78aca097e90387f304bd098e399871708421284131863b056e0cb492987530be90cb670c84031c810ade11596090ee5098e4fb87b30f3e27ec3548a0680ef0a1c08c807300ee1aa40b5c16b0f621ebc571416b960a1ecc573407784c60a1c03b80730a3e1b2c25584990d3205ac5824263850e05d403b80730d161bc40ba81190cea1084212873507f21d4c92e8263127d0a1e03b8a1700ee27c40ba807309421a3c54d82870a3e18ec2fa428780ee05d44f8860f14a21a4c54a8713023219d421087350d5e0fe43a98a9724ba17442f6888f11e2101c54f871724a6098e58f87f282eb01dc039826302ea1b2c25c426380ee01cc13189f0823301dc039811913e20a1c131ca030f52098a143c073010201dc08c89f1050e1ccc4f384210e2e0cb44fd879d056e281c70c8418865b04643a1428793e227fc3d782638d9627ea12fc7330b95) (q (ReplayFast.packedGroup 6 0x35403b8073045a1e940ba82d580e60f24181422d8102082406a807700e60b5411683038e4648fc1d842d5878a28b2116c07300ee01fc25c831f01a90206116808100e608441044081845a0824039808102d507de3d987b1160902060398209045a03541d887350b2e020403b8427084a16fc5df83b70f6229841c781f7060628b416a819905350e3e1d884990842435c1c78a7928be45ea1dbc5bf00e60ec439a875324a61c0c3548a5915ce29041db89f703ee0acc27943b78d5229042df87350ea6494c381863715be089c31b8adf068e2a821d8c3b115de1e6457343b18f621e7c58a430393ee1ec44ff422d841201dc039822d06060d2446f83650c9a27dc3cf8a0686cb01dc1a488df041201cc25584a106d60d921d6cb0d0f3e2b8a1b2c9fb0f6627da1a4c19b01a90c0e116871701aa02042f0820900ee01cc21083030dfa37d43bf83cb1a290c0e38b8733084e10842128bbf24a6237c3ac868903ee435c1c78a710f3e2a02116c081041201cc1168a63068e1c4c1a48a0303ee0e2c3198afd044617442f988c50f9e20bc1818403048d0d261b28208845b0824039822d065a01cc03b842109ee1dac04080d50692283c1d88930869310840fb819b21ad0cb63d587a915c508b610480730f561ea4571820900e61eac32689f68103082403b8073045a109c21080812bce085656d87b115e9020621384250e66085456d87b30f3e2bcc0408af8845b0824039822d15ee1eac56d422d81aa01fc03b8073042a12e4116831f945a0ec44ac422d80e601dc104821501aa1e941db8a30841301dc2548499084e1084104822d0c2e1c7c3928598845b082403f8073084e109454a822d0b7e0cb45518a91063e27c431b864d152e2a7c3cb8aa70e6a1aa45df8a3b075a089c52884072b2e23ba18fc07f152a0cb45518421045a16fc10480d5084e109418f83cb06922efc68a8df8863f01fc06a832d1546165c5448711152208241d68a5103ee0ef418f8a9e877b1084104807f065a2a8c06a8a91075a29440fb90d700ee1c5c3bf875914d604bc21080130532176404e93e0875b01fc03b80730e464ee43bf8a9f0ea61e5c553432d80fe01cc28f807f00ee108411684f700e61dac10480d5065a19344f8432d8336108486b93b903ee2942116c20901aa01fc03b807308422a6c1168aa3097219ec874832d13e207dc52883ad142d0cb603f832d00e508b6548879b0f5a2a9c54f88df0796285a104c0d5004e004c104822d077a12241e483cb04310ef606a8209045a0e3403f8a950692294438983bd07ae2a7a1a4c3c5142d08b603f8073045a2a8c1a4851e877b2a540f780270026294410b92710c6e213454b88b10ba217ca1a4c22d091208242548499004e004c2cc871b1d4e0ef2116c20901aa01fc03b80730b2e2a44544822d15361e6c3d68aa711be2a7a18fc1e9080d08b603f8a950e2207bc03b8073045a2a7c3cb8aa703d21d4c203877f0e462942116ca950e2207bc01380130c9a18cc10b8a970296174407285f3277a0c7a104c07f00ee01cc104822d0e3e1dfc5488753154e1e6c3cb8a9b0c7e2a7a116c07f083201fc55180730c7e147a104c1ef01aa01fc1c683eb07960f141048aa314a227c4387834906062a1c478848907ae08b2244c07f08310fae03f8a16865b193419643d7804e004c31f864d17e10ef63268216876f01cc03f84b900ee25741d8c09d24650eb61e293b8842b109c210821484df01cc137863f07172c243d98aea84df009c009826f042e0d9657580730f661934584426f83de01cc1e282050296277450180e513160d3c57587b31612192c31983b315fa04c44c49422842b1c6430b40d580fe269403980d513721ec44d740d580fe2694224807700e6109c2128733135e1ecc3cf89b5137a02062df8bbf11bd01fe040807300fe09bc10a836501aa2b8c58685970f222c2206ac07f038612a4250826f042a17040e680d5010210840ca814b06ca2b8c4ed89831586297458680f30b5e41ba1b2c26f042a0ec2137c08100fe073c0e681c300e61cf40ca859724760d941c58ae714b225f44eb826f15810e2e3d6895886cb276c4c18b0515862974137c113069a03cc36f421581aa24ac158808f00ee237c1b383ef093201fc0e681c3095202fc08ac55b0b3102fe39a84a9004e006c25080250b7a04a4541834504a6268203fc081095612a424c80130942009403f948706ca0bd405f939b24a604543a9859e822b0204250811501aa0d941ad8417004a01fc05f8013271e096c25580270d661ae4137862f058a08521b2c077010201fc06a8013004a040c08583ad06ca15a4390877f0ea609ba166c797160909be06a808100e604541db841680ff0354040807700e612ac25484990842128401284492476166c390877f0e961d4c3ac957f02e601fc0e481d1241609bc35c829d059a51dc36086c3221d09be57189b514ba2c3453a89db13060e540aa81130b5e09ba03fc0250952112406a80770932166c390877f0eb205cc04084a1084255fc3a986fd0df248ec0098e8f00fe0ef44da8a5d14ea0e5482f80af1e3a0e2c7cf43bd81aa020403b807307620edc14b88f2876f128425586b9058a23ca1d8c0d50942020425586b9022a01cc1b38417058a287c3cd8a3481ab0ec406a81cf1251035606a8013004a488c06a83b700e6) (ReplayFast.packedGroup 6 0x4944f9430388be0c0a18bc5a50b5604944a2430388ba3c5216ac5af123d0b46213842505ea4c22092c425084604942ab42cfa21e17a489042cb9ffe1174801407f80fe02fc5514081817e020458b41c78b5a2b5a0a9c153038d070e19c81c281eb1c5407a42b98bf64e12144c4b724fd098e0618b2a846b137c31442098576336205fc763017d07de36982ca83e309a4ad341df89fe45f20e6cd9903bd071e06281f083870cc42aa4173893a245a094c4cb256d045605f895c8217253449e842b128104060858ac0817f12a424c859f00fe02fc0e3807315221e9c54d863f152a01dc08a81010251045603f80bf022a2942094ca890856192c542411580fe02fc0e3807315221e9c54d863f152a1c340408aa70c662a5c25484990b32066c0c385690aca45ec4bb864d150a29ac1a589f1072e210205fc1c7010212a421284a1084602fc19e833507de0fb41f4817308162bbc54089e10b821c742ab8a6715ae0e5c6c940bf817e071c1b38417095212644dd40bf817e06641ac40bf822a071c2558499094202fc16286b70c5e1a540e381150956128405f82c50d6e18bc01382d108260d9c254849900260a6410b871d132a0c5a05fc077056202ac20681c706ce020451a8449039a070c094855b017d04a625484990b31045603b82b1015610340e383670e6612a424c80270036009416782df041211240e18633046a0d1408a8128838f01cc0e387a300fe2a4403981c70f46009c009801b004a098c39e8947013e287a0e3c08100fe2a7c58a83ef038e0d6c0fb8417077611220fbc07f153e01cc0fb873c838f298403f8a9f038e0e7c15c41c780fe2a7c53081c70512261c3e580ef057326e40e78958851301fc54f82098952126445041c780fe2a7c0408b1507de12a4012884910b608244c381c7039a277c0b789b906fa214453c420981022c5421182090226045c4ef855d15a1082603f8a9f14c225640e786911371020603987810102098a0fbc2e112b105ce25584a9067e0fa41af408180e602040b9878f0f222b8a0b9cb090f362baa040c64b0c7e020457b878100ee12a4009801b0942108c55c842b158e18cc32685690ab62bac57e8a0301060ecc56985bb0b56110c79a40818c7e01cc3c88adb0c9601cc3c887810e5a12a4009801b0942108c0408aab158215a42ad897d0c9a2b342dd863313ee020c08b8adf00c60d542218223296e33ac79a88d10f062162040c0730f2201dc2158aaa80ff01cc1fe80810f0201fa040c073042201cc040863f03ed020603981f701022c5c3198afd15ee01dc21384250c9a192c5018ab908562b1c38d921f14fa088c39783d905de15a44c5835100c6156c569811710060952080c71b02010206039808105721aa40fb410186c2040418b83d70631020604081730411086655e8af908562b220b9c0730f56108c15c81f714821574566864d00e607dc4fb834f04420acc319863f0c962b7c56d8aab02e6110c2b4861d12fa2344417953a8413020403987ab03ee29044eb864d13ee0acc03981f70572109c21286330c962b7c555872f02e615a438d897d243e044c0318a7105de0f6a0f4ca230856286a0bac9d90856274209ac7ff026905ce03b807303ee2b0431f810b88562b6a06acaf308562b0a040c21100e501de040817700ee112203fc2b9154e2a8c3c88a9080ef042c10c820901aa1ccc040817700fe01dc03984a90932109c210802700261094012871702ea07a49298bbf0eb205cc12480a9014609bc326863f05b62ef2137c22d154e1e6c54d41e98b7e08b40f4424984920a147cf817b1ee9092682f903b02fa3d8a0bac10b0432082406a8733010205dc03f8073095212642138421084a166c5488a590ad208b41cd897d0b7e03bc0ba410b8432035404081770026009408542198432035438e82f50e6602040bb84a90932109c2128bbf1d4e166a085d53f0215082610c80d5010205dc03b80730952126421080130e2e11ec17a85bf1ce231840478d9d0b361b0c2b48208843302040bb844884132974077898283ef0cb41c540e787624a0206ac07f00e603540738a9f0a122a8a073c0730422035606a80e683431cd43a985bf24a503560d0807300ee01fc04081e901aa2a9c3cb8a9083d310842df8e7115361b0c04740d58ea61cd40bb84a9093203520d0c073084e1ec43d781a107622b8c39a87530b7e1cea0d0c08102ee1972073c08100fe01cc0738a9e82eb2efc82f40e782ee12a424c83b115ce1cd43a981f70b7e035692987210b35020603b80730952109c0138013084a0354104808101ce05d4108859707621cd43a981e915ce07dc2df8bbf24a62604144821904b606820f4c07301aa082404080e704220ec43a987350b2e07bc213842506a61ec43d78ae3158216fc3848bbf130208540f487408343418414b417580ee01cc07380d504120b5410840e7804e02040ba801301ce0d2406a863f0342085a073c349041201dc03980e711be08b61d687b30f3a2bba073c175010207bc10480d500fe01cc0138013045a039c10b826f0c5e1ea43a68afb14ba260c4fd83f904460d1c1ce870f00c60922116c349095212644ca814a82eb0d2406a8175034306540a5417580e61934104823706ca020406a80e7065a09ba073c0270026039c10c408181aa02040ba93b90342049a0bac0810412)))) (q (q (ReplayFast.packedGroup 6 0x2ac9b8407b8036028c2558499013a01ec324864f0d3202fc39a85ca817f08dc33a842306560cdc0158e7b19e209ac1468b331a79027600d80bf0916006c2b38675069200ac2118e7b0e6a1d4c0d0825f00c602ac21384250e42487c0518cf101aa15949b38241057a34f44f689e912d227fc04e834b0bfa1e2a05fc01b017e15ac36580a300e607440b540d58cea0c7c34980ab005633c412089e4817f19d439a87530342004c0128109017e0c7c349802b1b4a286c50780f312d902fe39a8675095612642138021094202fc0159370817f1cd43a981a1017e0af43478025002604242558427004212849b9877d06560cd40558da500e602bc20b83010806294205fc7350ea6068412f86750956126421380210942018c9b8409f8916006a031c02b1c01006e0e580810e2e1ccc05f92530eb2108c08a801b01aa1024051809f059a018c11681c9038e156c32e4063822a108c166840901aa0204051864d0c7e18cc03181c9038e156c0ba82190b5e0402031c06303ae158c0e340638146071409280f512fa2b345388adf13ee2bbc03183550e62045c12a82ef07ca088c40140f58846171407a82d50f3e263c56b8b0100c60c5a04fc081022a028c25484a1058617042ad81c9045a18fc04f401b8102004c00d814d0106193425584a106d502fe0408115084602fc0a685bf0956004c00d84a106d6020a0e5c08100fe1c5c08a84ab0942108c23d8335066e16fc05580bf05620adc31d896a81ab020403f8717022a028c009801b0846073c0e5807301aa191c31f8083045a02fc23d40d580e6028c0e081cb039e020403f8717022a12a4009801b0942108c06a8083017e11ec2e082cd038e156c04fc101013e07d206ac07301021c5c08a84a909421934116847b066a49742de855b01a901fe03f84a90146073c25840d5820207d43d980d4859b0b3422e84631e690b36196915c813f1e7c10c4081813e083c05181d107aa15cc040809f00e60854085c2cd162a042c5864215814612a421384250942108c2df82e1177e07242e0855706620cf420b420f81ce01ca0e3c20f15de071c4f0420f841e275c2d589d2841f16bc2d98acc8103027c04040bf95e223fa04fc09f017e083a0f4c1e908be117479e41e99e6e118c8af4139920e4fda05fc215027202fa0d0c427084a0b7a05fc0bf013e12ac24c84a1160a0c6454f834907de0cac055807305621b0c20b84f507821a6472d4139817e027c08a81390692035403987ad020104e605582b1066a0cac05f809f09561264250807302d6105c1e0869909ea396c3618a28817f027c39a80a3017e1d4c18f82d106560cd405582b103d2068452e834d042a2a6c20b81d107860e344c181391369085604f83fd042305ac03941a1817e0c7c04f81a083d302fc18f809f160a068603980ab0d86126425084f51cb61a4c08c40bf841e027e0d081e90b7e0c7c051809f017e28c20f4c1a1017e028c04f8a310146068404f85bf022a0d240f441a18b7e068418f807e8343084408a85bf152a10ac0d08a88842316fc08a8073042211ec1a4871f042a10ac56087b115890c7e38f847a83430d2403f41558b7e0d3a08ac1a10b7e055418f8115069f0d7c03f411582aa2a14555811515690c7e5428aab157a1e7c03941a182aa2a1455581a11561055655580a30932009c009801b094200941a7831f06a60fbc0e8807306ca13d4558835905ee0cac0558a6d082e1b1c0e481cf196237744e78155134d0d962df847b0e421c5c2ba4353863e0d3c5558abd06a601cc3cb8ab506ce18cc1df83c114310d4e55e8aab06a62ac218fc31f01450d6623d80730e2e1eb455a434f817e2ae218fc2d714310c665628ab508562bd218bc4431e650b7e17a87230e0109be3998bf483431ecc03941158f6201ca051c0730146045449c82df129105ae0b58a91153e1eb454d4115822a1c5c0d08948845b09bc1168a908343028c49c81150f661e7c4aa81a112c10b7e3d8895885ab2a342d58aa681eb0c6450340a385be045418f82d50932004c05184ab084e009c010801b094200944a380f5067e0cd49b88297125103d616f811501ea250439082d500e6105c195836708f625643cb896085bf0c5c08a42d58562045403b80ab069e1c8423d8961129212841ac82df05b20ac403b80ab022a0d3c390847b00e6004c18f8427004e1094012879712b21ccc31f85690ab627f438082c31bd60af4081891505aa24c448d80ef20950b36166879b0f2a2b9a166c2cd15c50d661b2807306b225221b2c2b100ee02ac08a834f0e4211ec4b0435f8e2e11ea1acc79b12a90d4e3cd8072869f03d44a043498e4211ea196c45f1e750c7e08a80f50b2e2502085c7950f5a2bba07ac0f5022a109c0138013084a006c012807302161cd43a983ef128e0cb44aa831f0f5a1c0438b8958865b04543a98735084e10942df86a30e02254438f87170e4625344ac893111c6546c203431f80ee045419580ab0562105c18bc3c11251042e28b8961129201dc03987970f3625644aa863f0c96042a16ac31705a903d64918115063e16fc31b864d12b20cb407a847a865b0b244ab431f9246145c25584a100ee0b2435b86310c7a042a07ac1150e461c7c31b89850d520e341e183c1144a283c505899914460d3411380f5119a22ca18cc3190b5e26fa18cc5a50b56) (q (ReplayFast.packedGroup 6 0x2d3405184c509730e446b489ab114912de76291770656463477e8ef9112e12ce36383a4896306ac65a44ab99c64252254d5bd28110e8e8c991b4843345dc1d181e30fd61fb433386690432241c44285eb085e1bbc58c44a18b8a01e224cd55521d112261ce8442890b1b1c80f447ba00e3b5403f8ff888933b3476383291d950f5e1eb8ff68843138421040ff808e118426584ed27223724a2580ff112e148465a444381ae5344120841e884f11742308ecc884b101c7d84211842201e2211c6c722b510862c6867305dd107e23084cb29a2088c0924419897a14bc23f8e9b081b10e43048405801e003420244078d823eca202c58b0d750f961f28f8c87f308ec7ad43ef860232021f5d56b1f250fa6ab58f5087cb55ac7c243db8df63c421d1c3a322ed0f66270858315c2131404483030ce6067c2968a1c817b02f43e243d78652084a1e4c57d2b090f16826832b20950f0e2ee905286671774859426b86660d0c13593ee877f177478843bd8eee40420d1c77d051e068c19343bb8df63e4a1dbc6c11f1d0ece3608f5a87631b0476043ad8d82407a1d1c29f10d61faa1cec6c720650e66397873108890e5e3608f30871f416c9fd911287171384a448ae086fb003ca0a436b8c4219b21b2c4e1290e46f4177435f8d8e3b021acc6c71e610d4e3638f5a869f00fc482434d89c2024c23687dc86972cd46d58b22869328e497b85988027004c53443358026206208fc013023d04860098120865b004c807432b802625d218fc01327110c660098aac862f004c3aa43038026339217bc013275d0bc60098fa285df004c25942e3802645c2014c01300510b8633292b285bf196c97e86b685bb1f9451c86c51e410b6e36286ea85af052c32a42d58efa0b463fc945b28ca1afc28b83a2857b0a2c5cb42b7851619ac30391cc842f199410b428da8ea4d7212fc29f0009083e22e8e6304760ca4107425d9c6e1174332804d0996107412593911132225c1528839262a46a433f86810b462c642f185e711661d9c283400586ea15f40d5939d0fd62024419800502d103f618d93b901fa14c42ba425584ee124c931423b88ba132c73185e9044a1afc6e4422d89964e548bb4219899611748df8dc908620ad4a3d4005800a09ca10bc823188d08567ce85f484231b043b5951111d5083e78d821283eb1cdc16e41cb844a4f649e041c79132225c44d8907121e10c42178069038b07ccaae418b82f61ef209fc46108621bfc43b8237027e5474358818a834316b4a27418ba33a0b8a0bac3ef24b904fe023918d2352528c8c18f2681ff035c113846129a203fc1aa813e82d7132c230841d11d6035c6e4944b29a2226444b889b0ba2179c47193152352243c46488cf0a06513c5ff8893115e045c2bd415f899611846e4944b0496035ca6885d10e22226c111890f0dda0d545ff4155a3d614f40cf9413249104be2b7864b0ae104a61a08598824b3724a6f944a8233010426794d301fe13b49c8823b0486226444b883910664634059811307ce1ee40f1866528aa1a0433f874f0e1a1794449841f0012142c98a41158082133c44b889b231a243c05a80b3290a212c15382a502261012085c2f105e61eda084d28d203504060458593246903d6392927481cf19940f191cb10fa21dc3e087f502be1eda06ac4c101aa134c023841d01a205b499590d081ab441482c40bf8d8213ba054c303222e118c78940a5878e52e2051c18b0b12036c72a955e813f162472f409d802625d450240818c661af203fc4611d3901ee142809680ef0f140a5407388c247fa013c4cb191e527a012c7390ad9004e00980768043132c96584ea8037225c125401380fe006c00984850101004e010801b014612a421380270026109425087330e2e01cc1b3807b013a16fc170864d0c7e2efc10a81cf082e00942dd85f107da030c0e88297042e071c2a780a9209502761cc801a80f7128459e847a80e7006c250807302aa55fa039c073045a01ec399809c80f70084039809f11be01ec00d8763014608b435f864d0c7e00940618297014a0354b1582a8804b004c01280bbab66052a052c0270026085c14b82bd01aa3e0a04fc01b094230ea010c01b09421a9200dc01b0042027c052807280f70bdc3ac807a813f027c0e780a2815307bc05f8deb0579027e00d80a3013e02ec24c801301520304010845b095612a401384a1004a1974ad985650ab216ec03980f502160ec407381c70d7e193c32086350d1e48ec1e082170d7a0a74080911f22d23ceca0290f48203108c7298f17223251e4802409f8cba027c010801b01461594080807302160b8406641018042083a07ac07301460724052c22d0c96039a03dc7330e2e494a010c07b0036028c0098021014a1c5c23d80ab296a0ac424580cc814b01cc03d80a501e9008603d80a50042237c12e40f5823228a205fc4270842579a052c07b0e6a1d4c0d0801b014612a424c86bf0b7e193c320834928860af405283f50b36073c05f80d5825e284a05fc17708464364057812903323e0a03dc0210e6a1d4c0d0801b0146009c009807b0c9e190416d82170526029639a809d8b7e029203dc021003601ec46f83cb0aca197203dc01b0916008403d87530146033410881c9233a0f04904407b80e6028c16b816a80431cd42558499084e0084250807b0562) (ReplayFast.packedGroup 6 0xf3419380471fa2039c7e542a783324aa40698675098a028c15394e725760f34193833307060cd483743838332131404481a2866b084c194904a8667013433a84cb083a006c2be935d0aba1faa193cedf1dc20ca476d42a78546028c1e192a90546028c76e819901a619d42628089003614b482c8e1f03470f842708165866a496a069c5dd01a6066495482a3098a028c0f783cd214a3c6482d9113200e13fc0af91250d7e0f8428b8225085d034e15180d305e600440d18165200e13143be828f0de5059606892a90546059478c90d32226078c27f93451f4e44920b2c04d01a2066495482a3083a1df49da828f054e444486881e302ca0c9a153c04d01a210749ae87eb231a225c1c184ff27be432a0d1c2a305e6028c15381a31f990bcea738d4c83470a8c051905b00224ed40d18f1b20b1034e06982f302f60e340cc83bf01820dd419943bf85460efc9548ec8877f15c47f643839e22128413242f382f60e340cc92a9054602241ba82f301820cce5928383269e47c2179c38d05e63c642b890d285e705ec068828d071a0bcc2b8832b21a10bce1958f1681a7034c05182a31f9a50e47ec40d381460a8c06942a7a0e250e482940d3809a034c41a87c1110a1fc458c93f526ba15040d292ad054d034e1ba8333098a022406983c503c609e432f8303054f4164a1c908081a70dd4026935d10e21fb417980d3121e2214034884b0b46088c1aa872f02661fec40088c7140220ac30d82a7048e199c9914333a5523b74a1c8ee88547177426583330d8a13b444d890f05620efc24d804700d20a8c2558fe285471b1406b872f0546357c0b5449b877e0ccc9548ce31d890efe199847109960ccc0cc92a9098a107436284ed1132241c41c88970cca159c90183250aee1d8c2d0925b0a2e10bc7964333877e12dc21483330332126c25bc3bf255212dc77d90b308861b1c86344b7896e066485283bf0a163f7412094d10d8e3faa285d55509e6422225bc3bf2552022425b449b8b864ca4349849a8a0f05ec146419f883a01341e39177033e3c0a1dfc5dd0332131404483bf1c3e4294154850b203a45dc8c285068a17142c0cc83bf214a034495485550b03110c36383c720650efe1df850b01a24aa42c08f2f093240722c0c55508a613cc7fc4555878e3b521dfc50b255202241df85551d8e3fc4221857f8d8e3fea2aac089065603440cc92a908a63b4c3658ed70d8e17146338c27051e05ec765453d8d8e110a1dfc32b01a20efc8bb83c7231a439c44b84b321d50efe02680d1083a0efa285c1992552028c29e81ef214a3ba428590708a7b4aa405184cb0a7a15544878fdb11361b1c276454f848209c229ed2a9014614f47749555209914f695480a301120cac8bb87ed231a243c44b854f0a7a09942e28eeb00fe13ca238c0470cca132c20e939f0d8a159c44c88971136035c89f857d0b0215fc41c91a90216243c39785d12406513c033870d08e115ee3df8493299915ae0f1856a8ae3011c068841d03c6114c3df80110f820dd445185088adb1b04848456b848201fc18091a68acf1b14ad845659d9a32cc80e455da62a41c22aacfcb00fe3b0a2a7d04700fe3b8229ecee71d3a412a272c4e5207d05b602684cb083a05b208dd3f5232e168c58c83e7044e046c0d88827102d14ee265841d1cc64bc443b452da08608ec82c451f8cd60894481450b89e63f62284c17b01a2078c1ba87bb1016498a27fc0d1051a3c6c0d58e9f01e22f12146c04d05190f1e026841d22ee1fac3f6890700122214217843103c607944f585a2877f45dc0cfc1e328a1028e22080a308b6067c2628033072214cc0a28bc081472dfc051419d883a055633291d8814705540198b0f01460efc262838f033a084600886650421006e023841d1e36533c8ec8431231a19dc00d438fa3d613140438e5d078e12e2051c3bf02aa028c01980e5161e42741c7803302aa028c5879007008e132c20e913b224a06aca678f1b05d252543f58e9f08620d54ad9871124aa509a27ecdc51b8209721dfc15500664aa45878ec9077e05540518f1919b6335c26282fd1dfe067427ac25d00210bf67318f1b04763c5a10cd2a91d9905565bf84f502aa1b149cf8899107213f20aac02b02aa13d410c80a3203a362c92485e10a76017c1588ff908f609043eb881d03fe0bf4043415599c6086405184c5011213fc0ce82a922ee1fac4198507028a0552283c29f21660dd400291f522ae140e32f830289ff13d410c80a32aaa45dc874918d1692225c87d84b321fd13f6265841d0cca4c542bb8533151513d620e84cb0146086427a92a91d8a3b5476686c5169213b41e48ed289eb338c10c829f014647ac9548f2f1df62d247a0800505520f6604383c71cb9086607283d90146130410c848909e723648bb8e9f08621fb4388890f110a2f7ca4244c1808e132c362939f29a2512c6e488971136091438891a9121e513c3fe94a487b34aa410c80a3033e1314260819d07b2162406d933525fd0f66262819f0146132c20e83d91daa1b14125889910724c54896920287b3028c262821909820674671829f00560aa477d800507b23d02260cf0b19c63b1a10cc0a32b9a08648da8241280e53443eb87d5121e1b1c483889b1d3e0994290903284334aa4ae680a301ca33e467e82191da9028e0cf8033214a))) (q (ReplayFast.packedGroup 6 0x12f40129299244e16640cd8763053652c4342407f89c6006c066804d099610745b5807f1f260fac7c08f5f2ae23e6c0d98f7080ff006c1968f851d6e32cc03f84611f621f54487866b0d96226c7d9951d17b213842e28fae865b138c00d80cd16d612f4297956b1d3611fcab88439004a18242fc800f001a0cb41ad85830b16489c35d819b1a32344465d85711a250d6e00d8ebd066a3f0a196d5710036132c1968461066a3e342a78f7c866b32cc10c432daae232ec7568eaf05ef4a64068922702ee0a3210cc01b1d623dbc2308470841f1b040cec5c50905035651780df252a0df205ec29b16c902ce26584611652006c7c28cb31f25028e2658b58803702cc6d681990166131405e80d50146138c22080c129ce0c7400d8461244a117449d8ef3033a3b8206ad2bb016702cc22e80d5041e11849548f10841f4c0405940d5a55203520cfc86d24050356059845d08c21314051808909c611049808ce9279a3b8406a866b06561b2c9af8f2d1e6248940cc86c70b8a4dac9a18695051e1ddc49d831b07dd03560599301084e02cc22e846126023cbc3628441279a33a4262819901aa1f8c6608665108e45da06ac0b308ba11849808f2f09c60f6c91240b381aa02cc00d818d0b1213142658335033e0cb48028fff00f21714275859b1132145cb0b419f866a02cc06a9007003606342c484c509963ffc2cd85171c6e512a06ad2a901aa0cd4059801b031a42940cf84c51c3e1624265859f0ec63954067820f203a160476a420f8d8a1c9c276419f81463f447ec84c11d850356954833501aa02cc0518675098a006c2c4818d033e166c94b8517041e1b1c80f8ed71ff651f4217420f8996512c10c8ff10ad6402a0cfcfd11d8614f47ed40d58166006c0c68589098a1fa40cf86c501a9067e80e934108f50356265820f28963fc2059c01b031a03542c48335098a0cb40cf8151099602cc17b87e907690bde0c6858900f24dd426285c504ca38742cd92970527167c9b587210a4a0a4a0b8c5c5222102ce0268897231a46a405980b50b46069414e861902e2281436584a485271dc472a870104bb008c1b5419f81aa4aa419a82930d8e028c00d818d214a097433a8589098a4a5c2cf86e11caa033c1e3819f0ad643aa149c01b009a063485292a9098a0cb414991770fda4634487889704960bda149c01b031a4294954804d22ee1fb48c6890f112e092c27885c505250bde79683d321cd0a4e79883d321d5097682795551dd508465dd87f081ab4aa400d818d0b12054426283350422035419a829304220bdc70f81ef070613cc8bb9157231a225c259915a84230a4c70f833519c600441088cdb19ae09747884293866a006c0c6858902a21314149835b01ab444c2cd8517085e21dc78d80d486b70d6c17bcf2f19fe006c9ba818d0b1213142cd85170a4a14c421782f71e363d021adc01b031a1624262859b0a2e126446c842e85270d6c71b8292876b444406a8877085d0d6e3628293803606342c484cb009a13b444b918d016606940b7800f23b605c4262859f076a0a4a19ac01b031a4b6a193c6051da90a8e3028f18841f19d4ae6856483474b1478140d5a31a46a408d401b8546006c0d180d5006a2c3c7ef40d58346035400d82a3041e3f7a153c3272069083ea7392bb1fc23f741948fe28347068c01a8b0f0546083c06a81a30423387c108420f834600d4587801b05463bbc00d82a301aa068c70f80110c5613f484a41a383464aeca7382a3054e035400d820f211236fc6dd856d01fd083e1078dd31b9e2c6c08c4327a0760ca481c42a78346035400d92a929ce4aec7768ef106523bca0d1c0d500360a8c04490850346426c1f08dc700da08ec51f909483470a8c00d80d51e36398c2ee909481ab068c06a801b28723fa20d1c0d50346011c00d84c50146132c20e81992872030495d82f3079a423c81f90b30602071c27581e3238642ac48393df085e148407487d517fd0356151801b213a022406a801b0546068c0519037213a06648529085008e10749748079212a17140e3826483470a8c00d80d281ab0cac84d40d3a552066477788fb1df5006e06982a7003603541938047098a06641e692bb29ce034420e83350346402c7f8837503c64e0a0d1c4c503320f34a7386750112068c1eb4335808e0344265841d0afa4c5cae48a52864f13140cc83cd2576539c9548448833b05ec1808b2329d20c4c1ad81dc81ab034c153801b29ce13140cc80d5079a030406886750706084c0bd86d316621b040b690fc81ab01340ce401b80360a8c04784c50112035480283e1060610846b682fd8ce21cea06ac2a700364aa415180d31d92011c068857d01aa387c265841d262e3fb206ac2a7054600440bd80d309961074a63401b81a60a8c00d82fd064e1a1c06a4327809a4d748c688971c6e23aa17ec01b0546023c06992a919ba0134044841d0cca47644af8f1680370bf415380d10546034c33a801b1c3e00441c1817b051a44447168e3103de38dc07f401b85fa013415381990546023c06984c50112132c20e8327003606cc865401b81a2006c0b690d11bde53da199c67116410c9e15380d101a619d41518011070605ec146816d21a10bf695482a301a63c4466b8cdb05fa3bfc70f84f4854f0a9c0cc92a901a60a8c26280a3099610747e694e72576) (q (ReplayFast.packedGroup 6 0x3f6064956b00fe032407e80b284530c040bf8b2281fb024c3ee918d27ea069423086d70562023c26592c51ad233a47988ee10cd60eec1968f1d1e5a0c040bf932d0b8a3bcc0c3809f04523012064c0b3019201fc23f80fc819301fc05980c904ce0d340bcc04d0996107404989630fba46348d4810b27ea168c58c872f0b5a08bc08d817924d1099e03f8267018a006c26580930dd61f7435f918d232e0a74172434d8996024c4b186eb0fba1afc1a4d18d23520d349fa8b190b5a3cb2064c45b01fa0322018c6d30562023c13380311b3225c207ec4bd0562023c00d8e9b0a5e18242fc80252532489c2cc8177033602443ee918d232e0a743bf875305321b4c2528b3b0c5e2b52064c46108b60ac404784cb258a3cbc67480930fca1f7451c918d27ea069479886c10906171479685830da613847448807065a552c32f86ab04a64a6c33f40b380fe032405980fc85a328cc7f140fd899655ac07e8047203e258c48885c5046e406c18a832a819302cc03f82b1011e4b14aeb80c903e20eb480e41f1808e132c74d852f08fe18242fc80252532489c0bb8878816701fc23080b301fb4b14ab58ecc8167118403f80b3258a032641f8ed48167118403f82b1011e4b147668ed5198a12f474d852f0126178430485f90fca4a641a4407f80fe02cc064801b1e9a01347c081f108ba138c20e84c305a21afc07e8eb3019a2dac7af81c704ca01e42e28f99039719ac0e540fd85a21afc00d8f8103e2130c692806d08ba122c0a68079024e3d7c33583bb00220c0407e8f9903970c0c1a081ca81fb117478d85c5085e31fc07e82d285a3006c7c0804d08ba132c20e824b2896225c28b918d23524fd458c81a50a8235a44978f5f038e3aca0f8c45d00363e6c2dc91cb1e9a1afc78d82251f310326064807f0166356c7f640c980fe356c03f80b30192117416881f100f20d04195900485ab117416a41f188ba132c5e68078819301fc22e88e90166356c80340b380fe07c405980c900363d2c33a8f8f024b1b1c09240c9816607c403f801b1e96117400d8ce31f1902ce06486c700fe11748fc81f106b61afc36383b508ba006c261866b078e10c42f080b2878f1b1c35f83bf88ba006c78d82251f890ed600d8f5a86b7006c7e3432788ba006c78d82251f85032603f824b112e46348bb807f03e203242f0845d003647e47ac84c30cd61b2c059d34301661a52184c0930fc2243c3ee91a908ba516c9cb871109960b6c51e41f180fe356c0f8807f099611742bf86ea83e307c4265807f08ba25bc3758d5b04331b1c76b41f180fe07c43fc86c71ab63fea092c45d0996092c44b918d2352465c2d182a1024907c6265807f08ba0b6c04987e50fba1bac6ad9397104246a435f86c7206601fc6ad84cb08ba0b443be86e128b605342f085170916049c2b78541088e111400186190cae08dc0fc83011fb504ee2d387f4824f219c261891309710356ab58ebe80ff0c9c10c807f1ffe024c94388990fca1f043ee835b1ae635d400d84cb083a407c36384ef0b8a0424744812701aa1b2c19593b5078d049e0a6848b005a065429980872bc604ec9dc83090d41035680e8e890b0605348c4848b1ae635d47e880d5076a06940dc81b703e23f8c0388aed17d607040e4849306de4c3c554900b0ec61e8c3d583cf024e306a1dacd751ae6122c0a685831d123f4406a901d09c23fc4aa5929506fa2b3c7f182950cca078c3fa930f04f2402c0ae819b17b503560bb8285036e03521adcecd12de3fc2193c21900fe0c9c1da806d08fe12f42978e9b0bf218242f080252532489c2cc81770ec602443f28a391c6e1a12193ce9b0bc24a34ab5835b064e25bc7fc43b5805611fc2978e9b0bf21824946956b004a4a64913817701221f84487847a86b7024c36295e8866b132c23082da843301fc00d8f5100364a3429793eb2ad63a6c23f9571004a178430485f9066a08641f28ebf1ed63df40688452866b55c4946801b00da3e047598f5f1ee24a64913819b0ae10866ab8852f251a12f400d8335043232ec7569299244e16640cd8763042e3ad203fc07f251a0d6c1df802b076a4e0470e911122260cac03c83151d120f365599294878f0a4451343b5805616949c0928d1c3a122c1da43c58d8e17141488c66877f0d6c03f848b251a0134265841d077e0f140368e1d21964444049858309c21f748c693f5034a1e24aa59295029a35a41be905322f206cc84a43c581460d6a1e1c73b0a7d0efe1ad807f251a122c2d280a300da38741dac0930fba46349fa81a517f216240c391792c02037c0a68c010f910d6e03f928d003634bc7c98d33029a0d6c7d8866b0d963ecc36383bb1f3e100c1da85c51f5e0cac7448aaf12a648bc54c43b597aa2eac1da8c948777130c3be819b26d61a521dac4c31a6634bc0e481cf1ad24dac6138f630d2a03bc91d8c8086b7006c94683bb1f090cb6270804d231a46a405a93f5053a069435b92f925590a8e9a895ed01671df4148407f89c6006c066807f0b9a0a8c78884610166444c36580790996258c1a68170816711848658e1b1c2e013426580b3023205dc35f9063069a061c5fc42a380da138c00d80cd27d655ac74d847f0bc218242fc832d054638d482d8461253255c4913828503360ddc14d94b0865b01b4271801b019a024c3f28a390a5e) (ReplayFast.packedGroup 6 0x6b600d812501ae06847c9812f1c6e1174059801b1a46347c02684cb083a092c9c88897231a46a49fa8b190b46150c2d8822710aa198c6e440d7824a006c7cd84c30cd606847c9845d1a46347c036812f004207bc03c80d70d7e181c3f180bb0d2a3acc3b8877706820d9408a8f990b8a099206bc12500363e6c0d08f93004207bc0b08eb3083e035a0b0c0bb0041049609781252b460494097956f0342006c09781251a5e34cc0108eb7005e05340d6845b28c61f8c130875d155e0df402a95b31ec63ecc0d78faf09c2160c7448acf28e23dd43a480d10aea14c4292873b16261e14210920b0b2a06940e4876127ea1a7c1b787eb060e20241248160835f013400d84cb0b8a51ac44b918d27ea4d740d291791ee906b60978ce3024b006c0d681a11f6204bc01081ef024a3f1a0d6c12f004207bc0d6846109e606b423084c30cd604bc0d08021003645dc8c688970c0e1b2c7d9869517b20d042e2832b1f5d06b60d6845d004204bc00d80bb036506b60d08021003602ec75b412f80363d340d68461099606bc9cf88972352513c2a0889b121e226448386c500be068400d84e31ea203342608e9f226611c428b80f1025604ba0d6c1af0342006c7a68f511d561b141258897235211740d641af835e006c7a641af844a068400d81ae844b006c0108f5903e602ee0a6802f0986181c13093430d96122c119828b06fa02ec25f41f380363aaa08dc3750235072e3c28d8483670d7c11641af9ea20d4c22140e98a5e19f2004d2550012033c0748f6b007256ca0d6c021099605343ae803f088e1504a258517125d01ce271844100e504be7a4812f030e2cc20d1c60d1f610686306802082b7003c486411b82f6059a088c32b06824f0206ac9ef27e902ce26587eb11062264732407f898614cc5b984b880d701ac9fa402180fe006c059802109c203540238f4b08c2160c0138c8f1f1e1b043ea8f8d00d20cac07fc237062901fe08880d5003600840598f8b08c23d2c78d8e9f0a2e347403f80ff1f1a130c0f88b5b1ede12e427f8f5c81ff01fc00d80b30042044406a8f4b1a2e346c15883b701fd044600d802101663e2c00d80b3004201fc158808f1e963e1406a8d1d27d63a6cab88f5d0c1217e40d98f6e8043008403f80b301aa046c08893b50986056c36b8461077a0e4418d81cb0222130c1c893b502b61b5c0238461003610741df86e11aae3db419581f11d3e10c41808a571efe099c726415b80360ac40478f5b1a1e056a088c04708c210740d086d3044a05b474f84310faa225c38881108343006c7ac85b90d820fe208dc021016601fc08d801b0562023cab58d331f66056e744832b1566094c18a411b8236008406a80b300fe0ac40ad416d89c211b20adc08f02b612f423f8e9b0a5e1824012834882b7118400d8d311a5a3ec420381188237008403f80b300360ac40478d0f08323d42010c0b301aa00840d181a1003601fc08d8fc30da619ac7238213098635240238461083a07c47e28f7b09723da40e380d102f6099412587a70f66056c3ea886310ee01a45a5843082b7011c20e93b68237068423091cb10ee46348d493f5023614ec0ad816c8343011c23084cb083a3c6c21881f3231a46a408581a1232e4fd46148265035e06b439782271136243c03488b304864d520f9c4611e3610c474f8711008e10743ea8897022344cc0348265048607cc7268009022203a428287c6834702cc00d81a31f5e08ecab58fc28477006c0598d471a86008406a846102321b047e241a38042035403f80b3003608ec0d1426781a24f7a11dc4c30dae0ac4047956b1a6619ac1dd81f11eea12e47b182490f7907c636b82b1011e19ac1dd84c3030e1624149945e834702cc01080d5008e118403f82b1011e006c26586d3034607c42e286c109d63ec444b9571231a4d747be41f19f66355c9f58e9b2ae23db430485f91efe06ce94c80d12a9a20c20d1c04708c2006c265841d01ae23ac39788970216068408c8ca308fe3ec20d0d18d235206849fa402183460354023846100fe0ac4059808f003610746878f570da606cc7ac8f5b0cd617141dd826500424ee404381c71e8d06ce00d83b30b71068e0d180b300360fa20d1c0b300363d6405980d5008e006c265841d1ea23d5c9f595711e9252642be931681ab02cc03f801b01aa4b14758412981a2141a06ac0d5016601fc00d8267034606cc75f86d71d56117400d858309860894195842f1d82145c09441b38346006c11d8eaa8347117400d8ebd03463afc7558f1b085e145c00d84c31d82517c2e284b11d5d068e00d845d23963c6c75540d5834602cc03f801b258a035475b41a3816601fc00d81a308fe4b1475b41a380fe02cc00d84cb083a4b1475b8eab145655c40268ead03663aba0a3c45d09961f743f091a9121e477c61491b3226610bc218822306aa174438886ec816702cc22e806100fd03260a38b2e816703240d180b300fe0ac404782e503e20d321adc04d083a1f7494391a9021630a43978e58869b12f49468e9b0a5e11fc7848cd508190d26202843885cb01fc158808f03e24a349f595711db64cb477641f188c207c2133d2c500fd068e0648ff1019237dc6f9807f05621e1c0d14179a88e14fa07ed0690d6d0326064956b01fa032403f80b302f21b5c117d2c50996258c04983490fb9))))) (q (q (q (ReplayFast.packedGroup 6 0x4be0748009048207bc261866b0cea55ac36587f31cda0eec057807f22aa100c836830102fe02443f2882110d207fc1d485e11c9d03a600480d901d204ba08bc37518b103a622f8047083a19d40498b33272e516c3ee87e1047a1c448d4890f22ea2ffc2258c29022e140426893bf115222b4074955c826736a46d28700825f0024097866b0cea55ac36587f31cda41b41dd80af03424062097c533010e06540a2826f05ea263496993eb24f24392086c26d166503a60f3953481b34e0476840d781b606049c74065848224148c980650fd9025628c851b112501960ef806480df117caaa406784222412014c3cb2be1008604580db0051006e65686b68013008430680950012035c00d8335008e118401081ef099610743ee87e1250e46a44878899289e30a4034806709d60d541118117048e209446388a70c361ba4330813b0a8d006e00480d70036024c0238461004207bc265841d0fba1f84943918d2352042c4878899232e0e6403484ed056a396200dc01b203a008406b801b012a1184265928711321f748d4944f09da30a402387e1121e01a403386bf01b2045c1aa8223046e18640f780e90562091c41687cd0266039430382d700dd03a606b801b012a11842659287113213b42428ffe81b340743be82bc812b024c004401b8012006c02180d7066a132c23080e9113238dc276401b81ae1184004806100120364086817701ae118404a801b0996138c06680e92155036606b84610012018406c40e9a402002206cc0d901ae00249008461001200840f784cb0fae220c8d99133289e30a408b8355044603a40088147048e53043fb882c81d3002401081ef061103660d1800905aa035c244900681af03a404a812f1e5e0e5c04a80e9004206b4004812f1e5e035c78e8665043233a467384412916116c90087eb27ea069406c8ee1261e3cc206cc0392b6614cc0a280dd01b215bc0b0855681af03a404a812f1e5e07940d680210cca035c14e81f384b61b4c6db412f825e079604a80e91e2207940f98f1c8433507c00441f3812a03a41ac81ad012a03a414f91970fe229fc15f84031e61079604a80e91e2206b4004802109960adc5ac8f2e8367171479841af843619620d6c0951d9a03a60048d5b01d105b601c963481d3002422e8095099605b407481a3a8560022074c0e91da905b609780951d92002404a82190ff103a616d8ec8812b4b1404a40d78012132c8f240958042098404a8195253902ce18681932901028e130814d024a0df41284095812a11e401040958012008404a816d014601b48298e1d0165028e06b80e9014600220b6c0d7027f356c00440d781ae025400480211aea3f446b9828502fe04fc80540d7812a03a400480210996117416d806d1f9a35b4059c28502fe04fc008409581d2008400484cb04c20254026810d0166116c06b806d1c3a418c0d2814d06fa45e40b08bf882d7053409e812482c31f8c40387850785035e06b8094827b066c20581d682131dac93d40b380120434265838701650256271813d059604f422e802101d200242658095250e2264a358d731aea02543f28a390d8a407c2e281091d120494790900a827b03a400484cb070e38dc1bb40e9a51a03a40628021001200ac097942b04b200bc02f901d1ce613dc440813d08b608ba074d28d004200bc004826101d20584889901d02da116c0b582a9029a0df4ad99071034305fc9b2416ba03a444c015816a82db444c00484cb22b61b1c375416b9ce65794092907106fe0a149b240d5810a2fbc06a415f8efa0a2c37940e98012356c074413f86fe0496130802f091605343ae947100aa1044183869e81d30584803839d0ff2002206bd365001103562b185690a2902ce1bb80910d7e1f74943816d01664442039c9370e01009e3be84d6801301cc013804708c2002433a80d7056200840f7801b0996035407488eb09d61afc36085c91f8a22d40b6860d10521f5443b84251d3e44cc21880691c9a0d54419824703ca0a949f340e98012199406a8073004e118406b82b1011e008400d8899112e20e48c691a927ea2c640d285410e624ab46a18d491f8a1b040b580e91f5d03560138009003603541d988ea81ab002400d80d70042199401384610562023c2658899112e20e48d48c290e5e343c6848f5b0d8205ac0748f5080e7009c230800909961074039802708c2002406b82b1011e008400d8d0d1a1e34247ad86650d820e940b588991ea220e407440738166035498a402781ae4b1400d802101ae01cc09280091d7a3aac27085830762009a039c45b253e293c03940d581aa536444b918d23524fd42d88b18824b049409f81a1001202cc00d84cb083a3adc98a80d529b232d444b85b1181103562d485a701a904fe06b92c503e5049696280d6806311fc018400981ae0ac401081ef00361074092804d034611740d6815f0d7e04fc1938e9f08621c440d78fc309c2160c64787d5112e44cca4282651c9a0d5400441af834611740d68125004207bc06b82b102be1afc09f801b1a9e352c7e385c5022a099209fc45d004219ac14084c3231652bc28f85e10ee204fa0d6c0d7003606b49628ebe8347006c01081ad034501ae0bd806a835b035c097ce570041049606b80211cae006c7ac40d78036068409781251f26117406b81ad1f3213842c18e37004d) (q (ReplayFast.packedGroup 6 0x1d1a0d6ca331e39068e1e981a1807e4f6a09bc553127d049e9ed805911da094c3a4854481db071c0764051a5520142037d017221a44ac856825f229501469e780470cd64b143658051204239ec73f83bb008e3ed473f8e7b026e45740378127216e4cb48394137808e445c148813680a31b2c02392c527da017c3358675005606840d180510916053409383d500de0eec04987e50fba1f8453f918d231249940d681ed03ca045c80690272046266c36385c528ad07960e881e521dd07b6245814d07aa0cac74483cd155d07960e88e850426459483a90b908061b1c180817f01a20b0491880f7047e08e41b994fd2a4107460ce81c5a17a4cb483c41ada19a4004008807920aa425c180817f01a24cb407d91190a2e04420cec6c70339068e0d0867500561b2c33590171cd244340d1914b07760f148a741a3898619ac17890ad053e28cc9da912a834319d401586cb098619ac69d8f531f0e3e5403783bb09723ddc7dd8fa11eca1b1c180817b03423edc19583bd0636296a0d0c4cf0b8a2404a4e416788621784730415f820a4e1c11b837c822f133426790228223130c0884103830e4e9a06bd0cf20ae01ac84c40d58d9619ac0c3858901aa097472a40d58986061c2c481a10d2901ae0f183750a1203442bd404780d650e4023406b80d6395c023406b808e19ac3678e4700d502760dc8c4080d701ac04e80091a8207c4023400f8b1210ec21b800f0b2e395204ec06b28da011c004809d1b0607c204ec08b008e1b3c8c693f5232e069414e9601013a129439b81f080d7002406a8f79008e1b3c335806b1fce027e04f946c81ab0354261839100d5035633584c300d60c0c00480af008e1b3c74491f101aa3e247b38f551f8205ec1808375013e29cc53788630f660e8206ac66b001202bc02386cf02fa025c3f287dd0f82462404f8fd51fea03441ba81e31146059a04fc4d3065901ae26184b9008e00240358f79013e55ac857409f80c2117c9628ef680d70024ab5806b1a823a646d4932d1b0501ae00480af008e027c367866b00d5027e7aa90291faa15f408b406ba58a0ac404784c3001202bc20e804d013e4dac34a91f300d63e247de8f670afa1422035c17d00d6025c1ba87dd1822303c48087b322d5027e0048177013e025c3ee89011e76060c8a8409f835a3ef2035c09706ea1f943ee8869231a24041d0813b060241ea023c04726be027c035808b0655027e00480d500d63de404f84c30721027e06a80091f2e011c7b384c31eaa45dc14f87eb101220cc04f815f015d027e0bd837504a901ae06a8009008e3ef40358d3d1a820654299898d25a649e2035c0d5001234f47cb8d41008e19ac7b384c31eaa01ac7bc8589030e027c2cf87210a4a1dc4ac4406b809a1344004857d01a206ac9ae828d0fd605ec40480af02d21df4145836f04f60f4435f83fd00cd00860a280db01ae040c198832f0e920d7402e802103da08c432a404781aa002403580471eaa360c6bf81a28267130c18d87290eee1682023c06b0012400c03580091fea19ac26180d500d60714099808906060024261841d1da23f9c8148047048215f40e88913051e47347ea85e1132d07467f380af097214247ea41c580d60354954813380123d52035c0d5001201ac7cb81331c5601b40d1c1a3051e06342c484c30526532a0d1c18d0986184a099c00900d619ac26180d51f2e0224181911f219e013420e90990afa1b2c0ef80af0a1212e482b406b80d607140d19375031a162402684d30986002420e906116fe4a5c2cf85250a621dc472a802314f61a4c1b5873b0266380c0328cf4834701ac06a80090345071603580d500124aa40d1cd411a7a01be36584c30cd6061c1dd936b1cc101ae06a81a300d655ac365866b0012071479d90f500de45420e2c1c503a2077e147827a83a3013426984c30012107405784b903a23cac872806520d9074612f804d00123bdc1d1908c838b00247d684d300123e2475d8f790482117c13841ad82ee066475d8f790f7a3d9a0d1c6cb09860024335830301123e248bb8fc10fd60c541a0881d046e1a542f081fa80d719ac06a86cb091600240a692a9024e0f547de8d3d1ef23d9c1dd857d0356034403580ae83431ddc3b88c3d1ca90366142817d2079035606c80bb01a9051e25184b50d7104ee846935d21e903a6261869505f6166206ac0d9251a03a400480d52702406206ac00901d203642458127029a0f5436584c3011a19ac04987e510d2051c1dd813b015e0a449a186f30bc217dc301936b0ec61dc49e8873b0e0205dc0c383890aea191c06a81cf09f2392c20183a918ca2f2c61b80f3056a4dfc7ea4147a70235fa09dc6cb098619ac98383bb1cc104de744866b09860bc49da91f1015e0c0c0068015124a28447258403142a07440e481cf245e4ab455b8559010504be0a58b7681d3002406c80e90176433a074c00901b2017c10486cb1c56130c220866b03de400c269804d029a0eec09380af20ae024c0bf87dd20c6462419681a5223e4e2c84c808b0b12061c8bc80df28be58040ea81d70a22155c04e813681b3002406c8f15008e38a4712841d2ad6443c22f80e901262ccca2d87dd0fc2400c8c6890f09a658bc9cb81c506d903a600480d91e2a117c80184d306b6024a06cc0e9001204bc9b380d8825f0024097956b1e55) (ReplayFast.packedGroup 6 0xa1482041e5971e2eac3ce8bb083bf1eb43cd8bb8838f23b49f9834482cf059c0e387af0f3a2ee20e3cbb50f322eda0d6cc1f183a1e3460d400f836a003a0cec3f52a5647c20c4c1d50d920772083c539020d05c60b8807882cf2e445c98795172903b61fd83f70d7101463908ad8804323846538ca50f323252007d41111da1232002c66b001e001436581de800b011c0b380ed001e40840578089065645740289117053e008400290b680a350e4007402182ce03b4023800f00a23ccc81090ed2aaa116c9d491490836010436584c70cd60bc48ae84d500ca41cc01980208267010426a9485138202d2076c00f0112011c335832b02ce1b2c0ef80ed21de3fcc86c9439219a04cc12f908a826703b40238167001e01447829439219a19d40158ff31bfe19ac36581df03ca438c23188d90862178406a892681db19ac00786cb03be059c044832b00a2011c0768f1f1e6a3b3ca1c8f130266097c77a413380a2059c023800f01da50e4789866b0d96077c044832b031a162478f8b7f1dc604cc6068f3906021b1c64040ed8cd6003c36581df02ce02241958047287203b40c4845b08c64ea40374189a87219ac36581df25d20224195819d035a09040c441ada12e400488681ab035903b60238167001e50e4044832b022e19ac36581df00a2079407684631276443480b82410082071a0f2c66b001e1b2c0ef86750056014430295ed04d60352076c0890656045ca1c866b033a03b412086cb03be0626aaa900d0312409a076d001221a010420d8b7f00f241542e280ec82cf003c044832b02cd06b62508de28313100c36381ac8043062401041c783c60a7c36c419da296118c81195552231059e2638e5109be19ac3658625195104ee3d583930dc101fe02d801a80032084932800080c7100c033400f80a2011c007807f21da3e247838cb71fea0104031813b02ce025a09dc7dd231a4ed409d406380a2003c03f8f071fea010403180cd1f12011c8768cb7211a02bc91487dd231a04ec0ce832a82cf0a14489904881d30fec92e406380fe003c701804721da19d403186cf25da0ab4093407f801e0144023807f1e6603a488b8fb5204204dc04940e9808e003c03f8fb500a203a4ab5914881d3011c79990210d9639fc04987dd22c24634074915d299e07c485b413783c60a7c8c841118bc2273203fc6cb09be19ac312897b25da04dc03f800f1a7a1b2c26f866b0c4a25eca43812680ff01fc007805102221b2c26f866b0c4a25ec9768137855e016c9ed4111a5da0a741b8811108b60184795820d20310446158808f0d96137c335862512f6521c3f3948311da094c0fb840e80ff1b2c26f866b0c4a25ec2fa805100fe03340ce831e80ff137c31285f5196e45ec365866b12f60dc4976800f0562023c18f807f002a0b1c3f3893308b60184143400f80a2011c00781671f0e3c14088956b21c504467f98041099e118c9eb90cd01ff024c48886eb0fba0ad42f7407f8c4a137c2fa86cb0cd625ec18f801508b2521c26193430de61dc409b925c801f130c02880470cd603fc0888eb90d963b3c267800f1e26033403f845b038e3ca4af6860528821ddc3be84371dc60c6c78f85970451071e02386cb1e721b1c07481c3981a120a03fc6eb0d8e3ce2007c04700a21b2c261866b07ba3c7c0e1845b00fe3ca4af6860528821ddc3b8800f086e3b8c18d83891dea28342cb8bfc80ff011c02883dd1d9e1b2c6778f3901d23cd40f8807f1dea4cb477140e98cd60cac2c1834101d1070e030956b1e51044607f867500560144023866b09be32dc0888cbd1d5e4bb4365862512f61acc755831f109e005422c921903863acc066801b129e2474499821d0456187c0d3892111a208fca5e41c389be19ac31286cb0d6625ec18f801508b2486400f884f196e3abc1ee81c32a5e3af40d589c6835b1714581411189be03fc261867500a2011c33586cb06e218942fa897b063e00543f3845b0222033400d894f12a6067410e861f071a1df41f188c912b63c4444886c70db90446976829d06e232dc1ee8061022106761488924822306b477940ff808e04440b38f53033a03fcaaa8f94833b118c0e340ff808e0f747d08f5301fe06740e3d56b1f5506767db819d1eee06ac6f185c51f75067669d81f081ff1b2c0238d3b098619d4015866b06560bc4006801f1eee3eec07f81e51f5503fe7a98041083601ac7b280ff290a1f5c48387d11d3d059e31284df0bea1b2c335897b063e00549ed41118cd6071c365811103da0a8c0238167202e44340ce914e83db55ac02381671cd2405c04987dd231a533c0f890ac82cf133423193d70126258c3f085c5121e409c6c480788223071c0b3956b14be1b2c33a802b008e19ac8a58e69202e13840ac829d229e1adca0781110c421e1439d41e5abda18143bb87710ac20daca1a41678d96130c335846327ae059a0e3c4df0cd6071c22d86cb0c4a1f9c2fa897b002a0c7a0e3c1c700a2033426f80470cd64bb436583710c4a17d44bd81e5063e00544a7884f12660abc22c872f043a08ac90c861f12422474468824104863ffc34b962e83cb1b2c261866b02cf0f8c04987e123be059a0e3ccb707ba4f5c9768371053a024c3ee918d02b20b4480541c389be19ac367948725da189415685f5038611643c282531882154c49f865506d6))) (q (ReplayFast.packedGroup 6 0x3b02041c1db0202045c041802f001213340a695e5046a0b6c22d8249045a0712124c14d07aa01f4051408383b6040408b8083029a08d4370802f0012024c3ee9243045a42f2041c1db0202045c2668082847f061c8bc81d7151e0df2041c14d046a020c3724235805e00241168fba810705340c3858901be01f401782db08b60f540f681a5036a366c126803f010507b60a6818722f258043e48b7d06f9076e080811703da033436281da83db08fc128819b071a017c36284cd029a093c14a8b6517ee2f3c61981c918ca08d412481ec846b0d440728e5d026203a43e6823518e109566138c230b5630c2052ce5d0a660292128c29b0dc21b145b2824f186626ac0e081c9114a0c4c5fb8c650736315a127c00903564f3c85e423f8d8a1334127823f102a3e3a127c295034a58045028c710b5e319a080c10122d9092e07d8865074d09262be8238847f17a414f8dfb136d08b61308476840f17a4a5493f68203045c81684d5047e3cfc0208ea51d46081c2628199045a387c0578905263646ec3f5857706de392c48390610b3e143c28b8531085e1dfc0808408845b135479f90f9280a116c20487e726a6430c2be822c80bb0ce419b805d0631000e4d988d300064eea121ca652376019c3f58393266108fe08b92a9040d08ee7b09016824315d40908572845b08b487c4239a6320a7c3f580b6845b17a420d822c82431434090423180123eaa115c24d03ed08a61148231045600248b34229a8064a3411441df8c4a077a114c2311f8e08c4abb8e9b0bc23d1411490fe846b21cc1ef42318bba08c2119c19908b610d427688d5087e4af42ce4231a51a08ac11882331d823e3c12080091f761b1421e85e1228908ce1158009022e55d4ab893eb038a409a118c22b04620024abb8fba846308ac08b84cd25c60b6a117c29718cd089e1138f6684571774115422d8cca37ec429422b8c1a4a3474d85e11e7e3f0487c822984822732113c8bb1fa9089637d8f8881db1adc0768a42841b01cc5ac42079f8222ec8164117822e01e20f8c4730c4a151432982370bc207c2102c009279e446208bc11722dd073611b81bc822f45ac0e681172552081200dc4df0c4a08d45e18653003607862ad8a1c822f45ac00481cd03c2033410386c51f6e045c79a849f229507869e781e0839b45bc2ee916b0d8a0024214928d019a183474d852f08fe2eac5cf8b9b0b92073445a8bb51112191c23290fd04822d5a102d031040a338a103c6c508e62e6c102d15908c63d0a100c62508e613a42a241ff805e09840fb41e58bd246920f0c00922c9077e11a801a83b70a545b2412388c6372206ec89707490356004910c80030c042be850906ea05ec931880f0002202a04ac09501f502ee8e7809280df066c0f2404783c2024a015cbf718ae0e5462f402191c2008401587b10f3e32aa015c02111c2327c3cb8c9a804f065404381450616062200fc54b08a100767e093812059001606e801d0d960014303866b0986009c955802b1d120cac20b800d003e2b2a015c1ff008e19ac36580050c0e130c34a92ab003a4d7c0ba802b04c20b2406681db094a18ec0ef402b800a02ec02386cb000a181c33584c32556048c0ff867500561a54013801d01aa4d7c03781750eee1dc43f18701019a076c10081df840a077c5da8797176d08165d88bad0f2a2eaa100c17506ce149420b939907da129431c820117322e6c3cd8b9c84030b34054820108562dbc5cf82b516a108065a08ba90b5e2eca0cec75f033907ee2518ca8828f12b40a340518e6a014207ac73901e907c623186fe822f132c08b41e588e6188a0e8c34705d9073638489a8837b11cc0e641678e5e198a091c3430379007600e80dda69a001200ec01d01760012039c11722ba1354810401d800a1f8c30386cb0cea011c0ff802b0cd60374270948709860cac34a801d00e50376113800526be0894066804703fe1f8c30386cb0cea00ac33580dd09864d0c34a87770ee2076c0b3925d03ca1cd4502833b040a0d040918167140a47ec0e881fb03e22e120f2c0050c0e19ac36584c30d2a19d402381ff00564fbc32a83410d5a49e20edd1611f76409c79c8079022e31e20dec33f055e07d2091c70101c20b8c09195ea81bb089c002935f044a011c0ff87e30c0e1b2c33a802b0cd61ccc11481bd049e18ec328801b092e129c34a87170ee21c040ed80cd040a08ac103820103ca4974074833d00ba0b8c10680dd01c207445c28b4f16f21ecc2738b39171a16b48ae41d19f4202bc806801103a2084a115c6e1229e10245a741db843a21d20dec225044e06f400287e30cea011c0ff802b0e661d143b887010e764a649af80cd0c0e1b2c06a91fb23e6052c0ad85150ac6076c07481e520f23eec8138f3922ca029c85e41e583ca1f7c1088b8508061e6c5ca41bd800a181c365866b09861a5208fc11f037908a6002860726b5089e15b8004844b395c0024223829a1cec2ba421b829a086a10eca0507e21292015c02b1cf5086e5e881da843300bc5859212842b052c1b0814128e1084688b85c522310836289812084133edc2e28fb4824304842ab41ff83fe560436584df0cd6189410a41ff8d9619ac00286070642137c312801b049e44f2039c7770ee201ca0fdcb8f175a1ebc5d541f780ae11d490941f18f661eb45c941ed9efe) (q (ReplayFast.packedGroup 6 0x2054010402b801204ca014c021009e015c0df8f4f0ed6100c36380091ea607fc014802a80af05340df86c7001201d47d0805727c61d743ef829b18cd01d60a681bf0d8e100c3b5807500ae00a43ae802a80eb06fc3b58403099e122c0a686c700ea0294015875d007e019a015c29b017a31bc6328deb2a86073c0154075837e00243638209045d013e0df8009102a013c9e7900c809f0b740494021a552013c0108f97221e400c9e7911709a6066c0a691211c5601b404987e50fba1f8451c918d23be4fd48cb81a5053a05ac09e90cf27ee073428b865f2bbe4b4c1969628809f00840279057221e3e5c05794c10fba46343f28821083605342458075010a1b9411b90cf059e379a03ad003015e4f3c88b804d09160534715806d27ea06940f68249223e058406b404f804201d40c98141221e3e5c89095e5009e433a03ac02120064f3c88b8f9701261f748c693f5034a3974043826b0e4623d2013c02716d500869548020809f024c3f091df0fca208401688e927ee116c28b815e8043008481580211eaa06fc03a86c300fa066c6bf8d83203258ac3b195df0a2e026c0278c2717d21eac7fa8c190816049204dd5df0a2e360c6bf837f132604947fa407d833605348e090191fea01de2f4810080eb4f3c03a402988ea05341ea807d005101d60df80af0ed6100c361802100ea01dc06c918080ef16240c380df00ee122c0524077815e40a47ea817f185e306437a81750aae095203ac0af032a219c7f3817d24b100869e78020805311d40a681870052062493b8084805316240c380df08ea07b40da81c918ca026c115829a8043099c0108077005201d47da81bf013e1d8caef85171f6a3eb46a08d3d017206940dd93f5024a1fac09c8f888173122caef85310336496c24b8583029a04f4aa585bd02d64a542ad85d6813f066c7b386c3029a08e40eb81a5033e4fd203bc075004206fc3618029033658ac3b1925b2bbe125c24e807704da027c8394077829a06dca3080930ab21f9453f823e80eb00840df86c30052053402f80af08061dac03a8d3d1a823d9c24580a51ef201dc04280b906c63a2420b40b998ca086c14d407782f6169412f80b9039e165c5e98c65192215d4079807718f502e60bd8c19178e309c0e4923b0b8e2f9460388b5034e0bfc09a40a5829a06dc0c381ed03a901d60df86c3015e1dacb154021837e1b0c01485a5029a017c0728021014a2f3c633922b0261008601681bf0d8602bc201807507223974043849715ca1c8c3bf87530586482c0dd8b070042319447e855f042900a6133826b037e1b0c01480ef0252089c0c28f791f7a3ed42be84d503560a7c98c87eb01710616142819b166104a6057876b025103be01481bf0d8609ac0a6820d044e061458e8b65166203bc5bd83b903b908e611c83c124762f3c5fb80ef18ad08e65eb8c6f185e03bc1dc8c86841b00a40a6818703ba06241b18070805309ac0a681bf041a00a43b1876b015e066caef8517047209b47bc8fad1f7a3ed420d81ab009a47649fa8679086509b63618093050a1f946138a7f0f56492a11cd07b1ece41b4839903d08364f44026867923b100a6094819b044e00a47bc8fbd035615f426a823880531b0c1428c27185e2fdc1e08029183203a43cf8c30825302bc13682711ef23ef40948fb484e31b0cb15426da0f63d9c041903c841b06fc361826d0ec61dac057820d1f5a089642e9148841b01f411281870b3a145c0a6809328b61f943ee845b14fe463411f81a527ea0832136c1bf0d8609b403e962b044b35047da848b01460892113c22720f509b605781bf08061b0c056826b04da09c40bf8fb5009a019a138cf6720e601346cd81a5091607b2136c1870d86309c1368c2f0f561e4460c8c31039228146b2426d830e1b0c13680af06fe4974618879f183207241d78d6484db061c361840318320724afe8d6484d700b40a684ae84cf3efc132d38122bd097e17c8c2e837f4aa400281be84a3405c2678200837f06fc03c424d8822102c1a241bf84a2002412681bf04a2093400493e31f762054813425d899e418a128d2a9000a094212cc4bd261a1582128c24d27c6093e03c916d22c23f0442e902c82df05342c781b702de324c3e4924506f9007600e9160820f0c3c083424d800a08d2124d00303564262121d18d23524fd417092c6846b006c03c422980123e520f0c4632155073621482cf2c0a4fda080c6e70125006e114801b0202456a08bd0ad225605ec835410182021b140e681e1003608a408b8e1f21d63cc420a901e822f040411481e100361b1408b84cd1e62407c3708041048508065ac901683c34aa40e6c101003608a480f88151f6504ce9e78faa8203006c11491548107490c3ee92288037006c81981010036020c0048e5b022e3d148b38463053e555409981cd21fd07161598c948107040400494d70037040408b8083038a006c36284cd08363b5c23186650ace13b4a25857d1132145c7f588392985077e15c92988037071404181010332006c01a91db046a11cc26f820103be07845e142358812338a00dc083020207140cc8009045208d426f847303be006c3389327143908d679c959b21e507169548083810604043628117099a071476b849f1eb5071604181c50201076e0048f52838b00249e790268107040404188151a4e) (ReplayFast.packedGroup 6 0x138c0028fb100aa1894ac084731eea11447d78fb30afa15040d586c10b6902e604780750172076c05ed571001234ec7db8f7727d63d94068883102ee113a05dc58508a902e629784e3000a02dc25e8b49278249fc3b1819b00123d947d08e9b0c1a178410b8f868103020424340b780123ee2052c5c5017d028e0db9600813f138c35f86c10469026e14e943a810b002475c40818e6e47da00ac46b09ba148c2a6877b00b600540dd8f23038d01f62718004802b1374291854d25aa002c00a86a71f91011613e804480eb023c038c4df08d21dec3698625075625ec093406d800a3fa202bc00520490156ac084df009e014e239877a809f1b4c31284df27b6049c00b82ad043a25ec25284ad06d100be00484e3000a56048a6402b8d82453a014c00921c5008612d86d303790076946801980320074014910d11ba007400c8029221a00848878fff0d7e3e4c9f18171090500a600e80190012443a00ed2a9000a00a400c800900a600a400e8009091605341ea8021003216fc015875d2bca05ac0ff80a3007e41540d2828504ba0152015c19b00421afc9e790cd00ee446a014c01d0032400c7cb819b003238ac01085bf0d7e05342458029219e00bc3ae95e502d6028c116803f20ae069414289e3222d00a689082cf02010076002804f00520064010814d003a3e6c0158f81005e015a015cf4d099e1afca46401d804200ac00c80210d7e2db400e404f8052117400c80530052006422d804f052e01b2027c45d0022008435f80930fca28e403c93cf223601d486640298042006400886bf1f2e448401480790ed64a9c867802b84c200bc0a6848b0eba0df4ad9945b00fa4a0a014c0190022400c20d8029279e445c026814d00e21b941348b6b01ae061c0c4402988b6006401080112242400c71585bf0d7e024c3f287dd1472463403c8075279e433c88b93f5029a06940f681610492447a00ecfed11d2401a00cc01900524aa4010801d001207fc0428faa803b006480c92a91f5a008400293cf044a13da00cc01d005200bc015826103ee0064954802103b64aa409f80811f7500660ff92a903b600843f18261005e4aa42df813f1a763e847dd8403029a122c55780710eba0df400c95b31eca01f42ba81210446013c0b084210f0a3ddc0e481c10b2a026a015c029005e09840fb92a9003a00ac014802101023f02015c01d25523d5401481ff1f6a134c04f802b1f81027e954801d1eaa00a40ff8fb509a601347df829704c2008435f848b13ea086204dc17b035901f631f812e803b00740048029004201f404d93cf0102409a04dc07d000a007400480210d7e024c3f28a39279e40948068f21204d01f600e80290042026c00493cf0b7e0534af2807d01023a2409e837f034a312204dc0052552008435f829716da116c036c2610042053410c85e10c7e4a0c9e8401da79e001401492a900421afc036902b0cca007404d8081015d026eb1c902a80db001401492a900421afc00e806d0103066c3f18261005e16fc0a6848b062a01f43ae83d506763a2409e8019164226b41fd8121092e1274040407d829a122c1ea812480db09940568b58809f061c0274029a79e4aa4014806d0052008403e8009010b405c2678b59000a13da03ed01927024522014c0292552008435f807d000a00247a98f871aee3ee203ec0292552008435f8f551f1235dc0028fbe805301f40048005010a0084014807d0012001404987e123be1f748c687e514fe28e40cd86bf01364094267829f029a0afc05b83fd2c31026e01086bf0c0101f604d800500f9026e7fa938121d901f603e8265205501f62f48dfb2a8100a6010807d01261f9451c80090d7e001401480859fe62054878402980520794154402983ca4094014916680fb4aa401080af0d7e001412780930fca28e453f8a9d1e420a7c81540758bd20ffa036c2311f59013e245816e8057008430382610d7e053424582190eba0a2c01f8067080602ba010c005004100a6201829f0175008694692a9004200a40158009043d00ae014802b009e00bc010814d00af08b4114404f8042013c02ac02f029a08b40049000809f06fc360848b04c23664241814d0eba00fc00b802f045a122c00484cf00da084456795b3009e4152015c02900563e4c01081bf0d823ffc241800902e24f8c886402b804200a4015800900a74f3c7ca402b804206fc01480091c721b0424180090d82171410293e3219a17a407c81010ed6066c0084029805600bc0a6802900420024029822d1f71014e014802b005e053472d8021037e08b4004802f029a1b1c8128e8d099e1bac22d875d002e00fc24185c522c656cc5679077009f0a1483181a502c100ae0148021001256d40148021037e4f3c24580090d8e4094267809309061f943ee85c50f8246348b1802b071a066c878829503c60a7c482827317ee479405b80490ea222fa015c2a9053602f40528403217631940be81cf17ed00a6014804f00560082027c0210052013c9e78009202d013e9e784cf00120802014d3cf091605340278029004206fc36380570eba098402a80531b32002469b824d024a05ac0dd83f707f6082463a81c51885015e0278021037e1b1c0048f531aee3e1a027d3cf037e008429580930fc2477c3f28a39001200a4363804f204635e46bd86011fe605ac0dd8124809f)))) (q (q (ReplayFast.packedGroup 6 0x4405b802909c601f475f809f00c103967738f090bd2085a071c3291dd902fe75f841b2b0d02a62a88eb4813f56040f44079aac203da037c73b04e9004605b80bf00223bbc2c484c50112337404780091e2616442ed94ca802302dc271808f005201e405f80a919ba121c78b857d099a004470f8eff02a201bc7648f1903560e3c42b8edc80f3004403c809e81ab06ac42b409f816e3c5c2668029017e387c77f807d1e32027ca464079802200a405b80bf276a0f8478c80791d92145c360866e802302fc0cc801102a2131405b8cdd011e00247648f1301aa116c0408f1701c63b74068817b02ae20343f781a126b9038e72e80870a6612e43918a1d03be166a06ac0b71d92133c014841b00fa3c6406a8f17013e15f4ad840d5816e02fc0048f1300fa036205fc0b71d6601f478c8ec901aa02fc78b40d5816e00247898cdd01c902de01480b700fa03ac06a807908c6038c077809f0246512c27685e90a2e226444b8839231a03e4020889f164e082c973939104420d54123882506ae38c433294cf2986371207ccfed1c3e3c8400840ef833213142319007224a1714a6c8de3113206ac483909d296610ba071c029016e01f407580d508c6038c04f812309da17a444c8897250e463407c8041113e2c9c10592e7272208841aa824701de209207cc0d508c6027c2768899250e024c7a640e381aa01e47cd80e3224903be1ab80931a4503ae2c1808f09c22b840758089098a0f8421082fd05dd03ae014807d016e01e407786c12b02002423180ea81df0024ac0911a81d73e545b6900081cb023c24340e38b8a381a029c4dd00a60fca06ac4cf099a401205bc07d01aa02dc01494e5050609fc2318009014a03ba06ac07d01ca02dc01480fb04fe0a0c02084cf098a118c20d80c1033250b4071831d01aa10bc28b859d0b361d8c2bb80f92b5e0aa4075908f031643ea075c2a906020d2c07593de81f3066426284630182038c21785170b3650b418e827f050603e45e2812b03ba0b64162814681f7539405b40f989ca10a48e582a70356412a077c0ef2049039605b943901af539c1c140d5899e078205bc02908c6018406a8029011e02dc07d80d71ead037636083a50ed6544206bc463083600247a9866500aa3d247ad83250d82037205bc07d00120354014846301f202dc69c8d351f6e3eec36080d707490356014846300c2035407280fb80fa3d62072c0d50052138c047800501ca02da07cc08f01ca00a206ac029011e035402180091ea6343c24340d581aa00a426780090086160c231808f01f21b047dd84dd01f62b842f085fb0c1610c443b918d25ce06942de85c10aa647f207dc25b0d7e4fbc24340f983de00a426780410012010c2d28463083613b4593820b113e4e4444c889704420d5414e918d048e4b9c412811307ce204c3ad8357036234e40a8931509ba1b4c31281f3033a057464540d58052133c021867508c603e435f86c11f1e17a48e5820310ee241c095918d25ce03ec0d280d502c6075a07dc32911c903e6267846309da048c44f85e91a36045207ac58309ba2b8424340ef9fe60ca48064021811e0082072c62509be1b4c23981f10ef6007c3a2873f024d038e267890703c1035e08c811481ab01043eb87eb290a3114a514075873e07f2014c07500523c4400495751e2501d603a802901ae03547ff84cf09c600148898e1d011e121c9ed809f02e213bc44b9353231a2fe497340d9898a022426f819902ca0f8206bc02900ea03547ff84e3000a444c7c99581222202fe107807880eb1774014800900ea55d4800407580ea138c00280092aea446a03ac4e3019a55d430680091f2a024c3f287dd1472463403a9119299e55c484b40758012388c2718005011e160c2708079052a1b049018925157500a601480751d9a02fc27180051e5e1314a7380c123d23c7445c8ee1063a3c0c77981e306020dd4068817b28aa20d441b9265101a03ec0ab851707c23cb205fc02900ea02fc065c0091e5102fe03a80291d6e138c0028f2f1d9a5604796820f1e6101d62ee802900ea023c00484e3000a00ac75c8ecf099e199404980d723c900ae0048f36805300ac05f85dd29c6002480b84c50082030406588b90051032e83594e70182066418e912b022e42b448c806a817f029401540b99c3e402a052c0e3161d028601980c1014100f629784bd0a4e48b422a402b8172023c01e80bf0012405c26780930fba4634943889909c600148a68e690056116c065914b014a00248a7402b8012405c2678093250e22642718005229a00ac27640cb9d12160c27086d3099e0564973829d034a4ab4403954b0a921e1412982df1d121884313873b02f102fe26f86d30c4a11cc00f84510ef6049c156897b15ba12b4339867116261d14329871f01ea166201ec0b9011e01c406580092ae23f942718005204a024c3f287dd14721f04332803d20460c940039599017d00f633295711fca14bc25e8583169249fc9e082591fa6066c3b1803d201a0de47f940cb80e2133cab8852f097a0024271800501261f748c692e7034a036474690bb0356458c744927f2782201c065819b0dea1e1447a82a90c2a04741ba829916b9036604987dd231a056406bc29d0fca28e405fc52f097a1b4c74d81f50bc217e430492992796166205cc0b91ea2023c0048fab09be) (q (ReplayFast.packedGroup 6 0x1b1401f84cf1c0a0044014801b0fa643aa02bc4cf002200a400d86c51c0a439a025c0110052006c3628ff12036407c12084cd0b8a51ac44c889d107220744198a7f111a0b0404d83fd2016065c0f1920328aa07e43b18456806f560401780110052002400d86c5006e00ac7a98041099e48344d940378b06138400880290012006c3628089098a10841778671006e405c7348e67047601042678a6500ce46ec3f5873b107235bc09d9202806f02242c184e1006e01745708bf2805f0234049802b0fca28e400d8011090200a2015c0110052002400d802b04a23eaa015c0110052006c0158f512b023ebc3e98fb28057006c00880292b02205480d852b203d006e00d802f00fa00aa017c0110012006c03e914d0bba00bc03e80110012006c306914c805f01f400880290012006c7dc90f1048245340888e9a8037004400d807d1e5e500c03e801b1d7e004403e801b1daa3cbc04987dd231200bc7a092a52ae23ba49c58efa805f01f400d801127fe3cba00dd575002200a415884e30096015c9af84f7203a0a7c2678a650fe229fc017809f0036387c54e82a8805f00440174057802200a403e8fb1203a0a7c0208a5f2945012e008802900fa43a480e829f0482010421188aa802301a4008800900ae01cc054804b181a3d82025d3db007e11cc5e1862500da131400880730d8a01a4267841b0332199414f89b3119653e42f0855b009502a6036801100e61b14034800900ae01f4ac08d771e0a020670f838280db004403986c500d2002402b806d0102070c75c408180d2004403680730102133c1a793da810301a400884cf00ae1fac8c69287112e024ca358ec10b8a3af2036c01100e601a400480572b0201b2039c08100d2133c008807d00e6027c02b8f411e8a17142778897231a002479b81a129450206034829f002101ce03e805700123cdc67f8cfb090d01b640a8eb880d301f4008805700da01a476980751daa106c0048ecf00e6116c3f38ed726a6171476283c928d501ce036807d0022015c03480751daa1b148fc84ed1d8e226470f88391d96480c3b58ed680db01f402b80111daa3aac0348ed30a563b5a034c057001256047674057816e015c02084cf00fa118c034809f2a0101a605b805700fa118c67188d91d3e145c1f0806d001201a47dc406d8082133c23180fe80d3138c72d80f480af02a423180b700fa138c02b959b00da1b14004841b0102145c830857700d201cc2b340698332145c2ce8763143a4184969846308e618949ed8a770ef607ec00b800b007e16fcad98069092213343408ff71fae235c70f82d3121e570a034c46309da372444d85e1121e177c0349299046e436a054c463016e01f427182b100ae01b406680a8804706548fd8533028a2dac01c898d020a0754957802307da047a054c0a90d8a11cc9ed8b99002e002cad980bf05b6516c57f8491099a145c3b190311fae577c9878212817f3d5c2e28f5a80db118c036958101531b1427180091ea60b6ca2d8aff107a02b2040d59b0d8a118c74f944b10fa133451c808081371dac2018681057e1ed432f809a81033fdc8188e1f1e42084a036c5830d8a13140cc958f07c1015e03e84e3016e00242318e5b1b16015c040902f099a027c2768dc92896226444d85e10a2e2024487849f1eb2066483094cb143a15dc2c2806d01523f6406880bf1c3e046c15440bf83463fe2054c199098a022426f838f010e0c449c28012813f0ac427186bf0d8e006a040c4e30012560402b404b846e1962024c9c114c90046024801129ce012c0248011016e00a41ee8080810b16dc0e9408180123ae40218f3680eb133c03a404b80920044a73804a80eb1334769404b8022023c02a8011016e00a420d84e3011e0014042807501d63abc7558ebf0102012a03ac4e3000a010c76a8efb00ea012c9ed81ab002e002c97595b31dd102162718029016e004400280611d5e3aac2679581009615f4ad680be810319949ed803f23b101d6002809e8093004405b8029011e0204024831d0852138c03e8075010a01548ff408589c6010c03cc05503d101d603e804b0152018475f866501ba3b02025cebd00863d02024c081002202dc014808501820664460887b00923bc410982f31d963c0476f857d099a0352024c011010a030443d8199118250e404080b700520124025807900ea3bb476c85e90b0e085a03ac4cd083615f41ba849525e205ec40d8edb0bd2078c03a884280f300a40088b0f001650e427193db03d1012e7a080e50ed63d0a024c029016e00440408085018221ec0cc88c12872031c02480e31df5012626680b70052106c2be80490652572476d4049816e00a420d8f0b1dd23b541ba81e30a1205ec068830124c6012c024880f101620849328078818f3d041948f08810b004405b8029010a01f405440858102004405b802909c602147578ebd06ea13342be8eab0356001475f8665112a204441d92b902d10216021808500fa3bec7a080c71da902160be81ea810302040428187036e4b7a040c011010250e41c14081802202dc014808f1d6a002478f806108b60202042c0d30cea0e0c014801101a6010c05b808f010a010c65f848681d710a4271845b010247fa069c011016e03aca1c80c1098a06641f080d310f622e492d85171dd23c2c3b1817b01a20c041ba824a81d7) (ReplayFast.packedGroup 6 0x2ba073c45f09a6106c02094cb0012145c3b1842f10fa21dc51c918d2352042c05a8149258e0a842a1868102ce1a1206ec4d3056207ac020814d014a02fe0c480b98afa4c6a052c2b100be033422f84d3030e42ac41c8907085e145cad5401fa87e02e400f812101c6029408c401f817202ac20d8019003e026c08b815101a6131426f808b0082079200fc41b0082007c0a680c1063a539c97d80f9015e01ac05e401f803e2c3c18e94e7001602bc9ed81db01dd007e20d80d509be01f426a86d30c4a11cc0278127003e06244bd8665035619c4997817702e502e6a1f80190172037408b841b00820794262845f09a6106c05f40dd88be134c20d804101ba030418e92fb01f2039c05e40dd88be030418e94e725f6078c05740b98032026c0a680b90cca117c269841b008247640c480bfa8be145c217824310ed02e6332849d092e1b4c0a6845f083601046c291d9192e06243ea8877030e212c217812b0a2e16740ba80e903ad006607e8019287e04fa00cc01901fa50fc0bc408b8116532c33982fc803303f400c80b9017e50fc06e407f89c201fc3c4954b04a503769c080dc817f02e407e943f038602fa07ac4bb249902e6a1f80fd031a06f40df80b9018f13140cc8383066607ba05cc0f501fa02fc0f5801901ba02fc02684d31aee02e470f80c700c7018c05740f581fa03d406b814081eb0c740f080f480ff13842c18c8f08b61b4c03f41238c3238f203fd18d27ea06946cc84e10b06170403f85bd0f0a19c435585490e021d1432d40fda216008203fc04d09a646348d493f5232e069414e80fc80434b1400e401998a200849e78179027e048c05c8019017e56040f58d76803302e40df81bd027e05e4ac0804f028203d426a80188043008403f81df00424f3c0bc80bf16b213540f8410982f604220efcc5100424f3c0c6813f0246106c05f81bf037a05e42628e1f015e199404081df033207ac26a81db119603d42928531162617fa010c2b1004107c6ac0814082130dd40f68863021107be04484c5060507b614f960683d71afc361823481ef13540e780f70d86018a0f2c15501d5078e0f1832903b602da0f1c115065203fa018c0310039073e332829f039d078626292a929ce50b405781db0245077e00e814083b70dd42be84d501a205ec0ab8495101e001c6cf41d5991e12b464b407f8da211bc24e807e808b064c022407f89b6189403f95228117022c2c482ee83a724248e541cf89aa15f448591d8839b56bc0d841cb8ce6072a0e4c5e923c24fda0e3c1c3031903b60fa80ec82cb13640b2404fab02013a0e2c6cd0009049e3698126838705e4021813e819f033c0688acf01dd070626d800482cb059414440038006392a0dfc00319e106f60018cf48377000c75040af800602ba0dbc0031a7906ce0018d3e8363000c7df41ad80063a5a0d1c0031cf906860018e7a833f000c6d2419d800636020cbc0031cf106360018eba8313000c7bc418580063f020bfc0031d3105f60018d8282f3000c79e4171800643da0b7c00322bd05ae001916882d3000c8b64163800641f20b0c0032241057e001910e82bb000c7144159800638920a8c0031c5505360018fbc828f000c8b5414180063cea09fc0031e5504f600191528277000c8a441398006454209ac003203104ce001906c8263000c735412f800639b2094c0031b4d0496001907a8247000c772412180063d9a08fc00320fd04760018da88237000c6d141198006415a08bc003223d045600190ae8227000c81e411180063f9a082c003218103fe001908c81f7000c6ee40f9800642fa07bc003218503d60018ef681df000c85b40eb80064262072c00322b9038e001907281bb000c79940d9800643b206ac0031f69034e00191168197000c73f40c980064582063c0031e7d02fe0018f14817b000c87a40b980063c1a05bc003209102a60018f88813f000c7d6409b80063e5a03ec0031a8101d60018fd480e7000c814406d80063fd2034c0031afd01760018d7c80af000c810404b80063b4201fc0031ea900de001902a805f000c816402b8006400a014c00322aa4afc7e0401bab1a00262628589001100662be80d480230ac415d802d002100260c6859e8007000c00484e300320314001800909c64b0c00c4011818a104c6168193028206eca948017019100269468003802200ac00180cb002200ac001801b00523b34267800916b23ada004c0110056000c0048f2d03660044001802b1d9a00a47b0801a801306642628089002200ac0018ce719d2006c33a94f701b1000e01580090006133caba8ece8007004401480030012006c01586c52aea00dc606852f097a00bc9e08763230100de00880290006147400d402f82ee1752001c0030056006c00880290d8a002475c8ced19de2fcc461955b04664ca2001c02b0036004401486c527fe01d4a018eab087a178414f8003234900ae004802f006e00fc01595751ea634dc05e403f806e004401480090036177401f914b229e171411d403f8bba00dc025862509be4f6c01f80110052006c3628057099e387c02e84cf007e0044014801b09c63d848dd85c50fbe0dd49a990b480bb4564031821280af006c00880290d8a406c80f84cd0b8a51ac44c889d107229fc446809b0171012e2ee80370c4a137c9ed803f0096015c00d80110052))) (q (q (ReplayFast.packedGroup 6 0x62c0ab80af02ee0c143ba80bb244d003e004803b001e1b4c1c58bf3030a004625e852f278200f41a08420801f002401d8071001600ec23f852f2ab64fac74d8025024206240a680d50c1217e417b400baae20026004800f27b6005c00595b2801f003ca1f8011011a002400d801d003f033429b401b8022002400d92c5003e04ec04987dd231a4fd40d28d6880370044004825b028a4b1402280af003e024c3ee802d003604e2016c08302da045200fc04303d20182008d43f005a007c00840278b9e0522008c011003a00240168005013e026c0d881b7031a033402980d527fa02a420080268023002401684e1028a0ac4047801103220304050942d24fa050c0ee849d15ca06e462082d901d900460168009013e00cc0088005036202a40a280870a6639746b493b90ec637ac371857508b6061447092a6802300cc054807d000a06c404f82b1011e0024016852909c205140088193020e071c58980530da6035464b845f2b8900ce004802d00fa00e40a281951d1214ccad984a9002e0aac4b9402d801200b429984c528be05145048191006602240438533098a0e3c549831125a609bc3f18012805b00b400e8009019a008a016c009005a538c04f402d8012538c20d80050012011c01681c70082062400281b102aa0532016c14d031215f426a8005005a031497280d5039a01343f5935c808f01f400281b10012011c0e3804901b605340a280870a664bfcad9816d08fa0694054857505d6116c0e9404981b6060400281b10562023c0a280b30152015406a845f07b246e2023c181028a03140a981dc803f44ec004c009001f50fc00240098012003ca1f813c803312ec06184fa801f00640078009287e007c0af958110ba04ea00fc0930fba006e09781312b0204ec2c1918d18c601fa00cc01901ea0024098800f025e031a00cc009287e027a007c00f001250fc099400f80320024a1f8139001e027c053811500be006c0668093016e1f740d282e6803704e4007809f014e0454098812f0da6013c09d8139083a13540208665012647943ee829d231a46a497882eb0b62069422681232c01003e09c800f02be07ac0af84d514ca057c26a8041003602e408a401b8fd620e400d400f863a539c08a818b015d0026a1f800f0032002402f958102de07a400f81b100c24e040b0401f9cb606ec0634009801e006402f8009036205ac0b180a7020a007c0b080cd09aa396c0dd80e7270205ba00fce5b00f20182004c019001e058c0b5841b003e0584004816f09be135472d81bb008213140458105031602bc70f806502e1002600c845f001e058c0b5801f02c2135400481050356062ca4a80af0482387c0b840098032003c0b1845f02d6007c0b4816109aa532c00485170ec6011c21685e10092003c00c8163299614c42928009098a05ac00f816902c2135472d8041290a0f4c11b81710fc6387c0288103015e056c201923702962384033404788be1354020887d10ee21fc446918d23521f6c17580b5258e52142d685b3056a0acc3da401f8836010406082f3063a4bec082806b02e1003ea1f801f001e006408d81292b02038c269845f008e04840868092808f067c08e80c6803f50fc00c8047001e560402184e100c6010c06980930fc2010420d80cf0f761f748c687e50f82068c0cb81370cca0a7c8fa80b106de028c14280ef01921b0c00f406388be2174474815d02b239642c19287120e323c048842f0faa03c45ff4047a87e011c00780192b02018cac0807701960684063407788be13842c183e1191e574a031c09b01aa117c0d984e10b06323c0c287d510ee1b0ca428bff086210bc052823d048a04b42f385e30a32062470492e0808f50fc15880ab0da6003c00c80d71d1201f4093818501aa117c03e8e89056202ac27081cb008e075409587d510c621dca428431239610bc11b85e1015203c40798063015e1dac1d3838506ea028c0c440638336104c6d98257013a075a023c4e108be2ffc0ea87d4803f024c3f28a7f22e6069c0d480d10fc249943ee91890f820a7c5ac848f2c56079ca8582bf06f6074404a87b8801f50fc00c801f011a017c00781250086033402381a5035602dc089400f8032007c031885d01261f748c4918d0fca29fc046805f056203340f5804111760394007828501f24df40d2829f03da0afc05783fd10bd003e9ed805b002e137c2398625290606b40bf818722f2003c03b8101036a1d2405e85e1035d02de0c385892c0245e406f8a05002e038423393db0aad018e0318043022e034c05393db01d6005c8bc81a5008d018e22f806111d205740ac810e803f50fc00c801f0562106c0f580bf024204740cf8125098a135408f806301c6137c04581cf0225018e02093fd00c602da05fc2b103d6037405f84c501b203940bf81ad09be051c04580f91aee02f470f8109015d036615884d503d6106c02080d900ca01040e780e881b303649a993da81b3106c02080c900c6019406c40639c3e018a05fc2b10082017c03e814d019a03540db84d5017e039e9ed805b002e11cc312818722f2069400792e7029e1d243f581dd0aea241c1b185172c4a196206ec2b103d6010426993fd01ba039c05e8e1f00c6051a073d3fd056207ac20d804101ee039c07440f788be134c06894cf03560a343f58c8305d103a607f8e1f01ee) (ReplayFast.packedGroup 5 0x199401d808d001a00ac01280230066008400580cd0d86024c00d962b0fca1f743f080af0ed21d9451c87c12352477c8d280070c1a00c40018017004e007402d80590e0a00bc2be87d9034a066c004402789a2052459993110a322722001c03b27b6007426893110a32001400786650046000c01d85e311264f6c46480270039001e0058005001e0034361803b01261f9451c91a50fba46a43e0962b0eca1da43b18665003602bc01487e300560094011803300060dbc502827904ee001c0f3829d2be600bc0c7838100824bc42bc889311ce232445e85cf0be6052400e84df007d01063f1802500661324268801d007f189403786bc806b0014007808d001a00ac01d802100160334361809304821f9453f82c1080602bc0cd803f0bc217a401a403f87fa024c3ee888b0fca28e4361853519be19fc342812b09261eac3c98084806b3a6c018401b8d864c3a00cc317239100462c18011007a005400c9061098a066428b859f003600d413180c302ca0f04ae040358b06418428b84c50332167c3b1801900660094007866501022fcc01481c90061006e0cc80192976170c8ed94e5001e00c401a800b040e00a2008d43f001a00840468005001e1994008802d169200c4021801e8023008400d80110062010c00586c301262aa498787e10ec602bc8ef95812bbe517400e4011804a00cc00840018836000200cc1c503820064002403d81120056a1f80148077008400d4039a7d600c201bc04f0039000e001819c8067000c0be4031800604d2017c003022100b600180748057000c0394029800601b2012c00300d1008e001805c803b000c02b401b8006012a00ac003007d003e0018036801b000c017400b800600aa004c24d03b1000e004934900120014001800d00162d240b1400b800a000c004800d251a05e400781b100160a1408280d11cb600540b7841d0082006ca1e817080371834004400f80121a1c006c005000605ac0058005000604140048031001a4fac0b1400d82f2029c2ee81b080070024001800f01261f9451c84bd0a5e4f043b1847f1d3610e42f0800d0a061a0a001c0090a5e12f4946800f011a002c002847f220a183474d80250bc218242fc801b019a007494c92270b3205dc0cd876325420244057829b0ea61d643f28b6116ba2da451c80030f361a1200ec19f035a4cb407d401b801212f4297847f1d3617e430485e1001e009415880992532489c2cc81770ec6025c3b787e4801f008c00d8009036e003c00e80cd00fa10a400880288037006c011c5dd0011006e007801d001600240c4814d019a006c0118120803700740c694cf0fd620240db807d01a2)) (q (ReplayFast.packedGroup 3 0x1f8c057876b0cca1834018920311ae477c00280250066330437a800909be1894239801921b6004a004c00f0076106c00e80ad190a4c42003c003002a0004005800d000a003c0038e1f015e1dac20182c126622112003c003002a001c2ee8030800f00a400291a3001d0006262802b007636b4a16831d29ce4aec014802d005e02bc00080308007000c0168021000e023400f4007800600b401c80050086003a001c005001e00ac3328003006a001c00495710061000e002800f0cca00ac0148003000e0024306803080130094019803b030600da003c005001e00bc03d87dd0646007402195750061000e0148005001e) (ReplayFast.packedGroup 1 0x143f0022000c00a800d000a003c000800b0d86000c00a800100160664262803d001a0014007803b000e08dc12080291c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43558 : (runProg 6 (evenMask 217) (s43558,get4 s43558 0) p43558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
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
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h71 h80 h85 h108 h110 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43558 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R Z7109 u71 71),(R u1 Z9 1)⟩,⟨Z910,Z4306,Z910,Z910⟩,⟨Z1619,Z5117,Z1619,Z1619⟩,⟨Z2577,Z6370,Z2577,Z2577⟩⟩,⟨⟨Z190,Z3642,Z7284,Z190⟩,⟨Z1134,Z4512,Z1134,Z1134⟩,⟨(R u108 Z1859 108),(R Z5634 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6581,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z504,Z3875,Z7633,Z504⟩,⟨Z1324,Z4708,Z1324,Z1324⟩,⟨(R u57 Z2067 57),(R Z6025 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z6795,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4106,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1483,(R (R Z4842 u8 8) u112 112),Z1483,Z1483⟩,⟨(R u37 Z2296 37),(R Z6139 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3211,Z6947,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7137 u71 71),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),(R Z4346 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5165 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u119 (R u116 Z2621 116) 119),Z6458,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨Z294,Z3708,Z7343,Z294⟩,⟨Z1154,Z4546,Z1154,Z1154⟩,⟨(R u101 Z1894 101),Z5751,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 Z2834 119),Z6620,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3986 u8 8),Z7664,(R u91 Z554 91)⟩,⟨(R u27 Z1367 27),(R (R Z4753 u8 8) u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6054,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),Z6831,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u110 Z716 110),Z4142,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1521 u22 22),(R (R Z4876 u8 8) u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 Z2380 110),Z6198,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3275,Z6983,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R Z7187 u128 128),(R u1 Z89 1)⟩,⟨Z1001,(R Z4396 u112 112),Z1001,Z1001⟩,⟨Z1765,(R Z5356 u112 112),Z1765,Z1765⟩,⟨(R u116 Z2685 116),Z6494,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u80 Z393 80),Z3780,Z7374,(R u80 Z393 80)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4596 u112 112),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1938 101),(R Z5957 u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2873,(R Z6730 u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z602 80),(R Z4016 u8 8),(R Z7711 u128 128),(R u80 Z602 80)⟩,⟨(R u91 Z1390 91),(R Z4778 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R (R Z3076 u44 44) u52 52),Z6875,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z805 80),(R Z4194 u22 22),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1541,Z4911,Z1541,Z1541⟩,⟨(R Z2432 u112 112),Z6245,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3326,(R Z7015 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z149,Z3595,Z7239,Z149⟩,⟨(R u116 Z1031 116),Z4460,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1825,(R Z5452 u22 22),Z1825,Z1825⟩,⟨(R u37 Z2706 37),(R Z6530 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3826,(R Z7521 u128 128),(R u65 Z450 65)⟩,⟨Z1247,(R Z4658 u112 112),Z1247,Z1247⟩,⟨(R u119 (R u101 Z1998 101) 119),Z5986,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u57 Z2917 57),Z6754,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4048 u8 8),(R Z7775 u128 128),(R Z639 u5 5)⟩,⟨(R u91 Z1424 91),(R (R (R Z4806 u8 8) u22 22) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),(R Z6106 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,Z6906,Z3155,Z3155⟩⟩,⟨⟨(R u1 Z833 1),Z4252,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1564 27),Z5065,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6276,Z2541,Z2541⟩,⟨Z3375,(R Z7057 u71 71),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3443,(R (R Z7117 u71 71) u128 128),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z922,(R Z4314 u22 22),Z922,Z922⟩,⟨(R Z1631 u16 16),Z5124,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u116 Z2581 116),(R Z6398 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3654,Z7310,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1138,Z4520,Z1138,Z1138⟩,⟨(R u116 Z1863 116),(R Z5665 u112 112),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2788,Z6590,Z2788,Z2788⟩⟩,⟨⟨Z509,Z3899,Z7640,Z509⟩,⟨Z1345,Z4716,Z1345,Z1345⟩,⟨(R u57 Z2080 57),(R Z6029 u71 71),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2949 57),Z6801,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,⟨(R Z1498 u85 85),(R Z4847 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6158 u71 71),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u119 Z3257 119),Z6951,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R Z7147 u71 71),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R Z4356 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R Z5175 u112 112),Z1712,Z1712⟩,⟨(R u116 Z2630 116),Z6463,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z298,Z3718,Z7350,Z298⟩,⟨(R Z1173 u55 55),(R Z4562 u112 112),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1898 101),(R Z5851 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u119 Z2841 119),(R Z6688 u128 128),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z560,(R (R Z3992 u8 8) u22 22),(R Z7686 u128 128),Z560⟩,⟨(R u27 Z1377 27),(R Z4758 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2147 108),Z6058,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2982 121),Z6839,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z738,Z4152,Z738,Z738⟩,⟨(R Z1526 u22 22),(R (R Z4883 u8 8) u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2386,Z6204,Z2386,Z2386⟩,⟨Z3279,(R Z6991 u128 128),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7207,(R u1 Z99 1)⟩,⟨(R Z1013 u52 52),Z4416,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1788,(R Z5418 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2689 116),Z6498,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z398,Z3786,Z7501,Z398⟩,⟨Z1232,Z4620,Z1232,Z1232⟩,⟨Z1958,Z5962,Z1958,Z1958⟩,⟨(R (R Z2881 u52 52) u55 55),(R Z6736 u71 71),(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4024 u8 8) u112 112),Z7733,(R u108 Z606 108)⟩,⟨(R u27 Z1396 27),(R Z4785 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2197 108),Z6084,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6885 u71 71),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u80 Z811 80),Z4210,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1545,Z4918,Z1545,Z1545⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6249,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3333,(R Z7037 u71 71),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3603,(R Z7247 u128 128),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1035 116),Z4470,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1846 108),(R (R Z5491 u22 22) u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6536,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z463,Z3835,Z7528,Z463⟩,⟨Z1253,(R Z4666 u112 112),Z1253,Z1253⟩,⟨(R Z2032 u38 38),Z5992,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2926 57),Z6761,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4060,Z7809,(R Z644 u5 5)⟩,⟨(R u91 Z1428 91),(R (R Z4812 u8 8) u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R Z6121 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3169,Z6912,Z3169,Z3169⟩⟩,⟨⟨(R u65 Z859 65),Z4264,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R Z5073 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R Z6292 u128 128),Z2560,Z2560⟩,⟨Z3382,(R Z7065 u71 71),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R Z7123 u71 71),(R u65 Z22 65)⟩,⟨Z930,(R Z4322 u22 22),Z930,Z930⟩,⟨(R u80 Z1644 80),Z5134,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3666,(R Z7319 u128 128),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1142 u85 85),(R Z4528 u112 112),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1880 37),Z5721,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R Z6598 u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u27 Z515 27),Z3931,Z7647,(R u27 Z515 27)⟩,⟨Z1353,Z4724,Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z6034,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2954 57),Z6819,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z708 80),Z4122,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1503,(R Z4855 u8 8),Z1503,Z1503⟩,⟨(R u101 Z2320 101),(R (R Z6168 u71 71) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3267,Z6971,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7166 u71 71) u128 128),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R Z4364 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u2 2) u38 38),Z5189,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2677 116),Z6475,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3750,Z7357,(R (R Z321 u5 5) u8 8)⟩,⟨Z1201,Z4576,Z1201,Z1201⟩,⟨(R u101 Z1903 101),Z5887,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u119 Z2852 119),Z6717,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4000 u8 8),Z7694,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1381 91),(R Z4764 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6063,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6847 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4168,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1531,(R (R Z4888 u8 8) u112 112),Z1531,Z1531⟩,⟨Z2395,Z6224,Z2395,Z2395⟩,⟨Z3283,Z6998,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z113,Z3572,Z7227,Z113⟩,⟨Z1021,Z4428,Z1021,Z1021⟩,⟨Z1812,(R Z5431 u22 22),Z1812,Z1812⟩,⟨(R u116 Z2693 116),Z6502,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3792,Z7507,(R u1 Z411 1)⟩,⟨Z1238,Z4640,Z1238,Z1238⟩,⟨(R u37 Z1969 37),Z5973,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 (R u116 Z2891 116) 119),(R Z6740 u71 71),(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨Z618,(R Z4032 u8 8),Z7743,Z618⟩,⟨(R u27 Z1400 27),(R Z4790 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2205 108),(R Z6097 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3123 57),(R Z6891 u71 71),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z820 80),Z4220,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1550,Z4981,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6254,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7043 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z177,Z3617,Z7254,Z177⟩,⟨(R u21 Z1060 21),(R Z4488 u112 112),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1851,(R Z5505 u22 22),Z1851,Z1851⟩,⟨(R u119 (R u101 Z2738 101) 119),Z6558,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z472,Z3859,Z7536,Z472⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4678,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5998,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),Z6768,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4068,Z668,Z668⟩,⟨(R u21 Z1449 21),(R Z4820 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6126 u71 71),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u110 Z3192 110),Z6920,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z885,Z4272,Z885,Z885⟩,⟨(R u91 Z1590 91),(R Z5090 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u52 52),Z6358,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3388,(R Z7085 u71 71),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7129 u71 71),(R u65 Z26 65)⟩,⟨Z934,(R Z4332 u22 22),Z934,Z934⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨Z2594,Z6454,Z2594,Z2594⟩⟩,⟨⟨Z284,Z3690,Z7335,Z284⟩,⟨(R Z1146 u85 85),Z4538,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1890 101),(R Z5737 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2802,Z6612,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z524 27),(R Z3979 u8 8),Z7655,(R u27 Z524 27)⟩,⟨Z1357,(R Z4733 u8 8),Z1357,Z1357⟩,⟨Z2126,Z6046,Z2126,Z2126⟩,⟨(R u121 Z2974 121),Z6826,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u110 (R u80 Z712 80) 110),(R Z4132 u22 22),(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨Z1510,(R (R Z4861 u8 8) u112 112),Z1510,Z1510⟩,⟨(R (R u110 Z2376 110) u112 112),Z6189,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3271,Z6977,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7177,(R u65 Z69 65)⟩,⟨Z990,Z4378,Z990,Z990⟩,⟨Z1760,(R Z5323 u22 22),Z1760,Z1760⟩,⟨(R u116 Z2681 116),(R Z6490 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3763,Z7365,(R Z326 u5 5)⟩,⟨Z1219,Z4584,Z1219,Z1219⟩,⟨(R u101 Z1934 101),Z5943,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u119 Z2856 119),Z6722,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4008 u8 8),Z7702,(R u80 Z592 80)⟩,⟨(R u91 Z1385 91),(R Z4773 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2159 108),Z6067,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6855 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4180,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1537,(R Z4902 u8 8),Z1537,Z1537⟩,⟨Z2427,(R Z6232 u128 128),Z2427,Z2427⟩,⟨Z3319,Z7006,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z7233,(R u65 Z129 65)⟩,⟨Z1027,(R Z4444 u112 112),Z1027,Z1027⟩,⟨Z1817,(R Z5441 u22 22),Z1817,Z1817⟩,⟨(R u116 Z2697 116),Z6514,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3814,Z7513,(R u65 Z434 65)⟩,⟨Z1242,(R Z4650 u112 112),Z1242,Z1242⟩,⟨(R u101 Z1986 101),Z5982,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2901,Z6748,Z2901,Z2901⟩⟩,⟨⟨Z630,(R Z4040 u8 8),(R Z7762 u128 128),Z630⟩,⟨(R u27 Z1404 27),(R (R Z4799 u8 8) u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),(R Z6101 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3138 121),(R Z6898 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4232,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u27 Z1554 27),Z5057,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),Z6258,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3353,(R Z7050 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z185,Z3633,(R Z7264 u128 128),Z185⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4504,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z1855 108),(R Z5601 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2758,Z6569,Z2758,Z2758⟩⟩,⟨⟨(R Z481 u2 2),Z3863,(R Z7545 u128 128),(R Z481 u2 2)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4692,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2060,Z6017,Z2060,Z2060⟩,⟨(R u121 Z2935 121),Z6774,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z676,Z4088,Z676,Z676⟩,⟨(R u21 Z1461 21),(R (R Z4831 u8 8) u112 112),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2287 37),(R Z6134 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3202,Z6924,Z3202,Z3202⟩⟩,⟨⟨(R (R Z904 u2 2) u22 22),Z4298,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u91 Z1597 91),(R Z5100 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),Z6364,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3415,(R Z7092 u71 71),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R Z7110 u71 71),(R u1 Z10 1)⟩,⟨Z911,Z4308,Z911,Z911⟩,⟨Z1621,Z5118,Z1621,Z1621⟩,⟨(R u116 Z2578 116),Z6372,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z191,Z3644,(R Z7291 u128 128),Z191⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨(R u116 Z1860 116),(R Z5635 u112 112),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6582,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z506,Z3881,Z7634,Z506⟩,⟨Z1329,Z4710,Z1329,Z1329⟩,⟨(R u57 Z2070 57),(R Z6026 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z699 80),Z4108,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1494 u85 85),(R Z4843 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6140 u71 71),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3221,Z6948,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7140 u71 71),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z4348 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5168,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2623 116),Z6460,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z295,Z3712,Z7344,Z295⟩,⟨Z1156,Z4548,Z1156,Z1156⟩,⟨(R u101 Z1895 101),(R Z5770 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 Z2837 119),(R Z6626 u128 128),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3988 u8 8),(R Z7666 u128 128),(R u91 Z555 91)⟩,⟨(R u27 Z1368 27),(R Z4755 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6055,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),Z6834,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 Z717 110),Z4146,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1522 u22 22),(R Z4880 u8 8),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R u110 Z2381 110) u112 112),Z6201,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3276,Z6984,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,Z7203,(R u1 Z90 1)⟩,⟨Z1003,Z4406,Z1003,Z1003⟩,⟨Z1773,(R Z5366 u112 112),Z1773,Z1773⟩,⟨(R u116 Z2686 116),Z6495,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u80 Z394 80),Z3782,(R Z7376 u128 128),(R u80 Z394 80)⟩,⟨Z1228,Z4608,Z1228,Z1228⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5958 u71 71),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2874,(R Z6731 u71 71),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z603 80),(R Z4018 u8 8),Z7724,(R u80 Z603 80)⟩,⟨(R u91 Z1391 91),(R Z4781 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2181,Z6081,Z2181,Z2181⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6877 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4196 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1542,Z4912,Z1542,Z1542⟩,⟨(R Z2433 u112 112),Z6246,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3327,Z7028,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z7240,Z161⟩,⟨Z1032,Z4464,Z1032,Z1032⟩,⟨Z1831,(R (R Z5457 u22 22) u112 112),Z1831,Z1831⟩,⟨(R u37 Z2708 37),(R Z6531 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z455,Z3830,Z7522,Z455⟩,⟨Z1249,(R Z4660 u112 112),Z1249,Z1249⟩,⟨Z2011,Z5987,Z2011,Z2011⟩,⟨(R u57 Z2918 57),Z6755,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4050,Z7788,(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),(R (R Z4807 u8 8) u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),(R Z6108 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z6907,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4254 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1565 27),(R Z5066 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6282,Z2547,Z2547⟩,⟨Z3376,(R Z7058 u71 71),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R Z7118 u71 71),(R u65 Z19 65)⟩,⟨Z923,(R Z4316 u22 22),Z923,Z923⟩,⟨(R u80 Z1635 80),Z5126,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2582 116),(R Z6399 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,Z7311,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,Z4522,Z1139,Z1139⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5698,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2790,Z6591,Z2790,Z2790⟩⟩,⟨⟨Z510,Z3903,(R Z7642 u128 128),Z510⟩,⟨Z1347,Z4718,Z1347,Z1347⟩,⟨(R u57 Z2083 57),(R Z6030 u71 71),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2950 57),Z6803,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 Z704 110),Z4116,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1499 u85 85),(R Z4849 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6160 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3260 u128 128),Z6954,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R Z7149 u71 71),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R Z4358 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,(R Z5177 u112 112),Z1726,Z1726⟩,⟨(R u119 Z2632 119),Z6464,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z317,Z3719,(R Z7352 u128 128),Z317⟩,⟨(R u119 Z1181 119),(R Z4564 u112 112),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1899 101),Z5870,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u119 Z2843 119),(R Z6713 u71 71),(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z565,(R Z3994 u8 8),Z7688,Z565⟩,⟨(R u91 Z1378 91),(R Z4759 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2148 110),Z6059,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6840,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z739,Z4158,Z739,Z739⟩,⟨Z1527,(R (R Z4885 u8 8) u112 112),Z1527,Z1527⟩,⟨Z2388,Z6221,Z2388,Z2388⟩,⟨Z3280,Z6992,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7210,(R u1 Z100 1)⟩,⟨(R Z1014 u52 52),Z4420,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1789,(R Z5419 u22 22),Z1789,Z1789⟩,⟨(R u116 Z2690 116),Z6499,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u80 Z399 80),Z3787,Z7502,(R u80 Z399 80)⟩,⟨Z1233,(R Z4622 u112 112),Z1233,Z1233⟩,⟨(R u37 Z1959 37),Z5965,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 (R u116 Z2886 116) 119),(R Z6737 u71 71),(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4026 u8 8),Z7736,(R u80 Z608 80)⟩,⟨(R u27 Z1397 27),(R Z4786 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6089,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3105,(R Z6887 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z814 80),Z4212,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1546,(R Z4955 u22 22),Z1546,Z1546⟩,⟨(R (R Z2460 u16 16) u44 44),Z6250,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3335,(R Z7039 u71 71),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3613,Z7248,(R (R Z167 u2 2) u8 8)⟩,⟨Z1036,Z4472,Z1036,Z1036⟩,⟨(R u116 Z1847 116),(R (R Z5493 u22 22) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z6538,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z466,Z3840,(R Z7530 u128 128),Z466⟩,⟨Z1254,(R Z4668 u112 112),Z1254,Z1254⟩,⟨(R (R Z2033 u8 8) u38 38),Z5993,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2927 57),(R Z6763 u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z647,(R Z4062 u22 22),(R Z7811 u128 128),Z647⟩,⟨(R u91 Z1429 91),(R Z4813 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2269 108),(R Z6122 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,Z6914,Z3173,Z3173⟩⟩,⟨⟨(R u65 Z866 65),Z4266,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5078,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,Z6353,Z2561,Z2561⟩,⟨Z3384,(R (R Z7067 u71 71) u128 128),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z7125 u71 71),(R u65 Z23 65)⟩,⟨Z931,(R Z4324 u22 22),Z931,Z931⟩,⟨(R u80 Z1646 80),Z5138,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2586,Z6451,Z2586,Z2586⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3668,Z7332,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1143 u85 85),Z4530,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5732 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R Z6599 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),(R Z3974 u8 8),Z7649,(R u27 Z518 27)⟩,⟨Z1354,Z4726,Z1354,Z1354⟩,⟨(R u121 Z2106 121),Z6038,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z709 80),Z4126,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1504,(R Z4856 u8 8),Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6170,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3268,Z6972,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R (R Z7171 u71 71) u128 128),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),(R Z4366 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5218 u22 22),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u116 Z2678 116),Z6482,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3756,Z7359,(R (R Z322 u5 5) u8 8)⟩,⟨Z1206,Z4578,Z1206,Z1206⟩,⟨(R u101 Z1904 101),Z5899,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u119 Z2853 119),Z6719,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4002 u8 8),(R Z7696 u128 128),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1382 91),(R Z4765 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6064,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6848,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4174,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1533,(R Z4893 u8 8),Z1533,Z1533⟩,⟨Z2401,(R Z6229 u128 128),Z2401,Z2401⟩,⟨Z3284,(R Z7000 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7228,(R u65 Z116 65)⟩,⟨(R u116 Z1022 116),Z4430,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,(R Z5433 u22 22),Z1813,Z1813⟩,⟨(R u116 Z2694 116),Z6503,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3810,Z7509,(R u1 Z417 1)⟩,⟨Z1239,Z4644,Z1239,Z1239⟩,⟨(R u37 Z1971 37),Z5974,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 (R u116 Z2892 116) 119),(R Z6743 u71 71),(R u119 (R u116 Z2892 116) 119),(R u119 (R u116 Z2892 116) 119)⟩⟩,⟨⟨Z619,(R Z4034 u8 8),Z7745,Z619⟩,⟨(R u27 Z1401 27),(R Z4791 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2207,(R Z6098 u128 128),Z2207,Z2207⟩,⟨(R u121 Z3132 121),(R Z6892 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z824 80),Z4224,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1551,Z5008,Z1551,Z1551⟩,⟨(R u57 Z2493 57),Z6255,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3347,(R Z7044 u71 71),Z3347,Z3347⟩⟩⟩,⟨⟨⟨Z179,Z3618,Z7257,Z179⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4498,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5507 u22 22),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z6560,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z475,Z3860,(R Z7538 u128 128),Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4680,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2056,Z5999,Z2056,Z2056⟩,⟨(R u121 Z2932 121),Z6769,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4074,Z669,Z669⟩,⟨Z1450,(R Z4826 u8 8),Z1450,Z1450⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6130 u71 71),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3193,Z6921,Z3193,Z3193⟩⟩,⟨⟨Z887,Z4284,Z887,Z887⟩,⟨(R u91 Z1591 91),(R Z5091 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u52 52),Z6361,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3390,(R Z7086 u71 71),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7132 u71 71),(R u65 Z27 65)⟩,⟨Z935,(R Z4336 u22 22),Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5145,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2616 u52 52) u55 55),Z6455,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z285,Z3691,Z7338,Z285⟩,⟨Z1147,Z4540,Z1147,Z1147⟩,⟨(R u101 Z1891 101),Z5747,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2803,Z6617,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z531 27),(R Z3980 u8 8),Z7657,(R u27 Z531 27)⟩,⟨Z1358,(R Z4738 u8 8),Z1358,Z1358⟩,⟨Z2137,Z6047,Z2137,Z2137⟩,⟨(R u121 Z2975 121),(R Z6828 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u110 (R u80 Z713 80) 110),Z4134,(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨Z1512,(R Z4864 u8 8),Z1512,Z1512⟩,⟨(R (R u110 Z2377 110) u112 112),Z6191,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3272,Z6979,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,Z7178,(R u65 Z70 65)⟩,⟨Z992,Z4380,Z992,Z992⟩,⟨Z1761,Z5329,Z1761,Z1761⟩,⟨(R u116 Z2682 116),(R Z6491 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u80 Z390 80),Z3764,Z7367,(R u80 Z390 80)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4586,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1935 101),Z5954,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u119 Z2857 119),Z6723,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z593,(R Z4010 u8 8),(R Z7704 u128 128),Z593⟩,⟨(R u91 Z1387 91),(R Z4774 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2160 110),Z6068,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3052,Z6858,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z760 80),Z4186,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1538,Z4905,Z1538,Z1538⟩,⟨(R Z2429 u112 112),Z6237,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3321,(R Z7008 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7235,(R u65 Z130 65)⟩,⟨(R u116 Z1028 116),Z4454,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,(R Z5443 u22 22),Z1818,Z1818⟩,⟨(R u116 Z2698 116),Z6516,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7514,(R u65 Z437 65)⟩,⟨Z1243,(R Z4652 u112 112),Z1243,Z1243⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5983,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u116 Z2904 116),Z6750,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z631,(R Z4042 u8 8),(R Z7767 u128 128),Z631⟩,⟨(R u91 Z1421 91),(R (R Z4800 u8 8) u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2252 108),(R Z6102 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),(R (R Z6900 u71 71) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4240,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u27 Z1558 27),(R Z5058 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),Z6260,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3359,(R (R Z7052 u71 71) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z186,Z3635,Z7267,Z186⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4506,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 Z1856 116),Z5604,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2764,Z6570,Z2764,Z2764⟩⟩,⟨⟨(R Z484 u2 2),Z3866,Z7558,(R Z484 u2 2)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4696,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2061 u112 112),Z6018,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u121 Z2940 121),Z6776,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,(R Z4094 u112 112),Z677,Z677⟩,⟨(R u21 Z1467 21),(R Z4834 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z2290 37),(R Z6136 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u110 Z3203 110),Z6927,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z4300,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u91 Z1598 91),Z5105,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),Z6365,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3432,(R (R Z7094 u71 71) u128 128),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R Z7113 u71 71),(R u1 Z15 1)⟩,⟨Z920,Z4310,Z920,Z920⟩,⟨(R Z1627 u16 16),(R Z5120 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2579 116),Z6390,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z192,Z3645,Z7308,Z192⟩,⟨Z1136,Z4516,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5637 u112 112),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6583,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z507,Z3891,Z7635,Z507⟩,⟨Z1330,Z4712,Z1330,Z1330⟩,⟨(R u57 Z2074 57),(R Z6027 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),Z6797,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4110,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1495 u85 85),(R Z4845 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6149 u71 71),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u119 Z3251 119),Z6949,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R Z7142 u71 71),(R u65 Z32 65)⟩,⟨(R u27 Z947 27),(R Z4352 u22 22),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5171,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u119 (R u116 Z2626 116) 119),Z6461,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z296,Z3713,Z7345,Z296⟩,⟨(R u21 Z1160 21),Z4550,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1896 101),(R Z5847 u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u119 Z2839 119),(R Z6628 u128 128),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3990 u8 8) u22 22),Z7679,(R u91 Z557 91)⟩,⟨(R u27 Z1369 27),(R Z4756 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6056,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2980 121),Z6836,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,⟨(R Z1524 u22 22),(R Z4881 u8 8),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2382,Z6202,Z2382,Z2382⟩,⟨Z3277,Z6987,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z7204,(R u1 Z91 1)⟩,⟨Z1006,Z4408,Z1006,Z1006⟩,⟨Z1786,(R Z5399 u112 112),Z1786,Z1786⟩,⟨(R u116 Z2687 116),Z6496,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u80 Z396 80),Z3783,Z7389,(R u80 Z396 80)⟩,⟨Z1229,Z4612,Z1229,Z1229⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z5960 u71 71),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2875,(R Z6732 u71 71),Z2875,Z2875⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4020 u8 8),(R Z7726 u128 128),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1393 91),(R Z4782 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2188,Z6082,Z2188,Z2188⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6882 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z808 80),Z4200,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1543,Z4915,Z1543,Z1543⟩,⟨Z2443,Z6247,Z2443,Z2443⟩,⟨Z3328,(R Z7030 u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3601,Z7243,(R (R Z162 u2 2) u8 8)⟩,⟨(R u116 Z1033 116),Z4466,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5460 u22 22),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6532 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z459,Z3832,Z7523,Z459⟩,⟨Z1250,(R Z4662 u112 112),Z1250,Z1250⟩,⟨Z2019,Z5988,Z2019,Z2019⟩,⟨(R u57 Z2921 57),Z6756,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4051,(R Z7790 u128 128),(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),(R (R Z4809 u8 8) u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R Z6113 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3160,Z6908,Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4256 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1566 27),Z5069,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6284,Z2548,Z2548⟩,⟨Z3378,(R Z7059 u71 71),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z7119 u71 71),(R u65 Z20 65)⟩,⟨Z924,(R Z4318 u22 22),Z924,Z924⟩,⟨(R u80 Z1640 80),Z5129,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2583 116),(R Z6400 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z247,Z3663,Z7312,Z247⟩,⟨Z1140,Z4524,Z1140,Z1140⟩,⟨(R u37 Z1878 37),Z5713,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2792,Z6592,Z2792,Z2792⟩⟩,⟨⟨Z511,Z3907,Z7643,Z511⟩,⟨Z1350,Z4720,Z1350,Z1350⟩,⟨(R u121 Z2093 121),(R Z6031 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R Z6805 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4118,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1500,(R Z4851 u8 8),Z1500,Z1500⟩,⟨(R u101 Z2316 101),(R (R Z6165 u71 71) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3265,Z6956,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R (R Z7151 u71 71) u128 128),(R u65 Z63 65)⟩,⟨(R u91 Z970 91),(R Z4360 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1733 u38 38),Z5187,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2674 116),Z6473,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z318,Z3721,Z7353,Z318⟩,⟨(R u119 Z1183 119),Z4566,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1901 101),Z5875,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u119 Z2849 119),Z6714,(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨Z567,(R Z3996 u8 8),Z7689,Z567⟩,⟨(R u91 Z1379 91),(R (R Z4761 u8 8) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2150 110),Z6061,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6843,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z742,(R Z4162 u112 112),Z742,Z742⟩,⟨Z1528,(R (R Z4886 u8 8) u112 112),Z1528,Z1528⟩,⟨Z2389,Z6222,Z2389,Z2389⟩,⟨Z3281,Z6993,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,Z7212,(R u1 Z101 1)⟩,⟨Z1018,Z4424,Z1018,Z1018⟩,⟨Z1791,(R Z5421 u22 22),Z1791,Z1791⟩,⟨(R u116 Z2691 116),Z6500,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z402 u71 71),Z3789,Z7503,(R Z402 u71 71)⟩,⟨Z1235,(R Z4624 u112 112),Z1235,Z1235⟩,⟨(R u37 Z1960 37),Z5966,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2888 119),(R Z6738 u71 71),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4028 u8 8),Z7738,(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1398 27),(R Z4787 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2201 108),Z6090,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3111 57),(R Z6889 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z815 80),Z4214,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1547,(R Z4956 u22 22),Z1547,Z1547⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6252,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3337,(R Z7041 u71 71),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z173,Z3614,Z7249,Z173⟩,⟨(R u21 Z1053 21),Z4476,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1849 108),(R Z5503 u22 22),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2732 101),Z6540,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z469,Z3854,Z7531,Z469⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4670 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5994,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2928 57),Z6765,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z665,(R Z4064 u22 22),(R Z7816 u128 128),Z665⟩,⟨Z1446,(R Z4816 u8 8),Z1446,Z1446⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6124 u71 71),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R Z3182 u46 46),(R Z6916 u128 128),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R Z878 u85 85),Z4268,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z5079,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),Z6354,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3385,(R Z7083 u71 71),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R Z7127 u71 71) u128 128),(R u65 Z24 65)⟩,⟨Z932,(R Z4326 u22 22),Z932,Z932⟩,⟨(R u80 Z1649 80),Z5139,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2587,Z6452,Z2587,Z2587⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3670,Z7333,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1144 u85 85),Z4532,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5734 u112 112),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2800,(R Z6600 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z520 27),(R Z3976 u8 8),(R Z7651 u128 128),(R u27 Z520 27)⟩,⟨Z1355,Z4728,Z1355,Z1355⟩,⟨Z2112,Z6040,Z2112,Z2112⟩,⟨(R u57 Z2956 57),Z6821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u80 Z710 80) 110),Z4128,(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨Z1506,(R Z4858 u8 8),Z1506,Z1506⟩,⟨(R u110 Z2372 110),Z6178,(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨Z3269,Z6973,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,Z7174,(R u65 Z67 65)⟩,⟨Z985,(R Z4368 u22 22),Z985,Z985⟩,⟨Z1752,(R Z5315 u22 22),Z1752,Z1752⟩,⟨(R u116 Z2679 116),Z6484,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3760,(R Z7361 u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨Z1208,Z4580,Z1208,Z1208⟩,⟨(R u101 Z1932 101),Z5915,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u119 Z2854 119),Z6720,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4004 u8 8),Z7697,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),(R Z4766 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),Z6065,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6851,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4176,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1535,(R Z4898 u8 8),Z1535,Z1535⟩,⟨Z2404,(R Z6230 u128 128),Z2404,Z2404⟩,⟨Z3288,Z7001,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7229,(R u65 Z117 65)⟩,⟨(R u116 Z1025 116),Z4436,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,(R Z5437 u22 22),Z1814,Z1814⟩,⟨(R u116 Z2695 116),Z6504,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3811,(R Z7511 u128 128),(R u1 Z424 1)⟩,⟨Z1240,Z4646,Z1240,Z1240⟩,⟨(R u37 Z1973 37),Z5976,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u116 Z2897 116),(R Z6745 u71 71),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z621,(R Z4036 u8 8),(R Z7747 u128 128),Z621⟩,⟨(R u27 Z1402 27),(R (R Z4792 u8 8) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2214,(R Z6099 u128 128),Z2214,Z2214⟩,⟨(R u121 Z3136 121),(R Z6893 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),(R Z4226 u112 112),(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨Z1552,(R Z5038 u112 112),Z1552,Z1552⟩,⟨(R u57 Z2497 57),Z6256,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3351,(R Z7045 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z180,Z3620,Z7260,Z180⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4500,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1853 108),(R Z5568 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R Z6566 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3861,Z7541,Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4684,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2058 u112 112),Z6000,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2933 121),Z6770,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4078,Z670,Z670⟩,⟨(R u21 Z1455 21),(R Z4828 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6132 u71 71),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u110 Z3194 110),Z6922,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z892,(R Z4286 u112 112),Z892,Z892⟩,⟨(R u91 Z1592 91),(R Z5092 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u52 52),Z6362,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3401,(R Z7087 u71 71),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7134 u71 71),(R u65 Z28 65)⟩,⟨Z936,(R (R Z4342 u22 22) u112 112),Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5146,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2618 u52 52),Z6456,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z287,Z3694,Z7340,Z287⟩,⟨Z1148,Z4542,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z5748,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z6618,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z548 91),(R Z3982 u8 8),(R Z7659 u128 128),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),(R Z4747 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6048,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z6829,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z714,Z4136,Z714,Z714⟩,⟨Z1513,(R Z4867 u8 8),Z1513,Z1513⟩,⟨(R (R u110 Z2378 110) u112 112),Z6194,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3273,(R Z6981 u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3539,Z7180,(R u65 Z71 65)⟩,⟨Z995,Z4382,Z995,Z995⟩,⟨Z1762,(R Z5333 u112 112),Z1762,Z1762⟩,⟨(R u116 Z2683 116),(R Z6492 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z391,Z3775,(R Z7369 u128 128),Z391⟩,⟨(R (R Z1224 u8 8) u22 22),Z4588,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5955,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u119 Z2858 119),Z6726,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4012 u8 8),Z7707,(R u80 Z596 80)⟩,⟨(R u91 Z1388 91),(R Z4776 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2161 110),Z6070,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6860,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z776 u71 71),Z4188,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1539,Z4908,Z1539,Z1539⟩,⟨(R Z2430 u112 112),Z6238,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3322,Z7011,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3591,(R Z7237 u128 128),(R Z139 u71 71)⟩,⟨Z1029,Z4456,Z1029,Z1029⟩,⟨Z1819,(R Z5448 u22 22),Z1819,Z1819⟩,⟨(R u116 Z2699 116),Z6522,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3817,Z7517,(R u65 Z441 65)⟩,⟨Z1244,(R Z4654 u112 112),Z1244,Z1244⟩,⟨(R u101 Z1995 101),Z5984,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),Z6752,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z634,(R Z4044 u8 8),Z7771,Z634⟩,⟨(R u91 Z1422 91),(R (R Z4801 u8 8) u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),(R Z6104 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),Z6903,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4242,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u27 Z1559 27),Z5060,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6262,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3372,(R Z7054 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z188,Z3639,Z7269,Z188⟩,⟨Z1132,Z4508,Z1132,Z1132⟩,⟨Z1857,Z5605,Z1857,Z1857⟩,⟨(R Z2774 u38 38),Z6571,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z497,Z3868,(R Z7560 u128 128),Z497⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨(R Z2062 u112 112),Z6019,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u121 Z2941 121),(R Z6778 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,(R Z4096 u112 112),Z679,Z679⟩,⟨Z1470,(R Z4838 u8 8),Z1470,Z1470⟩,⟨(R u37 Z2291 37),(R Z6137 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u110 Z3204 110),Z6929,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z4302,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1606,Z5115,Z1606,Z1606⟩,⟨Z2573,Z6366,Z2573,Z2573⟩,⟨Z3433,(R Z7107 u71 71),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R Z7115 u71 71),(R u1 Z17 1)⟩,⟨Z921,Z4312,Z921,Z921⟩,⟨(R Z1629 u16 16),Z5123,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2580 116),(R Z6397 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z193,Z3651,Z7309,Z193⟩,⟨Z1137,Z4518,Z1137,Z1137⟩,⟨(R u108 Z1862 108),Z5648,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2781,Z6589,Z2781,Z2781⟩⟩,⟨⟨Z508,(R Z3895 u8 8),Z7638,Z508⟩,⟨Z1344,Z4714,Z1344,Z1344⟩,⟨(R u57 Z2076 57),(R Z6028 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2948 57),Z6798,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u110 (R u80 Z701 80) 110),Z4112,(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1496,(R Z4846 u8 8),Z1496,Z1496⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6150 u71 71),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3253,Z6950,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R (R Z7144 u71 71) u128 128),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R Z4354 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5174 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z6462,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z297,Z3716,Z7348,Z297⟩,⟨(R u21 Z1162 21),Z4552,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1897 101),(R Z5849 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u119 Z2840 119),Z6678,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3991 u8 8) u22 22),(R Z7681 u128 128),(R u91 Z558 91)⟩,⟨(R u27 Z1376 27),(R Z4757 u8 8),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2145 108),Z6057,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),(R Z6838 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,⟨(R Z1525 u22 22),(R Z4882 u8 8),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2383,Z6203,Z2383,Z2383⟩,⟨Z3278,Z6989,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,Z7205,(R u1 Z92 1)⟩,⟨(R Z1011 u52 52),Z4412,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1787,(R Z5402 u112 112),Z1787,Z1787⟩,⟨(R u116 Z2688 116),Z6497,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u80 Z397 80),Z3784,(R Z7396 u128 128),(R u80 Z397 80)⟩,⟨Z1230,Z4616,Z1230,Z1230⟩,⟨(R u101 Z1941 101),Z5961,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2879,(R Z6734 u71 71),Z2879,Z2879⟩⟩,⟨⟨Z605,(R (R Z4022 u8 8) u112 112),(R Z7731 u128 128),Z605⟩,⟨(R u27 Z1395 27),(R Z4783 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2193 u44 44),Z6083,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u116 Z3093 116),(R Z6884 u71 71),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z809 80),Z4206,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1544,Z4917,Z1544,Z1544⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6248,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3331,(R Z7035 u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3602,Z7245,(R (R Z163 u2 2) u8 8)⟩,⟨(R u116 Z1034 116),Z4468,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1845,(R (R Z5490 u22 22) u112 112),Z1845,Z1845⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6534,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z462,Z3833,Z7526,Z462⟩,⟨Z1252,(R Z4664 u112 112),Z1252,Z1252⟩,⟨Z2028,Z5990,Z2028,Z2028⟩,⟨(R u57 Z2924 57),Z6759,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4052,(R Z7795 u128 128),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),(R (R Z4811 u8 8) u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),(R Z6114 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3167,Z6909,Z3167,Z3167⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4260,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1570 27),Z5072,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,(R Z6289 u128 128),Z2558,Z2558⟩,⟨Z3380,(R Z7060 u71 71),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R Z7120 u71 71),(R u65 Z21 65)⟩,⟨Z927,(R Z4320 u22 22),Z927,Z927⟩,⟨Z1643,(R Z5131 u112 112),Z1643,Z1643⟩,⟨Z2584,Z6449,Z2584,Z2584⟩⟩,⟨⟨(R (R (R (R Z268 u2 2) u5 5) u8 8) u22 22),Z3665,Z7317,(R (R (R (R Z268 u2 2) u5 5) u8 8) u22 22)⟩,⟨Z1141,(R Z4526 u112 112),Z1141,Z1141⟩,⟨(R u37 Z1879 37),(R Z5718 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R Z6597 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z512,Z3927,Z7644,Z512⟩,⟨Z1352,Z4722,Z1352,Z1352⟩,⟨(R u121 Z2096 121),(R Z6032 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),Z6818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4120,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1501,(R (R Z4852 u8 8) u112 112),Z1501,Z1501⟩,⟨(R u101 Z2317 101),(R (R Z6166 u71 71) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3266,(R Z6958 u128 128),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R Z7164 u71 71),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R Z4362 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u2 2) u38 38),Z5188,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u116 Z2675 116),Z6474,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z320,Z3722,Z7354,Z320⟩,⟨(R (R Z1195 u71 71) u85 85),Z4574,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1902 101),(R Z5882 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u119 Z2850 119),Z6715,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z579,(R Z3998 u8 8),Z7692,Z579⟩,⟨(R u91 Z1380 91),(R Z4762 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6062,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6845,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z744,(R Z4164 u112 112),Z744,Z744⟩,⟨Z1530,(R (R Z4887 u8 8) u112 112),Z1530,Z1530⟩,⟨Z2392,Z6223,Z2392,Z2392⟩,⟨Z3282,Z6996,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R Z7214 u128 128),(R u1 Z104 1)⟩,⟨(R u116 Z1019 116),Z4426,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1799,(R Z5425 u22 22),Z1799,Z1799⟩,⟨(R u116 Z2692 116),Z6501,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z406,Z3791,Z7504,Z406⟩,⟨Z1236,Z4634,Z1236,Z1236⟩,⟨(R u37 Z1962 37),Z5968,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2889 119),(R Z6739 u71 71),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4030 u8 8),(R Z7740 u128 128),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1399 27),(R Z4789 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2203 108),Z6091,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3112 57),(R Z6890 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z817 80),Z4216,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1549,(R Z4962 u22 22),Z1549,Z1549⟩,⟨Z2488,Z6253,Z2488,Z2488⟩,⟨Z3339,(R Z7042 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z7252,Z174⟩,⟨(R u21 Z1057 21),(R Z4486 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u116 Z1850 116),(R Z5504 u22 22),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u101 Z2734 101),Z6550,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z3858,Z7534,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4672 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5996,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2929 57),Z6767,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,Z4066,(R Z7847 u128 128),Z666⟩,⟨Z1447,(R Z4817 u8 8),Z1447,Z1447⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6125 u71 71),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3184 u46 46),Z6918,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z883,Z4270,Z883,Z883⟩,⟨(R u91 Z1586 91),(R Z5089 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z6356,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3386,(R Z7084 u71 71),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7128 u71 71),(R u65 Z25 65)⟩,⟨Z933,(R Z4328 u22 22),Z933,Z933⟩,⟨(R Z1654 u128 128),Z5142,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2592,Z6453,Z2592,Z2592⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3689,Z7334,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R Z1145 u85 85),Z4536,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5735 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2801,Z6610,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z522 27),(R Z3978 u8 8),Z7652,(R u27 Z522 27)⟩,⟨Z1356,Z4732,Z1356,Z1356⟩,⟨Z2117,Z6045,Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z6824,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4130 u22 22),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1507,(R Z4859 u8 8),Z1507,Z1507⟩,⟨(R u110 Z2374 110),Z6186,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3270,Z6974,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,Z7176,(R u65 Z68 65)⟩,⟨Z989,Z4376,Z989,Z989⟩,⟨Z1759,(R Z5316 u22 22),Z1759,Z1759⟩,⟨(R u116 Z2680 116),(R Z6489 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3762,Z7362,(R (R Z324 u5 5) u8 8)⟩,⟨Z1210,Z4582,Z1210,Z1210⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5918,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u119 Z2855 119),Z6721,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4006 u8 8),Z7700,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),(R (R Z4769 u8 8) u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),Z6066,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6853,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4178,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1536,(R Z4900 u8 8),Z1536,Z1536⟩,⟨Z2406,(R Z6231 u128 128),Z2406,Z2406⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,Z7230,(R u65 Z118 65)⟩,⟨Z1026,(R Z4442 u112 112),Z1026,Z1026⟩,⟨Z1815,(R Z5439 u22 22),Z1815,Z1815⟩,⟨(R u116 Z2696 116),Z6513,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z429,Z3813,Z7512,Z429⟩,⟨Z1241,Z4648,Z1241,Z1241⟩,⟨(R u101 Z1985 101),Z5981,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u116 Z2898 116),(R (R Z6747 u71 71) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z622,(R Z4038 u8 8),Z7760,Z622⟩,⟨(R u27 Z1403 27),(R Z4795 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,(R Z6100 u128 128),Z2222,Z2222⟩,⟨(R u121 Z3137 121),(R Z6896 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4228 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1553,Z5052,Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6257,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3352,(R Z7048 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z184,Z3632,Z7262,Z184⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4502,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u116 Z1854 116),Z5592,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,(R Z6568 u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z480 u2 2),Z3862,Z7543,(R Z480 u2 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4688,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2059 u112 112),Z6010,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z2934 121),Z6771,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u21 Z1456 21),(R Z4829 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2276,(R Z6133 u71 71),Z2276,Z2276⟩,⟨(R u110 Z3201 110),Z6923,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z898,(R Z4288 u112 112),Z898,Z898⟩,⟨(R u91 Z1596 91),(R Z5098 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z6363,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3413,(R Z7090 u71 71),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R (R Z7136 u71 71) u128 128),(R u65 Z29 65)⟩,⟨(R u27 Z938 27),(R (R Z4344 u22 22) u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5147,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2619 u52 52) u55 55),Z6457,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨Z289,Z3696,(R Z7342 u128 128),Z289⟩,⟨(R u21 Z1151 21),Z4544,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1893 101),Z5749,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2805,Z6619,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z550 91),(R Z3984 u8 8),Z7662,(R u91 Z550 91)⟩,⟨(R u27 Z1365 27),(R Z4752 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6053,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),Z6830,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u110 Z715 110),Z4140,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1519,(R Z4872 u8 8),Z1519,Z1519⟩,⟨(R (R u110 Z2379 110) u112 112),Z6197,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3274,Z6982,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7185,Z88⟩,⟨Z1000,(R Z4394 u112 112),Z1000,Z1000⟩,⟨Z1763,Z5348,Z1763,Z1763⟩,⟨(R u116 Z2684 116),Z6493,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z392,Z3776,Z7372,Z392⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4594 u112 112),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1937 101),Z5956,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2859,Z6728,Z2859,Z2859⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4014 u8 8),Z7709,(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1389 91),(R (R Z4777 u8 8) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2162 110),Z6071,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R Z3074 u52 52),(R Z6862 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z804 80),Z4192,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1540,Z4909,Z1540,Z1540⟩,⟨(R Z2431 u112 112),Z6239,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7238,Z141⟩,⟨(R u116 Z1030 116),Z4458,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,(R Z5450 u22 22),Z1822,Z1822⟩,⟨Z2700,(R Z6529 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3823,Z7519,(R u65 Z443 65)⟩,⟨Z1245,(R Z4656 u112 112),Z1245,Z1245⟩,⟨(R u119 (R u101 Z1996 101) 119),Z5985,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u57 Z2916 57),Z6753,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z637,(R Z4046 u8 8),Z7773,Z637⟩,⟨(R u91 Z1423 91),(R (R Z4803 u8 8) u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),(R Z6105 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3149 121),Z6905,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z830,Z4244,Z830,Z830⟩,⟨(R u27 Z1560 27),Z5062,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6264,Z2537,Z2537⟩,⟨Z3373,(R Z7056 u71 71),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z189,Z3641,(R Z7271 u128 128),Z189⟩,⟨Z1133,Z4510,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5610 u112 112),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6572,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z501,Z3874,(R Z7565 u128 128),Z501⟩,⟨Z1319,Z4706,Z1319,Z1319⟩,⟨(R Z2063 u112 112),Z6020,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u121 Z2943 121),Z6794,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z688,Z4100,Z688,Z688⟩,⟨Z1476,(R Z4839 u8 8),Z1476,Z1476⟩,⟨(R u37 Z2294 37),(R Z6138 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3206 u128 128),(R Z6931 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z909 u2 2) u22 22),Z4304,(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1610,Z5116,Z1610,Z1610⟩,⟨Z2574,Z6368,Z2574,Z2574⟩,⟨Z3434,(R Z7108 u71 71),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43558 ok43558)
