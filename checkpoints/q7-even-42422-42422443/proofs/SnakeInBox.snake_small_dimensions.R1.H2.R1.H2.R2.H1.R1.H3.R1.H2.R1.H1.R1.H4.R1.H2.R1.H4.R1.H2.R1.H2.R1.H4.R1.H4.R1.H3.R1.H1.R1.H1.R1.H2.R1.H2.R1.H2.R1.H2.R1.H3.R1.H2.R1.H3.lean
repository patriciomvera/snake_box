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
private def s16107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 84670381948954) (lf 57349) (lf 57349)) (node (lf 12752117902) (lf 7248330800) (lf 12752117902) (lf 12752117902)) (lf 1843297) (lf 3416479)) (node (node (lf 11342651529) (lf 122054918258696) (lf 11342651529) (lf 11342651529)) (lf 11584834534455804051482) (lf 2056371) (lf 878307491728326696)) (node (node (lf 1253401) (lf 999877188910628878) (lf 1253401) (lf 1253401)) (lf 35738222010417) (lf 2072801) (lf 1035937878545055816)) (node (node (lf 29140078370853) (lf 84669778198554) (lf 29140078370853) (lf 29140078370853)) (lf 1513262256791076936) (lf 3227973) (lf 1144009973333737518))) (node (node (node (lf 1597575) (lf 655411) (lf 1597575) (lf 1597575)) (node (lf 1532083) (lf 7248412742) (lf 1532083) (lf 1532083)) (lf 15369789637) (lf 878296495538143256)) (node (node (lf 1171471) (lf 6051225687487578062860) (lf 1171471) (lf 1171471)) (lf 68723570860077) (lf 16980549813) (lf 1008913530458210348)) (node (node (lf 102815008792731) (lf 9932685332) (lf 102815008792731) (lf 102815008792731)) (lf 125908377247941) (lf 3260685) (lf 1135030264486920288)) (node (node (lf 8412526040113556504708) (lf 846766894597242916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1098995421161226388) (lf 3244369) (lf 1135024764311535702))) (node (node (node (lf 4630814725) (lf 135802840268868) (lf 4630814725) (lf 4630814725)) (lf 9002839869819446395028) (lf 1892521) (lf 107214061928494)) (node (node (lf 10403111059) (lf 882782498147827724) (lf 10403111059) (lf 10403111059)) (lf 139101174472885) (lf 2056315) (lf 878307492533633076)) (node (node (lf 2080595983) (lf 999880488385232916) (lf 2080595983) (lf 2080595983)) (lf 1646789) (lf 3162395) (lf 7084387477402337886232)) (node (node (lf 10920724719606218145828) (lf 655408) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 123159665246360) (lf 3318163) (lf 7084360466799689891884))) (node (node (node (lf 4764852231) (lf 6051198663690790535176) (lf 4764852231) (lf 4764852231)) (lf 9076653869361316282518) (lf 69826438291503) (lf 878300893987373086)) (node (node (lf 117108257235077) (lf 738668409583337486) (lf 117108257235077) (lf 117108257235077)) (lf 8523341883) (lf 14020088513050675347516) (lf 107214866939962)) (node (node (lf 999903581552459926) (lf 84667093352474) (lf 999903581552459926) (lf 999903581552459926)) (lf 1794243) (lf 3424565) (lf 1144006674798854184)) (node (node (lf 59926672416781) (lf 884806) (lf 59926672416781) (lf 59926672416781)) (lf 191323345518676) (lf 3309935) (lf 1112496869495832588)))) (node (node (node (node (lf 155655) (lf 98417297113124) (lf 155655) (lf 155655)) (node (lf 35737416622125) (lf 7382859824) (lf 35737416622125) (lf 35737416622125)) (lf 794705) (lf 3383707)) (node (node (lf 122891) (lf 7231970428395444469768) (lf 122891) (lf 122891)) (lf 105016045559963) (lf 2007157) (lf 1008913530189774888)) (node (node (lf 10330428896601853558792) (lf 78072708431886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115624304824) (lf 3162371) (lf 1008922877850550356)) (node (node (lf 88255274378863047984037892) (lf 11006427172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 184724396580936) (lf 3162439) (lf 102265051349050))) (node (node (node (lf 1597587) (lf 14899634270) (lf 1597587) (lf 1597587)) (node (lf 33538661720085) (lf 7382859846) (lf 33538661720085) (lf 33538661720085)) (lf 15369543845) (lf 878307490654584856)) (node (node (lf 10671480967) (lf 90169349013516) (lf 10671480967) (lf 10671480967)) (lf 68723570810925) (lf 1135041811574325428) (lf 1135014320024813612)) (node (node (lf 8043618171440365453450) (lf 882786895388868628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8412670172895966150788) (lf 3211535) (lf 1135032463510175844)) (node (node (lf 6912548903) (lf 90165322760228) (lf 6912548903) (lf 6912548903)) (lf 14967038103) (lf 3375445) (lf 1135030261869674592))) (node (node (node (lf 13221568645) (lf 16576774224) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123072213014) (lf 126459139653800) (lf 109961632899144)) (node (node (lf 29138736029715) (lf 76973196492812) (lf 29138736029715) (lf 29138736029715)) (lf 139100905906333) (lf 8389615675) (lf 1026927929504596020)) (node (node (lf 6375596055) (lf 738675005982015514) (lf 6375596055) (lf 6375596055)) (lf 745551) (lf 3277089) (lf 954849992890810398)) (node (node (lf 11342766245) (lf 12617039932) (lf 11342766245) (lf 11342766245)) (lf 745555) (lf 3539301) (lf 9298023798844391161900))) (node (node (node (lf 11208351879) (lf 6051225685288554807304) (lf 11208351879) (lf 11208351879)) (lf 8120639541) (lf 13503516619794991923246) (lf 954870333990141982)) (node (node (lf 7822122132367603810436) (lf 107761669537806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953575599) (lf 2089087) (lf 954870336271843392)) (node (node (lf 6509813785) (lf 7231970438291049119770) (lf 6509813785) (lf 6509813785)) (lf 13758931085) (lf 3424567) (lf 954857689472204844)) (node (node (lf 59927477723149) (lf 901200) (lf 59927477723149) (lf 59927477723149)) (lf 69825498701855) (lf 3473779) (lf 12013649934)))) (node (node (node (node (lf 548883) (lf 90167201652772) (lf 548883) (lf 548883)) (node (lf 1369129474381430828) (lf 999906875724578884) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1876069) (lf 107213926793227)) (node (node (lf 1269899) (lf 74774173237256) (lf 1269899) (lf 1269899)) (lf 1126003273486450842) (lf 8121131061) (lf 1135014319756378152)) (node (node (lf 10268876937) (lf 693635711844433940) (lf 10268876937) (lf 10268876937)) (lf 1614019) (lf 3547567) (lf 1144030866671910996)) (node (node (lf 99517413531813) (lf 11006754852) (lf 99517413531813) (lf 99517413531813)) (lf 14430134419) (lf 3162443) (lf 1008916278163537992))) (node (node (node (lf 1409359877) (lf 2023532) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447589) (lf 122053173543006) (lf 103916265447589) (lf 103916265447589)) (lf 61029808136231) (lf 1026927927625547800)) (node (node (lf 9530605704) (lf 9395814412) (lf 9530605704) (lf 9530605704)) (lf 106115557187757) (lf 974951) (lf 900827139535339566)) (node (node (lf 103914386186381) (lf 7231970434992514236436) (lf 103914386186381) (lf 103914386186381)) (lf 98530627489893313900199942) (lf 3326223) (lf 1144040762276560998)) (node (node (lf 11745435815) (lf 999889283538616356) (lf 11745435815) (lf 11745435815)) (lf 14430150809) (lf 3539287) (lf 1135032460892930148))) (node (node (node (lf 11074183301) (lf 135804585099358) (lf 11074183301) (lf 11074183301)) (lf 1515671) (lf 8255299691) (lf 125357413072996)) (node (node (lf 10182981059645284720658) (lf 6051198666989325418510) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9298023808193998979228) (lf 16980598971) (lf 1144021519816441908)) (node (node (lf 87421577519247) (lf 103364428267546) (lf 87421577519247) (lf 87421577519247)) (lf 12175328519692063621130) (lf 3375401) (lf 1134993977985957918)) (node (node (lf 11342749833) (lf 12617367612) (lf 11342749833) (lf 11342749833)) (lf 14967070875) (lf 3178861) (lf 135804584968243))) (node (node (node (lf 9740205152082650513412) (lf 693629116787933192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8120639529) (lf 111830139851395718072385586) (lf 1035935127282958366)) (node (node (lf 1237015) (lf 9530359822) (lf 1237015) (lf 1237015)) (lf 12819325087) (lf 14093884496544902398014) (lf 1035935129564659776)) (node (node (lf 158336117375006) (lf 882790196742488090) (lf 158336117375006) (lf 158336117375006)) (lf 5436465167) (lf 3195197) (lf 1135001674567352364)) (node (node (lf 11611177100) (lf 103361475477552) (lf 11611177100) (lf 11611177100)) (lf 105784551419033653416149022) (lf 3424633) (lf 12013699092)))) (node (node (node (node (lf 1204357) (lf 12617932860) (lf 1204357) (lf 1204357)) (node (lf 483379) (lf 999906876664299588) (lf 483379) (lf 483379)) (lf 64328745918501) (lf 123158389325835)) (node (node (lf 147337511018506) (lf 78074720927756) (lf 147337511018506) (lf 147337511018506)) (lf 35738222026797) (lf 7852564565) (lf 878307491996762156)) (node (node (lf 1269787) (lf 738671709997269012) (lf 1269787) (lf 1269787)) (lf 55531042054213) (lf 3326217) (lf 1144031966183538774)) (node (node (lf 6641602578041397330052) (lf 999889283538354212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7852433477) (lf 3293515) (lf 1026937273742819412))) (node (node (node (lf 2483134469) (lf 135802840023108) (lf 2483134469) (lf 2483134469)) (lf 134702859460757) (lf 13208400242012120989734) (lf 1144021517937393688)) (node (node (lf 1147016) (lf 9396142092) (lf 1147016) (lf 1147016)) (lf 103916399599773) (lf 2023639) (lf 1035935128356700206)) (node (node (lf 103364630364308) (lf 81369229738004) (lf 103364630364308) (lf 103364630364308)) (lf 40136939708425) (lf 3326229) (lf 864776900563173400)) (node (node (lf 8486285992611741450374) (lf 90167336337444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295834777) (lf 3277149) (lf 7895981169550786134046))) (node (node (node (lf 1006706695) (lf 630578722004631560) (lf 1006706695) (lf 1006706695)) (lf 1564839) (lf 1639378441399517228) (lf 139651064234110)) (node (node (lf 117108257235091) (lf 84671925010446) (lf 117108257235091) (lf 117108257235091)) (lf 4362592287) (lf 8389615725) (lf 963877535123947578)) (node (node (lf 122606218043535) (lf 10335649818) (lf 122606218043535) (lf 122606218043535)) (lf 1925325) (lf 3309873) (lf 954855490448949288)) (node (node (lf 33538393350181) (lf 13154222148) (lf 33538393350181) (lf 33538393350181)) (lf 8389402709) (lf 3309933) (lf 135798813409288))) (node (node (node (lf 13490004103) (lf 103363220307976) (lf 13490004103) (lf 13490004103)) (lf 12953526441) (lf 2007219) (lf 878296496611885096)) (node (node (lf 10671562903) (lf 882783597659455502) (lf 10671562903) (lf 10671562903)) (lf 17114325151) (lf 1148555360443547838) (lf 954873085252239432)) (node (node (lf 15235063971) (lf 999883785980477466) (lf 15235063971) (lf 15235063971)) (lf 7449862223) (lf 3522881) (lf 1008901984512376878)) (node (node (lf 61027123601455) (lf 107759387836464) (lf 61027123601455) (lf 61027123601455)) (lf 9371954918371161194654) (lf 3539321) (lf 135799618797588))))) (node (node (node (node (node (lf 90117) (lf 12013830180) (lf 90117) (lf 90117)) (node (lf 104465350049934) (lf 7382548528) (lf 104465350049934) (lf 104465350049934)) (lf 6510338129) (lf 3441021)) (node (node (lf 13490135177) (lf 9127690248) (lf 13490135177) (lf 13490135177)) (lf 11585104751533025091634) (lf 1859795) (lf 900827139132686376)) (node (node (lf 1677910025) (lf 78072573902862) (lf 1677910025) (lf 1677910025)) (lf 4362575921) (lf 2072769) (lf 109964249989192)) (node (node (lf 55528357437477) (lf 11006246948) (lf 55528357437477) (lf 55528357437477)) (lf 1513262256791076936) (lf 3260741) (lf 954865386053599290))) (node (node (node (lf 1335435) (lf 1466448) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7382630470) (lf 1466531) (lf 1466531)) (lf 15369789605) (lf 878297595049787416)) (node (node (lf 9961593097067773902854) (lf 84671790792716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 35738221977645) (lf 16443547861) (lf 1026927928967725100)) (node (node (lf 6862900449933387776138) (lf 9932767252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 7822338331541218279556) (lf 3293453) (lf 1144037463741677664)) (node (node (lf 8412526040113757855876) (lf 882795692287361060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1761367) (lf 3260753) (lf 1026943870812586080))) (node (node (node (lf 9463472261) (lf 16576544838) (lf 9463472261) (lf 9463472261)) (lf 9002857884217955877012) (lf 1876169) (lf 107214464581684)) (node (node (lf 14161240211) (lf 8191237151226128269324) (lf 14161240211) (lf 14161240211)) (lf 106115557073053) (lf 8523849851) (lf 900827139937992756)) (node (node (lf 4228112411) (lf 81371243315220) (lf 4228112411) (lf 4228112411)) (lf 13490495625) (lf 3195163) (lf 774706007795662878)) (node (node (lf 10920724715757726105608) (lf 884784) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 123159531028632) (lf 3375461) (lf 9297969755648862617644))) (node (node (node (lf 9597689991) (lf 81372987424776) (lf 9597689991) (lf 9597689991)) (lf 4362543157) (lf 61029808201775) (lf 878304192522305566)) (node (node (lf 117110136316053) (lf 738668411462385678) (lf 117110136316053) (lf 117110136316053)) (lf 8523341871) (lf 16980598973) (lf 1135014320964337722)) (node (node (lf 999903581552459918) (lf 999883785980215322) (lf 999903581552459918) (lf 999903581552459918)) (lf 1925315) (lf 3473717) (lf 783720903631814700)) (node (node (lf 33538124849165) (lf 901190) (lf 33538124849165) (lf 33538124849165)) (lf 1826911) (lf 3482023) (lf 738668407637180430)))) (node (node (node (node (lf 286727) (lf 135800692457508) (lf 286727) (lf 286727)) (node (lf 35737416622121) (lf 882808885755805756) (lf 35737416622121) (lf 35737416622121)) (lf 1843423) (lf 3441023)) (node (node (lf 221195) (lf 8191201120230085984264) (lf 221195) (lf 221195)) (lf 138001394393243) (lf 8389599349) (lf 1026927928699289640)) (node (node (lf 84122774184073) (lf 84672327663636) (lf 84122774184073) (lf 84122774184073)) (lf 1597507) (lf 3227907) (lf 1026937276360065108)) (node (node (lf 88255274414894044026257412) (lf 11006509092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5839167571) (lf 3227975) (lf 1135009371148746810))) (node (node (node (lf 1597603) (lf 884787) (lf 1597603) (lf 1597603)) (node (lf 93091568025198314593337380) (lf 122053039210576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1099004218327990436) (lf 900827138058944536)) (node (node (lf 11745353871) (lf 9395634188) (lf 11745353871) (lf 11745353871)) (lf 11658900736126696767532) (lf 2023543) (lf 1144021519279570988)) (node (node (lf 8043618172539877081226) (lf 999880487445331988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 56630151028807) (lf 3244303) (lf 1144039662764933220)) (node (node (lf 6912598055) (lf 999889283538534436) (lf 6912598055) (lf 6912598055)) (lf 1108007568553951382) (lf 3359063) (lf 1144037461124431968))) (node (node (node (lf 10000375941) (lf 12013387856) (lf 10000375941) (lf 10000375941)) (lf 1515699) (lf 7449976939) (lf 109964250284104)) (node (node (lf 46732801155093) (lf 76973062357004) (lf 46732801155093) (lf 46732801155093)) (lf 9298023808194401697964) (lf 8523833435) (lf 1035935128759353396)) (node (node (lf 4228112399) (lf 738675006653104154) (lf 4228112399) (lf 4228112399)) (lf 876623) (lf 3326241) (lf 1008893188419354654)) (node (node (lf 11342766217) (lf 12617121852) (lf 11342766217) (lf 11342766217)) (lf 1007707) (lf 3359079) (lf 9371909854331165917228))) (node (node (node (lf 1122313) (lf 84671522357256) (lf 1122313) (lf 1122313)) (lf 4362543145) (lf 13503584176538449985582) (lf 963877533244899358)) (node (node (lf 7822230220957885309074) (lf 9530032142) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575583) (lf 69827243663455) (lf 963877535526600768)) (node (node (lf 6510092319) (lf 882790194058133530) (lf 6510092319) (lf 6510092319)) (lf 5436465223) (lf 3522871) (lf 1008900885000749100)) (node (node (lf 103915460010125) (lf 901228) (lf 103915460010125) (lf 103915460010125)) (lf 69825364451415) (lf 3252619) (lf 16577052686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 90167940317220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430824) (lf 107759522070596) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 59930162520101) (lf 107214866432011)) (node (node (lf 1155085) (lf 999873891315466248) (lf 1155085) (lf 1155085)) (lf 1126004372998078618) (lf 8389566565) (lf 1144021519011135528)) (node (node (lf 12416393365) (lf 90169885884436) (lf 12416393365) (lf 12416393365)) (lf 1728707) (lf 3383707) (lf 1008923977362178134)) (node (node (lf 125906229469349) (lf 882795691481890852) (lf 125906229469349) (lf 125906229469349)) (lf 8043744303020015894674) (lf 3195211) (lf 109961632743496))) (node (node (node (lf 2483101701) (lf 135802839924784) (lf 2483101701) (lf 2483101701)) (lf 103916265447573) (lf 13208400242012121219142) (lf 1035935126880305176)) (node (node (lf 9530605704) (lf 9395896332) (lf 9530605704) (lf 9530605704)) (lf 106115557187741) (lf 974935) (lf 954870335063883822)) (node (node (lf 103914386137229) (lf 8191237155624174780436) (lf 103914386137229) (lf 103914386137229)) (lf 98531217785703672605851654) (lf 3195157) (lf 138551552344184)) (node (node (lf 11342766215) (lf 90167201890340) (lf 11342766215) (lf 11342766215)) (lf 15101255833) (lf 3178845) (lf 1144039660147687524))) (node (node (node (lf 13221666949) (lf 16576790636) (lf 13221666949) (lf 13221666949)) (lf 1564851) (lf 68726792429613) (lf 126456924700774)) (node (node (lf 10182981059645083369476) (lf 81373390077966) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1564735) (lf 17114816699) (lf 878307492936286266)) (node (node (lf 122606218076311) (lf 107762474844186) (lf 122606218076311) (lf 122606218076311)) (lf 1695949) (lf 3457321) (lf 774711505353801768)) (node (node (lf 12416524425) (lf 13153910852) (lf 12416524425) (lf 12416524425)) (lf 14698569883) (lf 3195245) (lf 16576774195))) (node (node (node (lf 9740205152083657170950) (lf 90169080578056) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8120639513) (lf 2023669) (lf 107212987891742)) (node (node (lf 2080579607) (lf 882783596853985294) (lf 2080579607) (lf 2080579607)) (lf 17114325179) (lf 17114816735) (lf 107215269593152)) (node (node (lf 1297089473536049176) (lf 84667764621338) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 6375989319) (lf 3309885) (lf 1144008873822109740)) (node (node (lf 12617883788) (lf 107756837699632) (lf 12617883788) (lf 12617883788)) (lf 140202699579551) (lf 3449251) (lf 16577101844)))) (node (node (node (node (lf 1335429) (lf 16577429564) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 999906876798517316) (lf 417827) (lf 417827)) (lf 59930162274341) (lf 125357412614155)) (node (node (lf 11611119757) (lf 7231763265011608305676) (lf 11611119757) (lf 11611119757)) (lf 68723839311931) (lf 7852564533) (lf 900827139401121836)) (node (node (lf 10404368998033136959498) (lf 9932505108) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 11953868501719538221060) (lf 3178765) (lf 1026943873429831776)) (node (node (lf 8412526040113757855906) (lf 90167201628196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5704818709) (lf 3342667) (lf 116558702510164))) (node (node (node (lf 4630618117) (lf 1112511166905303108) (lf 4630618117) (lf 4630618117)) (lf 6936804533563976614036) (lf 135255434215590) (lf 107213659275304)) (node (node (lf 1204243) (lf 76970511958028) (lf 1204243) (lf 1204243)) (lf 139100906021021) (lf 206716307161204) (lf 107214061633582)) (node (node (lf 103364630315148) (lf 81371108786196) (lf 103364630315148) (lf 103364630315148)) (lf 44535120453641) (lf 3375385) (lf 6346436649659320827928)) (node (node (lf 1384489) (lf 12616958000) (lf 1384489) (lf 1384489)) (lf 15101141145) (lf 3293533) (lf 9371720695450234617886))) (node (node (node (lf 4764803079) (lf 6051171642093026263048) (lf 4764803079) (lf 4764803079)) (lf 1564823) (lf 1639378441399468076) (lf 878294296917508126)) (node (node (lf 99516339658901) (lf 90169483231246) (lf 99516339658901) (lf 99516339658901)) (lf 8523358271) (lf 8389566573) (lf 1008913531397734458)) (node (node (lf 122608365592719) (lf 10335666202) (lf 122608365592719) (lf 122608365592719)) (lf 1679499) (lf 3326257) (lf 1008898685977493544)) (node (node (lf 26941055082509) (lf 13154238532) (lf 26941055082509) (lf 26941055082509)) (lf 191321466421332) (lf 3342701) (lf 135798813491208))) (node (node (node (lf 10268778629) (lf 107761266884616) (lf 10268778629) (lf 10268778629)) (lf 12953526425) (lf 2056439) (lf 878297596123529256)) (node (node (lf 14429659287) (lf 8191237152325639897102) (lf 14429659287) (lf 14429659287)) (lf 9371810785588751483038) (lf 2089213) (lf 963880284506996808)) (node (node (lf 15235080355) (lf 84669643751450) (lf 15235080355) (lf 15235080355)) (lf 6375989263) (lf 3547567) (lf 1026916383021891630)) (node (node (lf 61026184060943) (lf 107759522054192) (lf 61026184060943) (lf 61026184060943)) (lf 9371954918371161129118) (lf 3187075) (lf 806234503587856410))))) (node (node (node (node (node (lf 155653) (lf 16577232932) (lf 155653) (lf 155653)) (node (lf 104465350049934) (lf 7248412720) (lf 104465350049934) (lf 104465350049934)) (lf 794719) (lf 3539325)) (node (node (lf 7379454317793297612932) (lf 9127706632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 94905178124558541550665754) (lf 1859763) (lf 954870334661230632)) (node (node (lf 1677893641) (lf 78072708120590) (lf 1677893641) (lf 1677893641)) (lf 11806208975238779568176) (lf 1843393) (lf 1135017070347386952)) (node (node (lf 55528894308389) (lf 103365099356196) (lf 55528894308389) (lf 55528894308389)) (lf 184723389923400) (lf 3293509) (lf 1008908581582143546))) (node (node (node (lf 1597579) (lf 974928) (lf 1597579) (lf 1597579)) (node (lf 1466515) (lf 122053039210566) (lf 1466515) (lf 1466515)) (lf 16443547845) (lf 878300893584719896)) (node (node (lf 9961593105863866925062) (lf 8191048000041778364428) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 68723839311925) (lf 16443547829) (lf 1035935128222482476)) (node (node (lf 8043492070650799079562) (lf 9932996628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8412634141899923931268) (lf 3326221) (lf 1035953271707844708)) (node (node (lf 1368103) (lf 8191237164420267802660) (lf 1368103) (lf 1368103)) (lf 12618104422856248672278) (lf 3293521) (lf 1035951070067343456))) (node (node (node (lf 10000343173) (lf 16576774214) (lf 10000343173) (lf 10000343173)) (lf 516135) (lf 1876137) (lf 107214867234874)) (node (node (lf 7748434236364146507923) (lf 882782500161093644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996946589) (lf 8389615723) (lf 954870335466537012)) (node (node (lf 6375596059) (lf 90170288537626) (lf 6375596059) (lf 6375596059)) (lf 13490495625) (lf 3277083) (lf 783713207050420254)) (node (node (lf 10920724719606218145800) (lf 901168) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1794139) (lf 3391845) (lf 7084387488397454164012))) (node (node (node (lf 10134560903) (lf 6936642379230459625480) (lf 10134560903) (lf 10134560903)) (lf 3825639465) (lf 69826438094895) (lf 878307491057238046)) (node (node (lf 117110136348821) (lf 9529851918) (lf 117110136348821) (lf 117110136348821)) (lf 8523341855) (lf 16980549821) (lf 1144021520219095098)) (node (node (lf 999903581552427150) (lf 84669643489306) (lf 999903581552427150) (lf 999903581552427150)) (lf 1794187) (lf 3522869) (lf 810742501396086828)) (node (node (lf 59927477723173) (lf 14898937936) (lf 59927477723173) (lf 59927477723173)) (lf 69825498701911) (lf 3359091) (lf 806234502782550030)))) (node (node (node (node (lf 548871) (lf 98417297195044) (lf 548871) (lf 548871)) (node (lf 35737416605737) (lf 882808888440160316) (lf 35737416605737) (lf 35737416605737)) (lf 6913040483) (lf 3473791)) (node (node (lf 1155211) (lf 8191237149027105013768) (lf 1155211) (lf 1155211)) (lf 1126004373065261234) (lf 8121131109) (lf 1035935127954047016)) (node (node (lf 10268893321) (lf 693635709696950292) (lf 10268893321) (lf 10268893321)) (lf 565315) (lf 3326211) (lf 116561319755860)) (node (node (lf 99517413499043) (lf 122056797306916) (lf 99517413499043) (lf 99517413499043)) (lf 14430150867) (lf 3375433) (lf 1008911880117026880))) (node (node (node (lf 7158066364012550996100) (lf 1466476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 122053173428304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892455) (lf 963877532842246168)) (node (node (lf 7600842271574514024582) (lf 103363488743436) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11658900736126696718380) (lf 991351) (lf 878300895061114926)) (node (node (lf 86322065875085) (lf 81371108605972) (lf 86322065875085) (lf 86322065875085)) (lf 56630687899719) (lf 3260687) (lf 126456924405862)) (node (node (lf 6912532487) (lf 90167201808420) (lf 6912532487) (lf 6912532487)) (lf 15101255893) (lf 3408215) (lf 1035953269090599012))) (node (node (node (lf 11074117765) (lf 16576790608) (lf 11074117765) (lf 11074117765)) (lf 1564857) (lf 7315742819) (lf 116561320050772)) (node (node (lf 10182836929063844724740) (lf 999876090472939532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 9298023808194401697948) (lf 8523833403) (lf 107214464286772)) (node (node (lf 6375596047) (lf 738675008532152346) (lf 6375596047) (lf 6375596047)) (lf 647179) (lf 3195173) (lf 1026907586928869406)) (node (node (lf 101716168319113) (lf 122058407919676) (lf 101716168319113) (lf 101716168319113)) (lf 745499) (lf 3408231) (lf 7084387492795500675124))) (node (node (node (lf 9740061028098481635332) (lf 6936669400828223897608) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4362543129) (lf 1007715) (lf 1008913529518686238)) (node (node (lf 7822230220957683957892) (lf 9530114062) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114341567) (lf 14093884496544902529118) (lf 1008913531800387648)) (node (node (lf 6510092313) (lf 882790194729222170) (lf 6510092313) (lf 6510092313)) (lf 6376005711) (lf 3359035) (lf 1026915283510263852)) (node (node (lf 103365704188044) (lf 882808885621522480) (lf 103365704188044) (lf 103365704188044)) (lf 69825364451359) (lf 3375481) (lf 1112511163281424398)))) (node (node (node (node (lf 1106053) (lf 135800692768804) (lf 1106053) (lf 1106053)) (node (lf 1369129474381414440) (lf 999906875724660804) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 55531981545509) (lf 107215269134347)) (node (node (lf 147335430619140) (lf 999873891449683976) (lf 147335430619140) (lf 147335430619140)) (lf 1548349) (lf 8389566549) (lf 878297596391964716)) (node (node (lf 12416393353) (lf 738671705970737172) (lf 12416393353) (lf 12416393353)) (lf 1859779) (lf 3211529) (lf 1026938375871692886)) (node (node (lf 125906229502117) (lf 90164651491364) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 3244363) (lf 1135017067730141256))) (node (node (node (lf 4630585349) (lf 16576544816) (lf 4630585349) (lf 4630585349)) (lf 101716973625493) (lf 13208400242012121219110) (lf 107212585238552)) (node (node (lf 1163404) (lf 122055186694156) (lf 1163404) (lf 1163404)) (lf 103916399665325) (lf 2089207) (lf 1008913530592428078)) (node (node (lf 846763051944411276) (lf 882786898073387028) (lf 846763051944411276) (lf 846763051944411276)) (lf 1646665) (lf 3227925) (lf 139651063988344)) (node (node (lf 11745419427) (lf 90167336108068) (lf 11745419427) (lf 11745419427)) (lf 14430052505) (lf 3195229) (lf 138548935098488))) (node (node (node (lf 13221798021) (lf 76974940848136) (lf 13221798021) (lf 13221798021)) (lf 1466535) (lf 1639378441399517284) (lf 13087506552)) (node (node (lf 10182981059645284720644) (lf 666610817424326670) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4362592315) (lf 9372081034554964132026) (lf 900827140340645946)) (node (node (lf 105014032031887) (lf 10335338522) (lf 105014032031887) (lf 105014032031887)) (lf 1679555) (lf 3178801) (lf 837761900137103400)) (node (node (lf 828755251310133384) (lf 13153992772) (lf 828755251310133384) (lf 828755251310133384)) (lf 16846119067) (lf 3244397) (lf 806234502379896840))) (node (node (node (lf 9740205152083657170948) (lf 8191093033839028895752) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12953526453) (lf 2056437) (lf 1135014319085289502)) (node (node (lf 5838675991) (lf 78070023585806) (lf 5838675991) (lf 5838675991)) (lf 12819226783) (lf 17114816703) (lf 1135014321366990912)) (node (node (lf 158336117375000) (lf 84669643669530) (lf 158336117375000) (lf 158336117375000)) (lf 7449731143) (lf 3350935) (lf 837765198671986734)) (node (node (lf 103365704188044) (lf 107757508788272) (lf 103365704188044) (lf 103365704188044)) (lf 9371954918371161194702) (lf 3473785) (lf 98416223371284)))) (node (node (node (node (lf 1597573) (lf 13154803780) (lf 1597573) (lf 1597573)) (node (lf 417811) (lf 107759522381892) (lf 417811) (lf 417811)) (lf 13134604257418382426148) (lf 107212853936152)) (node (node (lf 13758734477) (lf 81373255860236) (lf 13758734477) (lf 13758734477)) (lf 33539064504365) (lf 16980549861) (lf 954870334929666092)) (node (node (lf 10404369013426501148682) (lf 103364025614356) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 11953940559313576148996) (lf 3195149) (lf 1035951072684589152)) (node (node (lf 8412490009117514285188) (lf 90167335845924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12544308434414017740820) (lf 3178833) (lf 1135023664799907924))) (node (node (node (lf 2483200005) (lf 107759387836467) (lf 2483200005) (lf 2483200005)) (lf 9002857885867424759972) (lf 1892581) (lf 107213927710764)) (node (node (lf 1812111379) (lf 76971183046668) (lf 1812111379) (lf 1812111379)) (lf 106115557138605) (lf 1693419988264583224) (lf 1135014320159031342)) (node (node (lf 1302559) (lf 81371108868116) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 3408153) (lf 7084360455804573614104)) (node (node (lf 26940786663433) (lf 13153894448) (lf 26940786663433) (lf 26940786663433)) (lf 123159665344712) (lf 3342685) (lf 7084360464600666636328))) (node (node (node (lf 1543626759) (lf 639585919246123016) (lf 1543626759) (lf 1543626759)) (lf 1368215) (lf 61030076833839) (lf 878296495940796446)) (node (node (lf 117108525703317) (lf 738668407435853838) (lf 117108525703317) (lf 117108525703317)) (lf 4228341807) (lf 8389566525) (lf 1026927929907249210)) (node (node (lf 855771350710796430) (lf 846761396367917082) (lf 855771350710796430) (lf 855771350710796430)) (lf 1695939) (lf 3375413) (lf 1026913084487008296)) (node (node (lf 59926672416805) (lf 655430) (lf 59926672416805) (lf 59926672416805)) (lf 191323345518682) (lf 3162479) (lf 693631311851765772))) (node (node (node (lf 13490004101) (lf 9127378952) (lf 13490004101) (lf 13490004101)) (lf 12416524441) (lf 2023651) (lf 878300894658461736)) (node (node (lf 14429642899) (lf 882783599538503694) (lf 14429642899) (lf 14429642899)) (lf 1581121) (lf 2089185) (lf 1008916280780783688)) (node (node (lf 1351717) (lf 84669777969178) (lf 1351717) (lf 1351717)) (lf 7449731087) (lf 3178821) (lf 95667981582382)) (node (node (lf 12752117926) (lf 5369282608) (lf 12752117926) (lf 12752117926)) (lf 9371954918370892693662) (lf 3219847) (lf 12013748250))))) (node (node (node (node (node (lf 90119) (lf 1112496871106445348) (lf 90119) (lf 90119)) (node (lf 26941189365801) (lf 122053173428272) (lf 26941189365801) (lf 26941189365801)) (lf 6510338129) (lf 3359103)) (node (node (lf 106507) (lf 882780298319101960) (lf 106507) (lf 106507)) (lf 11585104751532957909018) (lf 9224480056518695862450) (lf 963877533915988008)) (node (node (lf 3825410057) (lf 78072573984782) (lf 3825410057) (lf 3825410057)) (lf 12953575613) (lf 139654889996480) (lf 1144024269602144328)) (node (node (lf 55528894341157) (lf 107763145932836) (lf 55528894341157) (lf 55528894341157)) (lf 184724396580942) (lf 3342661) (lf 1026922980091658298))) (node (node (node (lf 1335443) (lf 2023504) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 122053173428294) (lf 1482805) (lf 1482805)) (lf 16443547813) (lf 878304192119652376)) (node (node (lf 9961593105864873598986) (lf 693631315811188748) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 68723839311917) (lf 16443416757) (lf 107213927415852)) (node (node (lf 8043618172539944263818) (lf 9933013012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8412670170696942895236) (lf 3162383) (lf 125357412778084)) (node (node (lf 3154452519) (lf 882795694166409252) (lf 3154452519) (lf 3154452519)) (lf 12618104419007622332438) (lf 3342673) (lf 123155772276832))) (node (node (node (lf 11074084997) (lf 135804584968272) (lf 11074084997) (lf 11074084997)) (lf 319511) (lf 1646761) (lf 107215269888064)) (node (node (lf 1220629) (lf 76973062275084) (lf 1220629) (lf 1220629)) (lf 139100905971869) (lf 8389615707) (lf 1008913530995081268)) (node (node (lf 2080563215) (lf 738675004505620506) (lf 2080563215) (lf 2080563215)) (lf 1646729) (lf 3211553) (lf 864778000343236638)) (node (node (lf 92919941079177) (lf 107764756545596) (lf 92919941079177) (lf 92919941079177)) (lf 778331) (lf 3457381) (lf 9297996777246626889772))) (node (node (node (lf 11208302727) (lf 666607519023661064) (lf 11208302727) (lf 11208302727)) (lf 3825639449) (lf 13503584176538450182222) (lf 900827138461597726)) (node (node (lf 6641530511650192507012) (lf 103363622961166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953575611) (lf 139105000128700) (lf 900827140743299136)) (node (node (lf 4362330137) (lf 84669777707034) (lf 4362330137) (lf 4362330137)) (lf 1925259) (lf 3359031) (lf 837764099160358956)) (node (node (lf 59926403915789) (lf 884816) (lf 59926403915789) (lf 59926403915789)) (lf 53332690001951) (lf 3391859) (lf 738668412200583182)))) (node (node (node (node (lf 286739) (lf 135800692539428) (lf 286739) (lf 286739)) (node (lf 1369121227842879528) (lf 107757508804676) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 15369789603) (lf 3539327)) (node (node (lf 1171595) (lf 882780301137838088) (lf 1171595) (lf 1171595)) (lf 9224227824150620029082) (lf 8121131093) (lf 107213658980392)) (node (node (lf 101715094446217) (lf 7231817312605183361044) (lf 101715094446217) (lf 101715094446217)) (lf 581699) (lf 3514795) (lf 1135023667417153620)) (node (node (lf 125906229436579) (lf 11006738468) (lf 125906229436579) (lf 125906229436579)) (lf 14295916691) (lf 3457353) (lf 954873082634993736))) (node (node (node (lf 872488965) (lf 974956) (lf 872488965) (lf 872488965)) (node (lf 93091568007182266614972436) (lf 7382859856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 61029808365639) (lf 1008913529116033048)) (node (node (lf 9597722761) (lf 107761535320076) (lf 9597722761) (lf 9597722761)) (lf 106115557187765) (lf 1040503) (lf 878307492130979886)) (node (node (lf 103914386186389) (lf 81371242823700) (lf 103914386186389) (lf 103914386186389)) (lf 56629748359175) (lf 3293455) (lf 1135033563021803622)) (node (node (lf 11342766243) (lf 90167336026148) (lf 11342766243) (lf 11342766243)) (lf 14430150857) (lf 3473751) (lf 125354795532388))) (node (node (node (lf 13221601413) (lf 135804585082974) (lf 13221601413) (lf 13221601413)) (lf 1515687) (lf 8255283307) (lf 123158389817440)) (node (node (lf 10182981044251920580612) (lf 76973196804108) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9298010295745849426076) (lf 17114833147) (lf 1135014320561684532)) (node (node (lf 52228882915351) (lf 10335158298) (lf 52228882915351) (lf 52228882915351)) (lf 876635) (lf 3309861) (lf 86871888560158)) (node (node (lf 12416524453) (lf 12617351228) (lf 12416524453) (lf 12416524453)) (lf 6376087579) (lf 3457383) (lf 8412580087702768582708))) (node (node (node (lf 9740205143286557491204) (lf 7231817306008113594376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8120705081) (lf 1007699) (lf 1026927928028200990)) (node (node (lf 7822230220957885309060) (lf 9530343438) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325103) (lf 14093884496544902529086) (lf 1026927930309902400)) (node (node (lf 158333969612824) (lf 882790196608270362) (lf 158333969612824) (lf 158333969612824)) (lf 7449747535) (lf 3522875) (lf 94568469954604)) (node (node (lf 12617883812) (lf 103358791122992) (lf 12617883812) (lf 12617883812)) (lf 69825364418591) (lf 3408249) (lf 806234503185203220)))) (node (node (node (node (lf 1138821) (lf 1466416) (lf 1138821) (lf 1138821)) (node (lf 434227) (lf 107759522152516) (lf 434227) (lf 434227)) (lf 64328745918533) (lf 109964249595915)) (node (node (lf 1206988890263601156) (lf 6051171644292049518604) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35738222026805) (lf 8389566517) (lf 878300894926897196)) (node (node (lf 828746454143238280) (lf 738671708118220820) (lf 828746454143238280) (lf 828746454143238280)) (lf 1613893) (lf 3227913) (lf 117660831383638)) (node (node (lf 125906229436549) (lf 90165322580004) (lf 125906229436549) (lf 125906229436549)) (lf 5704933445) (lf 3260747) (lf 1008922875233304660))) (node (node (node (lf 1409392645) (lf 135804584968240) (lf 1409392645) (lf 1409392645)) (lf 103915996881045) (lf 13208400238163494748198) (lf 1135014318682636312)) (node (node (lf 1163400) (lf 9396125708) (lf 1163400) (lf 1163400)) (lf 103916399665309) (lf 2023655) (lf 1026927929101942830)) (node (node (lf 86321998758028) (lf 882786898207604756) (lf 86321998758028) (lf 86321998758028)) (lf 44535120453701) (lf 3277077) (lf 756690509506084888)) (node (node (lf 15503581351) (lf 999889284478255140) (lf 15503581351) (lf 15503581351)) (lf 15101239449) (lf 3244381) (lf 1144052854287220860))) (node (node (node (lf 1105927) (lf 630578721870413832) (lf 1105927) (lf 1105927)) (lf 1466519) (lf 1639370194860933164) (lf 138551552606332)) (node (node (lf 99516071190675) (lf 6051225688587089690638) (lf 99516071190675) (lf 99516071190675)) (lf 4362592303) (lf 2072701) (lf 954870335869190202)) (node (node (lf 122606218076303) (lf 10335420442) (lf 122606218076303) (lf 122606218076303)) (lf 1794253) (lf 3211569) (lf 900812294920405032)) (node (node (lf 1417261) (lf 122058944790596) (lf 1417261) (lf 1417261)) (lf 8389402715) (lf 3260781) (lf 12013600776))) (node (node (node (lf 10268778631) (lf 9127198728) (lf 10268778631) (lf 10268778631)) (lf 12416622745) (lf 2007251) (lf 1144021518340046878)) (node (node (lf 5838725143) (lf 78072573722638) (lf 5838725143) (lf 5838725143)) (lf 17114325167) (lf 17114587327) (lf 1144021520621748288)) (node (node (lf 11208532131) (lf 84669777887258) (lf 11208532131) (lf 11208532131)) (lf 5302181903) (lf 3440961) (lf 954858788983832622)) (node (node (lf 1433647) (lf 999906875724562480) (lf 1433647) (lf 1433647)) (lf 8265145767599913156766) (lf 3506553) (lf 135799618715668)))) (node (node (node (node (lf 1335431) (lf 1466438) (lf 1335431) (lf 1335431)) (node (lf 1482931) (lf 122052099571782) (lf 1482931) (lf 1482931)) (lf 13134604253569890156580) (lf 878288798956634136)) (node (node (lf 7527046286980775231620) (lf 666609717912698892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 68723570860085) (lf 16980549845) (lf 963877534184423468)) (node (node (lf 10404369013426299748362) (lf 107762072190996) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 11953940565910645915652) (lf 3244301) (lf 123158389522528)) (node (node (lf 8412526037914533249156) (lf 7231970443788607258660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295802005) (lf 3211601) (lf 1144030864054665300))) (node (node (node (lf 4630683653) (lf 107760126361668) (lf 4630683653) (lf 4630683653)) (lf 9002857885867424759956) (lf 1892553) (lf 95667981148206)) (node (node (lf 10403094675) (lf 846753700457709580) (lf 10403094675) (lf 10403094675)) (lf 106115557138589) (lf 206716307161144) (lf 878304193998700596)) (node (node (lf 2080595991) (lf 81371243085844) (lf 2080595991) (lf 2080595991)) (lf 1477224663142137864) (lf 3490073) (lf 810731503863889944)) (node (node (lf 26940786647049) (lf 573488) (lf 26940786647049) (lf 26940786647049)) (lf 123159665344664) (lf 3162463) (lf 6862999537914772619308))) (node (node (node (lf 2617368583) (lf 639585921125171208) (lf 2617368583) (lf 2617368583)) (lf 2023591) (lf 69826438324271) (lf 878297595452440606)) (node (node (lf 99516071190661) (lf 738668408912248846) (lf 99516071190661) (lf 99516071190661)) (lf 4228341791) (lf 8389500989) (lf 1035935129162006586)) (node (node (lf 999886538786652302) (lf 882790193923751962) (lf 999886538786652302) (lf 999886538786652302)) (lf 1794255) (lf 3391797) (lf 1134999475544096808)) (node (node (lf 59927477755949) (lf 14898937926) (lf 59927477755949) (lf 59927477755949)) (lf 191323345469524) (lf 3285391) (lf 693631316415168524))) (node (node (node (lf 110511187370117) (lf 9127460872) (lf 110511187370117) (lf 110511187370117)) (lf 1531963) (lf 2056419) (lf 878304193193394216)) (node (node (lf 14429708439) (lf 78070694854670) (lf 14429708439) (lf 14429708439)) (lf 35738356260913) (lf 2089153) (lf 1026930679290298440)) (node (node (lf 55528894275619) (lf 999883786920116250) (lf 55528894275619) (lf 55528894275619)) (lf 14966972559) (lf 3195205) (lf 1135002774078980142)) (node (node (lf 11745411214) (lf 122052099489840) (lf 11745411214) (lf 11745411214)) (lf 9371950412022486253726) (lf 3391869) (lf 84667764465690))))))
set_option maxRecDepth 524288 in
private def p16107 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28fe2d983da8c1f10a419245cd8b8217322b7c56f0c1d28d622c834f07b928ce1cd831e944f15041e6811b0022143250fc0bf024900be01780948c03016405145ff83a202122fec4d305e60a322fdc1fb148917ce00480a28bd7112c0fd846a8bd3011454445e78116299a2f1c4b9147d073e1b581ce802f09d400b45dd808a2a1a2e3c4b1150512ce2588a32886f12c421b4439896210e2219c4b1086510d6258843486370c3418d431f861a0c7a18ec30d06390a1e10c8286874b12cc1d244f18966291a25ec4ad09790e9e25983a689df12bc27844ed895e13b2199c4af09dd047e045811e823b022c08e422b861e0cca08dc08b0235029e04480a6842f085c115422f842e08ba051c08901450cc6187833085bb0b5451a428185ba0a0204ac0870129026604380988af708845514575943e0dac513456f8af615ba124c5f30491004e2ba80128a7315d429c45318aea14c22c8c5fd0b2115362fe854c8b8b178c2e3458f8bc6163a2e0c6010bcd16fe30085fe8b3318042e245738b8215ca285c5eb0a15162e2f5858a8a1b17ec28645098bf614222cbc5fb0bb916562fd85be88e317a423843518b2e0d422c9c59506a116462c983508ad316641a8450d8b220d42124c5690491004e28680128a17142c00945098a12004a525c357024929161bb808914950c9602483248f7b0c4454043f9811a0fe2093c2710f7902460488126824702440914129812204a2095c091025502b604780ac8e7f09bc39f429384420a4a27cc4b509f10496048812487270c4c1c9409f811a027a191c3110645031611280c4847f087c11f4a41896e290221dc4b7087528de24d8a3686530c44194432786220c9a192c31106490eae25c83aa8bc30c4452244258afe1452210c5c10bc1019e2108425090d0196032806704c12ac6225846a94b7296c0e04aaf8baa115a28cc5750a31073e19d83848347137c1ee419b839e098200dc1a30036066a0a8c15104c1287e50f837306ea28b254cc1d304c115ae124857b0ad5150e2fe85428be3182c2f884ba8b6b05d42a3c5470b6922b60f088ac8a3b17f428e45df81222a622dcc5b90bbe160a147c22105e20a3a34ac6790d32082c34a474186960d2426f8740955b08841474aa1860608422adc5750ab51d0655084588bcf179c23845338e8214ca554c04b025a02fc076474186ea0dac4f4401f803e0672299c5331391175e1ed8aa50b3d174e2e985fd0b3d14ce55485d680eb17f4299407380ea000403945358bd614d239ec73d053e1d02555c1b103f90a36110828c9553137c4f0454b8aea152a54fc08f153d05c6181817094470c4402483430649287e5138a2306f2287a513c36f06da289a553c10101d12a8e268828c953b0c5424345718bfa15c2538c27b06110d361a6834914e1175e2eb89dc8a4b15d429245498bbe15222ebca9d0696175c5514aa58bfa16d2551c45913c1175e2eb85df0b720d2420483dc9543175c52983dc953f02b403180b8953b27240ef89e095370c441b4804f08520c9254cc0bf07a2049254bc34b15192a5625c84b507e9299e54280bd14cd15162ef854489cb012404244e389c613942434a8d951a025a0f4c4df03d211645248098952711641fe85ba95230d541ad8a8f844a088c0164a8d949211622acc5c10ab12a2e2d385bd07060d241ed4a89950e072c1304a8783a6043c0424a85810e00dc04a4a83835228ca2ecc40907110ff62e085d887f30da404f435f87fa0d7c1fc4a8180920d0c1934a7f843e036c13b823e8b37166c1a84a7d8afe167a53dc5250aea169a28bc5eb0a2d29b613c80848c0f29b43034a798a5229de2fe85d294eb037409b40b1811a023c04180b094e706044c1428584320a12304c6090c0d29c605e811a94df299404b457f8bfa15fa533c11b0a82146a532c5250aea161a2b0c5f30ac116ae065822c8adb18242b644bf895a12fa0b1c1630459159610b8491095a09a4532420585ee06c41024023895a123c52384bd14da16aa00bc023002e299c12082bd033914462888564845b085c1164a6d8c1217b2535c271095a29aa2a9c5e30aa515de2bb85f18be617c2121c21f048529ae0e284bd14d3154c2f185f494cf087c13a823e94cb12f411581638abe17ba0afc15f04b6058a2a3c5fd0a8d15e628885788bcb16bc2e7c5e30b9d144e28985e508e114ee100853a8a7b14f42afc6010abd159e28985670491172e30485ca8a7f1294120450f8a1e14fa531c221096a134c2434a618676274a11ec21f0479090610f824094bf04440424a5d9306270c0f388aa850708641414a5b8b9618242a842018c1216aa0ffc1ff04b2080252cc1770371295e2c185378bbe14da11dc21f04750a4611084d105211ef613782690f7917562ea85818bd61602522c04f148929562908a538bbe16e22c2c30d0836010418e454f8b0a17042a74a5183f6029204bc087012d293e02081bf0672293602d8070814b022405245ad874a11c42d686010bcd16262fd85889497018405245278bf6149a2a0c5fb0a8129262ec85c10a45291e1c583a48503086414c8280948b0da41924a43896a29060db843a8f9f09a413787ce947f0eac07d83c2947b103420e4a3b813604ea51cc09b03e928de1318217030e0a8c1154a3584c60a5c1824a33881a10d225dc4ad09751cfe131826d0e7d) (q (ReplayFast.packedGroup 6 0x7240cd4bcb815e22c243ec337067a21f4057833711612f2611a819895272d6c26f8a9281d302fc09680e8978f02fc0978b48978b0e6c5444bbb81162eea5e1c41b03ba115a5e0c2eb0611151e2028b5b0a8e05c25cac87f12462e544ee4ac5811e018c0238a8e81df065c5624019803203ba572c9e515ca248a5dfc21f0446068255ac057156a0052448c36f06d622425dec37516592eee1e7850c92f30f341e3897897730f3c0a2811c976f0894110812894fb0c6c53e8388976b0074015819897670dfc0564bb1894a08f25d7c4b901fe098253dca7b16e1153e020854e845f099c1174a278116289a5c5c49317152eb61b58b2e83d3021c0f44b8389262e0a5d5c48d09792c9617a8b24946700fc5194b7b84d22dea59bc2db16ed0dde1bb8b3680bf0b8402f4abf80a62afa557caaf06392c761bf815b05ee02b2191c04f06450ca61b48328848309dc12044a189422c725d4c385174f29f418e4ba581f205925b3c2e9040508ce0898232823f087410c811e80a301445b34a658076299454243f9809e0fe25d1c36914452d3602d8b4c96772cec5804ba186d60cec5ac4ad183ba2b425cfcacd01092e765b88a7b01312e6e19b8584971f035c0164add86da2e3a54ec31315392a2e05f8aa68a73102419e80350736041454585190a722b725ccc34115352e5e09685de972b016c55d4b93954a29dc1ed834f08ad2e4618783c706e61432300c3710c022c022a7c54f06392e3e20383828adf0dc458044cd85c21334141856f06652e3605f81229703124c5c04acb894e038c5654b8b854e2e2622984e0802f129c0718016970f12345c2c27109792e0e1548187042d2e0622984c9054213825bfc4cd05052c3e2488b0e96fb069c0e04b7b8922085a09ac0db02692de607c815c96ef130c2774b7585de0a4a124c5bf0bdd017e26684ee80bb017402f82488aa318242a84b73841e09ac1084af595ea083a5b7c04d16dd2dc6204838696df07ac04f4b6980b60cec5b44b6d84ba07525b4cb69039d08ee13b823a96d70d8c0164b0396060e0200fc05d028e028a00ac015003d2da657f807096cf08dc0cc4b65825e177a598cb3115092d8e201836d070d2d860248326886f103421b4b5f86de0e1a599c377166511c6225845108e1182e30584ee96bb0c0c10a4a4780860da45234b5b880a0f1c0d14b3f806a0cf418d45cd881a113c2e684b29667162429380611666028c1d18b3e96b3016c1154b5783c2025a54bc1e1152d295652a809896ab03dc27844ed898613b2191c36906452d4e040827d022d0ca6027832896132c240374b518bc60ef23e4c05b067201ba3e3c1c114d212f23e2c09b03e516662cc85ee8f870dbc1c247c186ee2cca070c48f0979036607080d900591efe3df87c90f860a5c3e347bf8f7e1f1414f87c08f7f0a6c15287be969f077c0ee89848483038c1204b4d867a00d40374a87843e08945434241894e0902571c371014d18162488ae28a2314443024b4b868e0f02537c03b14de0c6a5a4c05101cd2be610885330ab22be25a3c06501092d16225836f0a192d0e1c48457066a10441934b4183c2116259fc13d07ed046e1e6811a94ab29541ed4b3d965e0cdc59dc59f0afe2a8a59cc3c706da164259bc06104552cd60f08098966701841984b3194f60e1a597c337160108ce11980e6965b016c1984b2b94fa0c6a29ec03b012908be117853d02112ca624684ba964f0f440484b2581560592591c2e306652c8619b8382963f130c199426d892a09b415285aa963b0b1c53f428f82420a3a58dc34b0b420e1258cc03903ce025a58bc58b039d2c5628685d108b12c4e28b8aa68ac7154c2b14b1195b6287a587c4bd0aee0c1255dc03115752c361e88b0b825a287a017c02f14f62c02584caff07052c1e1e683da960b14c42d34b038a1a1672300c59d0a4e1802580c40907052bfe28c85a68b17162c2d04afd94f6025257dc37f07ed2be62d2838495ef0f342c84af58a4e1552579c3d102c9177e0ab85de95d312945744af1801601c2577c4d1155915a60ee844b0ad22b422a7c54f03110efe20583be8e7706fc39d4aed80960da455f456987fa15a218fc04108360c7a575c06106ee028a553c035063601bc1ca8aa695d3065411e4abf86822afa573c1fb014d2af60948abd024916e62dc831a94a30df45284ae587362a8c2dcc5b915112b8e13484bc95c309740fe4adf8b06161c29b851915bb033c004806e95b70bc40944aa3807e2a8a56cc5bf09c12b5e53b8a9895ab2a241bd8ad38a6216f2568c41b15312b3e1e2850c9533112c22b41cb83962a62566c115021a098251fc3cd158610142a08a3e959709dc11f40cd86321bba05dc0270176067c11380cc959305640ad8260958f0e54544c40515112b160c7802c958705141e7811a82a305540a84abf873e0c8a541c3cd02822a0c08d45b1820e15ac2d8452d8a9214b252fc04514bd0dee1bd8abe869b05041a680a2958302f40674abf829a028a55ec2f10af52aee082806e94cb29945194ab981ce03a455bc4a704792ad60dd807081df009c0ce40eb81de00640754ab38736033a551c39b063515161a085e089f30bcc26984f888e310742e2847086a315141a8411f879a047a544c3c707b52a1e02580ec9507151429680a29503128c1d04a67894610aa523c3430645) (ReplayFast.packedGroup 6 0x3ce0f08b5714de14742cf838507120f6454b40eb83b6263a069c44b08d1030625c84b506bd01be43e8bdd01e613ac4e0887f13ce040c43f80c113ce034c03789cb0606077c01a89e501d62d6c26f85b90b760e542b982ad044e2aa44ab4107880a16d45ad40eb939605142a3406f809600d409981f900de2dbc2c380570012016c28c8a9100e60e544f28a3f12e6210c08940d381822b92037c03503f21094038806f037604041df40c190fe279c11a80d30182252c5cb80eb122d030606980c1172e255a060c87f13ce034c06085870a322e52060c035063a104406089cb0606077c02680eb09be24440ab83d1172a14542b882ad0556089c13f8b270256026c2e440c1809a07ac5df80eb0ff224440ab80c081a721fc4f380d3020708d44c540d390fe279c083819b0afa160c2c38a530a32150408f8589079a022c1bf83e3006a0c3406989cb0a66137c28689dd104a0f7c226844f00b60cc40378103045d034e1e6811903d604cc11b807316de0e541ab83db07be100426b80d305a209fc173811d052604f426983fa833700d40fc89cb079a022c299830d09be077c0cd89e8877f04cc11b81c9004e2d22083c10712450e6622583750a190db622583750b2108d601a8585083607740df85870a9e1464578422f87320e5c2d640eb806a0414551839b15bd01ce11b8133009a03ac0768101004e01cc0dd81c883f30c7418d8411072a2fc2083caa314ae2aca079cbdd10fa13ac079810702a30dbc1b58a02820f03cc0fc810706da0e12083c0f303f2041c0268877006a0c341c2859f0b3a1684552857f0a2e2cfc18e8395082212ac2258539045e246c5f880bf025a2aa45538a87046a015c003805b168a0f14585812902aa0a3423d8151013e075c4ff8a9313dd08be22583bf17e208bc4b18b5b12b912ae503853916b624bc5f889f0877f24ac5dd890c820f21dc580817d020e14e448d8b970b3a0c34117894e820f280c01a859f0afe0c742d085170b3a162402d8b59169a01c42e381a9020e296a1b6c59f0afe16144c141f9938603ce079836d03f22c6c40280f306da07e42ec84090b3e2a9453b85df0a7200d42bf831d08222cfc1ca87f317e2206a0fcc035108a07e440a81bf16d107e63e984ab006a05f40fc8bad0b3e16742d0857f0b12145c59f831d093215aa1b6c5d901e620ac40883bf0b3e15fc2d0851714ee2a942ce8b1b13122c6c02d8abb0812177c489804b061a26141b6813315150efe4088b1b0bca26242cf85a10a2e15fc59f836f072a16742c48b4d165a04041d183be8bcb0f8c58d89af006a167c2bf831d167e168428b859d0b120dac5b48b4d165a2d6408184f10bca171a408c811175a2782408c5a10a2e204452789e086db26344c8894506da2f7a408c0350b3e15fc18e8b3f0932168428b859d0b12204440989ad03f215aa415c0f3105617642cf859d0b422a9453b857f0a2e219429c8035063a104459f83950b120134186886b06de0c344178409179e177c4a889c9025a02fc02d8aa6905f20bc48e486b83d62fc455a804d03d62efc1b7892116d22d645e781bb085a242c00d8019026208c45b78bd11495219601a859f0afe0c742088b3f072a14e44328a77154a20bc4e8486597e2249a417c4090bbd20ae07989eb02fa20bc41581f913c115ae1b5805b16b201c40de8a3c845f022c5e640f381e6220c58d887281e7220c0798891070903ce448859f01e6000c01f822f10d629dc432830d0b220f1459c83cd10f2077c445856b10d921e622c84df10f121964328867146b077c26f888188961162117c59f10c621ac099830d045d03ce0be859f0b4e152c2bf857106360c7424c888108122cec43c81df060603ca440c31d08220c6c1ca8bf11546218a435c44b1109177e0ef84df146908be2c88b39079a22042ef886a81e7137c0b88175055a03cc1174bf1809a07ac099823701da172601381a08ad7055c58544eb97ba02e2238cb87074b173c2fa41f9806a1f0c2cf857f063a0c6c24c85a10a2e16742c485a508420dbc5a68b59165a10bc218841d020e040c1c585c30b9215ac23882010a2607e423584eb074928f651e84b30b96170a5eec0af17b92fbe54989b097b7112c557410f821e2f6a5eecbdd11652fb6162819e8bff011c1a385fe979b0f345a24381979a0e02570c25b15c12fae17582c306112fa61528564955f010420d81dd155d2f9e53481c297cb087c111819e97bb02bc5ee4be386de0dac5144bdd97ba22da0e6c1cd038e09825f0c34714bd2f7643e88b106d62cbc2cf857f0b0a2f744544bdf88962eea5eec8b103a2018c43e834714be22741b58b3a97b708d45a44aa183be2a825cfc347173d2f662748ab096371614020841b03ba160458d8aae97af0bbc0fe4bd387e6141a5e4c047039a2f223edc2f705d2141a3ecc7d90fb60ce442147d9867a0cdc3ec4ab3806a041405e8ab2962b2b444f4487d90fa2f4c5eb42cf87fe0ecc1fd419b88962c52060c3d1026207ac5938125051203040cd801881a707ac11b8133059d003e00780d2822704b405f804d046e2dbc073835702262c2c054815097af277419c887e82a302fc026808f06aa0d5c0168b0b02ee05425e9c0af17a52f5656683c28ad30c342b44bd390fa22ca5e8c151015629625e7c08b079a2dc45e6cb450b3907260f580508337))) (q (q (ReplayFast.packedGroup 6 0x26239bc4f705ea0fea2ffc4910c0a11fe56c85ee88eb11d423f842a8be70dc408d856e8bd72bac58283888bd315fc58942e18ada0b82212c42516bd161602d858487ab0eac1e043d387aa0f4c03345e5830a2fa2273c1b109cd177e15482a10f99058e24881630c0917662ec87b907ca1eea2ecc3e707d21f2a1bdcadd160a0dea2e9c37b160a2d8a2e6c033037e293207ec1db01f917261be85ea8b7702fc58842e185c22dfa2dcc0f91649105e20b85cc864f012421481d1064e006c56584e4869b0dac1a685fa8b6f10a43de45b5817e04b41e8813d02490e6618783988b5b2954291851d072a0ff42cf8b428b5304042ff45a3868a2a6a08dc59f023616722c3c59f07ae2d7a2c2c36b06762c222c1c44b168115f61be8ae681d70784075457183c226fa2a3cbed0339150e13281e28a730bd410144e785ea2eba052caf50149120e20183c707b6294c2d18b628903104419440b3807602ca1a6c5270b3a2dc208dc5430a4e046a12bc15707f509562048b710b3e2a9453b85de84a7292404c422582622dba111c063176508860a08aea83c7085c2b181c281fb078c4dd402f867600ba05ec39101fa031203ecb171741013e2d287c2806300c401d804f103a023c03e4031806202d2027c0b90063013c018881d103e02f405787e8817b0dac03080bd0a4e167459740bd8442089405e41a1866e2c6a05ec37b014615f4273407986d62cf2027c031016e00ec40e40318446087c0278079006207ac21481a0806301e40278583006202f410f8225026601dc07340bd817a00c2125c131090502f62c1806300ae092c24180bc8497160c031807900ae04c405e40318062200c125825503aa1f5c40b8257049601e41a68117006606fc129810501361cda23cc33b0a8d0d36099858484a72da43fa40318062205c03c82550496095c1fc825302660d340ea81170fe21f5c082873a869b01e41fc81330262160c02b834c8063075c03c83f9026604c42c1805700620d3603180bd8ffa1fa41b880bd0fe100c640b81d704a601e41fc81330fae1fc401881bf16d2207a129c07907f204cc09885830ff61fbc20483cd04a614e41ed425380ae16cc2db85270a82145c1a687e500c61f5440480a986762aea03cc81900f2205c181825304960c240278583016e02a4299882d03be11e40f7809b0e8e161440b81df0606092c11182570442087c08b848108020e1c2cf85a514ee15645ae81bb033e104422d873d0ae21fc2240c73902d21e3203cc82d102e0c4404681df090207bc03c8a9a89cf028c0a087fc8903094c125830908f3120423c8221043e139c3df4585873e2a1a2c1c08d0622013c5474581873e0c8a2bec13d02560f444144469807a11a22b9c5270b3a0dc45b84571820a1f5a241c25304ae0884112812315e62eda03ec063090501e603c807d151d15ae08c8136817b02f4541455194922a62003c007001a2d121cec5130b520e722a7c1f7156115262528486879f10a4029c053073e0d041934351879e0d445dc4545882215122a3c05b039e2bfc55d453d872a0c8a29cc39506820c8a1d6c3fb075a0ffa29bc157015914661e8815715f513ae2048b30895709c40e0448589be0f82241c31100922a3a23dc697030a1a8a234c229031510962e98a9882c303e40b04231896e11cc23e8230884706142b243df95e604a208dc1410be6046a1c4c36b1641014611b8051004e04440734331829a2baa168c12f143d047e10f811e855b182427742ab84e21f1a11ac5830a6e0352118c42b0891056e595838482b3108c2434145895e12c423340f3846e2f1a037c1110bfd00ee07989c100de00ec05dc093017100ee037803b01e605145ab852114a602ec0ad815882df0c540bc802c82b704445e2892282b301bc03180f30bfe078401d8b570a460ff4118803b16ae146c043841b136a26a42258b90817701bc01d814516ae148c1fe806b01e6024c05d815b055a0dfc54f81f7162a05620adc06f01e6051405d815b00762d5c29183fd13ca0784049837f153e05bc2088231953227a20b7c1d1008e0434088834700c6023c22484b7036e29042418485062a05e4566802d033a067c17780c503e60b14593415b868e00ec5ab851f0b02148c1fe806300d6024c2ff82ad06fe2a7c0fb8159063e0e5420583c282b326d411889a8817701bc01d814516ae14842a480f3027a0564080816f0606279407989cb022204f4037803b16ae146c031808f02ae056c05d8939127e24442258375144d02ee01d8b570a3e14d453280bb0836262a05dc411008e07445f281d1008e04041a38411089202ec25b8acd02ee067c0ce802d044e0b14325831901a905661a3806f007605145ab852307fa018c07985ff055a05640ad82ab046a2b44425884d127e17a45f04235846a2f8448b42ad945a2b444d842ab80de018c2ff80f31316106c5324235901a203c0e5423180762d5c29184210ab20ff40f0844b06ea2b442358b4116e60844234820f166e10c42a881c283f308c4130414593ce03ce0798337028a26fa0cdc49d085505160798337028a0dbc4f1414580de051401d815194f62d5a0a2c0f3023b0cdc4f040f380de03cc01d815115fa0e12017c36b005d03ce037811d007603ca08fc27504c104760378be3070a167c28e853c82272a1448d41038076025428e859f1759) (ReplayFast.packedGroup 6 0x135454e40df881e06ca06bc2ab09161e7203fc461099901ee24784ba807f0fe42154019807e28cc1cd8234802f011c0e34015809a0af403f80e316a6090413b811700f61f3400a8017003205bc04187c680ff013416082bf057a09dc03f80df01ae08dc0c6809f0322070c282814f02220ba20c8c081032207520e1c04d057e0b0428281c2831b01fc08880b8829f1cec0c182d2816329740ee88a880ff013415f82bd00fe0b04194407f829e09dc08b806b0f762d4c03f804d0a0a0afc15782c108920f7c4ec824901621e3a0a7c277022e01ac3dd8b5300fe013415e82bf055e0b0422483df0a0a08e4124814f08a61d7c0c1818c84931d743d787b10ef6122c0d3820714d508e615e82bf05821cea0bdc03b016902c618c879d0f061e6c5c08249165101fe1dd804d057a0afc15782c104ee020c03f8117046e08e439d81c301620754169818302f50ba61fc80b704bf00ec4c3417b809a09dc0418117046e0af415f8307023e02741fc80b70076201a058c3b509fe097c06b80b10106087c04e809f016e0d541ab835900d20e4c0bd81b280ff09dc06f807f022d0b4e3af875b07b21d62143c36716d500b61b28361005908ee0758a5c838f071c3e64219871e0e820e1c7b10f320f643d1419186b60d540d7413587d20b945bb404d84ee013412c83088247191432686590caa123c3fd40c58c92192c016409d810602e2026c5030246013409a874705d60bb43c68acb04ee02745748505018a1e1c3a687b30f321ebc3d183e905561fea062cacb0246013409a80c5029f123424c879a818b2b2c3c682ed0e8e0b4c1758123009a04d404e850505d209dc574814f038603140c881f4818b2b2c10c823b018a0a1c3a740c595960cf43c180c50f390cf63ea828789761fec2f6878b0c122dda11dc79f07b21eda10ccacb047608641f483d90f3d0866565833c83871e5c3d387850f521eac24c84bb0bda182458f84610f4a11040e140c58f3603143ac41c38e961e9c3ad80c50f55053e3bb87450eea1e043bd877909320fa43fd877c818b132410c84ad034e09c45c285ed0ada18242b38b77029e0a1a04ec123009a04d43a382eb05da1e3404e81c30a0a2b2c3ca8499018a0f643c587b704761fec3da414987d205220e1cacb03860ca63b8876907b212ba0e1c32913750276091804d026a0ba4176878d013a26ec565827703861e1c3bd87b30eda081c266875d08c211043d641c39762064c0e18329915a273a0e1c7710ed21dcc3b3876f0ea6125417085ed17090276091804d026a1e343dc82771762064c0be8acb0f1a048c02681350f2a1d1c17582d305d20bb4155832903860d7c3da875f013a1dc21afc4ab06be1d0c3b983e9095f14143b5435f8542081c3aa43298eea1dfc1508762838705240e1877505421dfa155c48f092a1ed20e1c14903861e2415087b4838712ec04e85ed0eaa1d84304805e82931dc43b9876f0be22dda083c271034e070a04ec20705550136281804d022209dc56581230fa60ca404e80b7007614142238148813b1d1c02680df02461f4c17582d305d20bb43c6809d0a0a041c13b835f0fa60ed45658329016e00ec0a4c9d90f1e052423bc9cb11120cec505414989be1ea420489d4820f09dc56587d30652041c11d81490f3e0f643d54149895e11dc3d387850e961e8c3bc875b165209c410c81a70bda05242b3447787d20cf61ec874884771ea43a883e90f6d041e4e6810704761ed43c587b70f621fd4594423b8f1e137c44989d9067a28aa083c3b5020e137c26e8a2b08121ff2083c7b50ea21d7c3d0873d0f39027613b8acb06520bf40808ae9013e02dc01d850506a615d404e8107138d03163c287d70f5102764e687e91429013613b81230fa60ba43c68117010608ec062804d04ee045c035823f094a12240be8acb065202745a9818d0eaa1d643ae87570ebe1d4c1508319138d06360c687930f361ebc3da877d0ede0c64229820713f1063625d82710bea17bc2a985bf0386069c3bd87750efe2e043b1404d84ee045c035823f091208ec026817d011a2d4c04f818d00ee1f9432086550c76069c25d827117cd048e3a382eb0f1a2b2c0918a7f01b61efc23b84a5047614145a98347077a28ec00c812b07a20eaa091c5050245041e08389d882471f2c3c6874705d6048c0618b2707561fca3fec7a70f0a1eac3fdc4bb0feb181c02f47f395960ef23e5c78d0e8e0bac13b8b8d0f950ca61948ae907f11fc604084488fdf00ec05b47e993ee095450c435386a60d5c1fd42e984ee0ba418447e584ee06cc016823b008e045a062c27701ae03123ebc2a10ed51f561ec87b48fa7036c09c47bf84ee1efa3e6c17703391f2e1a381168557069c15547c7887611223cac7690f060a843ce40f787de2d52011c0f707de008a255c79505421e243ba84ab0ea91e563a987630ede12ae0d384aa8f1f1e3c3ca83d90f210e4e1c984d5090d0bb625a82ed023d0f7e17484b7036e047a0aec3df02b91efe06d81168f771ef408b40c5847e11dc06243df87be048a3dcc7b10f0e0a843b6478d85ce1d1e13b8308895712ac2458a6909751cf607b827100451cee3b5877107b21da20d9c0df171d06be0d981ae8a7306c4055853884fb09f45a9808116d914f619a853c8ae70dc40a0857301451ce60a6857c835f06bc01645518aa2)) (q (ReplayFast.packedGroup 6 0x841ae8707098603ec341805f07ea1bec10187010e06122c25d85ed0c12158c0c886b10cce16e40558085016d080e02f87070dfa1bec1f2870509861c0c138838f097e1ac42f682e30559017e382870709861bf402f87010e0609c41c784bf0d6217b4171860909de04d41f185970ccd017e382870709861bf4015801d004200a4381848b097617b43048563026a1ac433387db0b2e080c18483e300be1b5415980c481f71c1438384c302de1bf40dd8279007e11ec381848b04c603ec2f686090ac604d435884e70ccd03ee302856f0d8618ac07d801484c71c0c24586fb0be2130c2b181910d6214e4333419185ca0fbc5bb416f8e8a1a0c38182710a0a140427e86e70e0a1c1c16d848b097a17b42fa85f90c12154c2bc8b37163e05bc37f874304c505be341841108920de430b831106160e3c35881910416117c0b7853e8e8b1c0c0dd847b0a0a140427e86e70e0a1c1c137848b098612f42f68609166e158c35885390cce0fbc37d83b302ce18aa3a1c5010e0a122c28284fd0dce1c1c10684c305b61a6c0ca86c3170a0a942ff8be90bda2abc304844b0665098e18282a7054a1a6c0ca86c2842f1c3438183190e4d010e13182970086085a151c6cd05461a9a247c73b0c0a12f424786c48dcb0b6c16a86e48cbb1a9c355869d0cba1a7c13780228e7b03940a7473b81ba127c0a74719893e0dca388c20109e11ae636681850e4d192617580f902b918b61eb8590832b06541dd460b85721b722f4c7290d920a9437745498d2e159435343bb862a0c441dd421f862a0c4c10f854889bb1a641528696853f137414f45df862223fc47c89070672106c42e81d111c1175e4e081fb11d916ae3358ba50c59165e18980ff075515ee1b08029178204aa2b7c2730979159e24b848b0d99158e2308b22853706c45b3428389920b5414d82828aa31ccc5d587288a7f27d420d8a048a770c4c07f83ab08162f4a296c311132e265419b89928a5701ac5354493862a0c442448493091610ac393419781f2065a1f3c3e70e3114362458b8509860b941f782ad0bd91376152829b0d7d133e16a829b060913362498b8885ef0bdc0fe44cb806a1f220c8c26b032112be13385aa882f0a9c2ef40e9809603a21a8c08b06a10db62258416864f0d141934207861e0db20c3c2070d75060e0c1868b0cfa061c33c447188e21c220d3c1a703521ae21efc311062603941ef42a18c7a0a8432242078d4e1b34015801d0d1e06641038a72895b1c3c18c872889571c1c39583190e21120635b83190d6511f633783190cd111ee38084410d0511c618c871a881f0c4418983df894e0e821e9c1dd13790eee252842a876b0c444ec40df81be27621c9c311130d0e4618889d4871f0c54520418388f606040c186c8870327b444481bf133d0906474824113790dce25a84cf1539032e13180ca86cf0f6432743658622276a1afc311115d0d6e0ee86a286b3055c126c36104990b3e1b0835d059d0bb6176866d02da199219ec34701710ca629485e90a55090e2538242853f1b0414f86d2819b0334374429986520a6414d86a886531a6415086f4853b0ca434c829d0d810ca614c82970d2d0bb60b481670dd90ba623885c685bf1024124424f82362dc2126c029024a0ae409540a386e601840a680a30a5a05c2101c24d049e02ac10142d78aee0aea169c1eb07f1001e0038880821f2f24013810e84af0f441bf8256855f125c0c082170ac60aba149c12105250b0604d81f0857f0dbc1c0408382420bc404142bb85ae0c1213ac275057a0c22157c20716f90aae1a184e4850f072c1a38b4684ef18ec32181850ca1078e24d818503c509261b8811b070d09060fd89da8477090411d88b6848308ec05842398896278a11ac4b907810866293844b0a1a003452841d582662dba0e3c27504f2067a0b1c26902c5070e1a78454838306ac23084b2836703ec1d5419785d605920c8c1a7041607020c7c57b0bfa141a0c6c37101462c142b7416f88060f1c581415987a204920a4c1dd137505161e98b0a823f02ac0ff41178bae0e1a077c3470891032e24b82a5042d02f613e817d0ac9029609080ab02bd027607a838b01960e9c29d810881070aec5774069872a1202032c44b06fa166a027c88107fa013a02ec1fb06fa0292003c36f089617442cb81450bb6156c29381fb0b922944053821116e60b6c00383ed00ba132c305404d974614a42088ad6808705f40f7403f8062208a00ac277009a0afc15e8015094a1414021811701c608dc03280b7011e0c1c03b811f00d206cc207803f0171019625c847d077a00fc04e404384ee01340b7801500860c1c28282bd057e0abc160818f032610a405e8411087a01940bd808313b102f627f80b502f602ac4ec80bd01bf26f40f088ae817b1dac3b787710ece1d0c3b9848b05be0522041c7e1106621040f0855080ef0c4418a842a80870054252804d057a0afc13b808d0086027c03b8355010614fc06f803e8107013415e82bf0086027c1aa807707f2023400a84a5046e03bc10c804d046e0af415f8043013e0d641578077002a02341aa80ef06ae020c05783070a0a1294160821f077a12e405e8391012205941f984d502b1053e1898311074100b60cb818f094a087c0778287005a053a0b7c01504ee044429f4065843e047c03281b8829f) (ReplayFast.packedGroup 6 0x159c070826f097a03dc05e80db007e038425a831506220c4c2f7855f0026128c243847502fa032c1d086c701ba05b431240138bde16fc2fa85c501c203dc1ca80bd01b6159c02f80ab031e004c364817f09c211b4264841d0d7e03240c1869704121ab429c805c82ff17b42b684d90836114c2a4809b01921afc16a828502da046453a86248193134c15c828f00bb05ac330401387ae17bc2df855f0bda15b4065817d002601740ee86a30506026c30581f480bb138426486dd03261a8c0c182090d6e00ec10240138bde157c137822d019601042df85ed0b960c2c2f28a37083605fc270846f098a132402e81930c2619fc22086df035a0cb4195832f0db2166c1d880130192189a0d6c5ed0402172c21b824702da0e9c31383b10db1017620a817f083601040c184410d4a06c421b8433035a017401d890283631844185832d06560cbc34f85930a160ec4064862083270ae44e7418f8b7e157c38d86c7146e032c350841b0136138426484c70db6295415c88bf066e272a07dc31f0baa2f0a07bc0e1017a036c05580f707b20e6c38f81630d8d03de2b3803f09f612d438686c504de12f42f7855f0b7e032c07b84450d0a083407d869c81ef159c18a831309521c2c243841b0982138206dc0bd00be038406d80f707be11c41ec870d04de122c25e85ed0ada0a0c09084d3056e0a3c0b5847c82c30b143e241218dae0c6436e40f781c2036c07b805f01c603e632683190ca1036e05e80e101b603dc32783d90c9a038e071840e81ef193c0b6861c81b7129418a8311003a008406d842b0326039604287ee81b712d410f84f30626036c0d9840f077902f607084fb015612d4399872104de12fc2f685ef0ada157c07280f7017a1b8c0b5816d0cae19d431b82f902421b3c10f84c109e603e2090cb7b02c605f4063827d0d22083435480fb813605ea05ec4fb096a0c5418984d314c6087c24484a30d9e1c3c0b184af018e18dc05e8691041a082c35480c50d7903de27d829501ee1b8c179818e81ef0a5c14c81950d9d039602f803f09f61ccc390826f097e17bc2af85ed0ada12d418a83130e520c6438780f70d9e129c53184870dc6130427984f501f20a54565865701ca08fc12883d481f30b54142811902d605b433a81610c6d03de27d830316f6058c0c280c70d2205b405e863681c300fc02f80f70dea1c6407080cc81ef1bb402f86f3015603ec3778b290bda17bc2af85bf01f2048407b40f98b961bbc18c86e90916185418a830b0626134c53182f3094e1b041348b830d32031435780f916f6061420d8681042a13842208557098a1bc431681ab08c612ca07dc6ed0916135c18a831301f503e614a828c815700fc18a831301561bb437980f901c21bd424580fb897617bc2af80fb14c6128c1ec86e881f71bd407d812187b21ba420780e50c8d03ee360831506220a7c1ec8b7b0dd205f453340f98156017c37986ef06321ba459485ef0b7e03ec18c86e9165217bc2af80f881f700fc38c86f5062a0c4c2538a630da62e0434c80fb13760b1432340fb852a191c0728a3a81f300fc38c86f50dda0d841ae86c101ee134c17984f901f20a545568647024219941fb8169076218a207cc26917061a644dd82b90c8d03de36086d3053e13245bd841b0bfd031626985fd16ea047c12640ab80be0c5418984fb01ee1c7c390826f091602ac38d84bd063217e43848579099e1b6c53184a70d8e0a942f282bb0d121ad40d88bd681571c7c27d8721091609bc01f84b5018a12f438485ef0bf2157c2bc84cf0db6134c179821f0d8e0a9413683050576193c31782d90d6a19b4055812116f103de02f84fb02d603ec339853b0e2e03dc21e872d065a10244fe40f781f605ac339816d0c6a03e432a80f701ba2d4c18a844902f6290c04d840f030d03ee0b6816b00be00fc27d84b5062a0c4c13784bf0bea17e42a9857901f605bc10182f904c613cc24384a7094600ec0bd80b700d600ac00e83c1159a02040d2819f038a14b431d809b03050ab60dc8acc82cb00740108445007602dc0b280f90109098e17c803b02ca03e41e0420384de13ec1b0835d0cea0fdc26784f90cc505be29d83b10c3d03ee0b584fb077a14ec33a83d90cd103de02f84fb02d6098c23e40e1893a0dca062c71f04de0c54189871909461c84531848b0db612f42bb84ce80bf05bc37e805f01c203dc27d87050dce1c0c137802b003a0084014816b018a199c17c84bf0bf215e426786d509a60a4a07bc6e70dfa1c0c137802b003a0084014850702d605b406286670c56128404186c3091e1b542bb82dc81c305bc02f80e10dce1bf427d820301f600ac00e8021005205ac062866701ba03e45a98683041603da07dc70501f61bf2131c53b0779080e37e82030dcd03de08f86b081c31b9c37e87030a0e03dc070820382da18aa070c6fd0e0e00ac00e80210052038413186f881c309bc015801d004200a407085ed018a05ac333808305c21b5207bc7070e0609bc01f836106260d7410182ad0df203842f6820105ca128436182970daa020c1fd86670bc603dc37d42e580560074010802901890ab6015801d004200a4131c73b0189080e18a802b003a0c4c01080290786127c11a848709a21b5414b86c30e7a031202fc50300bd064604f817a81f70f6437c405f89fe1c140b78361003a)))) (q (q (ReplayFast.packedGroup 6 0x1cb435386cd054606a40c08542805b102c00e8021005a0bbc0528b9f0cba069410680a2804b1bd437986810d821a640c080c90ac9008e03f80190fde03c400e8021010a045452f817b00760d5418a831100560094011809f033210ac21e848903fe061c09c81190af6049c02186f50d021b0434c86af082e0aba021c4bb0bda15b401686790cfe0a0433d402d834e028c10686948047004c03f83610052026c094802d0a0e102c1db83b302be036c011865504d612fc2f7855f0c86191406b8042805b0c4c01485050c9202f41678b50804b006403f802502f6026c0f580c70599009601d801901e200fc03f8315062200ac00e802103320b2c21e842b046207fc2828307094606e45ea87ee803303c403f84110026017c00e8025004200a411383bb01ee00b43ec808514be040400c87f9066e1fda07bc07f032a12940788355003a00840bd87ef013e021415b8a7e81e3111403f40e580fe0d84014816515b6057a06dc0db0d09008e37986e90dd61bdc011866481b71a3c34386930cb6008e0938022819b1a14374820b0d65031e1618315062210ac25186550586190c161829502c60e6c32640a38a561fba041c03b06aa05ec05b8b6f03d607441638bb480ff1fbc051807f0a0203da03fc03f00d6036c04180a3093e004c18a8311003a0c4c0108029090e130426880f9019a138c01d83a1018e177452f811100de2ae422083c1047a28e40ff80ff0dca1cfc03f8b290bda1824072859707c613bc391816d0c7103961b0831306ba0fec07280f1075501fe151807e81cb2ca42f685f70c12143c07281090666041e31184610c6503fe37986d30d820a740b140f98a02028a06dc0830146127c188831301b60e8207bc4b70fe208d206dc7ef0146033437785010e3605b40888630819b140c051c0a30026020c1b08315005600741ae80cd0a0e00ec3f7806b01b60ec404083f50892065c21d825d034a00540cf80e301f203dc39387150e521a2c286866e81f31b3c36686c70cfa198424981350c0e2e1207bc49b01ee1a4434786890cb617c409a40f784ca078a071c7350e561b44211869281c3038439183e70ced0386070866d07ca19aa070c3e907de1c4a06dc0e30026033428380a30fde0d84189835d01b6074412d82eb060e0fec4e689cf13762d3c0f783ab0bb21a8206dc013019a141c01d829b04f2110401f80a301060d5400e80290fde05ec18480f7013e09d4073814f08e612241e081cb01fe036c3208655097617b42e5860901c2039207bc4410a0e00fc188831302660acc1d0847309120f040e580ff01b601fc25d85ed0b96182407280e10d7a1ad409a865e81cb1c8c31c81690ced03860e0872f0e3a04d4338407f8e5a1cd435d807f0dc1033628280cc81bb0acc04f40cd81060edc02f80130106028c07180cd023a279a066c7ef03a2074c0bd803f06c60d841aa8315003a0c4c066809f0ca2106c06e84a7156e0ad426a8487101e0cdc40540dd8caa159432140cd8fde0744205817b007610041ef80cd0a5a106c39587270dde1b243e782db161d033604d857503a20e5406680dd066e24041e3811681bb177c1ad88e0819b0e54066833700c22b544f240cd813615d40e883950616033409882cb04fe08e407d89ab06a22522066c9cd0906272a051c08300be033406e80e101c61fbc0e88401072a102c2ba80f70146106c29680e503be112c12a8bee814700ec07c8907140a28840518a2a81f30cdc2418a2481ef17a41ef865081cb26d419b89ae81c7007401080e481c303341db808281bb1414066c2950026020c1b0801d062600841ae85070fde0384066827b14e20374173857b0271038600985070fde0a54041802b003a195c07080e3010229c40cf82e703de0a82070c3610a0e0074189802106ba033604282790612096c17583fb07a9020e02f80130956020c2568217003a0084070803b02f602dc07c80cd0a0a11c459485ed0bde18242df813508fa0bac07b829514e229b418440f78632130c26680f681f3017c18c848b098609bc25e85ef0b7e2e2c07bc69d013603e2070c21700be004c2558083095a122c261803b097617b430480f708920e3c2408b230026020c10b805f0e1612b424584ab097617d42a9803b016e17b430480f70d1609c40358315089210ec0d281c5071e120401080e117c20e6c0fd88d481ef130c22087250ac607fc24040e18026020c10b805f095a122c25d85f50aa617b4304806b0c3612ac2618315003a0c4c010868b08920214138838f08760404240825d034a09641718465020e0714277856907c60fb41f583ab0b55020e10b805f0a0603341378501002612ac1b0831306ba0f0c1de85e307c60fec07c84a10106123c3fa812081b718c438d81690cdd032611382a909b902ae245826f08fe12f202ec48b04de0b5c25e401389fe13f40708013060602aa009c01300ba193a05ec4a3029d017606d80130c86038405e80db0026195413784bf0bde157c2b380cb045a05f406383d90c9a053c251827702da09f430e4013817a036c2b380e101ee004c38f86cd00ba1b8426982f302d60a4c339405d85aa132402e8727019205fc2708b8108361a9c065809b0aba15b42b5828482ff180c2b080cb02da05f40c2863504fa1a3a064c0dd02da18d202ec3110626128c0b6863501ba0e82009c0bd01b6) (q (ReplayFast.packedGroup 6 0x10e430d87290d6e1a8c22684570ba22e4427682830e56031436e405f813e005422380210d1e1a9c35c82c50ca900a601480c70d1d00a6014805d8dde0ba434040298356082c137868b17560e9425940238156005404f8447052a008401181f708c200a435386990d521a5402e402982fa07c404d802909fa1962014c09b002a00a41dc805e804702cc225802309d2029423540b3800e0c441b78375141d029600a8335000e0c4421080b280bf05f4160864f00be1872012c551092612f2011c0ab002a111c14a80210a0e008c35580e3058a1962011c0ab013e0094041840102fa0a5401080a50b3e16942ce8a770ab2149c440820f004606fc0f88007062221ec4e980af0bf623a2056c007062227d2012c007062226f2011c4c3002a0cd435386990c22008c01240ab802a027c2238021000e0c4427f80ad137a0bf400383110192285c052859f0b4a14742ac8b19042208540df80aa81930bf400a8335000e0c4423082110ab202ce2d287c313a902b614a86ab057a038a055c0070622231444780af0481029600a8335000e0c443e1838506d6284a04fc0070622261c0158015088e00740ce81eb067a0052010c015005600740eb80210086111c0ce809e814707940a4409f800e0c441e983928087001c1da402d970e10342cc841e8043110c00ac083002a02e400a8021000e0c44530887a8043008420386170dfa140427e85050e0a1c0c38386e70916130c16d826f097a17b4304833300460a9c34d809b0c95008e18580ab078e0afa010c0070622276401180150042010c003831114260cec4474023802a029401680230df900860108043805a027a010c36f002a001c188830b0042102c2048255179e11dc32781330262243c4b5847910dd00860038311111a0cec5084015800e0c4400a85750086284450a89f71436008446180af069a23ea010c007062227644fb8021134a00e40a84021800e0c44010806f09d624ca021c0070622274c003831113aa2d8c2ce85270662001c18889d916c6167c28e800706220084051804316322a1459a899300de24a2051c0070622020605788e88087001c1af402d8a0213f428280ca802b001c188840b002a1bf40168409142d00b6003831113b2112c20586fd0046185c1b0835d152a00fc18a830b062610245078375005a23e459981fb0bf615545508529139618b42718704805b001c20586fd08120c444ec844b0046008405788c103c207a434d80430c96272c52f8359026d008e0038311081227d200ac00708160c444ec830b00420d74059802306ea00544fa8b71179e16942ce895f0842149c016825702ae13a42a780ac805b001c18888f304822912011c00706c900560598015000e0c4406f89d5015e0d3447440158166001c18889d900d6010c01185f50b1e0cfc00a838f01de10442048424802b00b4003831113b20084021801d010a0dd4225836106ba102c54a803f014610b400a84e908ce1084040401586c20d74003840b152a00fc00e80210086021401680a3087a0dd418889d9002a135c44083fd010316945b8402d86c20d74205831504b213dc39b843b08120322011c01d0042010c042811506c20d742058a95007e008c016825909ee1cdc1fd83f515920bac1d880b50d2a033404d80da805b0d841ae840b152a00fc06b838f01de109c54e84f3023e0fea011c04308160c4418a808101ae0e3c077842b0046122425184bb0059035e0108a5f003a02141b0835d08162a5401f83150626028c21e80d707ea00541d8850309c6033434a8a3b01b701ec32a40d7807e13fc2798a9d091212ec34786bb018f082c3794015821a0d841ae840b152a00fc1b183f50a0e0ec4538801509522a7426a82b1056618f2040c40b06c20c541ae825909ee10ec1fd80ef05d6008c283404386c20d742058a95007e0c5400e8313088202040e981d116960ea4063828707f60bac17a85070192010c271816d03de1a62065c7070e0a1c0c373802589160092064c7230e3a118435a40c7881613fc27d83f307860bb40b7862f02d618a205ec007062227ea059c0070622274a052c0070622221c4fa833b13e5028e015802101020ab2016c02d0e3d027e20486fc8107001c1c8407f80c2174a03bc36b0712162c115405f82da191a021c1070c71009613784bd0c0e2cda003c025000d00b638683d90e6500a632b83670c9900961a387ee80470c54188819a80330b243e24013892e032c28884e0800f0d5400e802100fe00642228007032a004c04284a10321004e03f8019000e065424e850106aa0074059809f09421cf41e1400780fe006424e844500ee00ac00e819903ae00ec21e85010a06004c1b0802106ba00a40bd87ef0106026c0428abd03fe0a4452c800705f603941f183f50762048a003c07f0032111400e80210fde021401d850109ae00fc009836106ba00a4566810d09722a540ae80e1109e1f443f6884710a2001c41b4019803203c41aa801d004200ec0bd87ef010a008c01282e714e20ac406e4025804a026c323865501e218ec32180130a0e102c32b849104d612fc2f7855f00fe0d841888029019605f423a843d01ca04945ba81a70146082c320402581e2007401080850026141c1d983b7081601fc01f8355062a0c440158199013e10ac118843d0912009401680db05e20592016c06b005a) (ReplayFast.packedGroup 6 0x73c2ce8589165a0e8c02d85a10a2e02a41b4830f007601bc49b8bcf0052243a037c03b039e168428b859f154a102419d8369172e01bc0398395160e254a037c36b061e25a45e78a0c807b00f4015404189be070c0d1403d973200ec01e80af06d60c3c4478887179e09544378225111100f623c803b06d60c3c01e893712522f3c12a890f044a24c201ec03b06d60c3c0ea8b97007a2f3c4b4825512bd00f64fd8255141900ae01d840900562e6401ac0af10f500ae1b5830f0676016c0158369070620f441f8a1d0b3e16742d08aa50b12145c03e8b2d015210bc49a8b97010625ba015cb9900b60cec1f1836b107a20fc50e8b0113f2167c2ce85a10b4e01f455285890a2e152c2188b2d015224d40ea8b97139e25bc0b8809b160e04fc0a180a48053102c28c4015806a00ac5b4400f801e005400ec0a1016900560078899001e22ac00e8029002a003c01e836b08120e1c2cf85a50842010455280b1068a102445c88b5084a1044033cac716c101060ab822303ee22e4558840b09d2095a01ec015003a00a4007840906d60e1c2cf8a77154a0c3c01e8bcf117100f61a288a70fbe22843ee844b03ba116422b84d909b610442098b6100a60e5409b8a8907b622941e4840b0b821e9c2f78b28805300540078029112e010444d4029801e007e01d88ae803b003c05c4015916e003e00a800f003a00a401e806706d2288c1a28323003e1044204807102620fe40eb806e80e30da451183450646007c2088409014601be21289c4803f0e54208840906d6007a033c067129e019c1a6895a807b260c1a6899080530074007801500de0da41b58345144602bc19188e5072a1044204801f870e07745c9859e803b003c00a8029003a00f400f89bc807b261c030857308120cdc03c85eb06f604f44a38915161a266200ec34d003a007c4ed401d930e01842b98079128a00744894029805200f44de80418836022a01ec99300762372014c02903420202014c25f11b5003e00a803d005201044e18031001d019e20485f30a7a08845698b06801f0d34204836b16e209242cf859d154a01d42a6852715d604f41b4834514460c8c208839512b201c400783db139e0f140988125012220c4061828b00cd01c642981451285010601e899b069a26e2014c03d00e2276400fc36b16e21674293801f148a162403085d30112102418783370116010403b8a7d0f82105401484b1035613c411785af0796173c04f8b02817b01842048a1d066e01e42f5837b0be6250c09e8a31161a2602038c0610812269c19b80790bd60dec2f9813d00e100f600a80af11dd003e01e81d9001d02b605080b680e324644a68b0d136d00560388015015a21ec442887310ee10245af859f14ee0774059c545153102b60388883002b02b400a89bd0676073c2d0851700b6005455d8aed123502b602d833b039e168428b8abb130e0da455f891281370c0c0ba4071866e0dac2048079175a167c2ce85a10afe149c2c48517013601c4044806106f617cc0c68a45003e0ddc3e0813d029606ac25880ab10c221d4586886881570c3c01a8585167e00a4052c5b116a901c62bf803b066e0dac18788dd10b6238c3f387e311a2016c01a8585167e2e84038831d02020e541cb81bd06da03a402f88d681372eb42ce85890a4e167c2bf803b066e0dac187808b00822e6c20a831b01360224030837b148a007c1bb87c1005213c425881ab045e16bc1e585cf0b22027e22884348137217c00a88f681170cdc5d68041174d020e1e6805f160e0f74228849507160e7200ac1cf15fe0052037c0af11b5017e0458af6800f001c0d7405d800e2b12028c44b010e00e40f38b19151a146c28e85870731013e003834500920744042842916c203640bb81790f8d01160228050808702d401fc06300dd00b608880e880570dac19d8bad1752056c03e859d0b42126420681a90b12145c20e8a3d177a132c2e180f50e2100a610d821d0a1100961e685e6801f08a400784688043035400280d0803b02fc096898b003a04f40a68159131900762048061031a17ac19a8581130d00665828738802b0cec2e64013854a004a003c015087e001c3968019004a194c27f87310a0a1c74397848b00421a9400a84470d1a09c4015801d01360b0c0fa84bd0bda182409a867117d6110c0e34025800e1cb400c872f00421a9400a84470d1a1bc422187250bca1b2c0b086528033001c01086a50032194a003c0070085008e07683b901cd001e00a84430622005401f8007088e00a40118021004a013c0be802d09be271a016c0070e661ca4348848d0059013e29980070622013c4cf82551345013e05c80070622013c4e58889070200cc5b48a0a809f137c354809b0cad00964dd80ad017a137c012403f868e0052014c023000e0c4401f8a0d007e135c0118021002a0cd4027844709f6140c05e80290a662be41c2830105fe167c2d28a770ab2116422d820f089e171c2e585cf0bda18345d583330e69013e0038311142d00fe26b80210106009600a8335009d008e0118007002a0cd41b0831506220c2c189835d007e14042718839152a20ec4208403078e186415f4023802a027c22380ab004602f4014805f00ba0054223817d004209bc01285ed0b9615b430480a50d161a4433d84b3034a091417b8b1f0d2502960d485c7086a))) (q (q (ReplayFast.packedGroup 6 0x1e60978078808b0df402240c983c2027a017c14100a50006000802e818f00044bc40c58002175a061c001100102f600087fe8173000451740b580022122058c001139502ae00088ca8153000442340a5800226ca051c0011441027e00089e6813b000449e409b80020cfa04cc0011069024e0008922811f000449f408b8002209a03fc00112d901f6000891080e300044ab4069800225ea02bc00112f90156000894a80a700044b9404f800221fa024c0011041010e00089dc807f0004476403d800227a201ac001104900c60008938805b00044d14019800226c2005c0011315002600089b4800722cc000c00313c2000401d800b00fd000600480010062000c50981e106de2e72005c00100fa0dc401e4001811e00040e8802d00d201f40298b630b3e2a94001808f003201245e289c900e22482000c00100160064001803b006a2d8c2cf8a77120a00ec56888da806b00b400080190076000c480400b800200c401d88e48003023c0358035080e05342e98b630006002c000859f0b3a169c53b854d0afe149c2ca854b15c601f400c808b03ba106c5e1818b03120c7c1a7820b007e010c0b9403580a600b600c803b00d201f4001802d006a23aa024c409012500d600189e306e22dc42ce85270b4a108412a82df000617242be84e9027a00d42058352805b00ec03f808f00060dc416f8b710b3e29dc2bf898908362b4418f8a33072a25dc0168920806300244de4019809e00260018019011e00245018a29006202bc464403183c2012200cc00300320dbc5ce857113c100660048bcb011d002600189e300061024047836f006228044818b5f003207ec08d859f0b4a167451289750a3a01d42ac85270afa294409e80570002002404a88c7161a24ec1a18a47072a033c080816709ca06ec10940318006102405a803111ea0da4001808f0b46288c02a88de806b27241128954806310245af859f14ee2a94018836f02360da4001808f0b46288c208842503ae0fe401a81310146268201ac03503ba2522024c0990a3a167c204838706920d2c04780490b5a0262049c1df0e820952047c0bb000622c43f7800313a60d045cc85e10822102403e8003011e022c0ee842513c5023e00189e08117000c4c4408595a229e42be407980f20b42041ca3503f6176c2ad8aa080f701ec45e4081809e275203fc00311d501be187806e80fb000c4df407b800622ea00cc407003101e62dd8ba501e501de22580fa803300645af4041861a010439c40738a52029a038c111077d01be02085fa80d3000c4584067878e101452a4021897e181403d82730041019602989e480ab10440ee842480a7000c4ef40518afa01062988040809f000c4e9400f801e26fa009c5a30025011604482188087099c04e40418112019201fc371029a101c1f8403586e2093c4b0402f807200dc48b400f9382000e001802f001e00fc1e7836b000600d42758862807f000c017803f10f600d60078041006a010a020c04106d6000c53d8112808301140208002808b003c022842900a60dac00184eb124901164ec803f8206000a007c00f007e003c027899d1412079c022404f801e260c00780511385003e007836b01d62e72022c36b173901061b5803c807f00d4455403d83c22e7201ac093000500ae1bf8536802707cc1934003801e000c009802b113222e41a688aa80630104034848480572e64015840900622d7c2ce8527148a09042048b5f0b3a149c575813d0112167c10383c500c20d342b9807912362c2c4a740318056276c03c8927081217ac09e8061066e0dec2b9803103a200d44b38b0d140d00d6030857300620dac12a89d1006a256a018c0610062223c4b8833b039e18041bd85a1027a286c28b83d101522c2c49b403188120184044833700f22eb403b85eb06f6167c2ce84b1027a051c0a5857f0a4e162452287c1035602ac4388867161a2252015c03111e202dc0e888e900f2234c01588e4806b04b40f5804480570dac1878bcf04aa239c0f5813303aa0efc0e4810f0fd623641ab810b02ee007e2dd82608027003c00188b71732007c009802b143201fc47e402b86d60c3c19b8079175a1674293858911de022403085f3031a0dec522837712fe04f44a0845d159e2c2a00fc013003e23f41a689f8803f01e419b840911de0d342f585f312ca16d44964013817a2422001c00f06d6004c0018409003e00540158b5f0b3e2a9445a842910aa0d14033402b8812233442c8429078e0d145b08395022d005603580b8800700545cc803508120c3c02d81cf0b3e16845528517015200ac225803b13ae2d6c59c80030b0a2da408081bb123e0efc4e3402b8076276a00acb9900762762009c4090026003c015836b061e007c45c8bcf16be1694210842900aa0dfc05c83451446018c0e88b61010a0d5c1d888a302ae088c1ff81f717b1004e007802b002a00f402a8409011e05f421488cf10ae0d1403181d116c202140278b5f072a040444f859f0b4e2a9403a854b02ea0f6c1f080210796004a01ec015001e00ac0e7805b0b42145c054842900a6227a00ac00f00560054457800f005601e444e803f10a900561f1817d002a22ba015c03d06d200ac01ac03b006900ae02d803d06d200ac1b58409039e167c2d08aa50a2e02a4037825503460f3401d8929172e257a037c33b06d6) (ReplayFast.packedGroup 5 0x15c061805503b601a41cc8a990b060f241e583d708261064289858d0816026c3c8401d809e00241cf8087072a0f34583801f011e00c41cc809c8023013c0038003001200ec040839f0022024c027800700c616a400e4011809e001c0048003072a004405a809903c2019c054840b02ae0302008c003009e001c01d808100120d0c1ca8013016202e4010806708520c941ab8065008e0174031815700562b840fe8aab002206d42a3819f056a0242010c04f000e00ec04083430c1e013c0038155002602c4144803b010200240238357064204ac048802703a2151a00fc02502d22b0200ec03700120e5405c80970a3e14d456080708027004c027401997320202009c295000e00640058063002e004c040401b80ce019200cc04f0032001c004839f0076020200cc04f000e02bc14a813b003205f40f6829502fa002412180cd0ec9006614a80fd03b201ea004c009002f00ec003400980120202008c1cd002e07e400d400d80f6032c05540098b6e291c3de823b0822000c00682530011003601c80970a46027c1fe8a99007900260528a990011001e003803e800b0254002803900aa2b0c00c4007803a00f400781fb0022012c1be800d017e04b404f801f07a22c34094813d014e14a453b8a350162001c0118237056a002c1fc80850101007e04f800d0022028400f80b10042002c03c822480430194007809f014202dc1e3802c801b027c01e800f089607ec1be800d00e1007e010800e80230044058800f003e174429380a30043020c01e401f807a28d404f4011813e003c0088021006a02b401e81dd089607ec1be800d003e00bc026807e803f007c01e4035807a0df4044807717b615a41cd8335079a001c03e4021815a003c0088021005b077401e837d011215a402285d1153210441a385e1010100861e380648023028405b8011001e008401e81fb014207fc01683c7029a014403881310c7d00b60168035026201c201ac2d3010100b601e802d003201541a180068043028405b8011007a003c020803d00ca01c400fc347000d0046007803d089607ec1be800d80be00340088a82800f0f4400e808d014204c4125808b0042024c0258581161a02fc2dd8081027a054c1198043003e0164003804f02222d1a010c061008600740988049006a027c225837d014207fc00780c500de29441e483cb0a5214bc53b80750842102c06987790efa10bc1eb802108aa17b4246851280bf050402f8072803f02fc0978233003d02e6064800e814702e40fd8a4501450336114809280c30184021407986ae01e202cc05906720ca457540cb83c2000a020c3c7008100be2fd802f0af9)) (q (ReplayFast.packedGroup 3 0xa003c017003100160028017013e003c0ee80190015000e049801d15da000c000806b0175001605c800c8003013c00380af009e001c0318009002602c4000800516ca055c1e8802b0022006c00f81fd155606dc010840b0a322a041d7844880430e34014401f87a2055c1bf8063163a0eb200dc37f00c60aac1d68b1d155500461db83b10a3100160018011001e013c004839501d6006a000c0030022013c00483950002031c002801f07b500162d985bd0a821494002401f880a0192000c001003b005c0404001809e003c043801100120c5c1a1839f026e000404a85230a36147c29083fd0a6a294c00e80bd00a6) (ReplayFast.packedGroup 1 0x2005404f80010006001c0008009001600cc002806d00b6010a002c005002e020428a8a77016600f2004c001001e06fc0054003820a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16107 : (runProg 6 (evenMask 217) (s16107,get4 s16107 0) p16107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  intro h8 h14 h16 h21 h38 h46 h52 h72 h80 h85 h99 h108 h116 h120 h128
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
  have good : Claims4 f s16107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6263 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z7657 u88 88) u99 99) u118 118),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,Z2435,Z3875⟩,⟨⟨(R u72 Z184 72),(R (R Z6813 u21 21) u85 85),(R u72 Z184 72),(R u72 Z184 72)⟩,(R Z1468 u21 21),(R u121 Z2941 121),Z4272⟩,⟨⟨Z565,(R Z7140 u99 99),Z565,Z565⟩,Z1617,(R u128 (R u120 Z3304 120) 128),Z4572⟩,⟨⟨Z894,(R (R Z7395 u118 118) u119 119),Z894,Z894⟩,(R (R Z2032 u38 38) u56 56),Z3635,(R Z5114 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7773 u99 99) u104 104) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u116 Z2570 116),Z4064⟩,⟨⟨Z300,Z6918,Z300,Z300⟩,Z1509,(R u121 Z2979 121),Z4344⟩,⟨⟨Z647,(R (R (R Z7218 u21 21) u85 85) u99 99),Z647,Z647⟩,Z1755,Z3376,Z4668⟩,⟨⟨Z934,(R Z7513 u99 99),Z934,Z934⟩,(R Z2168 u110 110),Z3691,(R Z5170 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6564 u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1357,(R u120 (R u116 Z2680 116) 120),(R Z4136 u14 14)⟩,⟨⟨(R u65 Z443 65),(R Z6993 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1539,Z3105,Z4428⟩,⟨⟨(R u16 Z726 16),(R Z7284 u118 118),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u116 (R u108 Z1858 108) 116),Z3441,Z4991⟩,⟨⟨(R Z1011 u52 52),(R (R (R (R Z7570 u21 21) u85 85) u88 88) u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R u108 Z2274 108) u124 124),Z3756,Z5432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6750,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1393 91),Z2824,Z4204⟩,⟨⟨Z500,(R Z7087 u104 104),Z500,Z500⟩,(R u27 Z1566 27),(R Z3180 u64 64),(R Z4504 u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z7334 u88 88) u99 99),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1898 101),Z3566,(R Z5087 u14 14)⟩,⟨⟨Z1111,(R (R (R (R Z7602 u21 21) u85 85) u99 99) u118 118),Z1111,Z1111⟩,(R u46 (R (R Z2355 u14 14) u38 38) 46),Z3824,Z6064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6366 u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1203,(R (R (R Z7685 u88 88) u118 118) u119 119),Z1203,Z1203⟩,(R u46 (R u16 Z2450 16) 46),Z3881⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z6829,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1476,Z2946,Z4288⟩,⟨⟨(R Z589 u44 44),(R (R Z7170 u118 118) u119 119),(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R Z1653 u80 80) u88 88),Z3317,Z4596⟩,⟨⟨Z906,(R (R (R Z7492 u21 21) u85 85) u99 99),Z906,Z906⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3642,(R (R Z5135 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6430 u21 21) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1324,(R (R (R Z7794 u99 99) u118 118) u119 119),Z1324,Z1324⟩,(R u116 Z2583 116),Z4080⟩,⟨⟨(R u72 Z331 72),(R (R Z6946 u21 21) u85 85),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1518,(R Z2998 u124 124),Z4364⟩,⟨⟨Z669,(R Z7228 u88 88),Z669,Z669⟩,Z1763,Z3384,Z4688⟩,⟨⟨(R u27 Z945 27),(R (R Z7531 u99 99) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2203 108),Z3707,(R Z5176 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6620 u104 104) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1377 27),(R (R u116 Z2697 116) u124 124),(R Z4150 u14 14)⟩,⟨⟨Z462,(R (R Z7007 u99 99) u119 119),Z462,Z462⟩,Z1546,(R u57 Z3112 57),Z4448⟩,⟨⟨(R u16 Z731 16),(R Z7311 u99 99),(R u16 Z731 16),(R u16 Z731 16)⟩,(R u37 Z1879 37),Z3472,(R Z5064 u14 14)⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u46 (R u37 Z2281 37) 46),Z3783,Z5462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6765,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1398 27),(R Z2829 u56 56),Z4220⟩,⟨⟨Z507,(R (R Z7097 u21 21) u85 85),Z507,Z507⟩,(R u91 Z1584 91),Z3211,Z4520⟩,⟨⟨(R u16 Z784 16),Z7343,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u101 Z1938 101),Z3575,(R Z5093 u14 14)⟩,⟨⟨Z1115,(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),Z1115,Z1115⟩,Z2392,Z3839,(R (R Z6118 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6389 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z7736 u99 99),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2541,Z3914⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6854 u99 99) u119 119),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R Z1498 u85 85),(R u57 Z2950 57),Z4308⟩,⟨⟨(R u108 Z606 108),(R Z7180 u104 104),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u101 (R u65 Z1692 65) 101),Z3339,Z4620⟩,⟨⟨Z920,(R (R (R Z7499 u21 21) u85 85) u119 119),Z920,Z920⟩,(R u121 Z2106 121),Z3661,(R Z5150 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6440 u21 21) u85 85) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,(R (R Z7846 u118 118) u119 119),Z1344,Z1344⟩,Z2613,Z4100⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R Z6962 u21 21) u85 85) u99 99),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,Z1528,(R u57 (R u27 Z3014 27) 57),Z4384⟩,⟨⟨Z705,Z7238,Z705,Z705⟩,Z1787,Z3390,Z4708⟩,⟨⟨(R u91 Z967 91),(R Z7541 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2253 108),Z3724,(R Z5181 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6684 u119 119),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1381 91),(R u37 Z2714 37),(R Z4168 u14 14)⟩,⟨⟨(R Z482 u14 14),Z7039,(R Z482 u14 14),(R Z482 u14 14)⟩,Z1552,(R u121 Z3138 121),Z4468⟩,⟨⟨Z761,(R (R Z7321 u21 21) u85 85),Z761,Z761⟩,(R (R u37 Z1888 37) u38 38),Z3508,(R Z5071 u14 14)⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7586 u21 21) u85 85) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z2317 101),Z3810,Z5934⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6777 u119 119),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1403 27),(R u57 Z2929 57),Z4236⟩,⟨⟨Z512,(R (R (R Z7105 u21 21) u85 85) u119 119),Z512,Z512⟩,(R u91 Z1591 91),(R Z3234 u64 64),Z4536⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z7360 u119 119),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,(R u37 Z1962 37),Z3599,(R Z5100 u14 14)⟩,⟨⟨(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R Z7641 u88 88) u119 119),(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,Z2404,Z3860,(R (R Z6182 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6406 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7760 u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2559,Z3946⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R Z6888 u21 21) u85 85),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,Z1502,(R u57 Z2954 57),Z4328⟩,⟨⟨Z618,(R Z7212 u118 118),Z618,Z618⟩,Z1726,Z3359,Z4648⟩,⟨⟨Z930,(R Z7507 u88 88),Z930,Z930⟩,(R u46 Z2134 46),Z3668,(R Z5159 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6540 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1352,(R Z2619 u52 52),Z4120⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R Z6969 u21 21) u85 85) u119 119),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,Z1534,(R u121 (R u91 Z3041 91) 121),Z4404⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z7257 u99 99) u104 104),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,Z1822,Z3420,(R Z4910 u14 14)⟩,⟨⟨Z985,(R (R Z7564 u118 118) u119 119),Z985,Z985⟩,(R u108 Z2264 108),Z3746,Z5214⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6729 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1387 91),(R (R Z2777 u38 38) u56 56),(R Z4188 u14 14)⟩,⟨⟨Z489,(R (R Z7055 u21 21) u85 85),Z489,Z489⟩,(R u27 Z1559 27),(R u46 Z3166 46),Z4484⟩,⟨⟨Z768,(R (R (R Z7329 u21 21) u85 85) u118 118),Z768,Z768⟩,(R u101 Z1892 101),Z3550,(R Z5079 u14 14)⟩,⟨⟨Z1106,(R (R (R Z7594 u21 21) u85 85) u118 118),Z1106,Z1106⟩,(R u46 Z2341 46),Z3816,(R Z5996 u99 99)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z6807 u21 21) u85 85),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u91 Z1425 91),(R u121 Z2934 121),Z4256⟩,⟨⟨(R u91 Z544 91),(R Z7129 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1598 91),(R Z3263 u119 119),Z4556⟩,⟨⟨(R u65 Z866 65),(R Z7372 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1972 37),Z3619,(R Z5108 u14 14)⟩,⟨⟨Z1157,(R (R Z7649 u88 88) u118 118),Z1157,Z1157⟩,Z2431,Z3864,(R Z6204 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6350 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R (R Z7658 u88 88) u99 99) u119 119),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u46 Z2437 46),Z3876⟩,⟨⟨(R u72 Z185 72),(R (R (R Z6815 u21 21) u85 85) u118 118),(R u72 Z185 72),(R u72 Z185 72)⟩,(R Z1469 u21 21),(R u121 Z2942 121),Z4276⟩,⟨⟨(R u16 Z570 16),(R (R Z7142 u99 99) u118 118),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u16 Z1620 16),(R u128 (R u120 Z3305 120) 128),(R Z4580 u124 124)⟩,⟨⟨Z896,(R (R (R Z7489 u21 21) u85 85) u88 88),Z896,Z896⟩,(R (R Z2033 u8 8) u38 38),Z3637,(R Z5129 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7774 u99 99) u104 104) u119 119),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u116 Z2571 116),Z4068⟩,⟨⟨(R Z322 u8 8),(R (R Z6919 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1511,(R u121 Z2980 121),Z4348⟩,⟨⟨Z665,(R (R (R Z7219 u21 21) u85 85) u104 104),Z665,Z665⟩,Z1760,Z3378,Z4672⟩,⟨⟨Z935,(R Z7523 u104 104),Z935,Z935⟩,Z2170,Z3692,(R Z5172 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6572 u99 99) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1358,(R u120 (R u116 Z2685 116) 120),(R Z4140 u14 14)⟩,⟨⟨(R u65 Z450 65),Z6996,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1540,(R u57 Z3106 57),Z4432⟩,⟨⟨(R u16 Z727 16),(R (R Z7290 u118 118) u119 119),(R u16 Z727 16),(R u16 Z727 16)⟩,(R u108 Z1859 108),Z3443,(R Z5058 u14 14)⟩,⟨⟨(R Z1013 u52 52),(R (R (R (R Z7575 u21 21) u85 85) u88 88) u118 118),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R (R u108 Z2275 108) u124 124),Z3775,Z5441⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6751 u21 21) u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1395 27),Z2825,Z4208⟩,⟨⟨Z501,(R Z7092 u118 118),Z501,Z501⟩,(R u27 Z1571 27),(R u128 Z3188 128),Z4508⟩,⟨⟨(R Z774 u80 80),(R Z7338 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 Z1899 101),Z3568,(R Z5088 u14 14)⟩,⟨⟨Z1112,(R (R (R (R Z7603 u21 21) u85 85) u99 99) u119 119),Z1112,Z1112⟩,Z2382,Z3830,Z6113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6368 u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1206,(R Z7688 u99 99),Z1206,Z1206⟩,(R u128 (R u108 Z2467 108) 128),Z3883⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z6834,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1483,(R u57 Z2947 57),Z4292⟩,⟨⟨Z593,(R (R Z7175 u21 21) u85 85),Z593,Z593⟩,Z1659,Z3321,Z4600⟩,⟨⟨Z908,(R (R (R Z7493 u21 21) u85 85) u104 104),Z908,Z908⟩,(R u57 Z2067 57),Z3645,(R Z5136 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z6437 u21 21) u85 85) u118 118),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1329,(R (R Z7809 u104 104) u118 118),Z1329,Z1329⟩,(R Z2592 u118 118),Z4084⟩,⟨⟨(R u72 Z334 72),(R (R (R Z6959 u21 21) u85 85) u88 88),(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1524 u14 14),Z2999,Z4368⟩,⟨⟨Z670,(R Z7233 u88 88),Z670,Z670⟩,Z1771,Z3385,Z4692⟩,⟨⟨(R u27 Z954 27),(R Z7534 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2222 u99 99),Z3716,(R Z5177 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6622 u104 104) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1378 91),(R u37 Z2703 37),(R Z4152 u14 14)⟩,⟨⟨Z475,(R (R Z7013 u104 104) u118 118),Z475,Z475⟩,Z1548,(R u57 Z3117 57),Z4452⟩,⟨⟨(R u16 Z732 16),(R Z7312 u104 104),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u37 Z1880 37),Z3475,(R Z5066 u14 14)⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u46 (R u37 Z2284 37) 46),Z3784,Z5487⟩⟩,⟨⟨⟨Z141,(R (R Z6766 u21 21) u85 85),Z141,Z141⟩,(R u27 Z1399 27),(R Z2830 u56 56),Z4224⟩,⟨⟨Z508,(R (R (R Z7098 u21 21) u85 85) u99 99),Z508,Z508⟩,(R u91 Z1585 91),Z3225,Z4524⟩,⟨⟨(R u16 Z787 16),(R Z7353 u99 99),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u37 Z1959 37),Z3579,(R Z5095 u14 14)⟩,⟨⟨Z1138,(R (R (R (R Z7630 u21 21) u85 85) u118 118) u119 119),Z1138,Z1138⟩,Z2394,Z3854,(R (R Z6120 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6391 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7739 u99 99) u119 119),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2548,Z3926⟩,⟨⟨Z247,(R Z6875 u118 118),Z247,Z247⟩,(R Z1499 u85 85),(R u57 Z2951 57),Z4312⟩,⟨⟨(R u108 Z607 108),(R (R Z7202 u21 21) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u101 (R u65 Z1703 65) 101),Z3341,Z4624⟩,⟨⟨Z924,(R Z7502 u88 88),Z924,Z924⟩,Z2112,Z3663,(R (R Z5154 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6456 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1345,(R Z2615 u52 52),Z4104⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z6963 u21 21) u85 85) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,Z1529,(R u57 (R u27 Z3015 27) 57),Z4388⟩,⟨⟨Z714,Z7252,Z714,Z714⟩,Z1788,Z3413,(R Z4724 u124 124)⟩,⟨⟨(R u91 Z970 91),(R (R Z7543 u104 104) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z2256 108),Z3742,(R Z5182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6704 u118 118) u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1383 91),Z2771,(R Z4172 u14 14)⟩,⟨⟨(R Z484 u14 14),(R (R Z7040 u21 21) u85 85),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1553,(R u121 Z3144 121),Z4472⟩,⟨⟨Z763,(R (R Z7322 u21 21) u85 85),Z763,Z763⟩,(R u101 Z1889 101),Z3512,(R Z5073 u14 14)⟩,⟨⟨(R u116 Z1035 116),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z2320 101),Z3811,(R Z5942 u118 118)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6793 u21 21) u85 85),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u27 Z1404 27),(R u121 Z2930 121),(R Z4244 u124 124)⟩,⟨⟨(R u27 Z518 27),(R Z7108 u88 88),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1592 91),(R u128 Z3240 128),(R Z4544 u124 124)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z7362 u99 99) u104 104),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R u37 Z1969 37),Z3603,(R Z5101 u14 14)⟩,⟨⟨(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R Z7643 u88 88) u99 99),(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,Z2427,Z3861,(R (R Z6184 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6408 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7761 u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2560,Z3950⟩,⟨⟨(R u72 Z287 72),Z6891,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1504,(R u57 Z2955 57),Z4332⟩,⟨⟨(R Z640 u14 14),(R (R (R Z7215 u21 21) u85 85) u88 88),(R Z640 u14 14),(R Z640 u14 14)⟩,(R Z1734 u38 38),Z3372,Z4652⟩,⟨⟨Z931,(R (R Z7509 u88 88) u118 118),Z931,Z931⟩,(R u46 Z2135 46),Z3670,(R (R Z5162 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6552,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1354,(R (R Z2646 u99 99) u119 119),(R Z4128 u14 14)⟩,⟨⟨Z406,(R (R Z6973 u88 88) u99 99),Z406,Z406⟩,Z1536,(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z4412 u124 124)⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z7262 u99 99) u118 118),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,Z1825,Z3432,Z4937⟩,⟨⟨Z989,(R (R (R Z7567 u21 21) u85 85) u88 88),Z989,Z989⟩,(R u108 Z2267 108),Z3747,Z5221⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6734,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1388 91),(R (R Z2779 u38 38) u56 56),Z4192⟩,⟨⟨Z497,(R (R Z7082 u21 21) u85 85),Z497,Z497⟩,(R u27 Z1560 27),(R u46 Z3175 46),Z4488⟩,⟨⟨Z770,(R (R (R Z7330 u21 21) u85 85) u119 119),Z770,Z770⟩,(R u101 Z1893 101),Z3551,(R Z5081 u14 14)⟩,⟨⟨Z1107,(R (R (R Z7595 u21 21) u85 85) u119 119),Z1107,Z1107⟩,(R u46 (R (R Z2351 u14 14) u38 38) 46),Z3817,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z6808 u21 21) u85 85),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u91 Z1426 91),(R u121 Z2935 121),Z4260⟩,⟨⟨(R u91 Z548 91),Z7132,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1603,(R u128 (R u120 Z3292 120) 128),Z4560⟩,⟨⟨(R u65 Z872 65),(R (R Z7374 u104 104) u118 118),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1973 37),Z3620,(R Z5109 u14 14)⟩,⟨⟨Z1158,(R (R Z7650 u88 88) u119 119),Z1158,Z1158⟩,Z2432,Z3866,Z6238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6352 u21 21) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R (R Z7664 u88 88) u104 104) u118 118),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u46 (R u16 Z2439 16) 46),Z3879⟩,⟨⟨Z191,(R (R (R Z6816 u21 21) u85 85) u119 119),Z191,Z191⟩,Z1470,(R u121 Z2943 121),Z4280⟩,⟨⟨(R u16 Z576 16),(R (R Z7143 u99 99) u119 119),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1628 u64 64),(R u128 (R u120 Z3310 120) 128),Z4584⟩,⟨⟨Z898,(R (R Z7490 u21 21) u85 85),Z898,Z898⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3639,(R Z5131 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7788 u99 99) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u116 Z2581 116),Z4072⟩,⟨⟨(R Z323 u8 8),Z6927,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1513,(R u121 Z2981 121),Z4352⟩,⟨⟨Z666,(R (R (R Z7224 u21 21) u85 85) u118 118),Z666,Z666⟩,Z1761,Z3380,Z4676⟩,⟨⟨Z936,Z7526,Z936,Z936⟩,(R Z2193 u44 44),Z3694,(R Z5173 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6592 u99 99) u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1371 27),(R u120 (R u116 Z2686 116) 120),(R Z4144 u14 14)⟩,⟨⟨Z455,(R Z6999 u119 119),Z455,Z455⟩,Z1543,(R u57 Z3110 57),Z4436⟩,⟨⟨(R u16 Z728 16),(R (R Z7307 u21 21) u85 85),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u116 Z1860 116),Z3446,(R Z5059 u14 14)⟩,⟨⟨(R Z1014 u52 52),(R (R (R (R Z7576 u21 21) u85 85) u88 88) u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2276,Z3776,Z5443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6753,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1396 27),Z2826,Z4212⟩,⟨⟨Z504,(R (R (R Z7095 u21 21) u85 85) u88 88),Z504,Z504⟩,(R u27 Z1572 27),(R u128 Z3197 128),Z4512⟩,⟨⟨(R Z775 u80 80),(R (R Z7340 u88 88) u118 118),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 Z1902 101),Z3570,(R Z5089 u14 14)⟩,⟨⟨Z1113,(R (R (R Z7607 u21 21) u85 85) u104 104),Z1113,Z1113⟩,Z2388,Z3833,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6370 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1212,(R Z7695 u119 119),Z1212,Z1212⟩,(R u57 Z2490 57),Z3884⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6843,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1495 u85 85),(R u57 Z2948 57),Z4296⟩,⟨⟨(R u108 Z600 108),(R Z7176 u88 88),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u37 (R u1 Z1666 1) 37),Z3327,(R Z4612 u124 124)⟩,⟨⟨Z914,(R (R Z7496 u21 21) u85 85),Z914,Z914⟩,(R u121 Z2093 121),Z3652,(R Z5141 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z6438 u21 21) u85 85) u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,(R (R Z7810 u104 104) u119 119),Z1330,Z1330⟩,Z2594,Z4092⟩,⟨⟨Z352,(R (R Z6960 u21 21) u85 85),Z352,Z352⟩,(R Z1526 u14 14),(R u57 (R u27 Z3003 27) 57),Z4372⟩,⟨⟨Z702,(R (R Z7235 u88 88) u118 118),Z702,Z702⟩,Z1773,Z3386,(R Z4700 u124 124)⟩,⟨⟨(R u27 Z956 27),(R (R Z7536 u99 99) u118 118),(R u27 Z956 27),(R u27 Z956 27)⟩,(R u108 Z2250 108),Z3718,(R Z5178 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6624 u104 104) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1379 91),(R u37 Z2706 37),(R Z4156 u14 14)⟩,⟨⟨(R Z480 u14 14),(R Z7029 u119 119),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1549,(R u57 Z3118 57),(R Z4460 u124 124)⟩,⟨⟨(R u16 Z733 16),(R Z7317 u118 118),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u37 Z1881 37),Z3489,(R Z5067 u14 14)⟩,⟨⟨Z1029,(R (R Z7583 u21 21) u85 85),Z1029,Z1029⟩,(R u46 (R u37 Z2285 37) 46),Z3786,Z5587⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6768,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1400 27),(R u57 Z2923 57),Z4228⟩,⟨⟨Z510,(R (R (R Z7099 u21 21) u85 85) u104 104),Z510,Z510⟩,(R u91 Z1586 91),(R Z3232 u64 64),Z4528⟩,⟨⟨(R u16 Z796 16),(R Z7354 u104 104),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u37 Z1960 37),Z3589,(R Z5096 u14 14)⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R Z7633 u88 88),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,Z2398,Z3858,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6392 u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7743 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2551,Z3930⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z6876 u119 119),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,Z1500,(R u57 Z2952 57),Z4316⟩,⟨⟨(R u108 Z611 108),(R Z7203 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u101 (R u65 Z1704 65) 101),Z3352,Z4628⟩,⟨⟨Z927,(R (R Z7503 u88 88) u99 99),Z927,Z927⟩,Z2117,Z3665,(R Z5155 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6464 u88 88) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1347,(R Z2616 u52 52),(R Z4112 u124 124)⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z6966 u21 21) u85 85),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,Z1531,(R u121 (R u91 Z3038 91) 121),Z4396⟩,⟨⟨(R Z718 u80 80),(R Z7254 u118 118),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1818,Z3415,(R Z4728 u124 124)⟩,⟨⟨(R u91 Z973 91),(R (R Z7544 u104 104) u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2258 108),Z3743,(R (R Z5190 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6718 u21 21) u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1384 91),(R (R Z2774 u38 38) u56 56),(R (R Z4180 u14 14) u124 124)⟩,⟨⟨(R Z485 u14 14),(R Z7050 u118 118),(R Z485 u14 14),(R Z485 u14 14)⟩,(R u27 Z1554 27),Z3155,Z4476⟩,⟨⟨Z764,(R (R (R Z7323 u21 21) u85 85) u99 99),Z764,Z764⟩,(R u101 Z1890 101),Z3545,(R Z5076 u14 14)⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2322 101),Z3813,Z5974⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6801,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1421 91),(R u121 Z2931 121),Z4248⟩,⟨⟨(R u27 Z522 27),(R (R Z7109 u88 88) u99 99),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1596 91),(R u128 Z3241 128),Z4548⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z7367 u99 99) u118 118),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,(R u37 Z1970 37),Z3613,(R Z5103 u14 14)⟩,⟨⟨(R (R Z1147 u88 88) u118 118),(R (R Z7644 u88 88) u104 104),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,Z2429,Z3862,(R Z6198 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6410 u21 21) u85 85),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7766 u118 118) u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2563 u52 52),(R Z4052 u14 14)⟩,⟨⟨(R u72 Z289 72),(R (R Z6904 u21 21) u85 85),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1505,(R u121 Z2977 121),Z4336⟩,⟨⟨(R Z642 u14 14),(R (R Z7216 u21 21) u85 85),(R Z642 u14 14),(R Z642 u14 14)⟩,(R Z1735 u38 38),Z3373,Z4656⟩,⟨⟨Z932,(R (R Z7510 u88 88) u119 119),Z932,Z932⟩,(R Z2141 u44 44),Z3689,(R Z5163 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6557 u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1355,(R u120 (R u116 Z2674 116) 120),(R Z4132 u14 14)⟩,⟨⟨(R u1 Z411 1),(R (R Z6974 u88 88) u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1537,(R (R Z3076 u44 44) u52 52),Z4416⟩,⟨⟨Z724,(R (R Z7269 u104 104) u118 118),Z724,Z724⟩,Z1831,Z3433,Z4980⟩,⟨⟨Z995,(R (R (R Z7568 u21 21) u85 85) u88 88),Z995,Z995⟩,(R (R u108 Z2270 108) u124 124),Z3749,Z5341⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6740 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1390 91),Z2819,Z4196⟩,⟨⟨Z498,(R Z7083 u88 88),Z498,Z498⟩,(R u27 Z1564 27),(R u46 Z3177 46),Z4492⟩,⟨⟨(R Z771 u80 80),(R Z7332 u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u101 Z1894 101),Z3563,(R Z5082 u14 14)⟩,⟨⟨Z1108,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z1108,Z1108⟩,(R u46 (R (R Z2353 u14 14) u38 38) 46),Z3818,Z6037⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u91 Z1428 91),(R u121 Z2936 121),Z4264⟩,⟨⟨(R u91 Z554 91),(R Z7134 u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1606,(R u128 (R u120 Z3298 120) 128),Z4564⟩,⟨⟨Z883,(R (R Z7375 u104 104) u119 119),Z883,Z883⟩,(R u37 Z1974 37),Z3632,(R (R Z5112 u14 14) u124 124)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z7652 u88 88) u99 99) u104 104),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,Z2433,Z3868,(R (R Z6242 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6364,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1202,(R (R Z7680 u88 88) u119 119),Z1202,Z1202⟩,(R u16 Z2444 16),Z3880⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6819 u88 88),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1473 u21 21),(R u121 Z2945 121),Z4284⟩,⟨⟨(R u16 Z582 16),(R (R Z7149 u104 104) u118 118),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u128 Z1636 128),(R u128 (R Z3313 u124 124) 128),Z4588⟩,⟨⟨Z901,(R (R Z7491 u21 21) u85 85),Z901,Z901⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3641,(R Z5132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z7789 u99 99) u119 119),Z1307,Z1307⟩,(R u116 Z2582 116),Z4076⟩,⟨⟨(R Z324 u8 8),(R Z6930 u119 119),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1515,(R u121 Z2982 121),(R Z4360 u124 124)⟩,⟨⟨Z668,(R (R (R Z7225 u21 21) u85 85) u119 119),Z668,Z668⟩,Z1762,Z3382,(R Z4684 u124 124)⟩,⟨⟨(R u27 Z941 27),(R Z7528 u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2194 u44 44),Z3696,(R (R Z5175 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6612 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z1374 27),(R u120 (R u116 Z2692 116) 120),(R Z4148 u14 14)⟩,⟨⟨Z459,(R (R Z7006 u99 99) u118 118),Z459,Z459⟩,Z1545,(R u57 Z3111 57),Z4444⟩,⟨⟨(R u16 Z729 16),(R Z7308 u88 88),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u116 (R u108 Z1864 108) 116),Z3470,(R Z5062 u14 14)⟩,⟨⟨Z1018,(R (R Z7578 u21 21) u85 85),Z1018,Z1018⟩,(R u46 (R u37 Z2278 37) 46),Z3780,Z5452⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6762 u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1397 27),(R Z2827 u56 56),Z4216⟩,⟨⟨Z506,(R (R Z7096 u21 21) u85 85),Z506,Z506⟩,(R u91 Z1580 91),(R (R Z3209 u110 110) u118 118),Z4516⟩,⟨⟨(R u16 Z783 16),(R (R Z7341 u88 88) u119 119),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u101 Z1903 101),Z3572,(R Z5090 u14 14)⟩,⟨⟨Z1114,(R (R (R (R Z7609 u21 21) u85 85) u104 104) u118 118),Z1114,Z1114⟩,Z2389,Z3835,Z6115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6372 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7733 u99 99) u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u121 Z2523 121),Z3886⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6846 u119 119),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1496,(R u57 Z2949 57),(R Z4304 u124 124)⟩,⟨⟨Z605,Z7178,Z605,Z605⟩,(R u37 (R u1 Z1672 1) 37),Z3337,Z4616⟩,⟨⟨Z918,(R (R (R Z7498 u21 21) u85 85) u118 118),Z918,Z918⟩,(R u121 Z2100 121),Z3656,(R Z5148 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6439 u21 21) u85 85) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1331,(R (R (R Z7815 u104 104) u118 118) u119 119),Z1331,Z1331⟩,Z2606,Z4096⟩,⟨⟨(R u72 Z380 72),(R (R Z6961 u21 21) u85 85),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1527,(R u57 (R u27 Z3012 27) 57),Z4380⟩,⟨⟨Z703,(R (R Z7236 u88 88) u119 119),Z703,Z703⟩,Z1775,Z3388,Z4704⟩,⟨⟨(R u91 Z964 91),(R (R Z7537 u99 99) u119 119),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2251 108),Z3721,(R (R Z5180 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6680 u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1380 91),(R u37 Z2708 37),(R Z4164 u14 14)⟩,⟨⟨(R Z481 u14 14),(R (R Z7034 u118 118) u119 119),(R Z481 u14 14),(R Z481 u14 14)⟩,Z1551,(R u121 Z3132 121),Z4464⟩,⟨⟨Z737,(R (R (R Z7320 u21 21) u85 85) u88 88),Z737,Z737⟩,(R u37 Z1885 37),Z3495,(R (R Z5070 u14 14) u124 124)⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z7585 u21 21) u85 85) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u37 Z2291 37),Z3789,Z5602⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6769,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1401 27),(R u57 Z2924 57),Z4232⟩,⟨⟨Z511,(R (R (R Z7104 u21 21) u85 85) u118 118),Z511,Z511⟩,(R u91 Z1590 91),(R Z3233 u64 64),Z4532⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z7359 u118 118),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,(R u37 Z1961 37),Z3596,(R (R Z5099 u14 14) u124 124)⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R Z7634 u88 88) u99 99),(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,Z2401,Z3859,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6402 u21 21) u85 85) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7746 u104 104) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2558,Z3934⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6887,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1501,(R u57 Z2953 57),Z4320⟩,⟨⟨(R Z612 u80 80),(R Z7207 u104 104),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1712,Z3353,(R Z4640 u124 124)⟩,⟨⟨Z929,(R (R Z7504 u88 88) u104 104),Z929,Z929⟩,(R u46 Z2122 46),Z3666,(R Z5158 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6476 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1350,(R Z2618 u52 52),Z4116⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R Z6968 u21 21) u85 85) u118 118),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,Z1532,(R u121 (R u91 Z3040 91) 121),Z4400⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z7255 u119 119),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z1819,Z3417,(R Z4905 u14 14)⟩,⟨⟨(R u91 Z980 91),(R Z7558 u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2262 108),Z3745,(R Z5192 u14 14)⟩⟩,⟨⟨⟨Z88,(R Z6728 u118 118),Z88,Z88⟩,(R u91 Z1385 91),(R (R Z2776 u38 38) u56 56),(R Z4184 u14 14)⟩,⟨⟨Z488,Z7054,Z488,Z488⟩,(R u27 Z1558 27),Z3158,Z4480⟩,⟨⟨Z765,(R (R (R Z7324 u21 21) u85 85) u104 104),Z765,Z765⟩,(R u101 Z1891 101),Z3546,(R Z5078 u14 14)⟩,⟨⟨Z1095,(R (R Z7592 u21 21) u85 85),Z1095,Z1095⟩,(R u46 Z2332 46),Z3814,(R (R Z5978 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u91 Z1423 91),(R u121 Z2933 121),Z4252⟩,⟨⟨(R u27 Z531 27),(R (R Z7115 u88 88) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1597 91),(R u128 Z3247 128),Z4552⟩,⟨⟨(R u65 Z859 65),(R (R Z7368 u99 99) u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1971 37),Z3616,(R Z5106 u14 14)⟩,⟨⟨Z1148,(R Z7647 u88 88),Z1148,Z1148⟩,Z2430,Z3863,(R Z6200 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7771 u99 99) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2565 u52 52),Z4056⟩,⟨⟨Z298,(R Z6914 u118 118),Z298,Z298⟩,Z1507,(R u121 Z2978 121),Z4340⟩,⟨⟨(R Z643 u14 14),(R (R Z7217 u21 21) u85 85),(R Z643 u14 14),(R Z643 u14 14)⟩,(R Z1737 u38 38),Z3375,(R Z4664 u124 124)⟩,⟨⟨Z933,Z7512,Z933,Z933⟩,(R u108 Z2158 108),Z3690,(R Z5164 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6559 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1356,(R u120 (R u116 Z2679 116) 120),(R Z4135 u14 14)⟩,⟨⟨(R u65 Z437 65),(R Z6983 u99 99),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1538,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4424⟩,⟨⟨(R u16 Z725 16),(R (R Z7270 u104 104) u119 119),(R u16 Z725 16),(R u16 Z725 16)⟩,(R (R Z1844 u44 44) u52 52),Z3437,(R Z4988 u124 124)⟩,⟨⟨Z1001,(R (R (R (R Z7569 u21 21) u85 85) u88 88) u99 99),Z1001,Z1001⟩,(R (R u108 Z2272 108) u124 124),Z3750,Z5431⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6745 u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1391 91),Z2821,Z4200⟩,⟨⟨Z499,(R Z7086 u99 99),Z499,Z499⟩,(R u27 Z1565 27),(R u46 Z3178 46),Z4496⟩,⟨⟨(R Z772 u80 80),(R Z7333 u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 Z1895 101),Z3564,(R Z5086 u14 14)⟩,⟨⟨Z1110,(R (R (R Z7600 u21 21) u85 85) u99 99),Z1110,Z1110⟩,(R u46 (R (R Z2354 u14 14) u38 38) 46),Z3823,Z6039⟩⟩,⟨⟨⟨Z182,(R (R (R Z6810 u21 21) u85 85) u104 104),Z182,Z182⟩,Z1447,(R u121 Z2939 121),Z4268⟩,⟨⟨(R u91 Z557 91),(R (R Z7137 u99 99) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1608,(R u128 (R u120 Z3299 120) 128),Z4568⟩,⟨⟨Z892,(R Z7389 u118 118),Z892,Z892⟩,(R u101 Z1999 101),Z3633,(R Z5113 u14 14)⟩,⟨⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R Z7655 u88 88) u99 99),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,Z2434,Z3874,(R Z6261 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16107 ok16107)
