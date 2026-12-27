import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 990899678751719492) (lf 57349)) (node (lf 8265006124671624773776) (lf 1135023667417153620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819226783) (lf 882803942785318926) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 8707745985290935238668) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 3539315) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 1008900884195442732) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679555) (lf 1112519961656279088) (lf 1679555) (lf 1679555)) (node (lf 1076488969238724782) (lf 999877188910710798) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 1134990678310223896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 9297996768450533867548) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 882783596853706760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 8191147090228696973344) (lf 16712114361) (lf 16712114361))) (node (node (lf 18144022421519) (lf 1008913530458210348) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004373065261234) (lf 9371954901322555981888) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 120952453726216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034753) (lf 13153992772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335431) (lf 3195205) (lf 999907977518104646) (lf 1335431)) (node (lf 95119098552483) (lf 1144037459983581280) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 1112497969947000858) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023721) (lf 8781713105571002810380) (lf 15504023721) (lf 15504023721))) (node (node (lf 113810124972175) (lf 83572548526104) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877763625100) (lf 1116998270368809024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758931085) (lf 990900781685899334) (lf 13758931085) (lf 13758931085)) (node (lf 1007667) (lf 8707601877799440515098) (lf 1007667) (lf 1007667))) (node (node (lf 102815008792731) (lf 878307490923020316) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675319574692) (lf 6641602572536254922782) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868569) (lf 1062934181702746120) (lf 16711868569) (lf 16711868569)) (node (lf 9372081034554964132026) (lf 87969520812064) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282383) (lf 864790093830291508) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 98415686025224) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699612375) (lf 6051171644292049518604) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 1048656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 1071978765695696990) (lf 4630618117)) (node (lf 3154452519) (lf 702645114417414168) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 12013830180) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 7231862345302922264590) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 116561319952468) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 6641530511643681980440) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 129754385449040) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 8117450182627737239578) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 864777999202385950) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023615) (lf 8264979109117012951084) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 90168543707144) (lf 8255168603) (lf 8255168603)) (node (lf 139104127525053) (lf 11006902308) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 963872584167505978) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 7986610184) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555735073) (lf 87970325725196) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293461) (lf 8191246178216592326704) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 1144000076923781148) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575865442498) (lf 1466448) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135037413930598572) (lf 8117414147233648443406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981046451145162756) (lf 878287699444989976) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783085) (lf 9371657643955939688476) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820755) (lf 693631310173929480) (lf 6241820755) (lf 6241820755)) (node (lf 16980549813) (lf 8707854079378573721626) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186381) (lf 1008898684836642856) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622745) (lf 8265006135112823734324) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 1062946276330831880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1148553160883421374) (lf 103365904662576) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 1035933476740448320) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 882803942651101196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520101) (lf 120955675049996) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326241) (lf 8117459208518689669180) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 8781713136357328388164) (lf 548871)) (node (lf 15235063971) (lf 1117010364661170262) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 999897533097164814) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 8191246158425383026700) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 864786795630952494) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 1112497972765573188) (lf 1695939) (lf 1695939)) (node (lf 8657952877) (lf 8781650056275731136526) (lf 8657952877) (lf 8657952877))) (node (node (lf 3825410057) (lf 711654512359882780) (lf 3825410057) (lf 3825410057)) (node (lf 1532083) (lf 9150449837458353291292) (lf 1532083) (lf 1532083)) (node (lf 14430134471) (lf 999877188910170120) (lf 14430134471) (lf 14430134471)) (node (lf 8389615723) (lf 8707709967489032486944) (lf 8389615723) (lf 8389615723))) (node (node (lf 17044242358287) (lf 1135001673426501676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9298276022413756923988) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 8590589960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 130855037943876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1062970465587003472) (lf 1597579)) (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288670369) (lf 990890334647713818) (lf 106115288670369) (lf 106115288670369)) (node (lf 136354878750888) (lf 6936669404126758780942) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7600842271574581174410) (lf 107212853870620) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026049777679) (lf 1008923973939626070) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1062958375723958342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 108861986488346) (lf 2056437) (lf 2056437))) (node (node (lf 8043492070650799079562) (lf 1008892087766876188) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 417815) (lf 9371954882630858309662) (lf 417815) (lf 417815)) (node (lf 16711950489) (lf 846764694902669320) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492573) (lf 8781650066171335786528) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218076311) (lf 1008905281906409524) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810909) (lf 98417028366344) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 639588118269378572) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293453) (lf 129757271130206) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 756690508969213980) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 990890335318802468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1126030764565946594) (lf 107761669537806) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1812127763) (lf 123158389719136) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 130853897093200) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 882790197950447642) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093911069) (lf 1008913529518686238) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361316282518) (lf 9371909854331165917228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 13288128520) (lf 16846135515) (lf 16846135515)) (node (lf 1139548160517701820) (lf 882795692287361060) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 53328528793625) (lf 1135009370007896122) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 122057803939848) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 720652911562194956) (lf 15101321437) (lf 15101321437)) (node (lf 3490073) (lf 999895880608383024) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3506533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653543) (lf 1008893187614048286) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 14765416540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413527748780) (lf 8117450176030667472910) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645553180676) (lf 878300893584719896) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 106114751783057) (lf 6862963500321660567580) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 792710503452475400) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 90170691190816) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506840682637) (lf 1116999921246863400) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 9371810779537410097204) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 1071960072789655560) (lf 139103322218715) (lf 139103322218715)) (node (lf 70927023841377) (lf 120958090969136) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521223381137) (lf 1135012668542779456) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592315) (lf 990890333708189708) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 9396289548) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375401) (lf 8191246189211708604484) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 999907975236288582) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1144031966183538774) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862567473) (lf 98415821193230) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911075) (lf 990868890010124300) (lf 16040911075) (lf 16040911075))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 864790094165835828) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 999906881429028932) (lf 1794243) (lf 1794243)) (node (lf 8657952817) (lf 87971265249306) (lf 8657952817) (lf 8657952817))) (node (node (lf 101165808427158) (lf 774704907143184412) (lf 101165808427158) (lf 101165808427158)) (node (lf 4094074917) (lf 9371909845535072895004) (lf 4094074917) (lf 4094074917)) (node (lf 14430036119) (lf 10334978056) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 8781532972581023940640) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550765582) (lf 864786795295408174) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311931) (lf 9298194964217533874272) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 120954869743624) (lf 69825364418591) (lf 69825364418591)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 1071978764487606352) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1144040758518464614) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194036617376) (lf 98416626499610) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16644866216) (lf 8781343811501069385742) (lf 16644866216) (lf 16644866216))) (node (node (lf 97317584773263) (lf 94567664803884) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524477583) (lf 1117015862554853472) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 108863664685126) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 129752707727386) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1035913685531148316) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 9298023796645367906344) (lf 1515687) (lf 1515687)) (node (lf 136353804877976) (lf 1062937480237678600) (lf 136353804877976) (lf 136353804877976)) (node (lf 68726792364093) (lf 1071944680835235872) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218043535) (lf 1035926879670681652) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 1466376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 6936669403027247153164) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 15838740588) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 837755302262030364) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839618) (lf 12616958003) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315693613) (lf 129751902421006) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 126456924602470) (lf 14161240211) (lf 14161240211)) (node (lf 3288719401) (lf 9298023787849274884120) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 999920075568562268) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 8707755000186771390490) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384602653) (lf 1144001176099864606) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639449) (lf 9372062976718496792620) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 15838576648) (lf 14967070875) (lf 14967070875)) (node (lf 70927023726687) (lf 891802891542118436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625612834976808796184) (lf 954868683447631936) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 8590352392) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709958095008) (lf 90169349013516) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277083) (lf 8707854091473201627184) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155211) (lf 3309933) (lf 1155211) (lf 1155211)) (node (lf 12416589993) (lf 783718703803252776) (lf 12416589993) (lf 12416589993)) (node (lf 5436383241) (lf 15972810803) (lf 5436383241) (lf 5436383241)) (node (lf 8523735143) (lf 882783600880680974) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838725143) (lf 954870333587488792) (lf 5838725143) (lf 5838725143)) (node (lf 106114751733905) (lf 9371720694350722990108) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482325) (lf 76971182751752) (lf 16443482325) (lf 16443482325)) (node (lf 974935) (lf 108862389141536) (lf 974935) (lf 974935))) (node (node (lf 990879889489084556) (lf 1144021519011135528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9150449853405299277976) (lf 9371972909123995729972) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890863261) (lf 1071964470836232200) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658083937) (lf 11812208688) (lf 8658083937) (lf 8658083937))) (node (node (lf 123705863938193) (lf 963886877818667092) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 1112519959240359948) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 8707655913298387664908) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359023) (lf 990899676335702084) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8191345269503022563398) (lf 1335429)) (node (lf 55528894341157) (lf 1117015865977405536) (lf 55528894341157) (lf 55528894341157)) (node (lf 96716463925156082222497824) (lf 1112492472388780058) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 76974404534284) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 1008908580776837178) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 108857020432435) (lf 1925259) (lf 1925259)) (node (lf 7315529777) (lf 720660608143589402) (lf 7315529777) (lf 7315529777))) (node (node (lf 85232590831888008332066826) (lf 878300893853155356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846777897163571364) (lf 9371954881531346681884) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711868629) (lf 891797393312530440) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 990879885126402080) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282395) (lf 1116988374428614702) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 9298276031209849946212) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862875) (lf 1071986461069115400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 14764703824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 130850474541136) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1144050654123114616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 135800424103968) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 8117288046444081840142) (lf 8255283307) (lf 8255283307))) (node (node (lf 96766755192972) (lf 102264246198330) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403519221903) (lf 1135043455203901560) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 122052099571763) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 8117414153830718210074) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 1135014318951071772) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 8264952087519248678956) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 882795691481792520) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 11006509092) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104918) (lf 1135014320561684532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 107764152565768) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 8117261023746805940236) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178773) (lf 8117450194722365145136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3277151) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 1026906486611935260) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 13288128563) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 8191147080333092323342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491033) (lf 138551552508028) (lf 5704491033) (lf 5704491033)) (node (lf 4362477613) (lf 6641539521041959993372) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 1071978769118249054) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 999883785980477466) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569869) (lf 878300894658461736) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639529) (lf 9298167915131978907694) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 891809487940616200) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 1062939679261327396) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357631633) (lf 1008911878976176192) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905906333) (lf 806229005090111500) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 103363488743436) (lf 15772475619) (lf 15772475619)) (node (lf 3178785) (lf 1062946277673500720) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1206980094170578948) (lf 3457393) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 783720902826508332) (lf 26941055082509) (lf 26941055082509)) (node (lf 745539) (lf 1466496) (lf 745539) (lf 745539)) (node (lf 140203773452495) (lf 8707754993589701623822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429642899) (lf 1026904287253135384) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912512144) (lf 9297969746852769595420) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1761367) (lf 1071933684510195720) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 130852622024736) (lf 2023639) (lf 2023639))) (node (node (lf 990895282853224588) (lf 864785695783780396) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 105016045559963) (lf 9298276008120105762874) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053652125) (lf 999907975236206600) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889590849) (lf 129754989428796) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454617) (lf 1035944471856726100) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 9529876494) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 7305793435686459179020) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 107760730112068) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8707863109667572662340) (lf 155653)) (node (lf 8265006124671624741008) (lf 1144030862913814612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325167) (lf 1112497969141694478) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 882782501369053196) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723173) (lf 1116987275252531244) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 891816092325429308) (lf 1794253) (lf 1794253)) (node (lf 1144045712696787118) (lf 1071934784022380558) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 7822284264148849655836) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 891790796242665480) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039993) (lf 8707655924293503942688) (lf 2039993) (lf 2039993))) (node (node (lf 52229017165847) (lf 1026927928967725100) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 122052099571720) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926620958785) (lf 120959433146436) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597575) (lf 3227973) (lf 8781713137456840015942) (lf 1597575)) (node (lf 99517413499043) (lf 1144037463741677664) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 84667764465690) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999657) (lf 1062926486464200716) (lf 16711999657) (lf 16711999657))) (node (node (lf 6420178585566483398790) (lf 107212585435160) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 1135012668878323776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906611405) (lf 1112510067527876678) (lf 15906611405) (lf 15906611405)) (node (lf 811091) (lf 96767358402586) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 954848892238331932) (lf 120407194837147) (lf 120407194837147)) (node (lf 466995) (lf 9371720695450234617886) (lf 466995) (lf 466995)) (node (lf 16711950549) (lf 1071941381091704840) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 8191345248612301635616) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326799) (lf 878307492533633076) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 135799081369608) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 6936615359831718608908) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 122060555403356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 711652313672171544) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 891811143516471332) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 738668409583337486) (lf 16846266603) (lf 16846266603))) (node (node (lf 188435) (lf 117657408987222) (lf 188435) (lf 188435)) (node (lf 1071953480082833550) (lf 8264843990133075312664) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714439) (lf 129750358917200) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 8191237158922709663770) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 963857191004717086) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 9371783753541599313964) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 11811553288) (lf 6376087579) (lf 6376087579)) (node (lf 1139548161054703836) (lf 792723699739787300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022470681) (lf 1008908580441292858) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 16576544776) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 6936696424625011425292) (lf 70925010313249) (lf 70925010313249)) (node (lf 3326229) (lf 8707755012281399296048) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218145800) (lf 810734804009386014) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963883583311200390) (lf 974928) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1067481769849749676) (lf 8781496933888400261134) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645553180690) (lf 756688309610414104) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524526737) (lf 6346436651858344083484) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241820741) (lf 720652908340805640) (lf 6241820741) (lf 6241820741)) (node (lf 16443547861) (lf 8707863086577828479002) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230797) (lf 1008913530189774888) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622837) (lf 8412580087702768582708) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 1071953475719790600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9408965512754617893054) (lf 107763951239216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910161) (lf 1035935129564659776) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298010295745849426076) (lf 891811141905858572) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918501) (lf 122055186694156) (lf 64328745918501) (lf 64328745918501)) (node (lf 3195173) (lf 8781641074365243818044) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 1062957272789778500) (lf 155659)) (node (lf 1017911383462019235) (lf 1135024763170685014) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738356260897) (lf 1062947927880466446) (lf 35738356260897) (lf 35738356260897)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 954858788178526254) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 107764152664132) (lf 1794255) (lf 1794255)) (node (lf 7449976913) (lf 8781713106670514438158) (lf 7449976913) (lf 7449976913))) (node (node (lf 10330428900450345598984) (lf 878288799225069596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 1062927584632881160) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 882793493264105504) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636696870927) (lf 1135014320024813612) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026805) (lf 9298167937122211463254) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 999920069864292360) (lf 53332690001951) (lf 53332690001951)) (node (lf 3416479) (lf 13154385988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1071977664975962192) (lf 1335443)) (node (lf 125906229469349) (lf 1144039659006836836) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305118384) (lf 999897533902471194) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15436906664) (lf 7231817309306648477710) (lf 15436906664) (lf 15436906664))) (node (node (lf 7600842271574514024582) (lf 107212988088350) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585039) (lf 1144031962760986710) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 1112518863621029958) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 10335420442) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 1008913529384468508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93696104730989123072213014) (lf 9372080983420424912926) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136354475983060) (lf 87966299193352) (lf 136354475983060) (lf 136354475983060)) (node (lf 70926889492541) (lf 999887086797176864) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 135800423710728) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161129118) (lf 8707502790911056789516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 130856782774366) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 774704907478728732) (lf 11745435815) (lf 11745435815)) (node (lf 125908377247941) (lf 999889285216452644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 5570256915) (lf 125353990381668) (lf 5570256915) (lf 5570256915)) (node (lf 26941189365801) (lf 6641539518842936737816) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 130849870561360) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 891797393983979546) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 1116979578335592478) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 655368) (lf 14832853147) (lf 14832853147)) (node (lf 9335178535360133824700) (lf 8117450188125295378468) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 1135014320964337722) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 129754385448968) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212065) (lf 8117288045344570212364) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 1062946276331094064) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 1026907586123563038) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436399685) (lf 14898937907) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 8191237152325639897102) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 864774700667502616) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 7822194192156302082076) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 846753699786227720) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 738678305187987488) (lf 991351) (lf 991351))) (node (node (lf 121508719763613) (lf 1134999474403246120) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 9298167918430513791028) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928845) (lf 891820483057057800) (lf 123709890928845) (lf 123709890928845)) (node (lf 8658083961) (lf 122057602613296) (lf 8658083961) (lf 8658083961))) (node (node (lf 106113677893785) (lf 1135014321366990912) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 999897532962947084) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 7231916387398939181068) (lf 15906676963) (lf 15906676963)) (node (lf 3424553) (lf 8707755023276515573828) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1062958370958999622) (lf 1106053)) (node (lf 29140078370853) (lf 1026943869671735392) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567457) (lf 10335182874) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007367) (lf 999876089399083020) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1008905282241953844) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 1062957276212330564) (lf 1925315) (lf 1925315)) (node (lf 7449747505) (lf 6936696432321592819738) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269787) (lf 878296495806578716) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 8412724189696705167388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 792718200033984520) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599003) (lf 882793496485330976) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572064459407374) (lf 954870335063883822) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 9298276029010826690656) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 1062971565098647560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3244363) (lf 122054381387856) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1144040762276560998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869298094524989600) (lf 10737836064) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925227) (lf 6936696425724523053070) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 107213927612460) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403519221927) (lf 1135030261064368224) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 135802974634054) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 130852219371546) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 1116978478823964700) (lf 2214830107) (lf 2214830107)) (node (lf 1515671) (lf 9298167911833444024360) (lf 1515671) (lf 1515671)) (node (lf 136354475983000) (lf 1071944679626637320) (lf 136354475983000) (lf 136354475983000)) (node (lf 114852675792889672658419804) (lf 96768029491236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592719) (lf 1116991672963498036) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714816837451367415836) (lf 2023432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051153) (lf 7231817308207136849932) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260687) (lf 15972958318) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 864776900026302492) (lf 11745419399) (lf 11745419399)) (node (lf 954875284410613892) (lf 12617932860) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389500973) (lf 130851414065166) (lf 8389500973) (lf 8389500973))) (node (node (lf 945853788618670227) (lf 136349106659448) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362477615) (lf 9371954879332323426328) (lf 4362477615) (lf 4362477615)) (node (lf 102157552558725185994768402) (lf 1062970470351863900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564533) (lf 8781541976481743814682) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878285) (lf 1144021518340046878) (lf 4093878285) (lf 4093878285)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 15972810760) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 8117459195324550135844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756950164884652056) (lf 954870336271843392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 12013535240) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 738667310071709708) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 8781641067768174051376) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1171595) (lf 3342701) (lf 1171595) (lf 1171595)) (node (lf 828759099802173604) (lf 864783497096069160) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 180324605132808) (lf 15973376110) (lf 180324605132808) (lf 180324605132808)) (node (lf 7449927727) (lf 891790796914212878) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893331) (lf 963853892469833752) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 6862999529118679597084) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416773) (lf 990868890009567240) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 10738073632) (lf 2040055) (lf 2040055))) (node (node (lf 990895282853224602) (lf 810742500255236140) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 107760730013704) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658083905) (lf 108864268189756) (lf 8658083905) (lf 8658083905))) (node (node (lf 123708011454621) (lf 1008922874092453972) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 98415686975500) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 8781442889593360089100) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408175) (lf 999906875724660804) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707854103567829532742) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1135030260728823904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 882803943590625306) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 8707854071681992327180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812884109) (lf 1135009370343440442) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634058124478226382986) (lf 108863664291910) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657707057) (lf 8117288053041151606810) (lf 8657707057) (lf 8657707057))) (node (node (lf 85232590957989897477251082) (lf 837755301926486044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 9298275991627431346204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 84667764260872) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 999887084515360800) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 1116999921649516590) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 9372063007504822370404) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 129750962896904) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211529) (lf 14898937936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 999920072146010204) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1144050657881211000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 1112518861070893088) (lf 811075) (lf 811075)) (node (lf 7449960547) (lf 8707583856803861233678) (lf 7449960547) (lf 7449960547))) (node (node (lf 792721505079378060) (lf 105562781081664) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131403384938639) (lf 1144050654458658936) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 122057803939920) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781496940485470027802) (lf 1859795) (lf 1859795))) (node (node (lf 1946378253) (lf 1144000076588236828) (lf 1946378253) (lf 1946378253)) (node (lf 1466519) (lf 8412526040109193527340) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 90165322481672) (lf 6241869907) (lf 6241869907)) (node (lf 139104664527069) (lf 122056797306916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 1144013270727770164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187741) (lf 108863664209928) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 8707556834106585333772) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 8781532981377116962864) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 1035913685866692636) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 13289021510) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 8707655914397899292686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704687641) (lf 139647641542782) (lf 5704687641) (lf 5704687641)) (node (lf 4362477609) (lf 7895918118056491204636) (lf 4362477609) (lf 4362477609)) (node (lf 14430134419) (lf 1112519965682810988) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 1062934181703188506) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223397517) (lf 864783496760524840) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 9371954891426951331886) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 96762392346632) (lf 68725987057693) (lf 68725987057693)) (node (lf 1148555360443678942) (lf 1071946878650286116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910173) (lf 1008913531800387648) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 1112473779751305228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 107761535320076) (lf 15504007331) (lf 15504007331)) (node (lf 3211553) (lf 7305793462074738245692) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1206988890263601156) (lf 3482023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926672416805) (lf 810742500590780460) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 135801497845808) (lf 876635) (lf 876635)) (node (lf 140203773452463) (lf 8781541969884674048014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 1035911486507892760) (lf 10671546503) (lf 10671546503)) (node (lf 864788446778294416) (lf 9371756723147742019612) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232641470535) (lf 76974403977224) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 10738466848) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 864785690951942188) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 9298113881832055013440) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 1062958370958917640) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658067553) (lf 130854501072956) (lf 8658067553) (lf 8658067553))) (node (node (lf 123708011454609) (lf 1117009265149542484) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325103) (lf 12013649934) (lf 12819325103) (lf 12819325103)) (node (lf 15906676901) (lf 882782498147827724) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 8191345268403510935620) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 8781650085962545086532) (lf 548869)) (node (lf 8265006124671490523280) (lf 1144030866671910996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325151) (lf 135799216144398) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 891789697402585100) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 1135001673762045996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 990895284127760444) (lf 1925325) (lf 1925325)) (node (lf 1144045712428351662) (lf 8781641049076476379150) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677910025) (lf 1143997877564981272) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 8265006121918684200988) (lf 417811) (lf 417811)) (node (lf 12618104422856248573974) (lf 78070694395912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 7231970441589584003104) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 1116987274916986924) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 9372062987713613070400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 129749620490248) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8657838145) (lf 122058944790596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1062958372301406278) (lf 1204363)) (node (lf 125906229436579) (lf 1117018061242564708) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171361) (lf 135800021450778) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711983273) (lf 1071933685718958092) (lf 16711983273) (lf 16711983273))) (node (node (lf 7600770206283894702214) (lf 85771571781660) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 1144019868133081152) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 999907980940656710) (lf 14832738445) (lf 14832738445)) (node (lf 811059) (lf 103364428267546) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 516147) (lf 9371783745845017919518) (lf 516147) (lf 516147)) (node (lf 15101239449) (lf 84670985486344) (lf 15101239449) (lf 15101239449)) (node (lf 68727732019293) (lf 990879887542419488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122608365609119) (lf 954862086377865268) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 98415820259336) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 7231763265011608305676) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 129757136912476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 810731505474502680) (lf 3154436131) (lf 3154436131)) (node (lf 1613893) (lf 98417297195044) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 8781388847497343172622) (lf 16040943843) (lf 16040943843))) (node (node (lf 221203) (lf 117660831580246) (lf 221203) (lf 221203)) (node (lf 1071961176731410574) (lf 8412417942723020161048) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13893165199) (lf 135805524607056) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 8707745992987516633114) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 963877533244899358) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023591) (lf 8265006130714777223212) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 12616957960) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703804) (lf 8707709969688055742500) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 35736342749213) (lf 1116994971498381370) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021021) (lf 120958292295688) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 7231844329804901122060) (lf 70925010214945) (lf 70925010214945)) (node (lf 3375385) (lf 8781541988576371720240) (lf 3375385) (lf 3375385)))) (node (node (node (lf 891803995751956615) (lf 3424613) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 97318121824421) (lf 864777999537930270) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177349128326) (lf 2023504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135037413930401964) (lf 7305793436785970806798) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645284696068) (lf 774702708119928856) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 106114751783081) (lf 9297915703657241051164) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852499029) (lf 738667307118723080) (lf 7852499029) (lf 7852499029)) (node (lf 16443547829) (lf 8781713113267584204826) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 1026927928699289640) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526441) (lf 9150449850652492824628) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 891816085010481160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841401) (lf 108863462883376) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123705863954577) (lf 1116998270033264704) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808193998979228) (lf 98415686582284) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 129751768203276) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227941) (lf 891820483728162884) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 1071964472044535876) (lf 286739)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 70922862583841) (lf 1071955127135223822) (lf 70922862583841) (lf 70922862583841)) (node (lf 13208400242012121219110) (lf 8781541968785162420236) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7526974222789667537028) (lf 3473785) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 1135002773273673774) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 135802840023108) (lf 1925327) (lf 1925327)) (node (lf 7449976881) (lf 1062927585975828494) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805780631) (lf 756690508633669660) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 9371810766343270563868) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 1071934784021839880) (lf 14967038151) (lf 14967038151)) (node (lf 8255266875) (lf 8191237162221244547104) (lf 8255266875) (lf 8255266875))) (node (node (lf 52228882915343) (lf 1144008872681259052) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 9150612004428334268512) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 1062970465587003400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3449251) (lf 13288210502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3490121) (lf 120954869743696) (lf 1597587)) (node (lf 99517413499013) (lf 1144039662764933220) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118368) (lf 1062947928685772826) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136354878750888) (lf 693632413309550606) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 88520417992845) (lf 92368641548328) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142112670088899641358) (lf 1026943870007279712) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465223) (lf 1071965574978715718) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 120956614574106) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 1026906486276390940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515699) (lf 8265006128515753967656) (lf 1515699) (lf 1515699)) (node (lf 123159665344664) (lf 990879885126008840) (lf 123159665344664) (lf 123159665344664)) (node (lf 70926889361469) (lf 8781713116566119088160) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 1026919680415924276) (lf 122606218076303) (lf 122606218076303)) (node (lf 95507501207548606221221916) (lf 98417296834568) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918370892693662) (lf 8781289767206029213708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162383) (lf 14899216478) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3244381) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 783712106733486108) (lf 15503532199) (lf 15503532199)) (node (lf 125907840311429) (lf 11811577904) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389501035) (lf 9530114062) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403111059) (lf 125357412974692) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 6862900447727854010392) (lf 3288719405) (lf 3288719405)) (node (lf 794705) (lf 135805658841168) (lf 794705) (lf 794705)) (node (lf 8389566565) (lf 8117459189826991996954) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 1134993976845107230) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543157) (lf 9371954890327439704108) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 14764703752) (lf 14967070931) (lf 14967070931)) (node (lf 1139544861982818492) (lf 8191237164420267802660) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 35736342732825) (lf 1144016569262653498) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 135805524606984) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321377) (lf 8707583855704349605900) (lf 15101321377) (lf 15101321377)) (node (lf 3195163) (lf 1071953475720052784) (lf 3195163) (lf 3195163)))) (node (node (node (lf 122891) (lf 3457383) (lf 122891) (lf 122891)) (node (lf 11879653541) (lf 1144001176435408926) (lf 11879653541) (lf 11879653541)) (node (lf 4765294601) (lf 14899634270) (lf 4765294601) (lf 4765294601)) (node (lf 8523735147) (lf 8707745986390446866446) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 9150359765465805717532) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510330785989) (lf 882782497342062600) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 8707601881097975398432) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622825) (lf 9371954894725486215220) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 107757508788232) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808609) (lf 129754184122416) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863938201) (lf 1144019867797536832) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 1062947927746248716) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 7305703363693911605260) (lf 15369789637) (lf 15369789637)) (node (lf 3457321) (lf 8781541999571487998020) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1071965570347958342) (lf 1138821)) (node (lf 55528357437477) (lf 1026943873429831776) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862534689) (lf 12013748250) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040911047) (lf 1062926485121794060) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 1135006071808557108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 1112519962998456388) (lf 1925339) (lf 1925339)) (node (lf 8657936465) (lf 7231844337501482516506) (lf 8657936465) (lf 8657936465))) (node (node (lf 32437673631771) (lf 783712106397941788) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 9150593952646429409308) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 846761396367736840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 891800692518862880) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1008913530592428078) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 9372063005305799114848) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 1071978764487606280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 130855172161606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3260747) (lf 1071986461069115472) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1135043454868357240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 12013797408) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 7231844330904412749838) (lf 7449976939) (lf 7449976939))) (node (node (lf 792721505079378060) (lf 98965711314996) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015240155279) (lf 1144037460319125600) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 120958292295760) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 792718202181648410) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 1116999920441557020) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 9371954888128416448552) (lf 2023609) (lf 2023609)) (node (lf 136354475966616) (lf 11006148616) (lf 136354475966616) (lf 136354475966616)) (node (lf 139105067180253) (lf 103365099356196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 1116999922052169780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 135801497583624) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 7305604284502109274124) (lf 70925010329693) (lf 70925010329693)) (node (lf 3293455) (lf 7305793455477668479024) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 954848892573876252) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 13154803780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590572) (lf 792711605111881742) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704687635) (lf 136352529252472) (lf 5704687635) (lf 5704687635)) (node (lf 35737416605737) (lf 9298275989428408090648) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 120958292590684) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 891797397205205018) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241361933) (lf 878296496611885096) (lf 6241361933) (lf 6241361933)) (node (lf 4362543145) (lf 9150449847353957941294) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 1048584) (lf 16846119067) (lf 16846119067)) (node (lf 140204578824415) (lf 990882084149657636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225564) (lf 963875882702389312) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 16576937992) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181475939) (lf 8191093036038052151308) (lf 7181475939) (lf 7181475939)) (node (lf 3359007) (lf 8781650074967428808752) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 954855489643642920) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 16577839214) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 8117459183229922230286) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671562903) (lf 1008889888743620632) (lf 10671562903) (lf 10671562903)) (node (lf 797232803100295312) (lf 7084360458003596869660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007206597) (lf 999876089398525960) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089207) (lf 122056528871456) (lf 2089207) (lf 2089207))) (node (node (lf 8117414157133615939724) (lf 878300894926897196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11585104751533025091634) (lf 9298023806540972556346) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510330736797) (lf 108857020432392) (lf 121510330736797) (lf 121510330736797)) (node (lf 8658067577) (lf 12617121852) (lf 8658067577) (lf 8658067577))) (node (node (lf 106113677861009) (lf 1008922877850550356) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 806229005224329230) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 7305757406889440149516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440943) (lf 1062957271447371844) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8707863110767084290118) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 891797393312735258) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 8707863078881247084556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 846773498580074636) (lf 963875883037933632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 108859637760070) (lf 14832738501) (lf 14832738501)) (node (lf 1657395038999380016) (lf 7231862351899992031258) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098981675520925874) (lf 9372062967922403770396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950551) (lf 990876586591076360) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 1062937480238071840) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 1135002772938129454) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 9372081021903331885156) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862863) (lf 130850474541064) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 15838576720) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3490133) (lf 8781713150650979549278) (lf 106501)) (node (lf 8412526040113757855876) (lf 1144052853146370172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 1112519960582537248) (lf 1614019) (lf 1614019)) (node (lf 8255299691) (lf 8781370833098833657870) (lf 8255299691) (lf 8255299691))) (node (node (lf 96767761850510) (lf 107215269789760) (lf 96767761850510) (lf 96767761850510)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 122053777408080) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 1144021518205829148) (lf 4093878299) (lf 4093878299)) (node (lf 1564839) (lf 9297969755648862617644) (lf 1564839) (lf 1564839)) (node (lf 8255152219) (lf 1062939679260966920) (lf 8255152219) (lf 8255152219)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472891) (lf 135802974158856) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 8781343810401557757964) (lf 70925010329633) (lf 70925010329633)) (node (lf 3227925) (lf 891809488611885104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3342687) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 1116978479159509020) (lf 26940786647049) (lf 26940786647049)) (node (lf 6912925767) (lf 16577511494) (lf 6912925767) (lf 6912925767)) (node (lf 139104127393965) (lf 8781442890692871716878) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687645) (lf 139651064135806) (lf 5704687645) (lf 5704687645)) (node (lf 11215908654132681343016) (lf 8264852999531353325596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8043744303020015894674) (lf 129754385612908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 1071941381092147226) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638235) (lf 878307491728326696) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 9297996781644673400884) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 990888681219162120) (lf 68725718556701) (lf 68725718556701)) (node (lf 1148555360443678910) (lf 90168544067620) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123705863954589) (lf 1026926277485690944) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 12013633548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 108861046964236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244321) (lf 8707746011679214305340) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1206988891270258698) (lf 3391859) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538393350157) (lf 837764098355052588) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 1112510066051481648) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696983758) (lf 891790800135438350) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429708439) (lf 1116976279800709144) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 7084387479601361141788) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 9529573384) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583224) (lf 792721500716531744) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18144022454287) (lf 954870334929666092) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528610971) (lf 9150593972437638709312) (lf 138001528610971) (lf 138001528610971)) (node (lf 8265136760400524181660) (lf 1071965570347876360) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658067521) (lf 12617515068) (lf 8658067521) (lf 8658067521))) (node (node (lf 7084274890716363292816) (lf 1117009268907638868) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325087) (lf 16577052686) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 8117450174931155845132) (lf 16443547845) (lf 16443547845)) (node (lf 3473717) (lf 8707854102468317904964) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 999906878006476868) (lf 155655)) (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 990890333842407438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134705543946405) (lf 8117459182130410602508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723149) (lf 1144008873016803372) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679499) (lf 891820490371940420) (lf 1679499) (lf 1679499)) (node (lf 9372022478413690945710) (lf 990869991937769486) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797321) (lf 1144021517937393688) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 8412580074508629049372) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 990869989521211400) (lf 14967038163) (lf 14967038163)) (node (lf 8523849851) (lf 8117414157129253093408) (lf 8523849851) (lf 8523849851))) (node (node (lf 52231030448159) (lf 1116999921515298860) (lf 52231030448159) (lf 52231030448159)) (node (lf 1126004372998078618) (lf 9372081002112122585152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 130849266335752) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3293509) (lf 999920069864292432) (lf 1335435)) (node (lf 99517413531813) (lf 1117018065000661092) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 990876586591281178) (lf 106115557105825) (lf 106115557105825)) (node (lf 16644882660) (lf 84671925010446) (lf 16644882660) (lf 16644882660))) (node (node (lf 7600842263877932630150) (lf 85771571191836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026184060943) (lf 1008922874427998292) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480269) (lf 1112511167039520838) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 107762474844186) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 963856091493089308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 417831) (lf 8265006123018195828766) (lf 417831) (lf 417831)) (node (lf 16711852185) (lf 10737680392) (lf 16711852185) (lf 16711852185)) (node (lf 70926889558109) (lf 8707863089876363362336) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 98416625664008) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 7305550241306580729868) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 130856648556636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 3154436103) (lf 1008889889079164952) (lf 3154436103) (lf 3154436103)) (node (lf 6778691653) (lf 135800692539428) (lf 6778691653) (lf 6778691653)) (node (lf 16846282987) (lf 103363622961166) (lf 16846282987) (lf 16846282987))) (node (node (lf 679955) (lf 123154967126112) (lf 679955) (lf 679955)) (node (lf 1071961176664227982) (lf 9297861658262689251352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 130849266335795) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 8781532969282489057306) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830093) (lf 1008893187278503966) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 9371810775139363586092) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 13153894408) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054572732) (lf 8781496945983028166692) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 35736342749209) (lf 1116999922454822970) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 135804450734088) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450596896) (lf 7305631306099873546252) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3473689) (lf 990888681219424304) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3457381) (lf 2751668233) (lf 2751668233)) (node (lf 11342766245) (lf 963857191340261406) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 14764703795) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 882783597659455502) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553131524) (lf 810731505138958360) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 97318524493969) (lf 6641602571436743295004) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 9395339272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 1071941382300352538) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638221) (lf 1116985075893731368) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 9298023803242437673012) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 990895278289027080) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658083965) (lf 11811815472) (lf 8658083965) (lf 8658083965))) (node (node (lf 123708011454623) (lf 1116999922857476160) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 135799081926668) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 130851279847436) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309861) (lf 8117459212916736180292) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 990900775847329862) (lf 548883)) (node (lf 29139809902627) (lf 1144031962425442390) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221944865) (lf 1112519959374577678) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012120989734) (lf 891789700623810572) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 837768496401563700) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695883) (lf 990899682174271556) (lf 1695883) (lf 1695883)) (node (lf 8657952849) (lf 1071934785230585870) (lf 8657952849) (lf 8657952849))) (node (node (lf 12416458905) (lf 878294296783290396) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 8265105201110486532124) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 78073915621384) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 8707745996286051516448) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550798358) (lf 1144021519279570988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026781) (lf 9371972933313251541088) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 1071977664975962120) (lf 52232909938719) (lf 52232909938719)) (node (lf 3482023) (lf 120959567364166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1062971565098647632) (lf 1597603)) (node (lf 125906229502117) (lf 1135033563021803622) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305052832) (lf 1071955127940530202) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16644882600) (lf 8707556835206096961550) (lf 16644882600) (lf 16644882600))) (node (node (lf 97316511015053) (lf 107213659177000) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567662002214) (lf 1035951069262037088) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 1112519963132674118) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 122056126218266) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 1026927927893983260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 9150449844055423057960) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227672) (lf 999887084514967560) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727329366109) (lf 1062937481580478496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592731) (lf 1026927929504596020) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899919687724) (lf 417800) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371950412022486253726) (lf 5903651734897633214476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 810733704497758236) (lf 11745419427) (lf 11745419427)) (node (lf 125908377182341) (lf 12013928496) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792478821) (lf 122055320911886) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161207443) (lf 126453502009446) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 8265006119719660945432) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 16576938064) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 8191246166121964421146) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 1135014319085289502) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639465) (lf 9298276000423524368428) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 14898937864) (lf 16846151899) (lf 16846151899)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 1144021520219095098) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 130853897093128) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101304993) (lf 8781370831999322030092) (lf 15101304993) (lf 15101304993)) (node (lf 3244315) (lf 8191345257408394657840) (lf 3244315) (lf 3244315)))) (node (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 12416524453) (lf 774711504548495400) (lf 12416524453) (lf 12416524453)) (node (lf 5436399625) (lf 15839158380) (lf 5436399625) (lf 5436399625)) (node (lf 7449960495) (lf 8781532962685419290638) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838675991) (lf 954846693215076376) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 9297933718055750565916) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 891789696731021320) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 107762877497376) (lf 974951) (lf 974951))) (node (node (lf 846764701413228684) (lf 1144006673658003496) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622809) (lf 9150611980239078457396) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 999906875724562440) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023808577) (lf 130853695766576) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893777) (lf 1144021520621748288) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 1071955127001006092) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 792710505600253964) (lf 15369789605) (lf 15369789605)) (node (lf 3506473) (lf 891820486949388356) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 108860241739846) (lf 1204357)) (node (lf 55528894308389) (lf 1117015862219309152) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 846775146571595802) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040911015) (lf 1071933684510752780) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304812884133) (lf 864793392700719162) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 135802840416324) (lf 1794187) (lf 1794187)) (node (lf 8657936433) (lf 7305631313796454940698) (lf 8657936433) (lf 8657936433))) (node (node (lf 85231410240267290920763402) (lf 810733704162213916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702591025317) (lf 9298167905236374257692) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255893) (lf 882790193923571720) (lf 15101255893) (lf 15101255893)) (node (lf 17114816747) (lf 891800695740088352) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 1026927929101942830) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 9372081019704308629600) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 122054381387784) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490055) (lf 13288603718) (lf 3490055) (lf 3490055)))) (node (node (node (lf 73733) (lf 3342667) (lf 129750962896976) (lf 73733)) (node (lf 8412490009117514285188) (lf 1135043458626453624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 98417028759584) (lf 581699) (lf 581699)) (node (lf 7315742819) (lf 720654011073822734) (lf 7315742819) (lf 7315742819))) (node (node (lf 87970662170764) (lf 107214464483380) (lf 87970662170764) (lf 87970662170764)) (node (lf 131404458762415) (lf 1144039659342381156) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 135804450734160) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 7231970438291049119770) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1134992877333479452) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 792723697592205320) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 108862657576996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 1135006071473012788) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187765) (lf 103366105989128) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 693631313797922828) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326223) (lf 882802289357127728) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3211615) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1008892088102420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 16577495108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307900350637) (lf 8117360104038119899150) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 3557007385) (lf 138548129915004) (lf 3557007385) (lf 3557007385)) (node (lf 3288703017) (lf 6346391615862070296604) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 1062971569863491678) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 990876586591518746) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241624093) (lf 810740301231980584) (lf 6241624093) (lf 6241624093)) (node (lf 3825541145) (lf 9298023799943902789678) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 882802288551657480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824383) (lf 999889283538616356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10625756967207516209176) (lf 963877535526600768) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 806222408020246540) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 96766418878476) (lf 15504023779) (lf 15504023779)) (node (lf 3440927) (lf 8781713125362212110384) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 1008898685172187176) (lf 33538393350181) (lf 33538393350181)) (node (lf 647179) (lf 1048627) (lf 647179) (lf 647179)) (node (lf 140203773485287) (lf 8191246159524894654478) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544912) (lf 8264952078723155656732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 1062926485121237000) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023655) (lf 129753110380576) (lf 2023655) (lf 2023655))) (node (node (lf 990895282651873420) (lf 878304193461829676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94905178124558541550665754) (lf 9371954898024021098554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 990900775847247880) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889590881) (lf 122058407919676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863905425) (lf 1026937272601968724) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575583) (lf 1112473779885522958) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8117414146134136815628) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 1071964470836330564) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 8781650087062056714310) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1144037459110920203) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421857) (lf 891811142845382682) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711999717) (lf 8781650055176219508748) (lf 16711999717) (lf 16711999717))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877965025420) (lf 1008911879311720512) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 135802974240838) (lf 15906480325) (lf 15906480325)) (node (lf 958515) (lf 738675006653104154) (lf 958515) (lf 958515))) (node (node (lf 87421711769747) (lf 864776899690758172) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296319140) (lf 9372080982320913285148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101255833) (lf 999883785980035080) (lf 15101255833) (lf 15101255833)) (node (lf 16846119099) (lf 1071944679627030560) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326807) (lf 1135014320159031342) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311925) (lf 9372081032898448162936) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 5903597691702104670220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260681) (lf 15972810832) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1062971566440939614) (lf 2483134469)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 11006271524) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 96767761850508) (lf 116557897359444) (lf 96767761850508) (lf 96767761850508)) (node (lf 855780697969049742) (lf 6346382606463792283672) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731087) (lf 135804584968272) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 882790194729222170) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 810734803673841694) (lf 6241361947) (lf 6241361947)) (node (lf 1564823) (lf 9371756731943835041836) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 1071946878649925640) (lf 6241869851) (lf 6241869851)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 864793392365174842) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 12013142024) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 6051252709085342334988) (lf 70925010313297) (lf 70925010313297)) (node (lf 3277077) (lf 8117459201921619902512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1134992877669023772) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 655411) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598604) (lf 7305757407988951777294) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182836931263069306884) (lf 702645114081869848) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 97318524526761) (lf 8412426952121298173980) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 639588113840177160) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 84670985928730) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 7896071253637961613364) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 999895880608120840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1148555360443547838) (lf 8781641061171104284708) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357598865) (lf 1026927930309902400) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697948) (lf 16577036300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 9395896332) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 8781532987974186729532) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9887652997285959254020) (lf 3473779) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 864785696119324716) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695949) (lf 1112511165563125808) (lf 1695949) (lf 1695949)) (node (lf 1144045712696983726) (lf 990869989521752078) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 8264979100320919928860) (lf 434227) (lf 434227)) (node (lf 12618104422856248672326) (lf 792711602964119560) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040053) (lf 8117360113933724549152) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165851) (lf 1008900883859898412) (lf 52229017165851) (lf 52229017165851)) (node (lf 855787295844221082) (lf 9298167925027583557696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 108860241657864) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 108864805060676) (lf 8658034785) (lf 8658034785))) (node (node (lf 8265006124671624773784) (lf 1135023663659057236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 846775145766289422) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 8191237151226128269324) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 8781641078763290329156) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p30322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c47a80671916233c03a8427212a270c46381ef03c624a44a381151a21322e03980710172231a467c07300e202dc46348c38ef6230c3878901099a019c6a548c38ef61c0c1fc86f50ebe1d7464584cd0932123c340801d0052423c85390cb05d20acc1a4850f217e42f40338d75119e117446150cb80e601c40138015085602e445088d707960f3c03388b5046622c41098d3aa17f009400e850f218d429e0398339177e0afc17490a69917007424780290dea0fe43af908f0eba1bfc3818487002a187c308867b0c2e115485f90cb219a133464d846d1915433624380150052115486b50cb804a007436083490a0e431e0cf8100a17f1dec0398071086210b405b82f5079e235a51ac6f5142e14cc47e85350c5e18c43bd86e309aa175c2668067146a2efc38786c0a15b02ec0f082c507f21bd4469852101e61d7c38788c70ef6235a0f0c07300e207d405b40f3892e123c03a80730052009c00e80150b4e03cc0f081b4858b02ec0398071058a07e429480b711a527fe30b83488f8f1b9418f42c5817601cc03889ff016e1f1c2e488d313fe148c85682c5217b01c403980b711410b160388073016e0b12856c07500e205c23e3c07100e627fc05b83f911a61c0c28e87c7086210b485f83cd05e927fe0fd81f311a61f1e291878f91420b1645f81df81b2229205dc0bb03be0b142e685cf215a1c0c37f85230a3a431c3c780670dea23ac85e877d05e64314480478f8592070437a89ff0efa23ac4e889d506ae1bc407784d102161f143e387950f1e20fc3f6850304c6117412089e1132219ec201876093ff27fc86982fa93ff009400e81e503e2040486482f3218a27fc49b80d91201432637a84030ebe1d8435c82b30691431e03980710172433a856c6f513ca23f431882db0efa019c51a870f0dba1d7c3a184030cb60bcc6a142c583ee14a446941dfa18e1c3c86186ff0e0602ec37a8499092e123c2438029004a005486490cb05e60be486281df0ebe1d6c19b86810c22187c360845509d213742be852107b21d1418e828d058a1e1447589d113ba111c26680671ad90b1624380150052115447a89f3142626a422382170589077e8638497091e121c014801503be433420281ff0b4e15dc286845321a21e1485688f4a1a323ac856c06721594336863870f0dfe1c0c37a8499091e009c00a875d0d02184430f8617219a13a43608307047243443c289dd1342085c2668c44a1a30c1c47a8a131352085c0338baca19b121c00a802908aa14b4287834921a21e1447a89f3219a284a868c487002a00a422a88eb13a22774866c44700ce2ee2865d0c70e1e1bd4201875d0ebe19ec15990cd0e06125c2478487005200540ef90cb0f0a23d486885a70a32143428784530692019c86bcbbf177243562358bbaa1a323d40cf81d9069224a418380d71351432e38189d911d62784247801d08ca13340338bbf1aea0d2422e850f13a9077e24b848f03be14842d350c980e601c405c90cc817702ec0398071016e432c0388073016e22ea05dd0c900e601c405d90d10e061bfc294851d016e0bec85f88bb0efa435285fc4030dea1d7c35c90bea1ab01c403980b70b92434e86288d6a1a3100c37a807300e227943be8a350e1e1d743af867b0b9218a436e80b7218a0bea05dc07300e202ec86850c9a1920be486690d191a6433e24784870052007400a85290a46147445d845308c60b6c8538d5b1ab211ac6ab50cd9176432e3c288c6a19301cc03880b6a18f431c3c2877b13d1431e4ec877d14354316387874305221d1a861c9e50f0a285a860c2330c1142fe03a8073004a0074201876103760acc0808348a17b23ac3be87731202241438784030ebd42ee1aa824104c21fa43f8c7950fe20aba85cc5a3037d42de23890b2a16b0c2437a871b0d8142c68588f81216711b47c650b188e242be2378f7ea15b352c6a3846b1a9142ae19b86c0a1530c1c18d431f860e0c7a853c067114142960388f339e663db41428dd6a1470a1c7b050a187de1c2c1bac30106e9427e387875c9a7301c484e8d391a6942766788ced08d633ba69cc2851aa10b160338d3885870b0c19e82c4a137081c12b47bf90ea1efa84cc54b02511d360cc8195025a0c241c086b106910c6618383188e931d343548748a12f0c2438a8384a12b0c241bf44338dbe1d2a217c433065e10ba832c47d00fe4194417509382d2012c046509187f21d7a847c50d08c542360388299094e012404748239106208a282c6f10a09413e025904ea1170cac3fa90899116200a232c43f08c9421e038804b0942023a842c28b011d1fde43d87f681e703d407985a7092e00c2841c073014d42062b1907f8f4e41f643a884ea0f71b7436050798c7e126a3f3c85b0fcd41de2718564a0eb15343605073854e0262838c551093501ee035807a813301b404c506f86ce10c2836c6a71082225c43e482b912220aa835c899100141a601780210c2a1192833c10703a5419644887a0a0c7015c04c5061880a1c3c829505f8f42417644887aca0b722443e550598f9a224c3d7505790e2216c3d447e58f4a220c3f2505589a21402829c6f50b3e1d7a828c4cb015515e61e2857902f1413e2508454a09b1bd433d82550c39412e2e985e8a0930d3417f8219073a0c4a823c27104d20d22822c5d30c19410e11082290061) (ReplayFast.packedGroup 6 0x1d0c32d82f30f020e244c88979128e434c3bcc91f07ae2682351c6eb0f0226fc4c889dd06020904363899c8c1b1e044a045018dd6090c37e88850f2a200441f886b06561834351850113820fc44a1470b91322212079c0f301761b163ba878113d10dfe46b877911750b3643d87ec81e702ec1bf80f30eea2622079c3f9039a02ec079881903f625cc03982e908620cc415f40f387f2246c05d890106b61bd40e686eb0d8a1dd416688f512d6253418083ef04820cac401878d0fea0abc33580f30ec11b161fc891b06b61bac46b88b90d8a0e6438583ef06ea259c40449b780ea01cc2cf81b6923701d4184871b070d240648080ba86ff02ec480837f078e0f3405d891b01ae24de3ba893692371dd44db491586b61bac17f86cb01ae245448d890904820fbc076899d865620044b3c795110a1bf21bfc0bb12020dfc3ba896a92031dd4480437f81760fe44ce81cd06fe0d744b3842c939303bc076894286ff25cc120837f0eea25324cec07305c20afc198842a92e71dd44ce437f86b20dfc37588f506020fbc19588010f2a22141ac86eb0eea26dc36586fc92cf07ec40cc77511ad073605d81cd10324294494897f053e1c3c86c83cf0e921d1c37090df21b5253607780ed1416259c4a64819817620648724951880a141c2d3481981762064494494780ea01c41658f691d46050c6eb49298eea1dfc50d48f58eea272240cc0bb039a20641c483cb11ea434c3bf89a891eb435c05d48198efe2062444c6630dba1d1a40cc88911ea0dfc4e1881912c122261bf89c312c201d40388175103324a41cb876b0eea288450d90d30e1e429c4d447838efe0a7e3b58a20839b02ec0e6878321ce1dfc24384970afa15ec40c807112fe438c86f873b053d20661e883d91b811e0e05d86fb039a14bc24384970af615f403a8071103205bc51a838907a243a43c189a113a2036c4754819890e125c2be88190eda23d4876481980ea121c24b857b12a2425c0e086eb0efe25844f98a2113860d643648967128e0fc44b989d905aa0e3420c88190f1a222437e4973890e125c2be88f583de231a190c3070641073605d84e909e2073447a816b219e1d044b990eaa1db1db43b789d8a1d702ec872d0d9214b1dfc05d4973804e00541e583cf084e08cc4b980bb21ca4292874cee912c1439616b90d78efe258247ad0e521ce073c1bf877f11e90dfe03a830906fd23d64b088f5138626a41c990d701ae15dc49450e78efe4362872c77f12fe4364871c071039e437c14f90db0eea286a86fc2ef118d22363f6887b1119436e0388027002a0a7432d8238839f0c1c1ae831c839b125c243807500e2073c0b78581039a1dfc03a807102de43820e6c075212e01c40b78073060e0c74197833306ba06d43bf88f51252270c4ec8947039a0e3c08a8e92839f433c2bb87390e82073c4718961121a1e0c4ad83cb12af035c4ab41cf839e436c86f90e1935223d406b8928a1bf1e0c86f83cf12e7244447280d712e5437e4d088eb21bb035c48f50db87960f546e0c9790f0625fa0e7cdc107960efc0e790d98f0227620e7c30704ea009c00a876d0f0627b447589bf123e1bd40e786c121b20c7c2f78236a1b301d4039832f066606d44a090d1822a3a426e0c2750712009c00a82331b823ba686989a89b8301c486988e7122e073c7748ef7050a3702867c389092e121c2c090d1079a433c86c83c921ad43664b0877712d5435e86989a90eee26da869c3590dd60bfc3658213119f1bf418988cf110d43468688a1b0ef22762868c7770f0627a2867c97f0eee26220ddc405036906de0db833f03753a967528155219b04fc6d750cb81ba24ca85fc1d3217b1e8c85cc8930fb5259e2028966a15b24cc4d980d711f9429e370874690371c3c3a347938f26206a752c07500e2372c09d8e9a99170fe42184a35892e121c03a807102e205bc1eb857a86ff0fcc1bf496f8dce0f2c2b6874692cf01d403980fd217121b643d886c92a3125c243816b0af9233e44b87fa837f0ccc197807500e606d42e681be91871c6c3af48798f2a200419547eb91161faa0f0c89910d503ce03980710b9a02da05dc0bb12ce077c07981e11159079643d887881e71bcc294852112c21e143bd895b12d60fe438780f30ebd07860ef86ff0e061264243807300e202dc05c81e112c21e143bd895b12d60fe417482ef084e1c3c46187450c3e198a0f0c025003a14740fd85cf0b9a07944ad81010efa43244b590c505e5077e039807112de1dc43b9896112b6078445640bb8176077c51c87710ee6285c4f288d300e601c40f0c1fb016d077e039807103be22fc0f088cf0ee62764294852311d6274405b81f101b2247a467c07300e228842948523120a280c05b81f101b224ea45fc7850ee227b20f0c8bb0ee6236a0efc1df0a5207843c7c8db0ee2231a0efc07500e601c40ef878f016e07bc0f182ef084207ec2139095117e1dc4494894712fe233c4e148bf80ea24ec4a8898d119e27323c7c07500e2236c3b88767118e235c291878f03e615cc450c3d102e9077e03980710172236c45087710ece231c46b8523117e019c51a842f03e6077a51ac027002a0f2c1e78233116a22c410982d71a6d233e08a83971d49230e37a8499091e009c00e868104ae1d843ae90bf058b1ae41a440bba15a0b1405d83f9146a)) (q (ReplayFast.packedGroup 6 0xafa08ac1df090e12641e78663002a0f2c013823b07a20ef41c480750f1e22c43658a17138a24cc4d98a25043219447508f59022a17144a588cf1dd91b2e3bf89c31352284c18086cb100122c64c2877f12fd1e3e05d81df090e12641e78663079601cc038878f017222c245ac69b0d2e1a4481a48b1802a009c11d88b5119622c410c8651118e238e2668f588f1f123c31186f30932107417282f10d02427c3c747f185fe1b2c3f848df8a1a169a46dc4e90d81233e0f188d2900308643f8c6eb06a6233a3c1c70f0eba42ac3878497091e13fc4a8875c8d8b1adc3a341df8176077c183835f0dc20c6c11582270932121c33187450e1e1b120efc0bb0932125c247848700e600a4013802503be1e0c1b686d50c4a236c3f888011011236e36a86f30c461c3c3a2870b09ba141c46bc75f09fe22e62018680900301c4175829d08560fe436247f1802a121c014845300ea425c24c80270cc608ec3a288b90e1e1dc44c68a2b139a26ec50183930ca2111c7ee4783817622841b28783142e1dc43f88a388f0702ec4508365004e00543c188d707f210ac175823b1001228687390c2900301d484b80bb1142235c50b8771100228e246bc0bb0932123c3c187810efe1bd438789d906ca0fe43ae842b05ca22fe3108680914322fc24384990cc627144d98a251142261245fc77f1173121c24c8663138626a4509897f114308641c986511e8922161c98f3483bf1b7c0ef85770e8e1d243878885053f1e0c14f48858176126424380710c4a198c362829d05d6202645f89d90ee62882362c07300e209b405c878e83bf1b7c05d8499091e121c0398029004e077c362870f0e8e1d14274870b1003430c1b287f187f210ac17888d28e171bd431186250bba198c360833706721d7434082df057d1b1614f85270d8a1dc487046c5937624ec06b8904853f285c3b88a3883bf077c387878283bf1b7c87387450f0602ec1b28499091e121c37a83f90eba10ac17282eb01d71a043108662817702ec3bf80ea81e71bac36490550dfa1c2c41f40eb8d8a077c07980eb017625843f8829f06ce0fe42168389079e0f2c774897e8fe302ec07990d88d8b03cc05d86c521c91f26195906b0fd1063e0c7832b21121f5a3bcc9bb01ba280a362c0eb03ea03cc05d877f118d0dfe0ab8db883bf03cc49480ba81e703ac05d807500e2077c0f681710ae60dfc07986c486ff01c403980b7116a01c403980b700ea05bc1c488ad06fe0f3486988b08d470ffc48d44ff8dea1c3c3ad43e78fe222120efc0eb03be0f9c48641df81d6147c29280bb0dd60d640ef83e71246249c36486fd110a1e5441f84ff03ee229227fc4d10dd613fc22e89310dee1a8c48480f120aa161c2c8893b0e1e42443c0891e8d4701d403981b701ea167c0da893b07ee1dbc48f44ff80ea01cc28184ff01e2161c0db890887cf149400a84870052114c28f848f003a118c03883e70d4604cc09d8dc71b8a11ac6e446a380ea149400a84870052114c28f848f003a118c03886a31b6a36dc2358db28d470f9c03a81471d210f9e2928015090e00a4229851f091e007423180710b9e0f9c3518779027637f42368e068ef301d4760846d1d991a8e03a8071027e05546da846f1b6d0f9e03a807107ce33cc09f8ce087cf055409d8d1c83bf03ac29280bb03be07e40fb837e83bf121c24b8583126e073603a80711d4a01d403888b881e701d403881f3079205ba075c0bb01e603ac0e68775147907363b580ba81d703cc05d80eb0ed624120e1c0b7114903ae075806703bd06fe2b981f3101103ae1f3886b039a0f9c05d835b0ef21f2445080f300ea01cc03881c3037e06dc1fb85c9036a10b40758389079e200408586a31173051c099814b1b711a8e351891683870d6c24b848f0386245c06d89230ada145c40cc5af0ba1070e06b893f01da070c08547c9838207cc0f3810b01da21ac48480d7127d1de605d835b0dd61f243c8888f0ef21b2437e477981e602ec40c8778914315cc404486b860e0f2c1ae86e1063920663e48791111e02ec1ad83e701e6073437d86eb0dbe15b43b586fd0d9618c44dd830707960d7418d85fb0e91202603a80711141077e07981de8ef31dac501460d8ed6236a280c07500e203642808177123d140606c80db0ef10f9e07980bb07ce1dac4f643e78f0202ea079c1cd01761bd4079870f07ce17242b9856d21221e0448f89d101b223aa1f3c0bb039a03cc03a807107ce17343c0850111c6256c1fc8801085a05d41ae860c9003238c1e883cb0c1b255c48645018176073407983e70b9a167c2c3859b0f02140430688eb0fdb01d40388171123e070c752478d83864342280c70f100227243f685010dbe25bc3a3893f07120f441e7878c90031c3c1fc807500e2200421681750e8e0d7446f86df11ce0374477480187120f2c1e788e721a623923f6c70f00e601c407685010dbe25bc3a3838907a20f3c05b88b50f1b035c351d0d31221140638786f507f21d74335891b06b21fb41e883cb0d461e3417f86cb01ae19ec28089308fdb0fe438786eb00ea01c421681750e8e0d7436186fd110a1e5441f86a301ae248c82a89268f1b01c403a817107962454351c9a501b2245a1f3c70f0dea42443af83e707fe1014201860d0f1a1a8c3c088ea8f1b1e044ad46a381da0d6c35186dd0e8e) (ReplayFast.packedGroup 6 0x24363e58891103d210e445884287030c241c0490b83a224263e588910fb11de62a287788fc320543f049058936240632386450d8123f620781d491f7137c06080e691f323d480a84bb202123d625884af203d23ce06280de91df00b424d48eb8eb216aa473c90b03c62482472c7150701235e22186c091a716d42b1447786ca10aa18dc47708ea0c6a467c4df0ac9204643a88108f5720543d548cb89de15f23efc8750fbd230e449884a917f01cc05688a100260292458c5450b55229621e84a10096180422a48a1894a01cc056888782d20232438c03500f520fe37c86f50b5d20f6241847f10771be437a85a4906f121423f88218c2a1a02380c7010d8120660f48534902f04d43f680c503d91f4643a87d090131e744284801861a0c2c01847ff8c2a11923fdc025002e129c04947ed80d600f40a380788f5b06740d083488f3b216c43847998942024a2d6c04d08ad16a62d6848b0b511e5624684950b4d1e4637a83ff11851d7e37a875e8f1f0f0c38a87448f170c1c1b0831c8f071eb444887988ef3172c2c0470b8c2e095a37dc83708f91b462e785808d970da41fc842a8d87220c3ce460d8a3e16ba2f3c3f906d210c21bbc30106ed174e199832f036914062a1818d02310d3619f84308637031408c429f912620820f6c11903bf416c3d041c78f56205441441c588020afa0dfc0f101e504561df909681d7045405d8499091e121c03981c5038e148c36f856d01d606fa0e6c3f503bd06fe0df834d0a020732075c6f50e1e0fe43a3874303be427c1e780ea838f02ec0e28365022a06fc0e386f50e1e0fe484885c90b9a10c417881cd1149071e08a81c5037e02ec24784870052007400a81c70c4a1884229846506360a7c856876b03d914060fd860d11a50d36499876b12750a7e05d81c506ca045424b848f0a3e07e428083cf069a044414f80f50e8220621a6c1f906ca0d34218429f84da174c14f89848ba71dac14f898c8a030d94267c42d069b0cfc088431b8dba0d9418383cb04560c6a0e3c0bb038a04540df81c70ed624ec435877883db280c49d80d91209071e0df8499091e07b4267867d069a21ac280851d0bce174c4fb8a03038e27c22f3c48f093219f40df892d1276071c49345d381b20374473450193f6140449944cf8052121c00a8459037e188c4fd8a251266111c267850181b223f2267ca3902f6125c247807500e2147c0fc8a090b5e16447618dff026a3c320f6c07500e6133c31181ec899f1264247867d069a21ac26789051376036c50144cf837e0d3443586270a3a133c0e389ad13ee036c47c44cf91e6249c06c89f0869b14a431341ed92960d340f381b6838f123c014801d09f211a4243801508b206fc313852910d607b422e8671038d07b64d889f901b623ea0e3c07500e238347f68ed3088e04ec49141c5838a045405d8499091e121c014801d002a071c4a0906113da1dac4f286230a461474312846308a6278433e89d113aa277422e8671088e3fb20e3c1c5022a02ec24c8497091e121c0398029004e009400e801502f6071c4f286230a461474312846308a627844e889d50bce277422e89ed0b5e111c2c88fe8838f071408a80bb0932121c3b589ed0e1e07b436f85250ada1d1c3a188eb099e17340e386210cc60f541ec90dd1341133e29288eb0ada1fb20f6c70f0dea126424b8487005200944e884cf13aa137407881ed0b0e1724079835313421b843a3874307aa198c18384e78bd61b020f6c9d1099e27542688029004a125c26e86c90df61bac03a8071038e1b2c31086e113ba14c44d0844706a61bf4443878b1076139c2ac80dd123e07b40b844cf8d921c3c37a86eb0a3e166c475875f09fe071c1ad833f0c2a188437e851513ba221c26784470f1620ec27385590a01106607884d10a05071608a80bb0f0207142e9434d80ea01c41a641c580ea01c40e286250c42071c1a6c5c90b9a073438541c78e1e1bd424c848f11ad071624c8497091e121c0398029004e009400e85e70c460714847861509fd071635189c507d2289424380150052115438781c70d561ab436186df0dc241344fd89b31332111c1c582d308320d342e785730e7e26dc4998f05038a252a20cc6f50b361d7c19f8514869b0d344fd807500e2282429884d10da21fec3ff878b0f22205c41e841909ce07040a5870b82e224ca368c07500e241244c280dd126607b41ec8174838f1c3c24c8487038e14942b688fd0e8e1d0c33183d507b226cc06b8932838f289438786f5092e01d40398029004a27ec22386d10ebe1b2c20284dd1296147c47e81c70e16173c71a8e95031a3c32385c9fb0932121c3a387430cc60f541ec90cb13651b4624c84870b9217343a387430cc60f640e689328d971c3c37a875f09fe0cdc30886c08bcf1c3c37a85dd0c4e1b54291851d09ba1c2c3608743066e17243af45d38ee61e0408a80bb0932123c2438029003a005451c86230a52148c28e862508aa119433e8a31120a280c5078a2b0dde174c36884d108ba03bc22385031fda20fc344879510c6179a08ac1151012007424780bb022a228437986d50c4611940148499004e18942ee8487002a115403987830d02100c12582bf04da0b7c331829f12fe1e144bc429fa16234e208ac0bb022a189414f8499091e01cc37a83f9213e22fc0efc24b05ca))) (q (q (ReplayFast.packedGroup 6 0x43a631f89d580ea2752873c3fd10a943960838a40a1c7181476050e18b6a157a86fc6150c55437625382990092024a86dc63f12fd436625380b3052602420e3c1c709f5435e3df87a6a1a3186423350cf8f7a1f3a865c27900f5084610880e6a18706340f650b98db60c72856c4bd031a026a47cc4cb11f142ae3d787a300f54296321909f8c821b0284cc6e50641424e0cd8128a123031409d8500a11f1c8c2af5089923e1b04321849aa10b01cc26590498c7e17ec82450719006215a835c43d093e126a827c49f209d41a631f88208f0734e43c180689d4b12f47525055a0aa1b02831c20920ab184c2ee5051805608da827c605127541264498f44a08b154c3604fdd8162222c15c80a7034206743d6904708520be27a2c4a30cbe24fe39d8735123e24fc3604f35894617dc2f5891f0b0215f439a88da9ddb0fec42a4ee982762792760c63f051a198a752c18d012d271613c887120be2712751c7a300fd3a862fc88749d3302cc14990869d2b1c8c32f4e938f4201fa6e2c04d0c0a11626e0ca2508a11d8e1ff871b0ec5139e2fb84e6906b17a441a882e9b7311fc24686629b5f029402d83489a7312fc4e24d1d8bbe198a51ec63f0cc528e626485aa946b150c37d87d3023128c64fc8a2b8c861904512c4eb09e61b02510c53f0239286e29c8560942f20a4509c7ab00f1283e2888100941717ec11b4a098bf6198a501c7a300f127ee36f874693f3127c2fc8662921b24344f849f780920a2c04549f389ae034a4f8c0c5027e04624f6d05d012d27a63e887b3012d2796062811893c32154368490d921a13ea4eec6bb0c11276630a846093ab131c83849d18a1a11824e6c8490ac121ce3e1887293931284025808c938b014483948938412224a403c5cd0b4d1a9e353825f100d270e30589c189f2117a4dfc53f023526ee0aa807c8beb17d430386c089f7138c22444d389c213ec06384d29367416c29f89b3023126de26f85609367003c3cb49b18a7e26b6062811c926f00d403c48f981620ae484148f5a08e0be2410c4c3104123ae2a181ec91cb014404b4899857202a244bc4c308c5224e2f788918c221772445c0b10572132c054421184221e1a441c05101312206262805f015521fe38d83ff070121f60c6850110f7001c04b486780be1ffa432c4c500be02923a6c0750e99205e037881683db00f40f64861898e23aa20cc6f108311406037850090b71304847475380e2421237ec6ef2089183e377860e889310d422446eb8dd61bf2281c6f10a051bb6376875288bf10dc22f411780de045a08ec06f0239046e037811a823301bc08c409b80da026a189c2ff0625025e036809680f301ac03c407d80d601f203fc06b00fd215618488e4895b12b447c4847899224da256c4ad11e91ffe26187fe8f13222c3c44815911621923e9c8150fa51f0e40a87c28f6f20543db48039126200a3f1c8930fc50166430805890732184423482d90c220b241ac87b10cd20ce44b887c9017225c40547d591321f52409c85b1025004644180108f2f22443cb478791221e1a418c89110a91a9e44086a6905f21fc35344d39072134a23ec83508f92016419847c900720c423e4797905e11f2195c80506551e26401832a80b31e5c02c40118f1200423c3c787002126a60ad808d090604a24d2c4b900da418a3ccc0710f31268637a909e8b5b10f42d6499d8dea42424ccc075213104ae03a812a824f01d4093412d80ea04b2097c075025d11a621f846888c310fc23040a380e6028a4c8c07320a102ae03980aa8eb71bd43ad438786120e1a1c2c30907091d8e37a87628ebb1bd43ae412980ea04a226ec44109b902460388090812701c4049408b80e2022a229c43d08a51d8637a876081a70c34069431d860e0c7230ec6f70c39119e21f846688c710fc23145dd88861772228c43d08a1116621e845888af10f422b4455887a1152105c30b041526362619068815301cc05440a580e60292047c071011d0236038808c8a2b1be428a4989887a2622053c4cb014d21d621e904e90b321d442c41ed80d604ec06281ed00fd2626026849d09ea181c22c49858b9e232a4bfc4c30935247e2a4891e9197127446548df8982237a4bcc47f091615f24b9c2b1069121de42d887692df17b42fe86c0841f083c06f496b89960ae4340488780e202cc252888692cf127403880b32125258626385450b96169a4adc2851e69255e36e874492a310f424e84ef009a114a4a6c7310ac508f61378348846b08f400c8234814f01cc02e82bb014d252e0d38348923f151c36048f991f212d425b90309013202432a481d903a053448f481d9b92050474c48078656207440347cd91261f320a2c94b028a054474c494b9e3204dc76b484ba172212a4a3c6310c5e175c30e49438daa1d1249bc0730aa206b449b49419282370c6d881391bed25064a08135029e3ae24a0cf0702863a4a3cdc79b0f47224c3d1493f8882126a49dc43d009a1152427c84f10ea209249bc129003e0292499c7190ebd24c6498814d026e05446dc4931926205640a28dae9263372c0a08e9a925b170c2b1438386120e0a494c33105811f2e3e580e111221ee2493c4d50d8121f643e86a69247008411b491f826e36da48dc4df0b051eee44987ba922f1e9c3ef81d6922b00f401b8cee9223039c3dec8830f79) (ReplayFast.packedGroup 6 0x1b848545279850a3ce293bc4030ec149d61fd8682a4e712cc4f6c9ed126d1f963f2821ca48714fc92181df00f93a8e3d780351d4549c61fb842ca4df0d8c18e481190221e9a3fac7890fea0aba936c2a505f149ae37381cea4d31d04332480590462012463c8c9118e00c24d4c19702b626a4046801f08fe0292928d2510b291ede3db885ca4cf0f34217526582da4962931c03f2195498639f86c0a4bf170c20b920681db03240768118a4bb0c541378232a4b7097403451f5897a47d292cc049052a024a833c14b20cd492e208924aa4af131402f886508c605ec27c8594917f13240d188bea4ab0d8418c49d1898227420c0c0550302025a334c2b90cd1494e20481d49247004c491525190ba1edc04b524f8342411a926c3111529492e39683b08117059c147808aa49303340ca8128a48f0d7c18c524582ce022a921c1430231461e2419186a4830f3c3a4523fa11a07c486e48ef80ea15541bd88eea47b18d431e8834a47718fc25191971266126a91cc5fb094e0a6451e5237894e0a6c04852358a7e04e408c494d82a216dc29c894ca467053403f523189de47ba8a9c539106241742db90f1030a013c8a9522f909e157a916c5fb0cc1284e2b18a1310a548ae06884dca393472403f522983462192913c1df00f1489682383492447108c179522184d60bea90fd1c900f9434603190d0a1eb018487a521d8942114a90dc405025d486643e87a0a42f06b4097521588e23dd2909c32f02213c260a981471e1148462a284c10b4911de1788476a41f050443e4aff95fe2c141c58af6a41b012c22c520b84da08d2446c88d0dd548261fb81b9066610b24bfc43f12fd2b061888ac0a40f041c0eb5205826a46ca901c05f2403131423149d989862762583c68f1b312c0e5818447160d47fe1b3842c91df23bc096510180264402267c367099d47f624e8458a3f70bbc21751f9805608e28fbc38d152147d60c688e4a3e7054c03c51f1850201fa8f7c49d08a147b62cf91eb880a1d828f4c4a502da024a8f3c4cd1501478e14391e2a3b3031401e91d90239479602f8464a3c70a0479e51e1808201ea8efc4b3013121f682d905d097a21f28eec5eb123d476e07c8030a3b31f443d3807ea3af125424591d58dee1bd433e51d3828201f28e8c06108c942b6856885ba0b2140205ac43f10b6017c05a51cf8c9a1e5a4f6c05113da1e828e6c87b0231472e0aa91b5239341fc2b045858a32118a2bfc57f090616128e3c401058147163a88596a38705b41478090a383005c04651bf82be26628dec5510336169a8ddc7310ac927c629f89f0a373213c2b251b78fa6214a8dac03d02aa01e28d9c04100f144ce0838133018a03843dc905d20b644ca8d8c013003e152c0b1812d1332024c2c083fd07862152334c4cb2105198633084850cd146be38791ad8b3626728d5c5510255093e0188801049e0d228d4c7110e26126a8d3c013004208ea8d2c43d093a126a8d1c70f0e8546860f983c90859467e02f84c521051c1e38386ec8f170f5c3c5519d8c7e19928cdc70f0ebd234e29c88d2a33302cc04851978a8a131c24d5195807e0a1403d51938b6614e42c951918516024a8c7c7230af51d4e0248752a31b12348c5c7950b4a10143ae47fd859a1ff28c4c0b10346080a8c3c4950cc546160af854b0af9460e15289a4a30312542be517f806a45f60a78078a2f705a486c51798a9604b28bbc10f021a0d228bac47d20fa157a8b9c6f30c51427e33486630e22427a849c551212545c600887a4a2df13240d180a4a2db190c32084f509da1b028b5c17d012d45a642a812ea2cf14fc4014a35818a28d2445c1a3111528e60d18a388ff341743fc4905887e24128b2d05d22ad458e2a881bca2c303ec032515f8c7e1a0a117c6e5045d0e0e38a8382836306c4052515d8a9e15342f8515b8a9e126a8acc0470bca11228abc0570972025a8aac51108c508be11790a8a2a7165427c8462920b130c482409b854e026a873c12d21ce04a2839c4bf20e5454625281630119453e39485c30acd17662ec8468a237446c4cc514d8026451a8a5c5810afa1b7c38886c0a293017c8a3c43f10b54516062910aa2871c6c1ff875c955f2aa422e8aaea2830a4c047513f830a16dc87d513d8aaa154c2f85117894210f403880af222d44ee2ef821ca22f06b42a880a50152126c00f82b5222e04ba2f8c5f10c061b0244cc0af113144e683e847ca26f286c87891358f6e214a899c051063544c60be88e48bb7012c250825189de114a105c2510bb6082a897c5c90af5273682d89cca25b05fc40b512b89761e5a4b9c0a512e6420a894c7c310a5449e1fd8380a24b111c4ef512385760af41a451218b9215f288fc1b103660d224b9c40112e5447626f8a1b8b6e286a88dc1ab2233126c09691178e3a0e0288ac7ab00f5444e22984550bda2892888c3490e0618c2112c2250061443e0bf8543102d443619781b8a21705fc884c5430231083e1078786a20f016c02e8348a1c7127c871494b8356252a882c6db0e0642a2484c90903a5440e29f817d13d20462880c021047143fe48089d4a1b710fc86d50fd82f6025a87dd0f121f3074c87bc7df0f6543d60318348a1e312f4878431b82fa0c6c04b50f3818a0382878c185012d43be28384dca1db015c25c817d026a43ae04b905f00f1)) (q (ReplayFast.packedGroup 6 0x2a2609c0b100be21940ce897297f31bdc37c805f08d11fbe14685fb04da0bf411a83070fdd2ebe0aa81531e0d27860cb854b02be2664095801f03422782434c8691e7d068605882b50342028a488c53f0a72347a44ac5b30b7e365a434c2811ef51fbe0588db90fde0ac415a8bd1103f10a413882fa8fdf02c484180a905ea016c92747798522246a399c5b30b7e3caa352c6f708d11a8614892688d3f128c84443b3829e286a1d6c47f175d0ca668d91451b050c9e25783258a861e5a191c26b18e10c1629f85391db1046e2a1817f023504762238566816b170405a4117860e0c241f140fb861a0c2409640b58b76171481d4059903e2fe405a805901f609d4020807b0f52204c08b8c510e460c0417f81530765045e07d8275008201ec18287a120b61ea440989110946156440f83290d420c9434f830105fe192c96081c125aa31441d983ad08221ccc44a87d50606304c08e81170a860642181c15f259d016662f80fb04ea010403d87a90fce1de461f92c90c960bfc18186a50d3e0c9c1918329103e10d403583050f421e1c22380588ef30a346264059808201ec3d288230f521f9c238844908d601643f7886904c6086c2f440b5922202d43a080fb094609d40b587790602317c63592011826150c8ec40b592221d0407d8291094609d4020807b0f42416c182807718be30cc9008c13026a36bc885817b18d611ac62c80b510c94806020843500d60c0c182807b0f421e1c027854b02ca4afc2c0846b18b2145c90052c198664b0462852d9899206b405282e30155487e26f921ea59f152c36852c180824b02408c07f10220eb2822c15f032e266463bc01f01490ebe2aa904481f70ebc2ef8c7701f5432e24a858081f703ec6264c77a19617ec61f43afa59e198439180fb06020bfc02092d900f61ea44098c4d18a20ebc63b52d9989a09f462852c184fa4b04408807aa5a341f446940fb81f64b62912c6e1063945ce26481a3015145c600d802f046536be1828301008204d4913811698e30c5411a4c6788fe12343334c238dca42a25e8c7ad1b5d206e274858287ff1be407e834885fb1bdc8b940fb85fa0ffc5e882b9099618fc8ea86690d060bd405480fb080a411a1ffc0b118660ffc17e8c2310362f42613c35d24e1206e2fd866104da08d437082b9099618fc8ea908510361a0a611c3ff18a205346338c3e87ff02c46198bd118e20bf421a806b099618fc4b591d50d06185430b92691846264400f804f00b645c49128131184e0ffc0934c2385fa05ec2028c23034e4892611c3050602010461380790f42416c08b8c2308d63072638c2b925a12f466388c5f08e21a3c5e84c27829e04d461352dd88460bea968cc7125a2317a96cc81f17f1319e02080790f52204c18082ff0502319c1d985df0e46198218dc1330635440e09c9102921b011448649b380de26ca921c143248546c625291b0a187150c86151d98276476288bc4c9222d134e21b84d2a58b011496252c3806e4b0a8f9c04523e51b1e36386eaa46700d49195133806e44ca8e9c28723a5428e13f90a292b70a1c4ad51a186ba4682504c28d141113ee02284fa935302b44d4408b8166022a8e1c4a5238543be2a690ee9133132c44c49b1827e26c293ec4c90366100c0555265894a4992935c3c924d548761e5927ca41b012c90e4ec1894248323c5c6e10f15224e3228892975f1234332481f808210d4036830506064b64760806d25ba177c48884a30e82199424a8baf103d4b7676092cf9222246e3a08660903f010421a830506061e1c8b8881f0262246c22450cb8082432a934c4a324d13b066288041086a01b418283031d8209f49674ec19d82313296dc31d04690ebe20883aea5b309d49674ec198a2317c48884a325b630fc2fd8ec125b14b6e020843500da0c141818281259f01ec96787a0a5b331c4968c68f18ed319e020828125a201ea488c91118cd4b5e2a5815f0b014b560a98c50a5a71d0495f50cba19609e4968c7a90fce4b22967c787175f01445d752cd8a7216528e2c5b523894b0613e92c094430c141808a20a2e30c14181804122e246ca45cc8b90cf94b2e2a285cb0af92446020830505fe46d42718910838f01040e391b4a5930c0c17f803f043924460aa89110f491f763de87dca58f12843a952c5860a0bfc27180e68f33012c3cc52c3860a0bfc08380dea5830c0417f814d081e0eb2897c545225d4afe2a581650b054af60ae83790332049a95dc19b0aa2057409452b98b6e4ade29c91caa56b214c3d591b4a56718fc34049c18c1627042d352b18c3a18aa957c4c109354ab6094848b01494aae251857ca553013c8a352a78a1a2762952c05121e14a8e29c8562a5430e04321866491af110446b511b802e006c88d51458266451294fc0af0cd14a7608390f3826643ca94dc4370a7212d43cb52998d0219fc202864720a54a5e2ef8450a52b27ec22852938a96057c4c252918bf248c2947c0b124514a3626f928b893e17e42285153897a454a6e2c49f1b89094624e8250a4a3061425e85b70a724942944c179025544ae25e8096a1f714e48954685830a43ea1e1c3c31dd919fe342848d0cfd4a1e2538092a50b02cc8464e1b8a1e169a4a0c13b027e386a498c931128119ce12486730df94a0e0f2869ca503019c131527f8482098293ec35d24f7) (ReplayFast.packedGroup 6 0x10c0a4831101bd4eb6188821ca5bb0a4496e47e582a60c443f2807ea7571d3c2d241b1899206c25edcbdb17b20d225efcbdf17ba0d229d4c7cd10ae165a987c82308913ae609d8eb8a4f7065c98746c58d5a1b12611cc2324f619829d3c12f025205741c053338e824cca930c73924c1478e097812907760f0417d4e97a4f23e72730c5c3204d38e60a3813b1d2d0b1635882c492b7256c8f14e339c6638e40a68e60a74b294c3b98a608763104c1d851e3a3c63de29d1c4e909b94d2611a8f3f269109ae2a288de84cb09ac132834890f705f443d9234a7430e642b2539f85023de29cec3bb025d4e6e29f8564a73336bc7ba503b851a40ea9cbc0d10259093e127825306914e566a282811a694df69be8d52a07709b42fd903b24594e4e3478f7ca7230bcc9c7c331065e0b1a9c6c6d50e8d364644a8d8b0b7236423a6c74d02514e2e14886610e7a427a719c14f02b238ca9c4c04102b2347c9c3c72d11a54e160bf8e2c9d1312c474453838e5a159a9c0c17d24694dfe34782ae9d0f1d0425186669d0b3a143478e86a6fb1a3c6aa4b2d966a1dcc596537b830a455a9bcc1af10c14d1634a9344a6ef0fe434153758d2a3cc29b9c1531ee94da61599368a6e31bdc379862ea6df0c1c1858232a6db13240d680a4a6d705ec8ab5369856e0d229b3c2871a894d7e02d83f726bd4d9606886c0a6c7411c17a535f85fa4d7a9b0c42305f144468239110a6bf08e4992c30726494d763458d52a137017484d535b8d2a3e5a9acc13b1d214d5e8a38e88a6ab1cac20983b4a6a71a5473e4d0f8d2a343a9a7d34f202e11b46c4534f88d64d1e2388d7ea61f05740fe49e1a08a11fc4f0432385120c8a8c4cc9b08da2efa8b9c0b122e60ad42e681a3262245bc02e84c922ee2f442149188a5a3066c46f50b3a5a21e9a4c6c4bd0f2d17fe9a38d4b131a09b49a9934708da31946308f8d0c2a1ffc26189d921be18bc28485ff0e0624049aa4c4585120bca4c6d3471a961114020864b131a4d4c9a38c45261e4d3c3d487e70f4a1b0c411915921661ffc027935704b2352c10f80db00d14d5e4ec86f909861ffc30a90df0c5e1c0c37f86090d7a19149aac8b921e94d3e4c691e0a61f4d1c79c4c458bbe179469d8c47188a11b47a886150986276486f91d10c4e142482386ff261d4d1e2389346a42b1a247d0498d850e0a1413a9353131a48546a2498da69e109c9aa826d05e6352c5d98bb1056e11ac4c68d48a6ab34d49a7c42708da11c479c826d05e631946308f8d056e26363ff898d269d4d4e9a993471a954d4e2388fa10d123e7a9a8c199080d4d3e009925d21e94d3635b8742a6971bd433f455f8a72157a9a4c3bf02594d1e34a8d54a64f173c99353458d163a3a9a1c15300fd4d0687a9146a67f0ebc097533da4920e1a99dc5ff0dc208d299cc6310c5e175c304533784b249b246dc4f111b54cd60a7892d8e5224b2999c54b02ca1602990c13b00f13a4e09d93211d254a8e2db92a29fb3154462c463d9fb218f47b3533182be4b228ddc4e30a7246ea1dec3f3077a2152997c70306e14cae4a58880a44f04d4913932aa627105c0eb463da6263f6434b8fa08a8318f42a08796a65b152c097532b826a442a989cf9d1fb34c4c9958f6f9ede3f647eb532b90ce4caa8e7d1cf0ac54cae2358f65262711ac23886930d324c4c6cc5329862a0dc2993c16b0afd4c961ae83489f8b1a2c7e24fd98d1e3f62991c7030a653cf613c8f3ca55b1794486c53f12190a560248294a38f017c2628465233e09548e349a9a55a26a2990c4bb06494c7e2e5854510c14c7626481a301554c6e381862ea36f49148db89f0a6331484101531789f205ec96652ad8026005c056819702b64ab298ac8671f21491629f84e3027e158214ac29524894c4e4338d7aa6231be437a85a88e030d2411e87010c514c3e48088b8a61b1c0c1a4523d8c7648f2985c3f5085523ce3798532826f04dc083831111e54c2631a90faa60f104479053059f3625347cc490b82fe242c8a253038c6a12dc3cb530187f21d827b7c68b1edd4bfe69792fd8d2a3dc297dc5070d810e1638e8384a5f305fc2a18596a5ef451c7944d2f8d3234ba8f2d1471f55412e10485dc9a5f1a6c7d848638b6634ba37ec4c523c9078682586fd03c2218a343c74f0d0d0f4e1e98238946b01bc51a52f58b823f3a07ac0f506912ef65de8bc308da327a5dec47108d62ef25fcc4c517f131de26481ad18ee04ba4f2c13313c94bce29f92f29097075c4258566a5e704e42b0409d803e12940b18999013a0232978c46d1a954bbe15e81b313214bb62078311076915f62e484a50a8a05b42be423d84ce08f2975c4711a914ba6066812ea5cf137c0818530a5cb1294971c1630a96160a84dc61721354b860839145026603143e552df8f3a19522cac17f0a86165296ac17f1d554b3e0a584e314354b262a5812aa583145c2c1432580de0c928e3c865238e467a927d2010afa1cfc48f52018b0215fc278891ea3b305340ea50898b86414620981d49d370ad405483f705ed08c609d814702aa3a6a112c231044940ee11a886b05f53cfe00b90509e5703ec09680d121493c1e0a681591e3136be1408f389a3f41fc03f41b180b606c2635c53f0286158a62cc1ad18a3264400f812e989b120c24a8664987f01744b94c33856a)))) (q (q (q (ReplayFast.packedGroup 6 0x226c5dc846f190d226e23890d48b2b45242ca8c9090bb128c86d470d8502314a376d147179116562388bc8864b313c05780cb064a0ae48cf832d0676044419392c7210e0a3c1838bb1020e29142ca8311188116562378c82864f2ec42388c54864b02bc039830b06120c341928c7719b22f240618ca5087e017c018804b08e23242192c33706760c940dc914917a50c9663980af10ca030c62d40cb989e0cdc19d858710ba06e406580af11322194192817f185e030c60f432590ca2f3c196833b0222041c52140cb982a2ec419c8337065a0cec5ef80c98a8605fc2dd84af006a0c9c9138135001e032c06489370f421e9c82d8831064a1f7c08d85950b2e1c340ea83e90ee61bb4237889b1086140a5e9cc5b018631ca5e7cbcf01862eea42ecc4f17a621746344a038572132c959485d865a0cec0888a03176202bc2dd84af060e11bc238885d190e041c9639087148a310c14783111905217629c925710ca21740bd87e120cd280e2dd84af06120c345018ba108de11c40a5810717c62f84901886709f22fbc89d900b02f62fb40978865110217e4171918694070cec196811117a616ec257858706120c340a793b902f2049c07d817b0922280c3f687a720fa0ecc26f93ce940701cc185830d2406017c27c8031259a00cc5018856a773053c19d832d022214e42dd84af0b0e1fb48e587a10f4e137c418907d25461c8c9e79203262e4ee29e7c6bf067614549e6c5d10a594ee6184830710ca220417182e907b92f4e184830d0a964c14097816302ca05ec9dc81310b7600f403c87a70fbe074c0ea8107176e104c5e953b9974211bc2388be317c2219c2778bef2516402c5f653b582c64c1263bc55118ed4ebe0bd93a98aa204ba57ecb0b072a2bf29d1ca9915260e2c54f536f94a2293c1c58a52a6670a6c943530f818a440a982c54b01f5045e0b687410536045a960c29104da17ec91683d70469427e251909f0e7619822fbc5f70d3d48ce198833d085948560a893b4a3bb0b8c44047cb8f9627c28c7d2c10b01462e37286c0a277074c96688310fb1445e81985b72059402e3459214862b0c5421183709e5f142448d4e238bee4772696c68f1f153306345868f20152ea62458582946309b49b740c39462030c5d48e2308de02bc6608d2c9d2f190c1c34e2388d628c2696d0871a8d34a62358ce388de351a661c46f08d6176c6a34cc1852635425d5c68f1e5d2ea63458a319de6030c5d48d4b1462030c0578037020e1e1c4e49087241a04c4149828f09be3dd40b991171f3a3ce418880e90f7a21349824ba98bb61e1a575c4df241928c606180af258e1e1a48dc0d12745111643582f2818711140618dde8faf16ac28b85ae8f1306b405540c3888a030c6a54727891a1724283918a84134c3c3d240c388da11140618d4a840f09b414685fb245a246c11a86310e7649ba061c727028e041c22280c30fda1e943de87890fae081c30086891ff1081e01a845b1f0209b4335804d08ae137c074830f0472082410392b08faf11147ce4789818611148278f808e4f3bcc222c46b08891a9e06890ee8a83247c8c74445818611bc34793cb04da0a342fd8235060e0bf412d8d728633180431840c38186111418c8786881b1a3c711435f8d1e33ea18cc46b0185097e25193328187030c79c846f0d1e350212dca312515030e18c846f1de6030c6ef419381560b9c05240d582fe45142a193a881874f0c18c835f15d6030c6308c65278d030e1af8e97028e00e403f87a50f7a10dc03580530f42041c3618069041e030c062800d04be096c96187a720fa1f7c25b8095242a330c81490370b86074c0eb840d0f121f5c0c9929b2546286c2a0863b0e4e03543534aeb820e051c01c8f7502f20a0418893b924661ea43d287e70f7a4ebc074800d09be08742ef8451093e0a821afc35f1eea4f1474b8147020e13bc035803900a610dc03f87a90f421e943f386c30f7a01a410791ef0182003406285df043a035427791ef0bbe01fc3d4879d093a17f42f68ba91982331476d891f02ca4afc096878f15d52ea631a86550e461a2495f8ede86bf13bc14092330f4a1ef43d487e70072041c18893af001a44ec8f74319a786352c9e6835f17562ea49e593c719c634b40aa8ba91756116c33581791a520c44266831886bf4f2c1af8ba317424f1c67985c102962e845d1845b0cd605e467583110633127c2fc928b063213ac2798af7213e2f56291863105da293a1afc68f17aa0d7a6b3c01721dd2f5624f85f9251613ac5ea8bd327150d7e0bc803f028e01e434787a720fa127c22d866b0bf24a2c18c84eb09e6133426f835f0a463df41888af686bf18c431382690dee187435e8641213e197c1768723149e159c1888d6686334414190831906be18a435583310c394f369e18d4b25224f2e34593c98d1e366a9e3c49f0bf24a2c275938aa78b0a442fc891aa787351c2378786a7831a3c6b95141894e45029dfc3c50cc11e1e9788f808d4f1ea43d087e70f0e086c06380c30d4d4ef61888a4f24aa29029ddc53f027224b21d8c72b0761446e252807322a2152c0b1911aa7732afc92a8ae6a76f0d6413053b58e62159a336c6e106410c9e2a1817f026a01ac25d922700f2003c3d08831064e19b42cb51f1807e47c29d9c7d310b925d64ba821713054ec635b8744a75f) (ReplayFast.packedGroup 6 0x12c091804d1882113c019808706120c34386807b0f4a1ef409c8c0b17fe0c440a985f9251648c426f8c0710ba039c60480c517ea15440cd812e82731c34629803300f61e943de87a90fce0c440a981390436087c00685df01ce137c228849f18dd04e60a98311006601ec3d287bd0272003407384df251631ba09ccbb102a612cc028803300f61e8482e809702f61e9c83e87e50bbe16149188cd319ba4e1c39685bf18d604e22c2c0330fca177c12c8153062212cc028807b0f42417404b817b0f4a1ef400980870d7e1ae419b830d0d7a4a2c26f863101ce031460a93a70916161235fc5df0d7218fc0ea928b246227ea227c44f1761049e184830d032e0574093444f98de012c091804d0026021c22786bf11f21fe6639868f18f11afe62782791881113e3fc887b251613bc227832d06720134139849f0096005400980870d721afc184830d0dda2a4435e863f099628f483581d5053a155c1ec8197024d1af635e833925612a4604386bd0b9a4c740d185a9209a18aa43dc32d067201343fc827324064a2c22786ec8ff3004c04380b122de11bc3fc8ca50bf24a2c91884df194221762d992b68ff3021c058919f240617e494585190a2e18c416f91e68ddb146431845958bf218aa192cc73054e2fea16ec4cb017e02a20eac49f0bf2197a08ec7f905b9021e043869b18f103ee0b080fa81972a4454b83951545021e62780cb186a04745fd80870fda07540be8087026a1e84259905d012e013c8ab887d24e61bb45dd41d583aa11bc5d841d5982a021c259806d066e0cec07d81310fda1e843d3905d20fa0c9442e8bbb0b2a013c00481d5228e06f20eac309061a07540978bc50a6e17048e7459586120c342ca485d89660c24186805124e6220c878817b054a04bc24a8551194a1a2c4108cd8864b2f2c028927321e205ec09c41d586120c34996413986120c3461693a919ad021e09c885d10f62b240ea807109660c2c1868acd02c22b5c027805700a22eec5e58bb7087e00c40258049010e2ee41928bac95af4174184830d012e43c40bd812f0aa231b2566c13918292b2607d8ba7159211c460d4ac9985230b435c86af06120c1c4e48799051e0bbc3a58c170e6205445808af907162c2a0eac87b10ba04e43dc87d91092075407d8c2d0d2a30c20eac13103aa30a45e28161190a041c01b8471191e483445284df18920c4407441d5826207546168ba70d1611c42378c2f1836307c953920d223a30aa0eac5c102620c2418681611592483426f85610ace14dc097817b03a607543be8acd0e623372566c107176d2b2656485c1159a2cec8338bb8959b170423884e3242a2eda564cc9308e22f2a531c043275921ee42e8139276a305242ecbcf17d904e6259887b14c62fb45f481390a7e2174424892d17e5298e0be84b300da298c09980c5159a170429f9103246a00243e8905b08fa21245644acd978a44cc23884df241a323a565c8c3096601b42e081390a7e200c564c64d0ac52af6259817d11ca1ebc461805100da170409c853f2206158c007864d1005298e5318bca90f70cdc19d8113036a048c43d8c6e94c744cc23884df241a324a43dc4a502fa21ec0be8307157a298c3a98c410622314a55ec13302fa0cb419d8111157a28c6145804914612af61848307157a02146298ad7175a041c5668ac907262b2a56bc31105062c8255ec30715b22af40838bb706222eb243dc6bd0d5e05b4932828f0f3218240998ad70ca22b7a08ecc3501960ce419b832d06762f2408e8bdf17f604d40be8be290bb417482d887a823b2f246278c350196217408e8bd7174a05c45ed4ba58fda1e9c83e814702f60c2418680fb025e05e42a8829117b2301c6048ba525452f6629b8147030a33442e08ba50ac52f5e0bd8309061a2f5c5ec8185025e15445f5411d823a048a5d2c7231899048e19b832d06760ce45ef411d823a305407dc33706760c24186812722c603ea08ec7ed0f4e41f43ef814706720cdc184830d02e205e408e812f090614dc2a88123058e0a4462683d1016e0bda091c291066e4674391919b016a17440ea856316521dcc66a411d80ea1fb43d0905d066e0cec0de812317c218fc263906b023a30042388ba4823b1fb43d0905d0966455c04b804f0ffe1fb43d3907d0fbe051c6508c87196217040e3811d0efa07525f0cc0d22ae2f8462d485d819630d45e4833706760c241868c15260a152c098812f02f606f442e8bef181b30343478c1097df0cdc19c832d06762f7c5f1d27317612f8625992a9012d217618683090a9604bc0bd80750c7e217426391a5113630045f08c8717a61fb25edc33706720cec1968bdb028e02dc08890e5174d2f4e8b287a097932f242388bb097933a8462a4b3b86120c340bd817d030a306c9d48c90948b18fc4fc4595a1e2025c9d78bc8864b192c35e86af060e083418882830bca182459d40cb986a313c06583250b2a291402f914718d9291621e8073176211bc5f18ca509922f4c650849d0a8a48c44a884ef225e126c2ef85f918861c8c31987ed148a32a25e9cbe3006a17040a7917f0f4a1e9c3de87df20fa2f4c654900b195a0ae45f7933519612fbe18485370a7e316460f4bd386120c3494584df020e419c070856102f6031429b812f183d291614290570ca91656065859514892f3e34a8bf2948b)) (q (ReplayFast.packedGroup 6 0x31063918a12861b18d425f86fa86130c241868551242d28c629c85b31425259e82f887a8fcb1f9463048cf8e46233a1edc3db18c11abe575913287b7021c5ee80b307b6259c5188c690d721abc091864b0e96314c09183070e624934620519184a2460600987fea2cb2e7c4478b86a2c702cc84345cb8992172c0d188b0a2b702bc8434b8d8b6e4b32587cb8d161d452e28d8452a27f059c4e4513b810e318254dca9507162a6a2d1c5a3080a03f43af86b70a2913563ff801313b21214323845308aa13544b74f0195622acc3b28ab49dff35740aa8ce89d733c0475c8efea257110421e84810b0213da446d12b111a2c52895c77f0ef62c6a63ccc790b49448639088d6973710f424086650c112c76242845293e727cc5cd8767163944661fa82e908610dd61f783749ba311bc6a64231846237446f04dfd88e237f2866c71920e936ce6d9813f1bf93cce82e87b89ba3052c866427b9e6609ec6e84ee1807a44624a0c9411dc12fae5f58f32a23b06348db44d781f2034c26b852a8c1b18342e84c3f868a30fa85ec5b7217944660aa91b521ae03a234eca550d9229720f2c1e50d391dde1b090b88ed31ddc3b48b1c9d7316dc2d98efc905b152c2bd4473905a11ca5d4c4a70cbd2aae23f8ba894db055c7ba4a6988fe120c2d54a6794d22aac536858914cd2e667be8f770b723dd2555c58b0b1a2aaa58fc3f703711db63b68b1e93e71dd45cd488d8eea2e621bfc37f111a055475c488d86fe27ca1acc241276e0d64364888c9b8f373c0618dc6a1cb20747ba4aa9a08e18c2534cab5155216445344b9d8bf618c25cdcb1b0ed62c7a5cccb1b0efe2c5a5c6c76d0eee2e72588c179265a05ba1bfc153027a0dfa587cb9b17321da45c6455b8aba156c4fa4add850e1cc45774adb95b62b74587859116312b762c6858b16212b6e56e8adb0b122b8286ac05d0562028a405c35901e51fce40587f2939b01c465445018a7e14042d989cca1a3191c24d4bcf979e214a85ed2cf0296214c3f081d291a71ca446950818a1a451c46f81a5210142ce0289250a15b0a6411b50aba0be43c284dc041215643c2847c8b92335422e8bf814f122d420686890f520f345dc9914acb896605f48818097001e2b2c3d75059830a026a82bc7170eb508262f282089e7b138c8e542ada1160ab2797c073099641e20ddc5c90a8a14348a388df242201840dd4db1890a46026bec03900d1337635d86b50aad336635486b50c11335e2cf81b8913b101c82341e583ca227266ac45d1af9334e09a887d0f424812668d09120b247d2658c5cd0aa24b42656c9f127664b32603cc07228d32a60258c0d0942131c6494a9192022a42104c28504113296278912e9943120c649c43d22b6444a606c4851819324615e8990991f15542a9896e990f29c40a19218990b089c8824c838ee62e5a5aecb5d07260e9c1d28b0096bb320c57983ab16b9320e1cc839715f131e6245848d0e4131ce4ad8dd8921305fc4844c6f8382030a636c2672135316e01b92e08e6717043994a7397f229ca269c53909a50f6e0b383da9237151c48d4c598aa63cba62ac1a5263d0276009809c98930a349164c37810e30da108c0430421083e021820e988701d488c4c35892a452a618c717093530be3d787a324c530b60838bde9857031409f90ac985342f48d94c1b832e02c44324c158b163dda609c4830b4d24268a285bb0266041c48445f7886e4c0a2f5c5eb0bed3046057863c981b191c8894c0b8cd2016c15c8e9b26c530263ff8c07802604e2600c8b9057d2ffe30a90db17f719f445c893297eb105c7be4bf3891a197a5f7c7ff0c2a208403082e726364da204dc4bf01352fb639487311ef92fae13f8f3c97d3055484089ba97c705648f843d387a608da5f0c15513761ca4859488f8f02223a5cfc76b0ee61d9c5c1488f8efa2e7a416c82d111d0826020820900fd285e0208a1708912f7e0a5913e97b706344f8905922ad2f66212820497af0ecc0a7913710a600045e7c7ab22f9077e01e8ee903be4c825e5c147217e1fb25e4c4df10b92f1628a852e9777055c8dd4bb989be423a5dbc50908c51ede3db8592976315142779120975b175c2324ba78bae28925d2c63d01712cee1e08178964305e48d54adf8aa201d421f92ae95b345b48d2483582c2211a384d14700260942327c1ad0b5517562ea864f0e1220d256bc143126d2b3601a807e959305f48ab4a9995322b245be877317292b263b8878517092a663c0877f0ed62e024f9cdf7027e36c208fc6410bb903de07b811f13e52a4621e849d232d16768418401014916662ce8599093529ce2628c1294e3050c03c48f98b864c4a07cc4db01f2034a024c049232121ee028912a85a729cc1698a708ff30fe41f987208fcb048c34a8c7882331f3408c40818bf60202193c16721b9048e09183268e1b12cc441430b851a09b42fd823481030c2c183908d05324374040823a8d7f185431746bd82ce48da2c2c15f2609113e31f84a3232d0f6e1848307051e0f6a192ca9915260e545594123824631bc09cc49f0bf21152091c44f17f604e42278123064a31ba1edc42707b50c96009858517621af462783250ffe11bc62d46bd8bf2127c1488a3d0ff11616259804d1762310444187af0f46498c8da8c4f278a31a2091c04b0245087e14889f88273) (ReplayFast.packedGroup 6 0x22a29dbc02f0036008c016892b03de231a43cc26313ce43449db93d28ddf43443778878a76f07ec46a5121892612441a083f3224128be0fd843090f31dac3b38a368ddf1d3c86886ef10f2148c51787e9276e26e429480db12051fa618387e8a76f1d9c8684a2f8ece280243cc7670ee228723f4c6f30926124436d88d70e420edc8dd46ef84c643443b389ea84c74344131874f279d0c0650084471451098e8688409276e4fc451f90d108861104a0086250dae187c4b690b5145e4fbc1aa82db0486272c377851d0a520c041f48a0d120603bc43c87e92772098aa00d3f1215e434451493ef088e148c5004a2d945a111c50247f38fe60aba829c40520a528562238a14a13b12040989259092612248dd86f3060e1b6c46b88ef027642bc21e843f1fae11c484e5363935603744fa48f1a6c6269c06b88f093df08ec4f753ff8476276a9fec77b13b54fee36a93f98fca4f529fbc491090216042918582a7df1df49f7525986c649648dd53f5a76e43429f9c491005a04b46d9812883ef07dc45e423b8f0a1dcc5114233805e006c119823aa76b1e149da53f18efa43424f7c77113dd4fb6221843d27d94fbe3c28a1ca7db1b5c30453eb888610f4304862522e1468e36a91a2a7d31dcc49e53e78dea12440178023091200b42d3810121920d24823870aa7cb124436c912aa7c71dec49553e1892612249bbc3f526ed4f7e240801b011a0bbc04949959316261e3ba898692c726044b1899513560b2c50e53dd8902006c9ee4db38b3e1e422bfc57f1b654f7604981ef011d4f6e36f84f6941700bc00d8a0a92eb25d41098215135d4f664f590d1276e187c3bd89e313b6117428e89d6990b32149ec46c7a78a43421adc35b0d8d2fae7248beb1ec54f6624984810c4a198a9ebc96d0eea25a29eac6f50e1e235a119c6250465266e4cd8775133d1fe6249849106d21fe421653d3a7a228643ba8a1ca15f10f46a3843d1f0210f421f90aea7a31dec3bf8a36a78b4f143b9878114754f3e3b9877d147d4f164f7876b13cd4ee60338902a76f4edc4f5877513cd4ede3c0877d146d4ed63c08a18a76723543ba88d89a3f347c2b153b1830a43aa189c3650625072692290f3039227c2374c6210c461ba2126c24d0c3919c6468867111b9449689289d2a75f0e4c1ca898aa75b120400d808f079a0232856c02f003617ec856421b801a086a868d0d11f414c6e249848105224c6a997d177265d434621e843f269e3fbc2378d72845b1324039854f21a1088e111822d00610d36199834c9faf36dc09f8e1096031a543478fd695fb2bf41c5839f16014ea635693b0a357066c8d553838b7e4e0a87bc5cf0af523f687b88fc9b8706549744baf975e05246e1522f89c648bc27d53a782aa28c295ad2b50ac94ace8dc84faa157004c00b850909ba122c2314a7991b643ba2b4c5690ae6439a1b5c6f30a55091e53782d114f1091685587ec8023091c122801081eb0dac07a49438e1e250a6fbc57713f5372e20482db05a52ebe5d78dc302ae372a6e1cdc3028e052c6fb4dc3975e370a327c5510992193a3fec3f707ea02a2189c3f505ca10c2165c6cf04260c4c3fe82ca839f0f240e7527f85ca4aca838d0710b2d0e0e09083fd070520e61b282eb08550b2e165927e86571bc419588390a09441e88380aaa6c7037406c88e8a6bf07d4837532d86ba0f1c21553278dee09541a452fb8cfa09543414605893e1814331524f807e0a0403d52018c7e19f28fec5350a5a1bfc97d4beb854e3e2213dc27b17d63792573c39515cd09ee5f5827a91e71be447951ef892e3cba07ac24b01e9152614b8660827704ec2a48d109d5b13bc9934c218d1e3dc25eccbd122ee2f622a4c54902763aaa60cd201249e13a49304c178df21bdc230457f82aa04ec7564549827615240aa8eac8a93051c09d8e9102a604c42bf854908e23ada2a4cc17183226142a38549131325bc918457f931211bc2bf4c1f893a151c2a4896f08a213d48fe457f828e04ec7488131130a173c245854709de47bc098857f0bda4cb460f8c2124c14cb627791ef0bda127422980130262118c37c87e5249d42062e78545210147f62458495123e184c2ee802108c9262609d84711d4d13b602689890c02224c8fe891f09da24048d2532386660cbc0de436d86d60db429944978a8e125c24585eaa6430d741b28238a63f124c240829b26371994989c7370e7a235a870c5390e524382982c0ad0d794c0e0b0828f0f31347612082d1276d0b3e27691ee84c309041678260837717240dd91b1228d208e27184350ac221244268797104618cc68e84faa50f0a4c943498d8a722632970c55102514a5e26f9296a5a30a2c8ad52b789aa20822d0c4d90b42155a959c365049609ca957c3cd085949be42d91f48b5b18042d64119a3ea06342a180c502321eba928c0d1267d3bee77d869b1de51b3616c8a528bab1b342ea52358b3a06e230dc0630c361192605c4cb1815489e3988a12a4331cdc3605217857231b4265826d0cd202a417c801300424d7a841d08300b60bd474d8264931b01b44c6521187f224ca8edc42d24e20fcc09540f5880203d2613c3c9184d473e0428178a3771b6c93743638db60d8c18f40ff81fe476a899c3cb08551dde1e4877687070f141c1505fa0ae13fc3324c69815e1d4a629c16d246d))) (q (q (ReplayFast.packedGroup 6 0x23040fb867d887a11042b6c56d27b519c611988c08ab71b7c9ea42e588da360a12bc76b0efe288a119c1f7088600bc00d8441004600b486882570dea1c3c11988c70fca1dfc36086d511a908ce0fb825720c222ac8d788c501e20fe48cd85870e1e1bd4119844308821f9436086d51016235212bd0af21a208cc26f8493091210fc46e82e511921dac46a85290a3a228c12b88c500ce187c33e88d10ce23352172c77121a108ce26f81f7115e08cc2ad88dd21a242bc3b588d50c4a095a119c8af09be124c24482e5046619f2172d3e105ca0d940fb8493004612248cd90af086245bc0e686810c42095a172c49309120b9434082338c4208ca434c8691bcd235e23688d691b307e483748d788d6356a466c44308820c1c8c547939ece0a9c726424d888610fc126426384c6073c4f546ef839e1bbc51f441b8f26106a459c6530ca228a22a3c58b14210ede2a383b6915312548c6488f8b6227ba43cc6d727d5206e34d8b0084c30d54130480f87f244ca3f4c6f521991c9e3b9888e8bdf17bc831461b8c0224ea0edc1db184d09ae2e4826a8c1f0aec636455d8986186a2adc3f91341073e39181ce89a300f474943cd8a8e206a1dbc6b70e4d0d8e2428c34866f4dc44a34137807204da165c1331215090e24a8f2a846f05448444215839e098c4f5821505d2236210ad0d1039e287413189eb27a2124c240802f00361224340861f1452197c311896d03ee0bbc4c582370ca2085447141f791b2073e86881cf27a643443ba90d1039e07dc4cd82cb039e235416490d1039e07dc4cd86ef066e090c249848105de0bc44c3866512d2194c1b1824107120edc4e383ef2142203c7ce87f726fd07de0e7824303ee0ba446a41f7839e090c86886ef066e0fe437a81f7215e10bc218832d276602fc05e931f18210b2e0e7824321a21bbc19b83f903ee10c41ae89b506ce23fc1b293d7069610bc1c482cb132a499c06b8934876f0fe438d838707764fca1b1c87f1ef20e644e343378eea28ea119c257215d073e0e7852304860da437981f70dde42bc11987f9085a0cdc1fc88d70dae28b2166c97512ca256410c89548467073c29182430dde08cc3f48a05137a14a406d890684670e240e7852304860da437981f7215e0fe464587e526360d8c1db93df275a02148d0911904664fb416643b783ee090c0e7838906d2322c37990af0fca4c6c1b18523076e0f341708257039e090c1fc81f70dae4fac8d093f3047222a21e6c6f30fca4c6c17a828927da095a1dbc1f704860da464581cf0a4642bc24884810046122488c80b705de02ac8f6859f2532174430f8583184e0b361db8447132e25944c182cd135d0ede4af899312fa0b344d343638a4642bc31282f104af233422388c0839f090c1b481f70dde4344017801b004600b49e78c8b039e0bc412b41cf8486073c36c852703ee0da486886ef279e322c37983f9085a1f9498d8389088610fc1db836327ca4abc9f5862b209a1dec47b835112c50ede36c8491079244aa0e7d0d103ee090c1b486ef279e322c37983f9085a1f9498d8491090215ec1db93ed051208cc36b84910886110401690b5039e04b49ef823127c50ede85790d10ef60eae50a89f486c71dec4d542cd869e0b2a13dc18d1d21090e9fa8263215e43443bd89db0a46147429489d313ae23b422384d101de277c312861f27b225744f1850306ae090c422886d059a183c34892808473124424085230b06496411841f784c6434411c93fd04c608e49dc823904c621e429181f71242274c06c88ec847321e424884810472148c0f981fb0b0609ec1d583630d7217344ce43ab8dde23721b1c427083e07cc0168523003607e40fd81e706d21bcc0178023087e1474080834907564cb41b18267141608dc30f88b31152230446288d10ca6157422e901a87570eac474891901b2269a1d5c8f1124a036c470427b83e600b400d848103f6023424881e7025216c41bf93b6847321e437784910882122421f8239067e0cdc1fc83f707e6448420f8a23139e254c2d586db0a2a26f45088395182908e611c887906d210ac1d593dd21a2156c24984810cca1244016827b04660edc1e493f7025a0f322adc77b13010f3624984810cca43449f2877b130224ac329855b12810eae11c887906d210ac1e6932d27ca43443bd93631255095e3bd88c6847342bc868801b087e109c11c93df02d202cc8a0898e8473434437793cf0fca109c210887906d21bcc639875d0ec21aa49f39047058a0eac9f78369005e006c01182e10542095c30f831d04714fbe2498481005e008c332865f05c2187c12b53e78922122485cc19f1c3531ce43c84930902122463982e10d02187c32f88790926122463982e10d02187c01782eb084e0da400d82a1217208e2639c42710f20da41d5cc7307554f3e3bd8a2298e721e485c8232931f263c396872b1b1a11b480d498f9ef23dd4394846b12ef11c46bb43ab8926120433287e5084e108443c83690dde1244244802d220a25dc43f83ab03d6076c097898f0a32169c9f39300931f1244240898e8757109c37784930902199443c910512ee21fc24885810755263e2bd817692ef263c4de83a718e50eae248802d025a0eac639837f12250eae1d58913073625da1d5c3ab073224729dcc1f1117921e643c877521a14ede9db81f303f6) (ReplayFast.packedGroup 6 0xa61318491003607dc0f7848103f616040fa8023087a11040e780290db613dc0e789031272036450040299272008c4dc93e501ba280200dc0230926120421f801b039e00a43778263069a0fe41b4898b085a19941e4822b10f222ca014c01b004607dc249849108861224016843f0daa0854017836922321f941e893d5085a49c421783bd067a04bc17886830c3a18ac014831d10f100a637984930902110c0148489127e05ca017c307005e43440df8022805f006c10990d10046189430f802f01e6223c29180ee81e71b5489d93d481df1c0c868888f0a3a03ba017c6f307ae00bc89d931281df124424490d1111e15cc2e885af0706161c36a86f30e8e1d2435c80f302e606a40d78349047e03bc47689d301b6268a077c3e90ee628cc4de8907142225c417f834f01de11741954215a1a2008c0fb83d923f60b9410a865b0e92250c2b9888e85cb0f6486885231bee1c3c447421583ee0f648fd80230daa43443f293d50625084e0e790d10036008c1b785270426085418085290a420d3432d82e507561e14892434d83ee1bbc13182ef0bcd0c0601186d50dae0c0210ac2130046124c24082150daa1b5c3334215842a084c011836f0036124c24085290a421994172c7e50922122421f83d127aa49c42d2822f047308e423584711af108e61729010842b008c86882630daa14a489d93d5111d084e011801b042a08e41a6830704250d360118527039e1bcc22184410fca1ddc36088790daa0c02183c02327f6098a11cc6f303ee110c2208085017e0bbc3f282630daa1b0210ac0230a4e073c00d81f70d721aa410993d504c60c042f3877705de21e2109c0230a52149c868801b03ee1bbc3c5821310f200bc8fd888e8427434451687710755006e3f28213004608e436a82150de612442218441005a1b049ea8715025a0c1c39c801b005f4fb443c8289005d006e8688023003606fe44785230625006e01186d50902006c1e78093101606fa183c02304721b549ea8213042a07dc2498443091210fc1838369085e446417891fb085a1a0c43c833d25610c1e11c80230daa4f548688215060d0c4e89287731459084e3f290d1004608e436a821527aa084c183c88f0a52148c478824da7d22482109c02d09221bcc36a844308821b0438a812d0052124c2448481127e4c4c0fb842f27be0bc48fd8a091262244c48c890f123a084c442423980461bcc11c86ef04c60fe41b485e70fca4c6c2164239842a008c0fb84430882073c377826307f20da42f3842d05de21e41f183010db242d210ac0230de612442218441005a10fc18386db0d8243440e7824d0dde098c49c90b50bce1fe409682392636085411582578d121a547cf424d80460c1c3798443088203cc1269261237509363a483cb07aa006c2408093005a124437983070886110436d86c10e2a04b486888af04621dcc49040f3860e1bcc0fb849309024c4c8828c85215a282405f40f182c24cca017c63d017a07da011c0f103ee008c24490d1278a09340fd802f05e20c4c1b28a2f07ee02ac05e402f81e21f9407990d1049a07dc9e281fb0dde124c244843f26e200bc21782e90d0648cc19b402f8dba110c21e802f00360f3c1e59313218103ce07980f10d8d03ce07881f70926122412b81fb0c6203cc189868284af03c4868824d8ce2095c51d42338dee189a117c22f1446151c4a9422f845e25242c48944845f16342c88a0681e718c4126862681e308bc07880f30c6207dc131823307f20bc451742cd91364622117c0f3045d08ce13183650c6108ae115846d08d63612115cd7b08e2404a079c43d088208ac2b690d101e603c43c08232845703cc20488c521a103ce37a870f069a03c411580f3135e111c4d3867d059a43421a6c4430882231a166c77f135508ae07882330fca156a079c70f01e21f942ad912507f243443bf83ab235a03ca0dfc231114503ce0fb81fb061e14c48ff88d907120f3c17882cd0fe103c61f6822b045e098c0fb83f903f6073c51b8353037e272c07891fb08ee262c9d788b681e3073c0fb81fb07f20c3c249848107120d3433280f3133a414c078894e81e710f466c917104de09b421840f186a6124c22185870b36283407887f101e6083450086e3173506fe0e7844308821c6c85a87911b6646b43718587129e28340df8a00869b073c0fb81fb07f20bbc93383b926be0d3449c93f31396240c3c68cd7129d08be9e990d08457073c4dc82630dea233438d89cb0dca28dc221843f06ba0dd41c490a9045e0834115898b12da18bc1cb82d7209a24e44cf926b06b228021bac35d07f21bd4466871b13961c143728a3703ee124c221843f21a222f49e9904d03f6266c2168431078e0bc45cd896d06ea083440687eb1a3922f61ae81f721a24f4c0fd843105e218ba45bd0d312d9228e4928447125d0fb636e93f8846727f42238a2683ef43441f6823303ee22f445b878111aa148c29488c101b6228a0fbc1f7060e1b849ea90d1046622f43b988dc918f0c1c37086c091571c3c9c643ed915643421f4c3ed07d2273a462d3b513b61dfc4f348ab91562322447c88f27fd22be249848108861104244830723764f5436088ef046224f2455c2330f0a22f2405c43d088213da338c7710ed62862119c671046643443b888c88ce31f940fb86710dbe4f5446e42338466)) (q (ReplayFast.packedGroup 6 0x2ed46898d5f21de126a151c4ef0b9e00a448f898502d60a8c8f3492f80ae116c9bd8ea5060e4a4c2378d12915f11bc69b485b90b611bc34d8d7290b712742779291246217f42298017002a1a6409188af08de364c5e6885a915f015c22d88af08de09e486182451a424a4c18348af88de34f21acc5eb123a116c1ac8dd70bd622bc2f585cf093a13bc948923108a600a42fe85ed002e0054497893121de2f7454849318bd61a6470e492f8bd611bc9498ba119c224ae48f80c5130a04c4221492782b24e1a492d22b12dd248697e8df08fd3169c29986ff0fd124762f58809024611bc333891d1aba355c69b8d6111e2127c522803f0c7e197c13a807b0e461e9c83e928b1dfe115426f8567002a243a48ec46f1a9a199c2378809099a354434d8d4124c61e9c83e8d73123318fc24f85f903aa114439184df02aa159a489c49f0bf207545dc8450921f18fc24f85f903aa114422a86df0032047c3368d908ccf11bc2f5866719d1242e512928a920f28948fe490399ce17ae235846f1a8e176c2f548ff8b023cd436f84e90e6a439c36088f78056047a476c0b302b627da2f5cd29114a374403b845b0bd611ac23788ed1a8e3a6443a920d1aa202cc89f86e31d320c840598d351a8a1cc41888749152923be3ac868291db34a443a846f11da23ba478c5f91ac123be2fc8d5091db11bc6a1846f0d2e3552474c15b01662722473c6110c8a1772471c5cf040923862e78bd891bb191460c48d98d363eca46bc0ad21191bbe3778f868fef1fdc41748d58b820c1a468c1672665233631986628887015c22148c98c66151a463c69b1f1523160ad909291831d1c44dc4c7113522f62a784928f1313243c448b78d163e22459c6951d1d2036264880c8bd70d642f5846f19cd22be34d8e02914711ac724489b8a9e191c24945eb88d617aa405c4a709423ff22f5c46f114a351a1acc359101617ac405846f0d2a33ea447c6951c05216e8778a908bd711ac42d846f19ed0cae26584a30c7e0ee42f391d50656388c2f548858d2a389243cc40d1c41216e9488dda901b17242a2883b0946124c1dbc4a30f920eda405ccc306b1202634c92fc9003027494f43018c7e0c0426591d48cfb19f47b884131ec11fe625280710a8a132424947eb8d3636723e4c73b19490ede1db90a48f171a4c7d9462588de34d21acc62506b21e2c34a8de88f1b1a2c6f3478b8c4a0d646f246ef8d2a3e2a32dc00d14c50d66183846b1ba20d642378d511a8e1bbc34580950ede0c1c0438d4502a2196a3bbc73100961284906845509be177c40492148cb7015c6a98bb300e232a4906865b1a9d1dbe9818161017a2722377c057159634421aad37b226a2532130c3550f9209821acc46b08de1b6c6a3868b0d320d62372c2b907910d666a98d4319fa2ecc1ac46db88de354236cc4c723ae20ea36bc68b1f4d1b1e1e082f28c4b189436386d7060e11ac2e0808708de2e8c6728ced278e17e4945825b19d605e40a584f306220c845ea8af68daf3a8469446c78d8e3782336c4c70ab619b2363c46b1d423e0a34fc31101c5047e308811e8cfb103c5fa462588d61892338c103279919b626391d520ea124a32dc4df226d1896312865b08de199e34d8cfa8cb711bc67446259d42338a2f7c06f22cd17ae3a0865e8aaf297c3368a4e8447156c2ab401b8036088a116c01b0459093e00d824e81ff006c07f45e780363cba2cdc01b21d1166600d8598889f006c2274591803617aa112c01b0449162600d869e8adb006c91d4561803620022adc01b2351151e00d91968a63006c621449b803643fa24bc01b13a9124e00d849a8923006c8214031803600c2244c551273a4b82240c7331e4911de14b922c88930a342fd8c491e7e461c873432b8036128c79784970655111678680c50887216c75244418642441492a84f10a6910fe89480e6887b138c2b043ed93d226fa1f4c5390b66158a183c3071a4d0f66138936087ab180490b43d1909a1ef40714301803618fc2538f2f099601c42278301092e18445d483cfa11e48021e4c6f72695023e94f8013099602bc605808f090a47521e3c28f23d10ee631f84cb140647543088300875704f408c4383852629121bacea11ded0dae1fc919a86b3021c17f4353a23e441a1a7c28d0616312413682b908890d3614582b9015e132c841432b853a461a189c153126d0c1e2378ef08603006c31f84cb00e6128c8f78f4485ff006c0258c0d094201c415c84cb0936128402591130e321a0a172c53503f614ca131c0b7149509364d48dde847f17bc14e423b96c62dbc3b78b70845f063425e814321d508569a785b50471084e03a8555120907ee371892683ef14fc40b41f580761122074c8d71f7a11c46ac40e381d2000c07141f180ae12e4881800321d9078e2a592aa839f006c8a1844f0f2106fe00d893318621d7a079c03d027601fa077c03501bb053c9d840298df20daa00dd0af003600a2017c0c31f2500b619a83410855008e6e38e1718de381200dc02f00460374294843f005a008c00d81f703f6173c9a7824d0a46427447840dd804610fc016934f003607dc06e8239111e08ec0fa81e3045e146443588f103ee239c9db858d127903760fb8491091216ac0f1888e805f008c9fd8028805b008c01486d5003607dc21f81ef03e2434444782cd27a9) (q (ReplayFast.packedGroup 6 0x21c1a8898b12fa413c077825d00d2041c77943518b36127c1a88ff8842b021c7b341918b361544970812f02f215e41e0866081db021c7b3824d236a1e9c83e81550c7e021c07682150322399c71681d50a7e042e391810a832309348da87a720fa055404384cb00e618fc0c88f8086a335b492f8f0a842b03b412691b50f4e41f40aa863f010e085473382cd893e07542cd87231d0214e40854215849a01d426591b50f4e41f40aa863f03224f0a0e4c1550323075483587230a6e042e946856481db09348da87a720fa1e943de87a120b600f40aa808709c611b468282151a3614fc0629245136227c40e480e701c20fc41a880ed02161f143ea8d890b6a064210ac24d038e177c22d8bbd059a11b42718059236a1e9c83e87a910261eac3d0815500ee01ac04383d304f2134c2ea8d830a7208548e545d5832e132c2a885cd1472362470d85d501563f6400f83732576492c7ba45d58cf6448c381862689a702fc69592cf1b06211c63b817907824efa1e9c4cb1782177c2718d3b0c1e0f4c0cb89971b0614e494d84d30baa15924cbc5510b9a218470d823d06921c0c5ce43d3817e34ac9678d8326da211c63b81b1002600840bc8379047a0f4a126c087049a3e624c3c0871f3109361268851012a021c5f28cf10172261c6db8bdb1c2611b43368dfa930f021c6788be517ce015c31f846d1bf6127c2fc81d50b36261c709904f2516374c22a84f3002e006408f8a250e6e1c4c38a8e191eea0c84097812d0b6a0c440ee8a92932b185c9864993810e377a126c0871f320934428c79f010e214247cc46d1a091e7e04392f0849b093431f80871b522f9c5f28cf100e6132c2368dfb093e0754835855b251619b466e8a24849b264c043824d0f3e26a447c479f810e1e7c47ccd0508da3a84733479f894e166c31f80870996179c8ea85530aaa1e7c428cea11f011e7e043879f08da34aa3cfc4a7010e052c2368d5b177e34ec6c184e7259e2ea433188510e4609d414d881325da3dd2126c0871b5209340438cf100a6374c0218def04ba37240a5810700d21e7c3ef88f91c31264e043923919e211b48278dfa931f00d411740ef9a763bac0778f569317360c1228d2a930f33c46e48c2d1c250fb60c683ec9307015c04390f115923b624c0c87f22bd25f66b68f0b185a3fca4bac0871d562f6c7cd48bb8d6e1aa427b45998b3206fa456c8ad05b622ea4b8cc010d0125b603a913d092525a686789f092cb3dd433e93071df9258e13b8f38810f11bc0438d29209e1b6a4b0c2971479257e6108fd281eb080407a820492bb35340ac8d44849f093c883495989d6114a4aad1830d05254e53c86c08a931d042a4494f89464b4a4a4c2971d0d251e27c91bc928b1cb47bc455f8b66157a4a1c5cd0eaa28e24a0c6891ee124fe2e68c1308a924f600b91f8917b190c45e493b8c82412a2f8c5f108a1125e24f849683bf14fc0ef4939880a324249ac0c5027a039a336c5f9093e115400c8015251613cc31f811f0cda0752447c88f1c01240e3458daa91ff1f9431f849b0b9e128c0af854b11fe4612043c46f010d11ae3f29172810f240c2358086925f005c873462597924a2a043c0870c4924760b58c18810f11bc67187e5010e09d41428d511766096a48cd17723f9243e34a8fb291b34dec7d14087807e01ec3d3907d19c61f940438d4d0db64df42fc849f08aa00544878918914716cc29c89128ce327043404269899209a413883528bd7053c0e0858707664a8c29c84df0ece1df42c981d709f219c2043c087050a11bc67192911aa10a8e02b8244810f00fc03d87a120ba17ac22d8307123a128c948808708de43b49bd8d6f1a2e166c46c4087923a4a442f582a3010e11bc45180c3077235c248ec46f0db7355434a8d508bd717ac9488ce283c7057c0f18af709e20c822f5c5eb0db52066188815301c517ae2378ce3093a1f9401f85eb0b9e48c427785fd0bda00a448f89850af604c40b580790f4241744d282a510320a149cf48198e8a1c3c150891d0cfe479c30f8818923b4d746a848f185720f247ee48c78d2a39c236dc2a308de1b6c46387e507724a4446cd3c11ae1231e9488d008db711bc46382a30162133423787e5086e173c8b986db1fba1be437b8aae8db71b6c34a8b06918f343c68546db9ae636746cd8d97252618d414284d11a490a8e23586db0546231c2378d62918f1b6c61048afa5223db236dc69311b20a8e1518f630546231a333c17f03ed0a8e15192910cce4bf44974667a5221a6436d42a38cce0a8c4048123123a22bc63e8e5711e23f42457c123115e24bc31f928b093e17e40ea84f308aa005400c811f0cda396463f84cb0ab62892457c5b30a7222bc01f892f126718fc498ca45122609d488a8852925f11bc6b0491d8546199c404892f123a11bc93187a720fa048c49885bf1b36127c2fc890f002a1152498c69b1232366a497c12308de36345e38d0711e318fc945849f0bf2075403984cb11e1247634d846f1a8123c62ad8455144a006408f485b848a0c1a24dc4a30b9e1d040b58f350cbd0d66263805720ba20ac04c9157054a05ec34089c312c10a8e48e835910b60a8c2378d5685474a4491885fd0bda0a8c23788f08547127427784530066005c62785eb012a02e422d88af232a0a143d0905d125e0a8c18390ed08de) (ReplayFast.packedGroup 6 0x50432581230c7e21f447f92630f4e41f43d0905d0c96048c259869b11ca220c0bd82a507923fbc31f81d50cda4a2c39184ab1d9e137c09d939a90fb498c3d3907d11463dfa0a0c69b1afd047e0768ddd023e050443e8d77203224c42388fe69263192c091866c90fb03b46ee811f10fa24662388d190a7e35fc2df8f3c90fb03b46ee811f0282192c091891901da192c091863f092e21f456b81430a7e1e9c83e810b126219b47324931898e2b5c3d3907d0f42417429f8143007e192c09180ed0c7e12cc02890eb02fa220c18382a507921a0434187590eaa24c47f786170c2216fc4db859a926318fc26386830eaa127c4fc81d50bf20a4494a410b9fd2042c0ea49199f6a19b47e048ff9cca19b473b487d9d7a19b476744978c96048c6bc866d1ad50506076814112ee00fc10fc471092d050625780ed007e18fc43e8d771cea3efc7668fe700a206348758141043e3f8243ec0ed007e125c29c85b30c7e23fc56b81430f421e9c43e907d1226399247fcebd13f2075413a872317d1125e68c8c871a05047e08f80ed25d5047e076863f11fe047c7da84971f81047e076811f1efd166e2e68918823f192c091863f093e166c653811e91ff03b401f863f11fe3efc7da85b30a7224c247fc0ed11fe24ca06ec05101b924ce32581230c7e328c08f8fe691ff03b47bf85390b6600fc499411f93f20a4408f48f9a46a029247bc4af119f16cc65647d98fb61f643e6905d2399213e00390ea908f03b46ee481d89f6213c21e47e99ee23f1c9c48fc88f0f138c95945e78a723cf22cac69b21863b52280cded09a71a6c707444981da3e320e1c31102a6070a1c1c0c50a010d6642e8fc0864712bc2598e76863b1d0475640d38d6e034a166c18d13e1086e14b8c7083b341fc1f441958c7e057c2a5819511ee439a0e4c4e30622070e10d80e6832b128c0af854b09a6197a076c19501da0e0c2bc4195810e03b40ca90e30f0e03b40ca90e3010e0d3c2bb80ed032a18fc0e185fb04da0bf43f28323051a48b418583cb05e64da439b88930e7a1b048c392c1269240ec1a790e30a1602dc2fd828d04da3cfc491808703920434863822e8387070c0ca80ed21c6021c1a785768387070c0438f75032a07640e184c7010e3dd40768195051a438c31f85fb141248b413684a31e0e3e048d987a10c624174455895483b303b431f90e3010e07241ac81590f420b320e1c19503b2021c7ba80ed051a438c31f85fb141209b46dc918709463cfc78382cd0f4241740e19157134a05ec1528981025d0b368d98f8083b303b414690e3010e18fc2fd922d061609b40e4918726763cfc117844920760c740ec832f22d108be02b8087045e3afc6b6898f1fe508be02b808708b60104423822f0471072650484a3096906560ca80ed052229142bc41c3a2ae09ec04389831e3506560e18992823f18fc0ea85f9023e12ac0ca8199208e2aa44ca8594838707240e187e5059a15e408fc63f03aa17e424f928b02f2115400b801921ce047c2aa91d71449151e15c81ad0a8d12d67f8846d1b010b3625a81c90386021c7ba80ed0fca18fc1dc8e7f1c8605648f887a720fa0b342bbc8f91ccd12d625a81c28a8f131c2a8915f10fe4a2225ac0871eea15e49cc815300fa18fc0ea87e50f4241748ab89a502f60a941e484ab8bf2127c9458455002e006408f824d8dbe289438a933e8393021c25181c30a96179c0e48da900ae18fc03a85471c263dd41268dc921e206143d987df1c3205241f8c5bd20a109360438be711fd07260e1824d0946152c2f381c8849b021c9b981c30c7e128c12685f903aa152c22a8451002e15dc873424d80ae0fc40e180750c7e128c2a584930956151c0438f75049a0a047ab8f491dd601049d8424d80ae0fc425181c30c7e01d42a3808700fa1e8482e824d08da262a1f8c1c307e21e8404393991eea4a4c8f08087249e3d221f8c4a30a96179c04383f1180a23fa1f8c07520ba455c4d2817b054a4cc40e7867f0dee23fa0e1c08703863aaa1dcc4cb23aa3f720e4c0871c99070e0438ddf03860dfc0e483b9010e3dd49cc807d0f4a1ef479c8ef3026e352a1dcc08701da222c6ef939900fa1e8472683599056417431f84c723aa1f9425c805722ae26940bd82a50d02457c30586170c221d6422f84f90b9a45dc3f441c983860dfc07687e5010e18fc1f880730572132c8ea915f1fba1d3c0e48e131c22372425a85b701a90726043939900fa1e9c83e8f99039215e20e1c63f09460ee42a38073010e3dd41ac881d02de070a1acc3b9010e377c31f84a30a8e01cc0438f7502824e6403e87a11c9a12e41ac484788da346a1dcc0ed0fca0ee41f8c0871c9a021c6ef808727320fc23eac89b09ce28f23e2c4a306421b9c39d85828f0f33c42368dfa8bab0a6c9344579810e1e1a13dc18504f5134e39d873526ca439a1f8cf9b21863aaa1e9c03d26850d4624592110d050cae842832a81db021c6a5846d01da261c04392911f0103b62ac80ec849b3c2c8788ff281df069443040ed810e3d9c076879f010e318407780871f0219b44ba40ef81da09343cf91b50f4205543d3907d01de0d44043863f1f023e6c0ea928b0a72233a1a8d05d134a0a944158057097218fc26386810c1617344a3845e81df0934076879f02aa46d43d387df0f4a1b0c01e80570972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3655887f115250e8643f839e872f1b34525438d871a26041d08397152d260653e838f14fd0e365288a4b071a294a43ec87d0f021dcc55d47d58faa3dd22d0c5a10e360df497d82c491134bec0e2868289572224255497d96822ce41c58b4492eb3ee40ac8dea8fd31fa46f749558082284a112cb0d16161d945844199833208924a3c77f0f0a2e0a499c87f24ea4252498c93117261e045bf47e98fd23eda498c77d0ef61dd45be49138f0a1dc45c348ff8ece1dec5c0424995fa2bcc57c839115e9078612481e0912f10140df476d96962ce41ca8b408ed31da43b68b1a908b06ac64846a58df21a9216ac5d1017e211454f82d515012226444839323ed2226547839d152d21f6550876b154921660308a0e873f4bec15f86828197032c54d8391073e2a3a423c40508021a0a3eac15302ae38423cdc7a70fbe47622b6c2fb05e60ae405b448196ba2bbc5738ae8889314342d743a7973e4594393877517090e8e22483a316d60e745bf43a3874e0e8c5b0444996722d2c1cf8b4484a70adc8af83f905e508961ff90f5112d050611292250cc102d605a848082170504224810b00e218fc26182530c2a480445c856c88d30b7c1c383e385be0cbc1f987c707c90b7e1f183e106ba1f1a129c10b0986185431f88b923aa1e6c03884a721b60b7c234805f04a51e6e3f2811e828305040768d49021621640a0c10b00e20504227879a8f6f1c7c1c041418c96048c085814105361edc253863f00e2131c249854d23aa1f523dbc10b02820a6c25380ed108e36443db8d771af214e45228a3d233a35ac2ef8723245d211e3db810b02820a6c0768a45108d218e083805117bd1ede3db810a90b33a84076884682830504750810a828303b40a08d4901da0504423c4711efd20860748fb48f6f01c43cdc4a721b6130c31f861517f5168643f92750701151e0d287590b5105062d085470282042c129c071094e436c261863f20d21854234825312e116860858071094e436c2a3805f08d3130c30a920108d21c642d0466da10e1e640ad80bc8a8f042c16fc4c30c7e01c425390db0aa22ffa14ec5c110c505060858071098618fc253829321b631342ad88888217042c0a08f38849710148cd41418282042c224414190ce130c31f8615117241a416f824b02162f940a0424b90ce092c14e84c30c7e185445c906905bf157415f429d8fca130c31f8615117247543ff91d121ea411c5f792dc8497042c7ba84c30c7e185445c91d520d20a9443382df0172493c3d0905d053a092c12c825d177e151a125c28104950a766ad8e5500a2026425e92a71f91092e14e8971049629ba16fc10b1eea0a04261863f0c2a22e490091d520d21f9443f82df0a8f1ffc317870321e90b7e13882e705be49fc61184ab94f629f41c58a7e87731e6c03f410b821612ac1dc43f1830a05341f8410b821612ac076847125223dfa255c10b098618fc30a87ff240222e400e856c8217042c69a810b01da12ac7a9847118123d2a255c4ab021603b479b44ab821611c443385470a7216cc25784c320d2302430a82a51c824804255870c8a8f30249538f4c8217042c2a3866d0f6e2f1c261864b024618fc8348615054a22e49538d8b095e1574433846523a20d24683804f0e06026435f87af04e21e8c9318d5c8f6f151c336810b0c96048c3db8471028241a460482a51f7230bc38641418986305c0a047b78cda042c2388867181239a2336c8591042151c085866d10fa12cc26188470b6614e48348615054a48043a787ff009e1edc4ec4847896641a415288ff24c61e8482e8847013123fe9538d5e90fb130c67f861524c648043d0874f10624a9c4ec8d0909f212bc8c948598a8e2084085885920d20a9460484af08e2392443e888290b3151c410810b20d23024152847110b21c3443ec7af0f4646d242cd2a71cd5211e02787fe8283050483445478216151c6798c091bf9211605f85d114ed151e2a3882190ce042a2a3c10b1042302423885469043042c2618cdf096641a430a82a524021d3c95387ff19ea013c4ec85b30a721ede8ef84f90f6d19b608584c30c7e475432581230282208208fc7ff00c2047a2a3cda50a8e4a9c6ff454780a212cc261863f0b6614e44108615054a480404c84ab8e9e1ecc42c859309f2276224bc157270d050630a87ff056e474408fd0f5208e1c0c35f410b821603b47c7410b877211c408f88470282132c039864b024603b431f84ab092e16fc7b892630f4e41f47f7906b0a6e19b40aa810a892f03b424b44d3a0d614dc4894497807e132c039863f092e3dfa255c847023e050401f84cb00e603b431f85b310fa3ed424bc15509550ee60768d48828300fc24b814108e218fc26582b90d060f2450180730c96048c07683b90c2e0c1c2e0917d029e1e9c83e84ab1fd21d647f7826906a6134c7ed85470e5a31ac75e44d38522488a255d06b03aa14dc62044978c7e132c15c86830792280c325812301da05046bc87590c2e0d4c19984970e062aa42ef81c6828318fc26582b90d061d3c164803f0c96048c076866b095e16cc29c83b9060e45f43d087a710621f7c83e85970b260ecc20c85eb2506211208fc64b024603b431f811f09a6498c3d0905d20b605046bb8e75194612cc472847102f63f9c0ea866d095640648488ecc828303b40a0847101da) (ReplayFast.packedGroup 6 0x940c8d04f021503fe1919011097a39ca05dcfe51fce37e47ed8fe90d3a076403e40258216224c2fd864b01da26dc4ea863f01fe131c8ea80bb0946113c32f802512a502ee0c880ff01da26dc0859239043e02e426380bb079e07843aa81c5133e27ec32589d50c7e47543ac823d04fa088432e80eb0a1e1664295422194fe1e0454141e1a402188c43e40bb8322042c91c821f017217ec05d8631038b03b44db88ab10fe46ec06582da8177042c2fd863101fe131c8af863f25f606440859239043e02e42fd839f038a078432f86d5118202ec4568f7083c3131c2418a690a3a268207fc191021648e410f80b901da26dc44985fb0c962754106863f0cd603fc11084a3147a197c39d87351f2e21f48cd8403057e1bd43c8833d11b603ac82482290cf20e840b781e121ca38e428043a18b9e1dfc4c942bf821617ec31f84a30cbe192c07689b713aa0bf431480eb0cf24122118c341057e0f22114c6c101a212448b0933e844303b44db810b2472087c0c8819584fa094a07fc191021648e410f80b901da26dc44985fb0c96275431f86f3046209d40ca82670c46089c4b8847f091e197c36a83c30e6a1b0420880ff0a3a15cc48d859513824dba07fc0b9044e0f3c114822104ea0e848cd824b067e019424880ff01a216549d18785099a299454e858b202116566fa8f751cbe3d842ca8f768823276c42a43c3821603b44db9239043e02e40c8823104ea094e48c82db0b420f3a0cac10b01da26dc91c821f0172064411882750bf61bfc129867b032a0f0c2088f171c1e39f47f78d7f2042014484d441182160654449864b01da26dc4ea86f30dfe1cd436088db123e48e405c85fb01d6412420889e30ae605bc097824b074110464bc851d13c613721e1c10b1126192c07689b713aa1bcc37f87350d8208c41e18791212e246c28e83cf13062e644e1841105a61dc61688a88832b042c449864b01da26dc4ea86f30dfe1cd436088db123e48e405c85fb032a173c8dd893d09ba1484101824b0742383c73e8d7f2042334476a43a193062e644e18411074119ee05c88ab0e8e0f3c38987150cf617442e289828cf70b6c1e780b903b916867bf856da5d608e49c48e0483bb46ec49e8397025a04bc0ee93a30a531e141d0c77115490e5e1bf81772749094e08580ed136e48e410f80b903220b6c31f87030bf6197c23f82532376032a16dc9b91ee9094e1d08933067e1682118c10b0bf648e44db80ed245a28f46dc84a311564804311827d14fe29bc16d88208323042c14b88930bf6192c07689b713aa36e44d1863f23aa461c4a49239043e02e41298507134214a45ce8267047a033c2b6819102e208c41cb8820832306a40c8456d8b9a45dc0cf82028a5318fc08585fb052e36e410f852904ce188c4b845298c7e042c2fd82971b72461c449864b01da26dc4ea89a304a6141c4d09239043e02e41cf862b0cf6091c410425382160a5c44985fb0c9603b44db89d51b72268c31f894908ee48e410f80b904a60f3c43e919b049614a42e885c5132514a67c7820d0a52034495e45298e4602e42b682010b621b341cb85291f791b3609d89be8adb1c8c1c480b902620f5c36685b10a5238147f2830512a914a67bf80450a5211c467745299462284c29f8ece879f405c9a38fee84a7042c23b85fb052e36e4159862304a50ace31f83ce84a7042c2fd82971b72461c31f894908ee48e411a8f3f07ae0efc096825303fa17442e289ae84a7092c44441fd83fa14a4100421f821609b42fd8631021618fc504828d04da17ec4918f3f090e0c2c3818141021617ec13682fd051a36e4129864b01da26dc4ea82f305661c0c1a492390ada45dc4918f3f230e312444992c113464d2428584dd0202148c0cf824b122a18fc0858a09094626dc076821f1233403c4bb8fe6843f042c146826d05e60a9407689b7043e40447398c2b1d95087e0858c490e4618fc50484a301da26dc91c891913ce15fc10f89be9233042c91c89b701da3fa448c8e0893cf16cc5188b19160a1dcc70749e3a37624f24efc15914251aae35586b50e8d272e98e867b1395275e4eb8f8c85bb466c202840305b9276e3c883fb0cfd275e2df85b9203127560918c9a900f068c40349d3819e04024e7c3071e29272e2e68a38938f142c08049c39f7a16e47e049c182a6377234ecdf902b23f9a0f0ca59149a296c34e81e0937f381c09f8db486b33ef46f683591f7d09f613e8f72937b2a0c5428765150d09f67b2827d1bb903fe26d80fe928f251c49849b99fb611c46b240ff81fe14524dbc9b7254e130c31f8615079d26de31f810b0bf63124261861510ce25c413390de92a71cec39a8952936b4ddc1cf49af8462295a4c9ca9f0f022ac24c5c98b1f361cce2da8f988b8b264c2e287331cc23c6a4d5c27b270a38da4d3c9a71cd63c340be8ec2934f09ec71a817f1c550b6616c8f70934718fc8ea86610e7a48624d0c8470eb216ba4cfc99f0efa1e0455c499f95421dd4551499b86ca086a366c6cd0eff1e143bf8aa0928f1dec4a34997982e1fc24c9c0b5222e3c82399c5bd0b6a3c622e2c5c50e6616e4791498f9b6e38446158da8931716fc2dc8fa285af0b5c2da85bf1f910b5e7e785b91f8d091e16982d7048d261e75c85bb25e9260e54f8773156926063bf877115751fc687a91550691)) (q (ReplayFast.packedGroup 6 0x4ac0f981eb033e0b5c0ce8691044106760ce84711b21067e5238aa701b62a4a0c8c2c302ee0dfc5268a59032229520cac6f3072e370c9a8823d033e077205fd04f017d06462238bea817f07fc01281f90bf636e48c381ff0172009406584ff0e4602fc43e81d910d60ef40f981e7046a469c095826f04ce0644076841f06fe089a076c6a50fe102fe2fd8db9230e07fc05c80cb0de61b5438180bf10d60ef411a91a70c46119419e80ed0d8a10ac27b833f0a2a065404387d51eea07f40f9824783d614b20feca4f14a20e4c52540ed877a00943918737048e1b0205fc0cb0daa17ec6dc81ff017202fc8dd8747046a469c38a862308ca12ac07682da817f17ec06587030daa1bcc6dc918703fe009416180b909fe1c8c39b80bf04ce188c19e86c103fa08bc123c24703230644043821b01d23eda123c15d272d08be284846083fb1bcc1e281fd07fa4cf41a440bf8daa091c11a8f3f12460b5c11783d7025a260c9d280bf01d215fa0eec1dd1ec107fe0658025061607fc435828d0bf61d04136933b05e64e3c96d41ffa09e07fa117c715077e1d1a0ffc0cb061621ac065828d04da4cec2fd802505e64e3c96d826d051a17ec6dc9187004a032c9609349173a09b417982a51246094c12a81ff0aee08bc25a4255931e384a129c26d010e07fe391862b04aa0b1c2008191017e118c29081fe844f29743b58a60844340ac2da9030833b16fc2dc8ffa819731241298f7108ee3df42fd82210946197c3208643092a48b401282c3053202e40ce819f044e032c181838484a700942fd82210946197c82b86410c8612549168c49053211dc129421f843e08547b2425384a6067601688db0339094e05c849102150886827922d004a312414c827508ee07e4110869b0d223dd470b902b1fee4e24818422181723d843f4822104731a3c6f98fd327123f52110c2c317d63ee43968a8c843f1a6c10dc6911f3d07e67b88fa10d2640342388d9c839b147498c419f85a6372c3b8419d8af607cc2c1410b8b9e260a076c0871ee9033e3db909500ea124a05fc51d08c5009e23f8bf2804b042c4db864b01da2754012834f019e009c4e7867d085e18fc26591d5060248e405f8179175e294a013c19f0c7e26dc32580ed13aa009c012810b1126067432e84cb23aa0c04067822d13f60714307859a833f0094013863f038a042c26589b70c9603b44ea91d50bf6197c24181a30c1e132c44985cd078602ec70d86c10e020d2411e83172202272a0cec025004e042c4db864b01da2754067863f038a132c8ea83010bf648b48c381a3099617341e18e1b214e08f411a40cf8c7e009401381c5136e192c07689d509964754085834f0c1e48e4067819f0339071626582bd11dd067e05f81b0833b17ec1a4823d0435033e0858411090617ec44989b70c9603b44ea8297004a132c4d180270177141c2804027817618fc01284cb004e4ddc085834f08560d941b48b9c817726dc32580ed13aa042c2fd8027004a0d3c31f84cb26ee224c8ea860f052e11dc4cd89a3079610c41a487ad234e033c8bb89c6804f0094265810b0c7e26dc32580ed13aa4754180904f069e48e40ca8027004a132c085863f136e192c07689d523aa0c04827834f247202ec39182dd233624e400f92bd0323246436683cf13ae06447f28df91fd200f451841918472011429c8a1319de11c470240bb821617ec44989b70c9603b44ea8297004a132c4d180bb004e0acc31f91d506020d3c307923922be0af40c885c5017e174454f8a8110fa0b620c8c5fb22ee0644137823d0f5a016c28589d2832345dc14b821b1e7e248c99387ad138d02ee01284cb021618fc4db864b01da27548ea8301209e0d3c91c8195004e009426582b30c4626dc32580ed13aa18fc8ea830102160d3c3078893247217ec20882971346086c2418f3f124602ec1a48847192102ee28584dd09be149c1ac8101033a171416a40278216009423b863f245a09d426589b70c9603b44ea91d50602413c91c8252804b0644012810b0bf618fc05d84a30a922824217819f18aa113c2158015004e4c820cfc9b701da02ec31f810b0bf6128c32f8a090a920094217923906d6067c0e680b91f2e19fc31181e0833f03b408585fb0c7e02ec2518a09038a26dc32589d50cbe1524012842f24723dfc1b5873b0e6a224c36080b91f2e067c0f0c5cf03b3260455a876b1561067e1b5842f06d2173c274842b26160fdc11c80e9033e111c54582d114e9067e5358aad0b1a2ada05dc63f0176131c0129377021603b44db81d90c9627544da819f0d9610ac1b28b9c833f18fc26391d526ee224c2fd8411052e11dc4cd89a309060d142188235234e08f428980cf033e169c0fc8100817700940f0872301da042c91c89b703b217ec10f827d01760b6c11083ce8a1f2fe4995435189162fea195c49506a10c06180832a8a03132440344918ef6244a247c77d11fd10462fd89608787153c4a141fb8df207ea15fc339057d0e8625187c8873f129440541cf8d46073a1a2c35d101d0cf62f9893a837745240dd430d80da0c32191c5b1161d0afe1a18c3e8463153c63c422982b22b72110c56d1231087e31f82970e6e36e44ce89b483c30764012810b0bf618fc23b922d0cbe11fc4da93770d9620e431841d9804a042c624886b061507161a28230804b) (ReplayFast.packedGroup 6 0x163c28e8b4884ab081c9cc417f82f6009482f809505922e042678ad3156a0bc41748b3516b622041208357193a0ab208dc025017e3dd40fe80c3082616f4872811b04ea05fc6ef80410f3601fa0bfc17b02fe3b2c10ad1dd10c9046e05f90e5004a3dd40fe84bb0ea2104c25185bd20be09f410a8db70a8605fc2cb826f10ae48243e68b0d168e046c2b98399170d085606184bb0ea202fc7ba8413086a1f942de802500d60854251905f02fe09541378633241219942b98b0c842b01cc6128ecb098a017c23182150a12427a13ec02520be2e0490492d5165107e606582530172065401681f884df128c82f8b2315c215cc3328b2b070a0e6459241f9817e3dd46ef81f91c99090e4d581b703fe4c0459341ff935606dc59441fd882616f470b814d1b0e07fc8d940bf8fca1d0414886a10ef2190c05f821f24ca470c1e3816d068e0d0416f80af002e06f44cc8386817f16f405f875104861f943bc86a10c86190405f80c304de12ec319849905221d041d6843503fa0854035825484df253c0fd88db2406327a12ac54302fe41c210acc25042a3b2a121c5bd017e1d4405f84bb0ef2177c0fe8e4d028e090a0fec6a109320a443a083ad0fca2f9c0fe80d51b6d090e6698a1709be253c75540bf8d42190432187e5004a333470b88db129e443c76e40b984a616f4065802d004a174405c8f75082602fc21781e30e5a2dfc27f8b810ea23e7a0f1d02b0d223f1a05fc19504a6032c05c802d0ba202fc7cc8293004a129c82f84351eea104c2de853902a24e1c42481e30ea212ec50f8b810f2e19bc5ad82e9156902e60658253005a02e401282550ba2090c133c6911ecd090e2de802520563f3429c841704863cf470b42438a72009466684a70536052c967881d1092177c82d86610cc6451439e8edd02c2090c1de8b0484ab3edc3488ff681730a4401685d104a616f40658025032a02fc253905f04aa1d4425d8a1f04ce02bc91b813102c202e441180d51dad099e25d87510b7a09bc1338f9884df061472642678a72165c42b88c3259d09563f28025205633346c3853902964b3c40e884908da177c82e901527164a9428492031d0502fe0ca8253019609546ef84bb1f3216f405f8d4a84ab00942de902b0bce385a129c02d01963bca123d05f169908fe15880ec847344641fa8928844f131443288f901fa480a110d06d0a05087e03884a30baa1d040b6829b091a0f342c88660843731642628591213d085602f8bb70b2107fe083891683fb128c3a0877902ca0f342c841f987e2053461441e78c5618c430986ff0b121b0439a8026821700947c440bfa2fe1e843d388310fbe41f42f5402d805a3e6c01280bf005b042c348802c81730c142a18ed6805b00b4065819503f202e406581fc817302e47b3917b1bbd02e605c8f751ece02c460d886502f61fbc6d788eb1d5502e63f281e718f602e20fcc195019607e40fed2f11f1907e60fc87e5019600b401281fd03fe37bc05691c683ff02c4539881f0526377a0fec0cb005a06547b38f750fde4e649c48f9883f300b406587e51ece07ae0588a730522207a0f4c0871a9107660438f7e821700947cf802502163e22016c1e90d2200b40ec8f6683d307640f1c0251f3d0766347802d004a1a6c7dd84711ac5064601280bf8d1e3eaa05cc16b0e82128c2e790cb093500b601684a722f64364149813102b602e47c08f9b004a02fc72684bb00da3e6429c85b5104502fe81582211d06447476e40b9805a009405f80b908e2353a05cc02521b204c48bd868f0b7202e42388d0c817312bc14984a700da11c46c78539104500b60168ddf005a376c012868f032100b60ec87e5005a02e40f18f391f3639340f387e5005a07ac3a881e883e7259c43841e99eea0a04012831102a6430c0f487610ec610149988eaa83d33aac0af854b03d107ae7ba82810082128c0128d870b9e21c43d087a520ba1ef4188815319a221ec76e817b230a23ec8df41e98f8a2bea0f1cf810173076405c84711a9e079c3f2802d0b721a3c23880251a7e00946868d690b9e0a0418881532186078c69140b99f0a00940ec81e70fca00b434784a31ae239bc7a78fdf0072493c3d087a520ba1ef443d80b90b9e05ec8c291bf09be0304188815301cd079e251874102d60a4462686d083c31cb44ef41dda49e41fc49341d98196377c0ca80cb1f363e642da85e6833f139c0ced0a520a906567c080cb81961a3c085419188e233e2085c02508e2354a065c025017f1a3c7c440b9a00a39bc6b891f51d8d00b6065802d00e2129c84690dd247e0a64193816903d21b1405c93db0bf636e42ad87470daa14d205ccdc50c0a1c444fd402d83fe00940168f710f163e82016c5fb019602fc3a081ff032202e401686590e761d0439a802501d6087c2e7823f0d82236c7a28509048e25e205cc025019613fc0ff80b9017e14a408541918bf6032c05f87410e6a128c0ff80b9004a13fc6dc86630c820644435802d213e078411a802d0172188c2e788db045e36c40f5819f032a086c043827d23cd065610a89c2832321f437991bb0b9e236c4c191851732425c25540bf819602fc14b82750bf607fc012904f03f202e427f819103b221f40f982270faa1a6c7b0823912e9064605c86c5058613fc36a91bb0e8e13dc38a8713032a0da421583f70322))) (q (q (ReplayFast.packedGroup 6 0x9461d83571e4d0d660c087e506b22af4183811300961284038813f018a49bc1c38c3d1e521304286914710ea48344e8806109d6187c4b78c930a9e1c4438b85af036a3cc41fb83a6870f2af41a8830686b30d64729435b8b8200dc083920d09be4bcc89490f286b31f941ac8307121211bc73b8c0313990d663f2835086af483443a84a100e2274444d8ba686a3130c0258615182e047c60688b883031f940c083571d220d6402880870096041c5ef835b06a23b4a1adc35b02723b921adc025254e3b8a1acce31004a38ba1abc357060e11bc083834500a22f7c1a88f9486af012c19681391f5d0d460128cab139a40721a2ce7b004a39e219ec1391e59075e71d80251c7906063f281811d22021c75488a5020e17040eb805117be3acc9538eae83af0d4419e41818fca0604183832d1df1060601b93030fca17040a5846f020e06047b987311c96014490684df242a212c1a78849109a102c188905d0d86477c85d80688303041c0a585c1006e128445283450e620d44259805117be483426f921510960d3c424884d10a6102c1ce831120ba1b0c3de87e10eee06048ef80690c66090456f8c4b03ad0d4671f831115d60d3e0a583d124290d160839303094221d490686e309d6391c0288bdf1eee130456f8c1712023dea19ec04b17ee38c4714828f181a2fbc843432da54e0cb219dd2030673131402f85110a1a23e2181c2930ff64b847c2426189820c0a0ebc051006e041c961806904c2075a196c4c3182e0c9e30a84c30ffe047c00f82b713b622e433f84952435046609f81188607451c2868551003e16bc180d143025d0b7e2e688de821734b408542dd9f0e1a247c5410b82161bba12ac08704a90b6e1368b9d23760c2a16cc0c920050b5e2e08107211610248da87a50d861e8482e803d00a21c3499b806885ab1c7c24942d38e6217948ac82d3104e11ec96f42d3a3724562168c1510b6e061447e905881ef03dc0184273895e09ca165c31102a6037a163c5b9241e3b9a161c0871c950af6239835a8567109420f8348855b050c9218003109d0a5e25990ea84e712cc744426f97a601f2072c0871ec9003600680e48437086c7b842678dee119a12ac8671efd094e5fc8c88848f483c3d091d28437086c7d8406586760ce403285608487021c7c7423389b2136c09640dd897a0372113c0871f25037601a80dc84371a647d04219a4064c5c4404215820e0b2a0ffc3111ea907f60a48ac083f31a0442389fe83c713ac30d8615098627642ae8c170a321afc139832d120a13541a841db8a32189a0e1c0871f21065607391290ac9064626f85ac8173008c948898b03221c8c05c8025004601ec0ca869103c614e40e182751d422fa46f741c3804601ec05c869118f61f9412d419583221c8c012802300f640ac29c819504ea00947508be91c2d06560128ccd1992096a0c8c02303aa02e403d81910d221f9463d80be832300946648ccd017f1904321890a8173008c948807b0e66008c03d80bf0ea2009406585f901722e3c0c88291051a3dd40ca82eb243a2cd45b682171e71065654c8b810daa44143a38b6d0e2a0e2c5bb419180f6008c2fc8025019602e405f8751093e27e41238643209e064474c804b250e3b048ad8df70ede07fa0c8c5f9171e060c853939916da08646e941838fca17e49e381238dee1bcc31340bf8fca009466680bf04b502e6624866105223dd405f8751171e2e5c05c87750e5a0bac5ca8f55166a441410b8b6c817f0a4c012902b1c2e0094148828d1eea07747ad4091983e4a2c2628ad880f701ec01180250d361a3c0488723017e4a447e940bf9d4204e46f98033274d02462fc864b0246127c0ea86430c8232046e0407b8046009404885b90c96048c05f868f25223a84827928b10d2137c4fd864300f6379a05fc0250046032c2fc81d50cc202fc0bfc5f92516148c1198a2a82371aac30e40cba0ae13fc0ea40bf81720bbc55a8767156502e62478c8316fd01ee2fc849f08aa00cc03d87a90f4a1e9c3f387bd20fa228c7f18f5f1b1e206403381c28123008c01280870d1e0a44325812313f2096c2468c17195d016614987410d421de4932816d05be0f8c74b402d897e44c2011c0231f360644011c0cb004600b2020c1630a96128c04887fb017a26640d580a10a6100b601282671f3d008e05c84a304a616f4065802d004a065405f8f750826008c1498f9f0ea212ec02080c3015e4504048801302c6089c06a8eca8083128c012829320be3dd4020854b02c601243fd87c513324c8c9388b0d168e0e945b440419eea00940a489ab036e09bc121402384a6032c01680b9032a02fc7ba84130fca128c2de802503fa07e403980c30236152c02c828d00822f9c01184c50926190c32086590cae1bf462c88db214a079c92386e8808309d4020814d00fe1e9c3ef91d903ae05ec10a81071ae9016605c802d0196094c0ca81f9023601cc01280bf1eea07f43f2805917ce086c01140598946009482f8751017e3dd420984350b7a0164020814d02fe060c0ed81ab04aa09f65a38af1234215cc0908b3f16a60e545a141db84aa2c8a0c1d05f048e2e0458c8b290242076c5bb839316d905fe7ba814d0946009482f80c30ea2104c2de8187030605fc03584bb0ea2128c12a8af100fe15cc3d0866516a618cc3ba879716a2) (ReplayFast.packedGroup 6 0x17f4190809306e23bb428f83a3111a02d20dacabf00ce2b8a0d2c5c1020e2f2a069d28b0bf21bb2067c3810e3a033a049c7490901006e02f80730ab202c45398c1b034210a484a837f02ee4e4c5298a5106660e341c58391149e155c52f831700360a34069874a80f701ec049868b1d423942049c07b01921f9434580510096128403884b1034a024c147876f0f3204c4750861b10ea483426f8375226e08c426091470a1a305c64980612226125438887170e3a16bc2e981b50f8e0fdc1ee4231a61e3b8a049c1a500a2012c2508071096219ac2ac8ea10c3621d49068f790bfa137c1908ef70b82054489b8fa90982451c4e8850d0c3e024c60b8c930c4205cc88984950e2e09842d2817b035e149404b90f50f660dc43ef92528127012c25080711392024c17782ed26e2444c2ad8c930e3a09220d2c04b094223a40598e99011a04c490684df003a3ac41c18fa880f71a2c03d87e501920694183855906a238cc49b87a720fa02dc728817f8ab24a2c0bc84df099a295c2b3817f04610d4634580c9034a01ec183806b016e12c42ac8baf126e1e8482e88830d1e3ec4945904f027205e427980130cde229c190914721f6293c7bb83111e750c1e05b83071206368c6cf81510ab2413c0bc8da1020e4ef2183c68b016e37942ac928b209e376409c8baf02f213cc0098321228e13345278a570622148c6df8dd500a242cc342913709f24b9a03dc68b01921f94183801d1bca378c03d8de8860f069406487e5060e1a3c7a0904f1f610c1e347801d1f623df47d6928b02b20a042d98539243d0696345868f03063ec200ec4c1228e14342e68c1700c600740d290790fe10bfe21380b1032e49ec86a91770342007c95e42318e460752113c28b22c50796059913e81931a2c0648087044e3a846ee4181a14a25b2064c7e5010e03242df8f968193021c0648159126e1a3c3d3907d204a4a2c26f85670e4607546598a2a8193021c7b9808703063e4a055c10b030202ac17f81e50462032477c917f006a017c8f28187a40613e43d3907d0f4220c40a786950b8201ac2628bf90fca12bc29c839714620e1c4a6835b0b26194c15882b505d20b8c32681870e0e1fc43cb889f0696106c4bd40c9819207966f380f78dfa017c03984a100964b44057920d011a082c07b886481930c1c8bf87a720fa17042628bf900e61f948a4920309f20794064903c83cb45fc3d08831029e170401a84af0a7228c45c68593030e1d9c0f28706860f3cb48a486251e510bfe0558356819302fc26940ab8302219c085818101560e4c3f2808705720f2417f83508157042c0c08231060e23541c982b90fca032418388d50d2a021c055917f0f4e41f43ef82b909961f947c88ed525e6137c1d2899102f6419a1d2c3c9003e004c877839d981a115c341875512dd02ae05581ad204102ae15c917f0f4a1b0c01a807709961564055801f009e041c84580690812096417990211fb22cec97040c9a2fe00d40a787a70fbe41f43d0883100d6021c26584af0a7203241d98a3109be1cbc392864d07921e5c21d843920ce05ec055801f0026114c22b8483090a1a0c3a7859309f21bc420c839d10823074419439d825e1c6c492439390ce0e4a1cbc5b3095e08663d0883104310e4e04380251f2508c60eb890f046202c41c99229072e387c74c903c872f0e5c74c8fae872f02c4432817b183636f42d984af195a13e490143938462021c7068e9920450d6e25785b30a72495a118c0b104620d5c02f84c524522194231817b09f20d6c3d088311f560e1e25785b325990d6e56b8eb28463306c1ab41d78fca23c20c0c10b0302075c1188345121e379c3f2835b209e00d402880872046336c25985ad09be055442e90eb207a05ec00e435b86ae1f947d7835b030621a21adc051096621c43d087a720ba41f404b817b06b613042e691470a1a237c60b801322ba24fa1add28b0306137c1ac81592706217482043599efa01ec7bb401d898217348a3850d11be004c00e879519410d5e0438f94868b0d140438025067a3e4a1a2c33d010e4d6a16bc7e5010e0b0c6ee4231821606043f2808704620d141618dad1d1604e4945801309be21749ab423191660cf4043935283af06043f280b70462075c16b83571e5a373c61e8307236a1e9c83e8139017e004c45192f686af0b0c18342d786ae0b5c02884b3010e2fc47068e21093e041c9878bdf1b7a387c05f8ade86af0b5c01280870586382a0ebc7e503ae0d5c6d68e8b22fe1e943de8c0f209e041c722928b278e137c40c8e6286af021c19e83448463060405b823106ae4dd416b888486af08c40c080b70fca021c161830705ae0d4634a8e0e846306043f282310a7e0d446d68e3d006a050c1ab43518fca0604118853f010e0cf46d388d5006a050c1a843578b82284c3948e8e86a3284c3948e7c867b1f94161c4c3182e185426a88b9023d08c672982c3065a389a0c0c7e503023a64118846f1f260d447d742318166272409891630516012c04584a111d201c419e846f06ae0d642378f95018a49bc7d58c7522261734260850d19261c4438b871d04610d6623780c524de0d447c88c5d13990d5e75983511d510cf67138e531c7e031401b8e4717fa1cc418889cd241a393c26f843f0abd06063f2818106b2012c09f80c506b60c1c0eb926f067a)) (q (ReplayFast.packedGroup 6 0x480c7d280c901a614440c080f985da25ca064c27101a5009e0008027012f090c04b808725223e4a04bc0870d163e52013c001004e1c2404b8c071f49025e38486d6804f00040138243012e021c0648e4b010e03e4345901e81f3014442d808725261a2c6688ed28193021c12180c9252239e2064c097048601440e1885b2526021c9488cd11da1025e04b80870d16383204bc243010e4a44705402780021f9401387e50dae1e349a280338d16025c064805104a2004c27790ab002e25449188035093a09cc01980fd04f604ec8754033806621c43d0905d254a3be204bc68b04a2004c918895109de1274325817f006621c43d0809701931a548204097a0ba48c424e8251002613bc0bf929323ea3aec163818680670a141438f46804f09cc0138097093a03e42778251246221e400b8013006642ac0c980510bda17f40bf80fd033a49840648131126e43ac3d0827b20ba3c9c8b58ee2833b1be4133417f82d6173c0bf40f98d421de4246860301f209448558c172149025e0c18fa4804f09cc013929110f2064c266809683273a2c3478e8c812f3de4128804d06261e8482e801700a21c3404b82a502f6061c05b8f090542256c13182f705ea2c441b283f30859061e128804d246217f419084ef215612742e7802912de307c4c2857b0e2a0a844ad91e703de25f2065cdb9182e427a013cfa5099a413c6f08181251613cc1908139002e009c2fc827306b2032c3a386ab0d621c54742827510e21e8482e80510e1a025c152817b049a04ec0bb81870a461494318885905d622720c3ca5705de2bfa0c0c5f91b72305c12d417f805230644bc8bac81fb152c0b292bf025245e41fe81bd068e03f493085d708cd009e2fc81d5004e305c05f41258e6a0672085c5f92516075401380f9982e45b2064c58315561a9448f40ab84f621ea00dc1490d090006000801b1a85027e02685f508a902664b7845080370004072801b00023d8a00dc0010036219c01892030a121bf430984c517f201cc3f2849f2516092400ec49f0c8628ac2f8401b80020264261801b0096128403885590fca007405e89d9241a305c28b8519254e3034889898712fe156c38c8f011ee1007600d84a100e21f9443a920d003a17f40f1409980023dbc750801b803602ac01280c9013e014425984c30fca03e48bf87a1182e417404c82a5256d03e60128f03004a4bfa064c025124102ae0188dd70c4a04e400991471ed5027e97f8e5a8037006c26187e50ffe18540318c1709aa25c203dd05d106202642c982a50d0d006e00d80319036086a00dc01b0fca00747b5401ba516137c42e8dd68003006c0f4801b0216000407b810b003600c443380008063042c00d80010fca027c8a480ab122200c49e58cf91a4634cc8968d948063060c8a480ab006233e46918d330cce3652018c911053a017c039868b1aa21bf4901904f041603e4018803300f6339a04fc7e50216006c00080c9229200043f280ab013e33e46998d9510ba1fb401e84df030e4a2c6cc409fa79613145fc92030a12027a064cd530d1645246a880ab053a15640bc8baf098a2fe422d849f240614240c084510a32146c28b8b1515860af458940ab81624a3c60d886502f6480c27c80ab1b2a23dc69140aba51e306c058886502f629cc055920309f212c40f5868b1b26233c69040ab9aa6306c058886502f610a494789110ab212c41bf81770156354431a8895019233ac68a936703d903263988563109226cc68840aba406043c10285172515024e2fa8607042500063f280010586354a000c0011d424f2a000c7e50002060c9e5407b8ab2257494582db272a137c8e44001812600041af868b00f634c46908d0b02fa07da03dc0c900031564049837f0962339c345807b1a42342c7bc8001015501ee00e807a81271a3c3458d9b012603261af91b50f4e41f405b8559175e05fa05ac7310e92297a049c35f0d16024c9e440ab803a364a049ccb100f718946a74001a41e06343d08849055a01e41f4800107320fb200dc10b0156032403d80f7021602ac03d80c90fca006c34587e5012645242ac80b502e2060c0928183240603e419c81a52406142428886fd098a017c5fc80730fca22040c982b505d20b8c993870315520c644b7820b006211342ad83e103bf1c7416a40b58fca024c8a4855903be16fc05a41df8fca077c04992030a1213145fc809f046206960bd81a5175508c63f284b117f213149018509013e00d428884f90dfa452444082b5264e2eac8bf87a10f4e20c483e86130e062aa4647896f0bfa0dec99f80171f52053c29c8a310b260ecc391874f09be2c7439041dfa40614242628bf9013e1032049d20309f245240f5868b016221940bd8c1b012616cc77181df1c39024e058886502f6306c258809302aa24dc3d0868f10620d6c81f409f893e06049c540939c3a32b46dd401b8d16131402f8bf90ab2006c8a486fd240614445d7823102f60a347bc861901260ce404f8125126e1e841cb905b13e23b8a092cdbb1b9a242470e40938ab205e45d780730356252c3818aa90bfa1804190820b0542024c09280cf089a00c2146c6fd098a2fe4039849f0c264a2c05f8249944a156c0ea4181893e180c0c0423182f22ebc90185110dfa4524262805f17f221944408193056a0ba4171932704b63de438183191552) (ReplayFast.packedGroup 6 0x10e60008e168863000470a442d800232ea215c001197910960008cb8883f000464e441b80023c7a20cc001198d10460008c98881b0004678440b80023722200c0011b6d0ff60008e1887ef000466743f5800233321f8c001197d0fb60008c3887d300042e343e3800236121eec0011eb10f5e000901287a300047ce43cf800240ba1e6c001206d0f2e0008f1c877f00047e543b780023eda1d2c0011f990e8e0008c7a873f00047084399800240a21cbc00119690e4e000902c871b0004813438b8002384a1c3c00120650e0e0008f1a86eb00046c1437180023fd21b2c0011ff10d8e0008c8c86bf00047fb435b800240c21acc0011b0d0d5e000902a86a3000481c434580023f2219dc0011df90ce60008f208633000478c431780023192189c0011d7d0c1e0008eaa8607000476d42f580023b72175c0011d3d0b8e0008ed885bb000476b42db80023b7a16cc0011a350b5e0008eca85ab000475a42d38002352a167c00118bd0b1e0008f66857b00047cc42b780023e32158c0011f010ab60008f9a853b00047d0429780023bca148c0011c990a360008f9e84fb0004631427b80024052139c0012021099e0008d7484ab00047a8425380023812128c001201d09360008fbc8493000464f42438002405a11ac0011b0108c60008d88845f0004695420b80023d5a103c0011e8507ee0008f5c83ef000479c41ef80023d520f6c0011eb507ae0008c4683d300046f741e780022f9a0f1c0011d0507460008dde837712942a581ba81bf07443ee80de83b30a0c271815705a5070e2a285c9107630620ddc1630b0106e6461892c834b0b24325819d8d2e086a0c9c5ad112628920c3c067148103f6056916e8003000469780fc8273007c02790fd25c10006012813900021fac07e41398d2603f2000c00102721a6c0128fb282731a4c0004125894a058c2a582930ff604a4873917907fa4a82085c0b113c103f600086db000200949be40e5894e01c426488bd035a20d463b91270151024614c8234800311c400040878a8a1fe426480fc809312942a5816322a224bc2c0403380e62032018c27b1de9009e2ce886503720ccc076401ba29a4502000c01b1a86006c7b18001004a006c0138867010e4bfc7e140018002009c00d88090062021c9488fc280632fe403987e5012200c2000c027003600040438fbf10ce006c000895e804f00cc2ed80268067006c013803323220392019c027003600cc72e868b2522396a019c049004e006c45780871f8a1e343f280328093006c0248026812f05ac9654049810e1c247b2402780023da400dc0270036351a013c01b03d21f9416187e5003600046a680271aa217e49458139059e13d40098019021606740924027a6ba006e000802700921f94013801b00020cf47c18187065a06ec04b4187a302221a049c04b0942130c4ac8875182e024a00dc0270002006c02440979d4e3bbc4848f848037006c01387e5000203dc7c180af2386131488d833b015e13148cf82b100be16745fc8a7302d210a48bb88e28037009c000801b009307642ed82428037009c00087e5012e064c1cf81a500923254737900900a245ec78881070376401410f85bb00363f7a024c1c3009239240b1818703c6041c0f387b30fbe07ac0c285bb03a6052434781871f0e325c10f835883d7400c011900683cf12c447292a502f60c0c80141e39e1e008c7894049838606ec4d380491c5638d44848e6a809312c402888e50f5e1ec43dd87cd0d86078c024813103d6081c0f341eb888a3a420f1c03703c607ac7a689091d3907ae028810700d209640f39371043e041c02881eb0b76242434281491d6d07ae76181371eed079e76291452005078e0288f0f1d22111409e80591e09070e8bd8f86834b025c7c14193812e22da0c3c1630a96316425284c10a1a172456f91b1107617641b14097812e012c1288ea11f49032e43980e2812f012c12886d6804f009c04b80cb04a9060644d883b02ff13bc24e91131ace262207cc27d01a71d9c3b58b4e812f025c01380010fca032c0ec80d3004a03e47878025065a4a9c16c8ec481f3231c069803500a20cb495389a7052e1a5478981351d91034e0ec802501a639b419692a71d8a334480140d3898618541178461182e047c15b88b9106e1254323864512021bfc31386dd03f61a5487b900081970d140134097804e0b5c012888e804f00043f28027012e3e0c043807301963fb48058feb101a008c7f740cb9f12131402f8f83010e094c03982dd2406142428885910196079c13880f8819305ac4704097804e00043f28ddb012e03240438fff1cde3fb478880d3028e49ca069c17b030a09ac80240c99c92034c6ed805119820a4477780c90e821a841d68c4d01fa09147c240fd8b9220ec1db40d39c92376c9c9808701923bbc0a6927302f606147bf826b1f0903263479000812f1f9400080271f123e0c6608087012e008c7c5409798ae42047bf40278002025c01380010fca032407e849d17f213140398c1f0122034c37e9203234a184c0bf86490ab61c5c8c7923109de04c430f857b126e16c43d387df1f621c9c34792071e5905fe0398bf9012221e207ec68b121d034e37e86130c3213140398bf9183e46944a8849d00be29cc0d0842904e219242ad8ead0b9e110499740c98fca1b5c5fc84c500be)))) (q (q (q (ReplayFast.packedGroup 6 0xe6421f8235050e21c43d487a11026417407f817b22ae037207fc43b004a0e64143807716420e4c1b9814c8157003403d80ab057903761748250815715442e481651195015603d800d00aa102c3f283ed1399015602a81d103fe01ea02ac0ab00f6003404a81d10ede10ec0a88551004a131c06e8441088e20fc41d817b0b6201541fb40dd80f61f944e640ab8fca02ac03d80dd073e0b74357823481bb009400684c700f612742e4854509de44bc41d80dd00e215f4760889b12ad03762a285c911961274277912f02de1ce40bf40ab80f600343f280ab073e10fc4e640ab801a01d62a88075098e01ec24e85c90301024e083841721150156083906706621f6c23a81b8801b0a5c00680550062024c1ba82e3007a051c02884e8812712f40a387ed13da1e8482d832880ab015404a807b004a00340a38375020e0144049803d00f21e94361806904b21e8482e8077016e02ac03d8387004a0f3c34b833d068902ae1c68025079e03fc44182a50aae0be420485c52115024e1e78077093a13bc4a884530416005c142849b0876059495f873f22f21e3c1314055801a0094049814f01ba0f8c8da80550f42130c8a94093801a061425e807b028e09144f68057046a4644133405585462f5c2db8539030a12f420f8411007a46d412284e509c2284c3d0800900aa1c94418898d171a18dc110400d865a01ec19d8355001a024c1c183190156046474840ab80e212840258959241a13cc2618c17186e24146478874812701ec04984f701561ebc3e688630a59024e03d800d241a13cc2508025012a1dbc21d821d10c605441e7842d0e62024c1098321041610cc14183110395087603d920d09be0e5c1c681070292024c952800105fd0036006829683972cf454a91cf15f1003603d800d09ee218c10e400d804a01ec04a876f087600344318025079e1cc4083827302a201ec02584a10746137c1d5820b05060c441a780e30f821ee4409905d076a072c8ab43ab914a01ea1d1c45300f500361cc84d5006e041c3d787bb0fc6483443a84df0bbe229400681ee86ab102c1c58863073d0cee196807b0676130c60b840d045e113c1ba823500e2012c250920d10ea052c4ac84df09e6286c482884920b6323c194433b865a009403d8095081a08bc1f18375046a099c1aa843b0ede2f6c16c421d84a20e3410e82dc865b01ec2ed81d0829b05341d842d5a6d2072207fc095097203fa13fc29d1092234a0f9c02507a106de0d282c680f7009403d41a98a8a41749b58548833b0eac21d407b856201ec1e8411f8352386a03dc07b023e0b4a0ccd2a7056d047e95390b680f70ab408f82d300a211b415e843509c614e425e806d053a0adc39485b521c2130c30a89d922ea212427c863300f5047e169819d023e01dc1648ba503320ab413f8cd103e605ec18385cf02be152c99891bf24921e4400f80d114ce1ffc28a419985a606741568051048a0a5a08fc7e500ee11b408f85ff174a0d141d1824d19a2173c26186150ffe0b548e8801f00c6057c8df819902f6043c0f982050566428a08fc077012a02dc1968273068a0fc41c184c30c2a0ba408f810723a20cbc08881b6865b014466882451d22273c196833a833b1574164819c8abb1e7c3f282d3058e0ab40e8855d110e004c3ff82b68abb15742af87ff060e004c1d583c70875157e4e782d7018a04cc937455d865a0ada2a4c4c70b9215244308e1b208d155e1a28697070d152682e915702f64dc426385450b9216ac2a485a70eaa191433b85070aa71b0437f862e8a93015c25c905d1056455c4d2817b054a19c2298c51302ca2372296c38d228a0b72221d30f060d08760628133088500c610e8030877309e41dc8d7c8a571cac39883928a531ab49a6451f8d5a2772289c0750a96124a111c2230925142e5f689448a0709fc0e841b7812a08740db8a4289ef0dd435782e289eb21b433944e9902e11d487544e7806a43b2060c0c109bb04a409784890d8d136e34683ca843b05f410e40cb8196195226ccefb067501fe0a690bf00fd135646c825086170a1c21d414184da17ec1858c492582248c79f814110d64e42190d09906421b9c76044d38aa205ec0d78331026214c2198d0f911c90c9e2f787af22d50bfe79980e283f314fc183407b897a01ea0e4c3c903f1027e37c809e82af055c0e442e9a54e0c9a093c12705fd08e61748238843f045c10f42138d6e084a130d2a704c102e62c380b88177153405d42bf86620afa266c5532455072602281c885cb23cc17242138d62084a1a9c4c906a512d613f83d0895f10d425f806d0c6a12ba259c68d128112c669c82d2895f20148ac44ab89221a7c21d449b8502493c3d487a50fce1ef401fc819252e196c01f42cb87a217fc158403f807e0b2a03fc28700fd07f60b1843b04ee07f224cc03900a209743c14277894a0c8437086e725c508760c282e2823b097469c840f04ee047206fc17d018a037a0ffc2d30d5e0c1a006c2830622003410e4001800207fa248c0010fa9123e000896288ef00044b2430580020c12239c0010f2511c60008fd688df00048724467800229b2232c0012731118e000937288c3000493c432980020ca20a2c001028911460008cca889f00045df444d800240d2223c001178511160008c2488830004662443f800232da21dc0011ee9) (ReplayFast.packedGroup 6 0x57e25980dc82bb055475083d082ab00ac0e8415382b61fec462414d82b64704462414789821122090c3ff0e062aa208fc4b5058d046614e85392389042629d853d105d04161d090a4805700ac169403da0160f42015c02b007a0ac2015c02b052e01443f687a120ba416c18d82450006041425f828c820b11b4472817b01570ab41838261056d00f61698003005600f40288105021213640a38107015607b41d2825d077102ae08282c7005602ac08284d9020e0424028907309321ebc3d191b5252207ba084d04f0155041601580ab209e127c14b81f7020e126c0c1843a81df1234242911308a61c5c3eb403f89d61a9a015c02b007e10ec0778183015702ac1e840ef807e10ec055802b01ba0b4c0288105023241cc3d787a3236a048482780ee820b02ac06e84bf05a604144e283be820b0b4c06e802b00a24a4408282c720e609e4751410582aa0af201fc0dd097e0b4c01580ab023e1e8482e88e511060aa415587a720fa1e943de87a90fce0a740e0814d07a20a04188803d25164a4424f84df007e0b3c13e82bd126a04140848497031d05361e8904f03ed047e0a98389236a493c566811f02430f744a88398823f413c2324119877e413c10340ff893a173c91884ef0bbe17b42fe80290a821952055d00b01b900ae01580dd0156086c3448003043622d41df40ab859600ae158802b236a1e9c83e8155015614e421e85b5053902ae169846d056e00ac16980dd097e05544f6817b055a071c2ef84e30b9a143446f8795090614dc74a80ea805715e401582b7057a0ab406e84bf05a632c4135813b015500ae15882bd0b9e00ac05c934e80570b4c66885cf005602e416d402b8b9e128c2c380dd097e000c169858502be097c62c92d708761cec39a84ff02a627b40bd91bf15b600ac37c819e81df0c740f740eb82aa4ad206ec0030519030621d80b787a20a1c0e840b588762f8c86b84aa80f714fc0aa87b90f7e1ef482d87a7109a26c49d089ba805f00bc22640758862402c21c406587060d6c637827280ab0b2c0e8404d89b6106a00ac073049d004605791c2800700941e8805500ea01ec00180b50022005403b817706fe025402680dd087601dc01282a10e9208a2026d2a7087617342638025009a16b43008455090e120c41e8065217203bc0c9823d0eaa16943a4852b0a3614645638b1715ca1da403382308023030403a8461036e015403a80b501e61e8482d80b701ba050c51092a70f4e41f482e87ab0f4a00f433582c90a7e050c036829d056e09f43948437097209bc4d280c50aca004437d818b09ca138415786370c721fda06ec0150579030604a807b000602d402685cd098e4a9c2d6860108aa121c241883d00ca42e40778193047a1d542d2851b0a3218b430b82b326520d2205bc055060d02d602a8075055a0c1c66882d2802b01ec00180b500ea1274277809708760a1c02a80f30f521e7424e84ef225e1c8c91884530bbe00544648654816b01ec27792310bda17f403a80030b9e00a402a87e5123e26140b5843b060e091c1564075836e01ec1ed8003016a173436c8074816b01ec1ed82c30006015401283db016a02dc060804b011602cc113843b06421cc43a4924d03ed0306200838b17b6094a05bc39f05ba0e3411a804b0116067205ac5cf09de176c918802908020e2c12985fd0bda24aa02ac02507a206dc03d800300aa131c2e6819b0aa246f408f800d107e16ac283807d8eaa015e3f2896f00ae265455440578fca411c4b7862a80ab07cc02b807d00aa11841568be1053901f6001807b009a1f942d6860104da224c17e84f308aa18ac3188a25075e303423f86170e06149c28c807d237624f4880874d016a0df40908101058902d61d78dc305aa4cfa03ec15d084e0a241bd934907c101d64e681d080af00941e881b7000601ec47481d080ab01ec00192930579000e01283d1034a000c163400d8aa24de2001c29700aa01dc0068025012a015c001843b08de01d41e880770ab205d423780b70876009405a407580f60094060807b050e01f43d08075056e1c2415e4075a0ba1f94564844503520b72001c02507a2003402a805700ea01ec3f280dd01d601d407f800300f61f94161824281ff053c16c917f13da1e9c23a907d266a0b6a075c17d05860b5a001c53f029e170c394933514262124001905b270103760f8830681830c0c1cc870907c6139c1eb407581d601ec06e807501fe00f440b8475018103fe16e870905ad03ae03d87e5098e05ec0be844505ba12742e4854509de44bc2d3873f05b6141c0758a9081bb04c409a82dd093a2ec203ac4b913da0b4a02bc02507a2015403b8095016e015c21d8075029e156401287310e9205e452f405780aa01d40a7800d0aa201dc0128095016e015c1f18051006a45fc3d087a50f4e0f3482e86c30fbe041c2e181d300d2422c0bd8259081203741eb9147003e478a06ed26d1349015e02b8198818327b487592a904cd015e0a78551098e12e402b8447107e02ae0bd89ec80af015c25c814f0aa200f43f690eb0f421e943d3817b20ba1b0c3de907d134a0a9405584df229e08c4083806901c2096406040ab8fda1e8482e89a5054a053c02b84b9007a43ac0bd807b0d4e1f9426380ab002e0e72055c551025e04a424483c105ed01d602a800d004a1f94055843b00ea)) (q (ReplayFast.packedGroup 6 0x146805835a806f129c07880ce803700dc00d400589c60d92001c003051a0a743448004808f04f421a8a34805b05241888af5010a2cda002c155005a0f4400282bd00060a3402382c7009b1a4414e4047a2f60a5c3f2917b012a0134023800306b200e4083835100a2083421d83110292104c06f82f504ee07f42678af480a3000c098816d02c610ec17a83110826037a026c051097e013409282d322620c1a028c7af0f760134092843b05a604dc183404d812a1f94023c3c7002e05b43a0917b0526129c10f8059075a0d1c1a086b31332070c0de402d83ee0f4401681548063173c48e402d800a0af486e908d053201c4001809502d2050200dc10701c1003e2a7871709250026199833f00c203b2002c155000a01440044005800a006c00480b30d7a00b486c815b0876003c02384e306220c1c0c68969126900b600d8009000a3a641584005800a0f42007c01b001200140fb928507a1001606e806d0c6a0014007802d0062013410590fb09c6212487081fa809b00c409f802d01ba138c257403181ce0022016c009003600b447482b0805b001400480dd01ce0c14156830d0fa60b34183400f8036002411382b101ba12fc00d8009016618d414a843b0e62119c002806d001e14fc3cb884920ed003e004801b01660a5421d88ed01ba12fc036809b01ce0b8a002c01b0012001421a82b0800b0794113846703ee10ec3988479001e0014015c31115d60652004c297005a03740158009023900ae016802b023a037434482da805b00ac01880dd097e00b474889f10fa21ecc472822e805b00ac01880dd009a0b8c4f887d10f6600b41ba404d90c60b4a015c297009a037408e863500c615442c38297005610ec089801b0fca12fc16982b108da076405582b703ee05ec0d7828b11ca032c0c04063805610ec14b81510fca01c406e85590942047401f88a50e620c8443a82d3062e07dc4b7806306220a0c15b81cb0982156a04dc539086a18d404d402b852e00ac026c2d310c60ab2015c02b01b900260268009097e03ec026405181ce0ab2026c53f0c6a12fc193830d000e1f4c9c0401b858e014414b804d0c96037400d843b05a20474156404d803610ec02882c701ba000c346804d05a204741e7405182be0f4405e805105a502f60a682c701ba41cc3d782a7003610ec0a3848f017a04e20a3c0dd058e0a9c0a98c2b028e0ab20a9c14d060d04e609c82ea829b0b1c06e90730f5e006c21d815b21ba123c0fb80bd8fc61eec169825d1d42055c158409ba2722eea00dc15f01ba0b1c153809b017a006c748811d18560e0a00dc0bd02be037416382a700360c0c0738c2b079d006e05e82c701ba0a9c00d82ad18560c1a05ec09b02be0b1c04a80bd07a20254253829b02a619b409f80dd029a1ebc258414d81ba12fc036829f056210d427d88030bbe233205ec0bd0795026e0af80950382026c1e880bd82c202f491b409b82be04740e080dd058e00c404d87af0f9a057c08e81c100620c144f28306827f14e4156413981ce30ac10540fb801e440a065c7b30fbe1ed443b89d10c1614340bd823701961d3c2cf87030cea14cc1b682a506ce0bca065c50d0982169411885b120cd018e0a887310c6a041c23682b110ea483445285df09be07dc1888283019500ae0aa8095005603ec0b084bf023a04fc15b84c1228e018c3b7801f0026008409c82b125c21ebc34684e3035e0a7c163899722b20a3c92e81f6827f055409f93030af104fe259811d87a2006e06e84bf02aa00ac14b813f003648dc169816100a2110a00dc14703ee00ac14b80dd012a10ec0a682d300360b1c239811c803704fc00d8154829b055442882b6827f00ac14b815d0876054406e84bf029a0b4c015829702ba03740aa813f056e11b475082b0827f129c03884c1117a04fc00f9146827f1544001813f15be14342608107097e000c26985b111510576015829701ba12fc0aa8095017a0b4c028930f060e4c0c07882b1002611b48a382b6829b0c1c29f817d0fb208dc14e414780560554846829921ba01c400180950283050405e413f8602051a015c02b03a2039e0ba82c70b9a000c0a683070a7e037425f815d0fca173403684e3008a04fc0bb843b01ce10a4210817f0303130460b934082ff138c21a934f0e5a15943c388490bbe1e5c31986350456129c149866281cf05742e684e3008a05dc21d813f018a14fc05980dd097e10d40e0858700da039c101810301c21ee43df87bd0f86416c3cb8825109a0c344d889f10c6613ec92285650312177c3918391072a1cb41f4885f108605fc5d4822a82ff161c22d850d11be14142418b5f0ea64952073c15d0b9a138c0228177087604fc062853f01ba12fc21a81c10b0e01b40bd91b713e224343e787d120b61f4c3de847d10920c34073863b0aca1b3c188872d07d2217c40a85e882ef04fc06280b302ce109c100820502f6040c3e5414d8166066c0ad91ab029a450c534417580060a341698d390f6a21dc3d782a7097e057401d81751962143426085cd09c627448a3860b0d1a05dc1e880130f9a1eec46188d10876119c2b28307126a0e544d6417788f614dc9d5867482eb05740b5d0b705a50576158815502ba000c250804b02d6079447491630876119c13a8731051a18d443a84530bbe137c32a886f20fa07e42b2416b82ba) (ReplayFast.packedGroup 6 0x18404a82b9051a018406182b700c2174404a82b924ee480c290808081bf402c1e6409580c2174414e80df0a420254901806501af035c070c0c30519037e2e285d112622a648cd833f242503760d588f481af090c05c805081ab018490185c50ba20d5c20d844d083211441ad83510e522d645bf8b8b04f610541f5845d09fa1fd45c882410c462cca04ac06106de02ac3f284cb018e044202cc0610996025438786470d05014602c802e809301441e7401180c202bc00880488197018436089010c2225aa063c06106660cfc0d39106810b01841698399005e11341e583cf010a12ec10c917e817b008401740bb80c2069c97440b380c2252c88340ada0160d5a021c061015e1d4c145847f1d36010a055c0610016030c37283f48143002c06183f4813f0a3404ec0c3056d00be01780608137048c8884099830e292204bc06100b6069c052408382b200d468f407380c206b42a8812f099220fc184826909ba0e02038c07300c101be8f9843a809f041c24d404d8e5e178c32a404384ca0bea00ac55b20f5003e0308015051a11ac16382d3001e010c348824308da0d92021c015009a068c037400f802a1324026800f0e2e01cc2a7906b00670f44010c2570539003e019801522920134007846b0176173416986f50fca1d7493e801f00260084027804300e2444c241849f0a0213e44b78457144a17743058083048622d412640838ab2021c04181d1159a1e84415845f096e0d441d286970899010e24291128067013437a8015099201cc01982bd0a8a469438b875d24fa004c24e8545099201cc8d287e5017613bc897810508b2025c4ab400f802a132403980ad0942003c0214033809a00540d1803300df017c93e875d0a9e0b7a019c03308d603a41db4033857a0b2404d80150fca00ca026c04d08d60b1a026c015034617342d4850d1472153c53480bb05a61f94026827b00de027c236835e80df00542e585cd0c9e013417a81a30b52143413d835706a228e42a7853714d24c4423580bb05a61f940f6806f087203f401680130c7a444c1af406f807201bc0298437028629c423687a10f4a0d7c3de896f0132137c28c80c50422472c07587230645020654c829c80e3068c2a8864f025e4aec43f40158fca1734038875503464c4404e808101760052038c1a3262202740408a390a9e153400ac01500e10276012888b013718f415840958daa1d0a043c13b08e1020644580250c7a0ac40d185cd26220f0c05d87e512de0202041c11f012902060d180bb07861f942e6931125de4c7415d917701021324889890708ae120c30881db0b4d02062e69311003225bc4738906802b016c009801f0346173498884c9021e02043f28014810317343ac854714d2452a038c021002625bc6068891120d01a61f983bb019d018e0d98c3280871d740d980a080830d4412183fd0c6a10dc0359064806f0a742da82ad09920182016c06900c200b446b82d300060e2486e8173094e31a40408025052e0c1c163840f042a021c156402d805a0a5c0fb80031d4201a4188804305620c1c09e80c5006e0af429f84e30156065201bcea100c222fc00b402d80d2009400187e51d4202cc15e814900c2021c1838025005a07b40fd8063041500b606282d3026e1ee482d910b0559005e011829c8007005c0308ea11352000a00bc06907120494034838902c643742a587c500c226a4750804104ea00dc03890e7002e008c23b842f22a20ce401681fa80e301844d480690712010401b816321ba152c3e28ea105624b9403881ba806f018404e854b02c6132407281ad0f12020c09583fb006d01c629280250712148c28b8477085e480c03881cf23d64b22038c07101362d9c5b48b650eca4d3a04dc3a901ae2b42038c225269d01a6750809b00d21ad435486b90d6e1ac4038858900c20ac4262816a80d301842538071013610ec14d91e918a649940b68741002e02f4245848d18ce01a423440bd813610ec14d91e9002e018425380110e8205b49328c53022e02f428992e504be45e41bc864108761d0406583e50dce031c18f40cb945e031e19a88da817b10ec3a0866108761d0423440a1880602a204dc43b00c24c14001c2bd00060a5a048c33900060e4a034c493014204a2022cbcf0765006e1fa84410d120fda005cbf90491001e2c88aa90581000e0308003056210d402282d30076052c271810700d214e42db84bb259e2074424884d08da20c436187bd258a006c07180070016031c36990fb0122026c106827d2479026e08382c724b607da048c0af24ae0ada034c2b105a611b405e82b6808b0ac4271804503a24ae41564045a29205ac158400381660ac4001828d00c2009431e82d3020e11b41eb804504a622640bd81ad217a09ca022c46d020e138c0a5917f0412071c77087a704aa177c187907d04da482c1d9910125b209ca001c2b101960b4c001805f098a138c022814b020e026c29c85b71436207442688530bbe1b0c3de87ab0036038c8bf8007061e10e485e806902f6096410b80a503da024460840cb90ce0182059c30705a60ac423680b318b60adc03080bda2920ab2059c4e30561000e00181e281571cb414e409ba2920d6a04ac1e90a0610c2042c3cb0b6e0f3a036c06d26b2102a036c13b02661002031c751097616f406a406180060a4202cd00b04f5))) (q (q (ReplayFast.packedGroup 6 0x2d4a003c07100c21f9437e861900be131405d80ed0e060034042800922921d84309800318b2001c01f926108460e9c010403f80e201843f2800318b21bf430c805f098a02ec0768703001a02140048007002245243b08613007e0084060804506ce0b8404d8535005e08e44de402f80e200ba022c07100c200343f2800318b21bf430c805f098a02ec0768703010a0024003802122921d84309803b013500fe03080af223500ee03883a7153200be2b780148043037c1a8401180e201843f286fd0c32017c26280bb01da003404280092406184c0018c5909be13bc28b851b09e200442c482b100ea1c0c04287e5208e0b4c04d93390bbe07d441487ab062a01ba006c06110ce018401f82b90996000c2a5800d005e00ec34186470cfe18441e480250fca236c01092311312255c26681650465008603082b90006152c006802f007619fc30b83c90fca00fc010894b09961a0c3238611004a01144ab842300910116030800305720f242a5800d005e00ec33f84cb0fca031c01f80210356185c04d403f80c20ae426580030a960034017803b0d06191c33f86110c2e0f2401287e5077a236c01f80450092013439f88550ad2007c422404d80c215cc32387e505720f2426580c7004a24043a280d1099a0de409089988093255c36e86090c423112022d2310bfa1884022403f80c2000c006854b057200bc01d803f09961a0c3238485079200943f28a990a624d3c9d48989056100fe03082b90996000c2a5800d005e00ec3418647090a0f2401287e50daa00fc2988744808b1e3c179403b8f22092c010402f80c200343f282b90792132c06380030a9600ec0178045090a1a0c4b587910c2e187c01081ab0135011603082b9007600bc1e484cb00061f9428986470c8a011401fc06105720f2400187e50a3a1bfc48d80ca8077018403882b90792000c40084cb0fca0b4c19c83fd269e0ac4277849d09da4afc0fd804f087500be030800d05720f2426580030fca00bc01f85130c8e267433f861700760fcc1c08423016500ee03082b9001a00bc00184cb007e144c323899d0cfe185c322854b08121f941e48801004a00840bd81ab1296108c21d80490b62236c2c1813100760ac44a882a1016e03e201dc2d3007611b411589cf04a6041c03f404980c2132c28986450c8e1f94022c8db105900fe030800d005e1f9415c83c90996031c00188010a961214341896b26ee1e444ce86170042025499285a308460d9c022803f0aea14ba01fc03f111901160308423087620042b89179003e19a48fd8481007f118c0e8402f80c201c416487e505720f2426580c70cd6000c2a58113128e0e9c3c880210356414c44b90470e0a02542b8856b069600bc01f8b5716f62e0c5988b750d92011201fc781007d011637583ef04820f9a01fcb7917122c6c06c838f15aa10ec1b083de805f1df43ba8b5516122dcc59783ef073609043f9837680433144030400d80c20ae400184cb0a9606b42e488b10f1221843aa801f00e5000e0388061000613240d685512292008401282b9113226447ec801f025200bc15884a903be01a49a780730eb200341bc85af0e9214741d3402f80c206b415c899100261f942a884c9107e031c01f80ef0d06071403e402180c20384030800322920ada001c5d100ce000c03280b90539000e0338003008a17141698049009a01d429c8081087610742118021005d02160508060805f01843f2802f010a131402f823e810300d40ac922703c20f32033c061000601142e285d10fca132c01282b90792031c19580670cfe1a0c30b848501120cbc211835d01021d2421d80cf23f60c92044c7e5069210740bc91da81030cbc211835d0e9210ec06780c10ed9019e03080710fca0ae41e484cb004a26743c883f906d602540df842306ba12a421d806705de02dc3b6406780c20ae41e48c0b07aa0a82001c06100e201143f28003015e019c26582b907924a7c04780a7018e1ff4195801f00260a3c9209325087602043c881bf011204b2040c061099617142e88683090a0234034832480cf018405780450ba21f940558067098a017c37e92030a2203dc43282bf0ffa25cc309812106ce0da417288bb0a69019e00180bc80b3030c121404d815a0e62022c061010217142e887e505a602ac022838d07061094215838700ce0e2c8bf814f0f521e843d3879d105641f4032802505720ba41e782730e5224b48a780530f3e11d423d84df056216b41058461279a14d432a804d09f201642f0810908be13d45ac406580c20e1c3f2806500921bf49018511004618642fc80bb0135019e1c38003079e019c344835a80cf018405787e509960ae444c80c701b9011603080ab010217443f282d300ce219c37e92030a22184c30c80bb0ec2411c1a4809b0e060b9429a86a909be035454c83fd0726011419c40d580c21f9400180f700864ce2022c035008902ee03087e5065e0ad42874067853a02ac04085c50ba21f9405c8067153224c427f852923361c3c065833f0dbe2f12033c0610ba202e405587e50dfe019c3c880bb0eb61d7c06581ab0d76494205dd1a30f221c0c05586b70aaa02ec8648515012a00bc164900b01a9025603087170fca132c4b587570c2e02ca033c0610ba21714040809505a6019c59689830c460b9c33f80d6812b2b3c3b98ad28103) (ReplayFast.packedGroup 6 0x9d49104009860a0e342a182dc800f0184002800700121fbc0fb400980120f42003c0090016001c1e882d3000600d40c1928b252210ec26f82bd062201ec49a400b800a003c00b80050596000a004c009086e0ada004c0090002002c15b8307000a000c32582cb000600143f2800d0b9e12744a884ef246200a40f685ed0c6a1344018830a801b150c00180770002021c001806b051a0af42fb827e8017000c14280050bfe00243f2806b000203cc3d487a10f3a0a3431a84d126120c4c07f82dc8013001400782ac800b0a5c002800780020c1a002c003026a0b4c01a80790f42416c003800b228a01841698003026a00d403c80050416041c06293150f4a1ef436187a1000601ac169843700a60022005c007000a002c009800d0561004e030879f262900361698003026a00d403c87a50f7a064494e400b85a6000c09a803500f21e8482d91448013083c6be4007851a19ac0048007007a01840388001240614248a484c5010a1f9424f801d0bf248c4111865e800f001c158800d00160ab2006c00300024814183400b80020c1c3d08831053a12ec3a885bd25f1002604e8060800f01848a48061013e001603080ab0fca0ae40028007038a25ac30b8352800f01843f280ab000a002415c8025000e0d4c134860f0c2e002c28f862a8017018415c80ab0fca001400383530c2e09a432286470aa5001e0308645092a12143f280ab000a00241589149000e0ae401284c900021d640d988610b5e172430685070a2e1474005863105da0bc42038385001a0ac40018077000201b40b8809116061e04115865115d90036001807700020a741d383c5022a08ec0368a1701b62b12005c07101561f94001807700020054036817113e60242004c06100124bbc0e280131819002603082b909920d4c13491070686017438581c900323032002c0ab0fca0ccc197870304e20014004862f15521844005400581561f94002800980c209c415c800905e609d400182b123c21e9c83e8703065e0ccc8a487e50156009416980010c5e2aa4308822b269e11b416b89cf277609442e48a99128e1d54024400580c21c0c197833309922aa42fe800d000a30346b38900801b0184381832f06660ae4000875500ae43bc00f84d70b3e2642005c061144a112c11640098846000c03b8025000e0bbc060800108de0cbc8ff827105a605bc0da400780c202ac3f282b90992000c03b800105a606c403182bf06a623d413883d923fe11bc0b78098800b018415c86828007018400287e505a607440578003000e4b1c004800b08da0d8a004c061015e1d4c23f82bf05163a6c5e883330852010a003c001060e018400281d10006001c450808b08760f4400780af00020b4c00489c902620af4182873103ee00e4062802a8013018400281d10006001c450808b07a20ac415e843b03b207da003c0610006003c05787e50002004c02580072386109c0b3828f05ee0bec8cc847f014a05ec004844106060dc41cc80f50b6246da004c30703ee0ac495682bc800f012c16983d121620184057886502f610ec009929f0096000414682ad060e0ac431a84bb008d000e03080af000e000400184c5057e1f9402f8026800f018404f8061000602ac05787e500020b4c15c8899253e029c003805b06922c7c20282f90cfe188443a90b0800700240308003013d00261e88061000202bc94f801309920afc05587e500c606c41a482b9069a002421d800d011e09d414e82d3052e0c1c0fb813706221f044099354801b04c40a284a50119002603080af07b1001e199910c800b00b40e84003a2920182000c0610006003403080090fca000c47889a9000e306c00784ad05a610ec248802f006a0004081801b07263eb40fd8539016a0a0402084df000a4a2c1e6401b80c200bc0008007000610ec00487e5032e02c486a800f003645dc15a80a9057a00dc010402f80c2000c4d487e511e20ff421c802f0d1210c2017c0610006003c4d4838b03ce0ff43f288f1000e065c05890d51836008c05c85f9251602fc0ea85230236189a000c29d00c210ec00487e5000623c400381970162003c00d8001040616c401083570d120e64011928b04b602fc0ea852309e6431443e40218006003c004843b05a61cb421d8465027e020a000c0610006003c00380090876006c1698035135212443f2819701624354204842908420d245e8805b019a11fc245848d014604bc17083731dda11943328811150a142c000401b887e0fc40ee81ea801b0c5c093400980c209b400180b100120ad421082f88013018400180b10fde065c86a87e511e2002440f800d00360d22006c061000626a43f780b1012e11fc30d80548013018413687e5000623c40cb80b121aa306c004805b021a0334051810105c2073419b400980c2000c3f789a90012180402a400980c2000c3f280b1032e435404d400780c2001c00187e511e200ca003c061000602c4822848d0d42042a001c00d000e002400187e500220a34030800d000e030c028401180e20184406929100450026030805906a1001e0308071001a021400187e5098a316437e86190176002400380210b22026a003c07100c2001c8cf80af00221f9437e861900be131405d80ed0e06452400687610012184c0018c59010a026c2c8803b08460d9c17780c10a6a00bc0698b510eea)) (q (ReplayFast.packedGroup 2 0x16012801080070694000c2c700c200140eb8061000a02c400787e50006000400384c500be2fe443282bf034205ec146800b0192002418382ad057a3ba425d87cd10ae0462005c061000a003c00380b110ca05ec21d8003000204ec3f28a73060e0ab406291090fa21e9c03080b10852000c92783d303ee) (q (ReplayFast.packedGroup 1 0x3420d800f06b616d429c91cb09be0022006c5c30125002e3488000800b001415e4009a516008a003c02d00050016001829d0fca0012001c00307a1) (ReplayFast.packedGroup 0 0x53a001c00181d1004a001416980010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30322 : (runProg 6 (evenMask 217) (s30322,get4 s30322 0) p30322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h52 h56 h68 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7758 u128 128),(R u1 Z3 1)⟩,⟨Z827,Z4616,Z827,Z827⟩,⟨(R u91 Z1596 91),Z6130,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2583 116),Z6998,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z284,Z3841,Z284,Z284⟩,⟨Z1112,(R Z4806 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1890 101),Z6488,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2855 u120 120),(R Z7147 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z560,Z4114,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5136,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),(R Z6738 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u116 Z3093 116),Z7429,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z729,Z4344,Z729,Z729⟩,⟨(R Z1495 u85 85),Z5737,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,(R (R Z6857 u68 68) u104 104),Z2379,Z2379⟩,⟨(R u56 Z3282 56),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7790 u128 128),(R u65 Z26 65)⟩,⟨Z910,Z4670,Z910,Z910⟩,⟨Z1640,Z6260,Z1640,Z1640⟩,⟨(R u116 Z2677 116),Z7034,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z335,(R Z3974 u8 8),Z335,Z335⟩,⟨(R Z1146 u85 85),(R Z4856 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1938 101),Z6578,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2925 57),Z7317,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨(R Z1358 u74 74),Z5209,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2259 108),(R Z6776 u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3155,(R (R Z7467 u104 104) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z758,Z4426,Z758,Z758⟩,⟨Z1514,(R Z5954 u68 68),Z1514,Z1514⟩,⟨Z2420,Z6887,Z2420,Z2420⟩,⟨Z3372,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7848 u128 128),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),(R Z4733 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6350 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z7085,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨(R Z1196 u85 85),Z4908,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),(R Z6618 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2945 121),Z7356,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4210,Z679,Z679⟩,⟨(R u91 Z1389 91),Z5447,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),(R (R Z6805 u68 68) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3204,(R (R (R Z7500 u21 21) u85 85) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z777,Z4482,Z777,Z777⟩,⟨Z1534,(R (R Z5999 u68 68) u104 104),Z1534,Z1534⟩,⟨Z2450,(R (R Z6933 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3418,Z7655,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u52 52),(R Z4767 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1812 u100 100),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2801 u120 120),Z7122,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u10 Z481 10),Z4052,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1229,Z5072,Z1229,Z1229⟩,⟨(R u10 Z2124 10),(R Z6715 u68 68),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2979 121),Z7385,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,Z4286,Z705,Z705⟩,⟨(R u91 Z1423 91),Z5601,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),(R Z6826 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3262 u128 128),(R (R Z7567 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,Z4534,Z809,Z809⟩,⟨Z1550,Z6062,Z1550,Z1550⟩,⟨Z2548,(R (R Z6965 u21 21) u85 85),Z2548,Z2548⟩,⟨Z3475,Z7699,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z7766,(R u1 Z11 1)⟩,⟨(R u65 Z866 65),Z4638,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z6150,Z1606,Z1606⟩,⟨Z2592,Z7004,Z2592,Z2592⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1132,(R Z4815 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1894 101),Z6536,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2861 56),Z7165,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u10 Z579 10),Z4122,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5145,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2198 108),(R Z6743 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3110 57),Z7441,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z735,Z4362,Z735,Z735⟩,⟨Z1500,Z5814,Z1500,Z1500⟩,⟨Z2388,(R (R (R Z6862 u68 68) u104 104) u128 128),Z2388,Z2388⟩,⟨Z3321,(R (R Z7595 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7805 u104 104),(R u65 Z30 65)⟩,⟨Z921,Z4688,Z921,Z921⟩,⟨Z1649,Z6270,Z1649,Z1649⟩,⟨(R (R u116 Z2695 116) u120 120),Z7057,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z350,(R Z3980 u8 8),Z350,Z350⟩,⟨Z1167,(R Z4876 u8 8),Z1167,Z1167⟩,⟨(R Z1957 u104 104),Z6590,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2931 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,Z4162,Z666,Z666⟩,⟨(R u27 Z1369 27),Z5297,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2268 108),(R Z6782 u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3172,Z7481,Z3172,Z3172⟩⟩,⟨⟨Z763,Z4442,Z763,Z763⟩,⟨Z1519,(R Z5970 u68 68),Z1519,Z1519⟩,⟨Z2431,(R Z6893 u104 104),Z2431,Z2431⟩,⟨Z3378,(R (R Z7624 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),(R Z4752 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),Z6378,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2748 u85 85),(R (R Z7097 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4024 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨(R u101 Z1999 101),(R Z6622 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),(R Z7361 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4228,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1393 91),Z5487,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3208 u128 128),(R Z7523 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z784,Z4506,Z784,Z784⟩,⟨Z1538,(R Z6010 u68 68),Z1538,Z1538⟩,⟨(R u108 Z2462 108),(R Z6938 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3437,(R Z7662 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3782,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1022 116),(R Z4777 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,(R (R Z6426 u21 21) u85 85),Z1817,Z1817⟩,⟨(R Z2805 u120 120),Z7131,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u10 Z485 10),Z4072,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨(R u108 Z2144 108),(R Z6719 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R (R Z7398 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z712,Z4304,Z712,Z712⟩,⟨(R u91 Z1427 91),Z5607,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,(R Z6837 u68 68),Z2358,Z2358⟩,⟨Z3267,(R (R Z7572 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨Z814,Z4546,Z814,Z814⟩,⟨(R u27 Z1554 27),Z6078,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z6970 u21 21) u85 85) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3508,Z7736,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R Z7771 u104 104),(R u1 Z18 1)⟩,⟨Z892,Z4648,Z892,Z892⟩,⟨Z1621,(R Z6166 u128 128),Z1621,Z1621⟩,⟨(R u116 Z2621 116),(R Z7010 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨Z1136,(R Z4827 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1898 101),Z6550,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2868 56),(R (R Z7294 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4130,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u10 Z1324 10),Z5171,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2205 108),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),Z7451,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z749,Z4378,Z749,Z749⟩,⟨Z1504,Z5845,Z1504,Z1504⟩,⟨Z2401,(R (R Z6873 u68 68) u128 128),Z2401,Z2401⟩,⟨Z3337,(R (R Z7600 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7810 u104 104),(R u65 Z34 65)⟩,⟨Z929,Z4706,Z929,Z929⟩,⟨(R Z1657 u128 128),(R Z6290 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7066,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z387,(R Z3990 u8 8),Z387,Z387⟩,⟨Z1180,(R Z4886 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1961 37),(R Z6598 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4170,Z671,Z671⟩,⟨(R u91 Z1380 91),Z5371,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6790 u68 68),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3178,(R Z7488 u128 128),Z3178,Z3178⟩⟩,⟨⟨Z768,Z4450,Z768,Z768⟩,⟨Z1524,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1524,Z1524⟩,⟨Z2435,Z6921,Z2435,Z2435⟩,⟨Z3385,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),(R Z4756 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1759 u100 100),(R (R Z6405 u21 21) u85 85),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u56 Z2766 56),(R (R Z7104 u21 21) u85 85),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 Z1208 56),Z5010,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u57 Z2067 57),Z6654,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2954 57),Z7367,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z687,Z4250,Z687,Z687⟩,⟨(R u27 Z1397 27),Z5507,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3219,(R Z7531 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z798 u8 8),Z4518,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1542,(R (R Z6025 u68 68) u128 128),Z1542,Z1542⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6946 u21 21) u85 85),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3446,Z7675,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1033 116),(R Z4785 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u36 Z1831 36),(R (R Z6441 u21 21) u85 85),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u56 Z2811 56),(R Z7136 u128 128),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4088,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1244,Z5101,Z1244,Z1244⟩,⟨(R u108 Z2155 108),(R (R Z6723 u68 68) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7414 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4312,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1446,Z5642,Z1446,Z1446⟩,⟨Z2370,(R Z6846 u68 68),Z2370,Z2370⟩,⟨(R u56 Z3272 56),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z818,Z4590,Z818,Z818⟩,⟨(R u27 Z1565 27),Z6096,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,Z6979,Z2573,Z2573⟩,⟨Z3536,(R Z7742 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7782,(R u65 Z22 65)⟩,⟨Z901,Z4664,Z901,Z901⟩,⟨Z1627,Z6252,Z1627,Z1627⟩,⟨(R u116 Z2630 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3881,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1140,(R Z4842 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1903 101),(R Z6569 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2875 56),(R Z7299 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z640,Z4140,Z640,Z640⟩,⟨(R Z1354 u74 74),Z5177,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2252 108),(R Z6770 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),(R Z7462 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z753,Z4410,Z753,Z753⟩,⟨Z1509,Z5860,Z1509,Z1509⟩,⟨Z2411,(R Z6881 u68 68),Z2411,Z2411⟩,⟨Z3351,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R (R Z7817 u104 104) u128 128),(R u1 Z38 1)⟩,⟨Z933,Z4726,Z933,Z933⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6320 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2708 37),Z7076,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z4002 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1184,(R Z4901 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R Z6609 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),Z7347,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4184,Z675,Z675⟩,⟨(R u91 Z1384 91),Z5436,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R Z6796 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z773,Z4464,Z773,Z773⟩,⟨Z1528,(R Z5990 u68 68),Z1528,Z1528⟩,⟨Z2443,Z6926,Z2443,Z2443⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3754,Z113,Z113⟩,⟨Z989,(R Z4762 u8 8),Z989,Z989⟩,⟨Z1763,(R (R Z6413 u21 21) u85 85),Z1763,Z1763⟩,⟨Z2788,Z7113,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z472 10),(R Z4044 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u56 Z1216 56),Z5060,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2102 121),Z6682,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),(R Z7372 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z691,Z4264,Z691,Z691⟩,⟨(R u27 Z1403 27),Z5570,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R Z6820 u68 68),Z2329,Z2329⟩,⟨Z3257,(R Z7543 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z805,Z4526,Z805,Z805⟩,⟨Z1546,Z6038,Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3469,(R Z7686 u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3829,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,(R Z4799 u8 8),Z1107,Z1107⟩,⟨(R u37 Z1882 37),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2849,Z7142,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z554 91),Z4098,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u120 120),Z5125,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2170,(R Z6729 u68 68),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7421 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4326,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1476,Z5705,Z1476,Z1476⟩,⟨Z2375,(R Z6851 u68 68),Z2375,Z2375⟩,⟨Z3277,(R (R Z7585 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z822,Z4602,Z822,Z822⟩,⟨(R u91 Z1586 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),Z6992,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3545,(R (R Z7747 u104 104) u128 128),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7760,(R u1 Z5 1)⟩,⟨Z828,Z4618,Z828,Z828⟩,⟨(R u91 Z1597 91),Z6136,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R Z7000 u128 128),Z2584,Z2584⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨Z1113,(R Z4810 u8 8),Z1113,Z1113⟩,⟨(R u101 Z1891 101),Z6498,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2856 u120 120),(R Z7150 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5139,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6739 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7431,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z731,Z4348,Z731,Z731⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨Z2380,(R (R Z6858 u68 68) u104 104),Z2380,Z2380⟩,⟨Z3283,(R (R Z7591 u21 21) u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7794,(R u65 Z27 65)⟩,⟨Z914,Z4672,Z914,Z914⟩,⟨Z1643,(R Z6261 u104 104),Z1643,Z1643⟩,⟨(R u116 Z2682 116),(R Z7035 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z347,(R Z3976 u8 8),Z347,Z347⟩,⟨Z1147,(R Z4857 u8 8),Z1147,Z1147⟩,⟨(R u101 Z1939 101),Z6580,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2926 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z648,Z4154,Z648,Z648⟩,⟨(R u27 Z1362 27),Z5221,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2261 108),(R Z6777 u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,Z7474,Z3158,Z3158⟩⟩,⟨⟨Z759,Z4428,Z759,Z759⟩,⟨Z1515,(R Z5956 u68 68),Z1515,Z1515⟩,⟨Z2427,Z6890,Z2427,Z2427⟩,⟨Z3373,(R (R Z7618 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3719,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z945 27),(R Z4734 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6366,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R Z7087 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4018 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1197 u85 85),Z4914,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1996 101),(R Z6619 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2946,Z7357,Z2946,Z2946⟩⟩,⟨⟨Z680,Z4222,Z680,Z680⟩,⟨(R u91 Z1390 91),Z5453,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3205 u128 128),(R Z7504 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z778,Z4486,Z778,Z778⟩,⟨Z1535,(R (R Z6000 u68 68) u104 104),Z1535,Z1535⟩,⟨Z2451,Z6935,Z2451,Z2451⟩,⟨Z3420,Z7657,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u52 52),(R Z4771 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1813 u100 100),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2802 u120 120),Z7126,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u10 Z482 10),Z4058,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1230,Z5073,Z1230,Z1230⟩,⟨(R u10 Z2135 10),(R Z6716 u68 68),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2980 121),Z7389,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z706,Z4288,Z706,Z706⟩,⟨(R u91 Z1424 91),Z5602,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),(R Z6827 u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3263,(R (R Z7568 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z811,Z4536,Z811,Z811⟩,⟨Z1551,Z6066,Z1551,Z1551⟩,⟨Z2559,(R (R Z6966 u21 21) u85 85),Z2559,Z2559⟩,⟨Z3489,Z7721,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7767 u128 128),(R u1 Z12 1)⟩,⟨(R Z878 u85 85),Z4642,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1609,Z6158,Z1609,Z1609⟩,⟨Z2594,Z7006,Z2594,Z2594⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1133,(R Z4817 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1895 101),(R Z6538 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2862 56),Z7170,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z590 u44 44),Z4124,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5146,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2200 108),(R Z6745 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3112 57),(R Z7445 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z738,Z4364,Z738,Z738⟩,⟨Z1501,Z5821,Z1501,Z1501⟩,⟨Z2389,(R Z6869 u68 68),Z2389,Z2389⟩,⟨Z3331,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7806 u104 104),(R u65 Z31 65)⟩,⟨Z924,Z4690,Z924,Z924⟩,⟨(R Z1654 u128 128),Z6274,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7058,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z352,(R Z3984 u8 8),Z352,Z352⟩,⟨Z1168,(R Z4882 u8 8),Z1168,Z1168⟩,⟨Z1958,Z6592,Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z668,Z4164,Z668,Z668⟩,⟨(R u27 Z1377 27),Z5312,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6785 u68 68) u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3173,(R Z7482 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨Z1520,(R Z5972 u68 68),Z1520,Z1520⟩,⟨Z2432,Z6898,Z2432,Z2432⟩,⟨Z3380,(R (R Z7625 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R Z4753 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1755,Z6383,Z1755,Z1755⟩,⟨Z2753,(R (R Z7098 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z424 1),(R Z4026 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1202,Z4924,Z1202,Z1202⟩,⟨(R u101 Z2000 101),(R Z6623 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),(R Z7362 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z684 10),Z4242,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3209,Z7525,Z3209,Z3209⟩⟩,⟨⟨Z787,Z4508,Z787,Z787⟩,⟨Z1539,(R Z6018 u68 68),Z1539,Z1539⟩,⟨Z2465,Z6940,Z2465,Z2465⟩,⟨Z3441,(R Z7664 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3784,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,(R Z4778 u8 8),Z1026,Z1026⟩,⟨(R u36 Z1819 36),(R (R Z6429 u21 21) u85 85),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2806,Z7132,Z2806,Z2806⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨Z1238,Z5093,Z1238,Z1238⟩,⟨(R u108 Z2145 108),(R Z6720 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z713,Z4306,Z713,Z713⟩,⟨(R u91 Z1428 91),Z5636,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2366,(R Z6839 u68 68),Z2366,Z2366⟩,⟨(R u56 Z3269 56),(R (R Z7573 u21 21) u85 85),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z815,Z4548,Z815,Z815⟩,⟨(R u27 Z1558 27),Z6082,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2568 116),Z6972,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3510,Z7738,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R Z7773 u104 104),(R u65 Z19 65)⟩,⟨Z894,Z4650,Z894,Z894⟩,⟨Z1622,(R (R Z6241 u21 21) u85 85),Z1622,Z1622⟩,⟨(R u116 Z2623 116),(R Z7011 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1137,(R Z4831 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1899 101),Z6558,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2869 56),Z7296,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,⟨Z1329,Z5172,Z1329,Z1329⟩,⟨Z2209,(R Z6767 u68 68),Z2209,Z2209⟩,⟨(R u121 Z3137 121),(R Z7452 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z750,Z4388,Z750,Z750⟩,⟨Z1505,Z5850,Z1505,Z1505⟩,⟨Z2403,(R Z6875 u68 68),Z2403,Z2403⟩,⟨Z3339,(R (R Z7602 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7811 u104 104) u128 128),Z35⟩,⟨Z930,Z4708,Z930,Z930⟩,⟨(R Z1658 u128 128),(R (R Z6297 u21 21) u85 85),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2700,Z7071,Z2700,Z2700⟩⟩,⟨⟨Z393,(R Z3992 u8 8),Z393,Z393⟩,⟨Z1181,(R Z4887 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1962 37),(R Z6600 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4178,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1381 91),Z5401,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6791 u68 68),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3179,(R (R Z7489 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z770,Z4458,Z770,Z770⟩,⟨Z1525,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1525,Z1525⟩,⟨Z2437,Z6922,Z2437,Z2437⟩,⟨Z3386,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),(R Z4757 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u100 100),(R (R Z6406 u21 21) u85 85),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2768 56),(R (R Z7105 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4038 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u56 Z1210 56),Z5041,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2086,Z6662,Z2086,Z2086⟩,⟨(R u57 Z2955 57),Z7368,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4252,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1398 27),Z5508,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,Z7533,Z3233,Z3233⟩⟩,⟨⟨(R Z799 u8 8),Z4520,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,(R (R Z6026 u68 68) u128 128),Z1543,Z1543⟩,⟨(R u57 Z2490 57),(R Z6951 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3449,Z7676,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1036 u68 68),(R Z4788 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z6442 u21 21) u85 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u56 Z2813 56),(R Z7137 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4090,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1249 u120 120),Z5115,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2157 108),(R Z6725 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4318,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2371,(R (R Z6847 u68 68) u128 128),Z2371,Z2371⟩,⟨(R u56 Z3273 56),(R (R Z7579 u21 21) u85 85),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z819,Z4594,Z819,Z819⟩,⟨(R u91 Z1580 91),(R Z6098 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6980,Z2574,Z2574⟩,⟨Z3538,(R Z7743 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7784,(R u65 Z23 65)⟩,⟨Z904,Z4666,Z904,Z904⟩,⟨Z1628,Z6254,Z1628,Z1628⟩,⟨Z2639,Z7024,Z2639,Z2639⟩⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1141,(R Z4847 u8 8),Z1141,Z1141⟩,⟨(R u101 Z1904 101),(R Z6570 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2879 56),Z7301,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z642,Z4142,Z642,Z642⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨(R u108 Z2253 108),(R (R Z6771 u68 68) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),(R Z7463 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,Z4412,Z754,Z754⟩,⟨Z1510,Z5861,Z1510,Z1510⟩,⟨Z2414,(R (R Z6882 u68 68) u128 128),Z2414,Z2414⟩,⟨Z3352,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7836 u128 128),(R u1 Z39 1)⟩,⟨Z934,Z4728,Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6340,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2712 37),Z7079,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4006 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1193,(R Z4902 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1972 37),(R Z6610 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),Z7351,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4186,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1385 91),Z5437,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),(R (R Z6798 u68 68) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3201,(R (R Z7496 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z774,Z4466,Z774,Z774⟩,⟨Z1529,(R Z5994 u68 68),Z1529,Z1529⟩,⟨Z2444,Z6929,Z2444,Z2444⟩,⟨Z3413,Z7650,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z4763 u8 8),Z992,Z992⟩,⟨Z1765,(R (R Z6414 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2797,Z7115,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z475 10),(R Z4046 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u56 Z1219 56),Z5065,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2106 121),Z6704,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),(R Z7374 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z699,Z4270,Z699,Z699⟩,⟨(R u27 Z1404 27),Z5571,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,(R (R Z6821 u68 68) u104 104),Z2345,Z2345⟩,⟨(R Z3258 u128 128),(R Z7544 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z806,Z4528,Z806,Z806⟩,⟨Z1547,Z6040,Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3470,Z7688,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1108,(R Z4800 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R Z6464 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2850,Z7143,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),Z4102,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u120 120),Z5126,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2181,(R (R Z6730 u68 68) u128 128),Z2181,Z2181⟩,⟨Z3052,(R (R (R Z7422 u21 21) u85 85) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4327,Z724,Z724⟩,⟨Z1483,Z5723,Z1483,Z1483⟩,⟨Z2376,(R Z6853 u68 68),Z2376,Z2376⟩,⟨(R u56 Z3278 56),(R (R Z7586 u21 21) u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z823,Z4610,Z823,Z823⟩,⟨(R u91 Z1590 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2580 116),(R Z6993 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,Z7761,(R u1 Z7 1)⟩,⟨Z829,Z4620,Z829,Z829⟩,⟨(R u91 Z1598 91),(R Z6140 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,(R Z7001 u104 104),Z2586,Z2586⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1114,(R Z4811 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1892 101),Z6510,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2857 u120 120),Z7161,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u10 Z567 10),Z4118,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5141,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2195 u44 44),(R (R Z6740 u68 68) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3105,Z7434,Z3105,Z3105⟩⟩,⟨⟨Z733,Z4358,Z733,Z733⟩,⟨(R Z1498 u85 85),Z5751,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,(R (R Z6860 u68 68) u104 104),Z2381,Z2381⟩,⟨(R u56 Z3284 56),(R (R Z7592 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7795 u128 128),(R u65 Z28 65)⟩,⟨Z918,Z4682,Z918,Z918⟩,⟨Z1644,(R Z6264 u104 104),Z1644,Z1644⟩,⟨(R u116 Z2688 116),(R Z7036 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z348,(R Z3978 u8 8),Z348,Z348⟩,⟨Z1148,(R Z4858 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1940 101),Z6582,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2927 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨(R u27 Z1367 27),Z5257,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2262 108),(R (R Z6778 u68 68) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3166,(R Z7478 u128 128),Z3166,Z3166⟩⟩,⟨⟨Z760,Z4434,Z760,Z760⟩,⟨Z1517,(R Z5958 u68 68),Z1517,Z1517⟩,⟨Z2429,Z6891,Z2429,Z2429⟩,⟨Z3375,(R (R Z7620 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3721,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z947 27),(R Z4738 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1712,(R Z6370 u104 104),Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z7093,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4020 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1198 u85 85),Z4915,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1997 101),(R Z6620 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2947 57),Z7359,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4224,Z681,Z681⟩,⟨(R u91 Z1391 91),Z5457,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3206 u128 128),Z7519,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z780,Z4502,Z780,Z780⟩,⟨Z1536,(R Z6006 u68 68),Z1536,Z1536⟩,⟨Z2455,Z6936,Z2455,Z2455⟩,⟨Z3432,Z7658,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3778,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1016,(R Z4773 u8 8),Z1016,Z1016⟩,⟨(R Z1814 u100 100),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2803 u120 120),Z7128,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u10 Z483 10),Z4062,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1232,Z5086,Z1232,Z1232⟩,⟨(R u10 Z2136 10),(R Z6717 u68 68),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2981 121),Z7395,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,Z4292,Z707,Z707⟩,⟨(R u91 Z1425 91),Z5605,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),(R Z6830 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3265,(R (R Z7569 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z812,Z4542,Z812,Z812⟩,⟨Z1552,(R Z6070 u104 104),Z1552,Z1552⟩,⟨Z2560,(R (R Z6968 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3491,(R Z7733 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7768 u128 128),(R u1 Z15 1)⟩,⟨Z883,Z4644,Z883,Z883⟩,⟨Z1616,Z6162,Z1616,Z1616⟩,⟨(R Z2616 u52 52),Z7007,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z295,Z3862,Z295,Z295⟩,⟨Z1134,(R Z4824 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1896 101),(R Z6540 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2863 56),(R Z7171 u128 128),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u108 Z598 108),Z4126,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5147,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6746 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3123 57),Z7448,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z739,Z4366,Z739,Z739⟩,⟨Z1502,Z5840,Z1502,Z1502⟩,⟨Z2392,(R Z6871 u68 68),Z2392,Z2392⟩,⟨Z3333,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R (R Z7807 u104 104) u128 128),(R u65 Z32 65)⟩,⟨Z926,Z4692,Z926,Z926⟩,⟨(R Z1655 u128 128),Z6282,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7060 u104 104),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z381,(R Z3986 u8 8),Z381,Z381⟩,⟨(R Z1169 u21 21),(R Z4883 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1959 37),Z6594,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,Z4166,Z669,Z669⟩,⟨(R u91 Z1378 91),Z5366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6787 u68 68),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3174,Z7486,Z3174,Z3174⟩⟩,⟨⟨Z765,Z4446,Z765,Z765⟩,⟨Z1521,(R Z5974 u68 68),Z1521,Z1521⟩,⟨Z2433,Z6899,Z2433,Z2433⟩,⟨Z3382,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),(R Z4754 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1757,(R (R Z6401 u21 21) u85 85),Z1757,Z1757⟩,⟨(R u56 Z2755 56),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1205 56),Z4925,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 (R u36 Z2028 36) 56),(R Z6624 u104 104),(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,Z4246,Z685,Z685⟩,⟨(R u27 Z1395 27),Z5493,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3210 u128 128),Z7526,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z789,Z4510,Z789,Z789⟩,⟨Z1540,(R Z6020 u68 68),Z1540,Z1540⟩,⟨(R u108 Z2468 108),Z6943,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3443,(R Z7665 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3789,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1028 116),(R Z4783 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u36 Z1822 36),(R (R Z6430 u21 21) u85 85),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u56 Z2808 56),Z7134,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1239,Z5099,Z1239,Z1239⟩,⟨Z2148,(R Z6721 u68 68),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7408,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z717,Z4308,Z717,Z717⟩,⟨(R u91 Z1429 91),Z5637,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,(R (R Z6840 u68 68) u104 104),Z2367,Z2367⟩,⟨Z3270,(R (R Z7575 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z816,Z4550,Z816,Z816⟩,⟨(R u27 Z1560 27),Z6090,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),Z6973,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3512,Z7739,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7774 u104 104),(R u65 Z20 65)⟩,⟨Z896,Z4652,Z896,Z896⟩,⟨Z1625,(R (R Z6242 u21 21) u85 85),Z1625,Z1625⟩,⟨(R u116 Z2626 116),(R Z7013 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1138,(R Z4836 u8 8),Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z6564,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2873 56),Z7297,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨Z1344,Z5175,Z1344,Z1344⟩,⟨Z2222,(R Z6768 u68 68),Z2222,Z2222⟩,⟨(R u121 Z3138 121),(R Z7453 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4396,Z751,Z751⟩,⟨Z1507,Z5851,Z1507,Z1507⟩,⟨Z2404,(R Z6876 u68 68),Z2404,Z2404⟩,⟨Z3341,(R (R Z7603 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7815 u104 104),(R u1 Z36 1)⟩,⟨Z931,Z4722,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6298 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),Z7072,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z400 u68 68),(R Z3998 u8 8),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1182,(R Z4888 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1969 37),(R Z6606 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R Z7335 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,Z4180,Z673,Z673⟩,⟨(R u91 Z1382 91),Z5402,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3192,(R (R Z7490 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z771,Z4460,Z771,Z771⟩,⟨Z1526,(R Z5984 u68 68),Z1526,Z1526⟩,⟨Z2438,Z6923,Z2438,Z2438⟩,⟨Z3388,Z7643,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),(R Z4759 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u100 100),(R (R Z6410 u21 21) u85 85),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2778 u38 38),(R Z7110 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4040 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨(R u121 Z2093 121),(R Z6670 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R Z7369 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4256,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1399 27),Z5539,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z6817 u21 21) u68 68) u85 85) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3251,(R Z7540 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z801 u8 8),Z4522,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,(R (R Z6028 u68 68) u128 128),Z1544,Z1544⟩,⟨(R u57 Z2493 57),Z6954,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3460,Z7680,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,(R Z4790 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R (R Z6444 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,Z7139,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z544 91),Z4094,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u120 120),Z5116,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2160,(R Z6726 u68 68),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7418 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z721,Z4320,Z721,Z721⟩,⟨(R Z1469 u21 21),Z5661,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2373,(R (R Z6848 u68 68) u104 104),Z2373,Z2373⟩,⟨(R u56 Z3275 56),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z820,Z4596,Z820,Z820⟩,⟨(R u91 Z1584 91),Z6106,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z6983,Z2577,Z2577⟩,⟨Z3539,(R Z7745 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7788,(R u65 Z24 65)⟩,⟨Z908,Z4668,Z908,Z908⟩,⟨Z1634,Z6257,Z1634,Z1634⟩,⟨Z2646,Z7028,Z2646,Z2646⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨(R Z1142 u85 85),(R Z4851 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1936 101),(R Z6571 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7310,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R Z1356 u74 74),Z5191,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2255 108),(R Z6773 u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3149 121),(R Z7465 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z755,Z4414,Z755,Z755⟩,⟨Z1511,Z5862,Z1511,Z1511⟩,⟨Z2416,(R (R Z6883 u68 68) u128 128),Z2416,Z2416⟩,⟨Z3353,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3713,Z7846,(R u10 (R u1 Z40 1) 10)⟩,⟨Z935,Z4730,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6344,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2714 37),Z7080,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4008 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1194,Z4904,Z1194,Z1194⟩,⟨(R u37 Z1973 37),(R Z6611 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),Z7353,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4188,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1387 91),Z5441,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2284 37),(R Z6803 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3202,(R (R Z7498 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z775,Z4468,Z775,Z775⟩,⟨Z1530,(R Z5996 u68 68),Z1530,Z1530⟩,⟨Z2445,Z6930,Z2445,Z2445⟩,⟨Z3415,(R Z7652 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R Z4765 u8 8),Z1001,Z1001⟩,⟨(R u36 Z1773 36),(R (R Z6416 u21 21) u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2799,Z7116,Z2799,Z2799⟩⟩,⟨⟨(R u10 Z478 10),(R Z4048 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1222 u8 8),Z5066,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2112,(R Z6706 u128 128),Z2112,Z2112⟩,⟨(R u121 Z2977 121),(R Z7375 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z700,Z4272,Z700,Z700⟩,⟨(R u91 Z1421 91),Z5596,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,(R Z6823 u68 68),Z2348,Z2348⟩,⟨(R Z3259 u128 128),(R (R Z7545 u104 104) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z807,Z4530,Z807,Z807⟩,⟨Z1548,(R (R Z6050 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2537,(R (R Z6962 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3471,Z7694,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3835,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1109,(R Z4801 u8 8),Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),Z6472,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2853 u120 120),(R Z7144 u128 128),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4110,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5127,Z1254,Z1254⟩,⟨Z2188,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2188,Z2188⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7426 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z726,Z4336,Z726,Z726⟩,⟨Z1489,Z5735,Z1489,Z1489⟩,⟨Z2377,(R Z6854 u68 68),Z2377,Z2377⟩,⟨(R u56 Z3279 56),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z824,Z4612,Z824,Z824⟩,⟨(R u91 Z1591 91),(R (R Z6120 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2581 116),Z6995,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3568,Z7756,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7762 u128 128),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1603,Z6146,Z1603,Z1603⟩,⟨Z2587,Z7003,Z2587,Z2587⟩⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,⟨Z1115,(R Z4812 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1893 101),Z6534,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2858,(R Z7162 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z576 10),Z4120,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5142,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),(R Z6742 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3106 57),Z7438,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z734,Z4360,Z734,Z734⟩,⟨(R Z1499 u85 85),Z5752,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R (R Z6861 u68 68) u104 104),Z2382,Z2382⟩,⟨Z3317,(R (R Z7594 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7803 u104 104),(R u65 Z29 65)⟩,⟨Z920,Z4684,Z920,Z920⟩,⟨Z1646,Z6269,Z1646,Z1646⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z7055 u21 21) u85 85),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨Z349,(R Z3979 u8 8),Z349,Z349⟩,⟨Z1158,(R Z4869 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1941 101),Z6584,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,Z4158,Z665,Z665⟩,⟨(R u27 Z1368 27),Z5261,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2265 108),(R (R (R Z6780 u21 21) u68 68) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3170,Z7480,Z3170,Z3170⟩⟩,⟨⟨Z761,Z4436,Z761,Z761⟩,⟨Z1518,(R Z5966 u68 68),Z1518,Z1518⟩,⟨Z2430,Z6892,Z2430,Z2430⟩,⟨Z3376,(R (R Z7621 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z953 27),(R Z4744 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u36 Z1726 36),(R Z6372 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u101 Z2740 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4022 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1200 u85 85),Z4919,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),(R Z6621 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),Z7360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4226,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1392 91),Z5463,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3207 u128 128),Z7520,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z783,Z4504,Z783,Z783⟩,⟨Z1537,(R Z6008 u68 68),Z1537,Z1537⟩,⟨(R Z2460 u44 44),Z6937,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3436,(R Z7661 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3780,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u116 Z1019 116),(R Z4776 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1815 u100 100),(R (R Z6425 u21 21) u85 85),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2804,(R Z7129 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u10 Z484 10),Z4070,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1233,Z5089,Z1233,Z1233⟩,⟨(R Z2138 u44 44),(R (R (R Z6718 u21 21) u68 68) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7397 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z711,Z4302,Z711,Z711⟩,⟨(R u91 Z1426 91),Z5606,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2355 u38 38),(R Z6833 u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u56 Z3266 56),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z813,Z4544,Z813,Z813⟩,⟨Z1553,(R Z6072 u104 104),Z1553,Z1553⟩,⟨(R Z2562 u52 52),(R (R Z6969 u21 21) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7770 u104 104),(R u1 Z16 1)⟩,⟨Z885,Z4646,Z885,Z885⟩,⟨Z1620,Z6164,Z1620,Z1620⟩,⟨(R Z2619 u52 52),(R Z7008 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨Z1135,(R Z4826 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1897 101),Z6546,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2867 56),(R Z7172 u128 128),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u108 Z610 108),Z4128,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1307,Z5165,Z1307,Z1307⟩,⟨(R u108 Z2203 108),(R (R Z6747 u68 68) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),Z7450,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z747,Z4368,Z747,Z747⟩,⟨Z1503,Z5842,Z1503,Z1503⟩,⟨Z2395,(R Z6872 u68 68),Z2395,Z2395⟩,⟨Z3335,(R (R Z7599 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7809 u104 104),(R u65 Z33 65)⟩,⟨Z927,Z4704,Z927,Z927⟩,⟨(R Z1656 u128 128),Z6286,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7065,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨Z382,(R Z3988 u8 8),Z382,Z382⟩,⟨(R Z1170 u21 21),(R Z4884 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),Z6596,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,Z4168,Z670,Z670⟩,⟨(R u91 Z1379 91),Z5370,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2272 108),(R Z6788 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3175,(R Z7487 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z766,Z4448,Z766,Z766⟩,⟨Z1522,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1522,Z1522⟩,⟨Z2434,Z6917,Z2434,Z2434⟩,⟨Z3384,(R (R Z7630 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u91 Z973 91),(R Z4755 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1758,(R (R Z6402 u21 21) u85 85),Z1758,Z1758⟩,⟨Z2758,(R (R Z7102 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,Z5005,Z1206,Z1206⟩,⟨Z2064,(R (R Z6628 u104 104) u128 128),Z2064,Z2064⟩,⟨(R u57 Z2953 57),Z7365,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z686,Z4248,Z686,Z686⟩,⟨(R u27 Z1396 27),Z5506,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩,⟨⟨Z790,Z4512,Z790,Z790⟩,⟨Z1541,(R Z6022 u68 68),Z1541,Z1541⟩,⟨(R u108 Z2474 108),Z6944,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3445,Z7673,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1030 116),(R Z4784 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u36 Z1825 36),(R (R Z6438 u21 21) u85 85),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u56 Z2810 56),Z7135,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u27 Z522 27),Z4086,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,Z5100,Z1241,Z1241⟩,⟨(R u108 Z2154 108),(R Z6722 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7413 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4310,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1430 91),Z5640,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,(R Z6843 u68 68),Z2369,Z2369⟩,⟨Z3271,(R (R Z7576 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z817,Z4552,Z817,Z817⟩,⟨(R u27 Z1564 27),Z6094,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),(R Z6974 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3514,(R Z7740 u128 128),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R Z7775 u104 104) u128 128),(R u65 Z21 65)⟩,⟨Z898,Z4662,Z898,Z898⟩,⟨Z1626,Z6250,Z1626,Z1626⟩,⟨(R u116 Z2627 116),(R Z7014 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1139,(R Z4838 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1902 101),(R Z6568 u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2874 56),Z7298,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z639,Z4138,Z639,Z639⟩,⟨Z1348,Z5176,Z1348,Z1348⟩,⟨(R u108 Z2250 108),(R Z6769 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3142 121),(R Z7460 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z752,Z4400,Z752,Z752⟩,⟨Z1508,Z5852,Z1508,Z1508⟩,⟨Z2406,(R (R Z6877 u68 68) u128 128),Z2406,Z2406⟩,⟨Z3347,(R (R (R Z7604 u21 21) u85 85) u128 128),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3670,(R (R Z7816 u104 104) u128 128),(R u10 (R u1 Z37 1) 10)⟩,⟨Z932,Z4724,Z932,Z932⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6318 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2706 37),(R Z7074 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4000 u8 8),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1183,(R Z4893 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R Z6608 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z7343,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,Z4182,Z674,Z674⟩,⟨(R u91 Z1383 91),Z5432,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R Z6794 u68 68),Z2276,Z2276⟩,⟨Z3193,(R (R Z7492 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z772,Z4462,Z772,Z772⟩,⟨Z1527,(R Z5986 u68 68),Z1527,Z1527⟩,⟨Z2439,(R Z6924 u104 104),Z2439,Z2439⟩,⟨Z3390,(R Z7644 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z4761 u8 8),Z985,Z985⟩,⟨(R Z1762 u100 100),(R (R Z6412 u21 21) u85 85),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2786,Z7112,Z2786,Z2786⟩⟩,⟨⟨(R u10 Z471 10),(R Z4042 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u56 Z1214 56),Z5058,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2100 121),Z6678,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),(R Z7371 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4262,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1402 27),Z5540,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R Z6819 u68 68),Z2325,Z2325⟩,⟨Z3252,(R Z7541 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R Z803 u8 8),Z4524,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z6030,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3463,Z7685,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1106,(R Z4792 u8 8),Z1106,Z1106⟩,⟨(R u37 Z1881 37),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2843,Z7140,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z550 91),Z4096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u120 120),Z5120,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2168 u74 74),(R Z6728 u68 68),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7420 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4324,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1470,Z5692,Z1470,Z1470⟩,⟨Z2374,(R Z6850 u68 68),Z2374,Z2374⟩,⟨Z3276,(R (R Z7583 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z821,Z4598,Z821,Z821⟩,⟨(R u91 Z1585 91),Z6108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),Z6986,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3540,(R Z7746 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7789,(R u65 Z25 65)⟩,⟨Z909,Z4669,Z909,Z909⟩,⟨Z1635,Z6258,Z1635,Z1635⟩,⟨(R u116 Z2675 116),Z7029,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨(R Z1145 u85 85),(R Z4852 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1937 101),(R Z6572 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2918 57),(R Z7312 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,⟨(R Z1357 u74 74),Z5192,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2256 108),(R Z6774 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3150 121),(R Z7466 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z757,Z4416,Z757,Z757⟩,⟨Z1513,Z5872,Z1513,Z1513⟩,⟨Z2418,Z6886,Z2418,Z2418⟩,⟨Z3355,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7847 u128 128),(R u1 Z41 1)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6349 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4014 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R Z1195 u85 85),Z4906,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1974 37),(R Z6612 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),(R Z7354 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4202,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1388 91),Z5442,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),(R Z6804 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3203,(R (R Z7499 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z776,Z4470,Z776,Z776⟩,⟨Z1533,(R (R Z5998 u68 68) u104 104),Z1533,Z1533⟩,⟨Z2449,Z6932,Z2449,Z2449⟩,⟨Z3417,Z7654,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z4766 u8 8),Z1003,Z1003⟩,⟨Z1791,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1791,Z1791⟩,⟨(R Z2800 u120 120),Z7119,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u10 Z480 10),Z4050,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨Z2117,(R Z6713 u68 68),Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z701,Z4280,Z701,Z701⟩,⟨(R u91 Z1422 91),Z5600,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),(R Z6824 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3260 u128 128),Z7555,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z808,Z4532,Z808,Z808⟩,⟨Z1549,(R (R Z6052 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2541,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2541,Z2541⟩,⟨Z3472,Z7695,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3839,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,(R Z4802 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1889 101),Z6476,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2854 u120 120),(R Z7146 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4112,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5131,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2191 u44 44),(R Z6736 u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7428,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z728,Z4342,Z728,Z728⟩,⟨(R Z1494 u85 85),Z5736,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,(R (R Z6855 u68 68) u128 128),Z2378,Z2378⟩,⟨(R u56 Z3281 56),(R (R Z7588 u21 21) u85 85),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z826,Z4614,Z826,Z826⟩,⟨(R u91 Z1592 91),Z6126,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2582 116),Z6996,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3569,Z7757,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30322 ok30322)
