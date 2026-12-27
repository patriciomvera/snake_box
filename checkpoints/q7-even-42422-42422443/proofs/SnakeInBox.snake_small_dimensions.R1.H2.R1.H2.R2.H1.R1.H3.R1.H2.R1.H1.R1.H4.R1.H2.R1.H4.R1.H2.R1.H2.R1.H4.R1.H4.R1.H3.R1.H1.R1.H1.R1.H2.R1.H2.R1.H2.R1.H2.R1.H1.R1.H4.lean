import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19754 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135014320024813612) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 12013928496) (lf 1384489) (lf 1384489)) (node (lf 178127595274309) (lf 8707863116264642429008) (lf 178127595274309) (lf 178127595274309)) (lf 2007157)) (node (node (lf 918828892453707914) (lf 105565599039546) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695688745) (lf 8190993956846249820172) (lf 62125695688745) (lf 62125695688745)) (lf 7852433477) (lf 17114833137)) (node (node (lf 10404224882845128286226) (lf 9371783744745506291740) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 130851414065166) (lf 2023575) (lf 2023575)) (lf 15101206689) (lf 3195205)) (node (node (lf 53330676293663) (lf 9298239979323086733370) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557073053) (lf 8781713116566119088160) (lf 106115557073053) (lf 106115557073053)) (lf 139104127590573) (lf 10201686040))) (node (node (node (lf 1597603) (lf 1135024766928781398) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1112518862144634928) (lf 12416589993) (lf 12416589993)) (lf 13490495625) (lf 1135041811574325428)) (node (node (lf 12147957907) (lf 16107110512) (lf 12147957907) (lf 12147957907)) (node (lf 132504104607913) (lf 720652910891106316) (lf 132504104607913) (lf 132504104607913)) (lf 15101255881) (lf 3227907)) (node (node (lf 33537051025421) (lf 8486511165991677591580) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 8781650056275731136526) (lf 12953526425) (lf 12953526425)) (lf 15369789605) (lf 3277149)) (node (node (lf 1008911880453079196) (lf 2023475) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 8781650068370359042084) (lf 8523358271) (lf 8523358271)) (lf 1080995317913796782) (lf 13087801408))) (node (node (node (lf 9597689991) (lf 102265050841116) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 1071986461069115443) (lf 130304007577765) (lf 130304007577765)) (lf 14027432077) (lf 17114833147)) (node (node (lf 10268893331) (lf 6862945485923151052828) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 129751768203276) (lf 1482805) (lf 1482805)) (lf 8389402709) (lf 3408153)) (node (node (lf 12684861581) (lf 1144000075715772444) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026781) (lf 8707655920994969059354) (lf 35738222026781) (lf 35738222026781)) (lf 16175128805) (lf 3260781)) (node (node (lf 95119098552483) (lf 12013649934) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 15838576710) (lf 17114325151) (lf 17114325151)) (lf 132507192107185) (lf 17046790270))) (node (node (node (lf 900803497552822404) (lf 102266124582956) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 90169080578056) (lf 97318524477583) (lf 97318524477583)) (lf 62128917192777) (lf 16980549821)) (node (node (lf 10805780631) (lf 9297933718055750565916) (lf 10805780631) (lf 10805780631)) (node (lf 417831) (lf 7674539167076483022862) (lf 417831) (lf 417831)) (lf 1008928926708973726) (lf 3391797)) (node (node (lf 122608365609119) (lf 9372080988917983051816) (lf 122608365609119) (lf 122608365609119)) (node (lf 95507501207548606221221916) (lf 103364830920736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16846266603) (lf 3506553)) (node (node (lf 8412526040113556504708) (lf 16577200160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 999902477678067772) (lf 106115557171361) (lf 106115557171361)) (lf 974965) (lf 878296496611885096)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145828) (lf 573491) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670170696942895236) (lf 8121131061)) (node (node (lf 96217938911367) (lf 138550948364346) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446957) (lf 6493947545257412608012) (lf 62126769446957) (lf 62126769446957)) (lf 16443416773) (lf 17114734785)) (node (node (lf 1270046982769172498) (lf 9298059818845317169180) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825639449) (lf 846754799969337358) (lf 3825639449) (lf 3825639449)) (lf 15504023779) (lf 3342661)) (node (node (lf 10625612834976808796184) (lf 9298185943824139583560) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 129753378816036) (lf 139100905971885) (lf 139100905971885)) (lf 8855504637150434525356) (lf 10604339230))) (node (node (node (lf 11074084997) (lf 1135032463510175844) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 999902483382517820) (lf 1417261) (lf 1417261)) (lf 1679555) (lf 974935)) (node (node (lf 12147957893) (lf 6346391615862070296604) (lf 12147957893) (lf 12147957893)) (node (lf 1080969475564880044) (lf 90169349013516) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101239449) (lf 3383707)) (node (node (lf 2214830093) (lf 9371954881531346681884) (lf 2214830093) (lf 2214830093)) (node (lf 67624193466427) (lf 7231844337501482516506) (lf 67624193466427) (lf 67624193466427)) (lf 16443547845) (lf 3440993)) (node (node (lf 15235063971) (lf 98415418064904) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 114361021104176) (lf 4228243487) (lf 4228243487)) (lf 1974385) (lf 14362894422))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 5903588682303826657288) (lf 130303739076749) (lf 130303739076749)) (lf 1062963875027648652) (lf 17114816747)) (node (node (lf 10671546515) (lf 8855193845887406506012) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 8781496932788888633356) (lf 103916265447589) (lf 103916265447589)) (lf 191323345518676) (lf 3326235)) (node (node (lf 52229017165851) (lf 9298113863140357341214) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 7674728324857902694426) (lf 33539064438813) (lf 33539064438813)) (lf 15503794345) (lf 3441009)) (node (node (lf 99517413531813) (lf 1062947927880466446) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 130855843250256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175194321) (lf 878296495806578716))) (node (node (node (lf 900812294652502148) (lf 117659287601196) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221903) (lf 129751499767816) (lf 131403519221903) (lf 131403519221903)) (lf 131955422757064) (lf 14093884496544902529086)) (node (node (lf 10268893321) (lf 8264925057125391384604) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 8707583856803861233678) (lf 1515699) (lf 1515699)) (lf 1843297) (lf 3522871)) (node (node (lf 122606218076303) (lf 954857687056285740) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 129753110380576) (lf 106115557187765) (lf 106115557187765)) (lf 68727060930661) (lf 3375485)) (node (node (lf 6912548903) (lf 1112492472791433248) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 8781650081564498575420) (lf 106115288670369) (lf 106115288670369)) (lf 1007715) (lf 1080971124227833896)))) (node (node (node (node (lf 1138823) (lf 1135009370007896122) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 13960110160) (lf 11342766245) (lf 11342766245)) (lf 1646665) (lf 7852564565)) (node (node (lf 783713206178758790) (lf 123159530176596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 7674539165976971395084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 52232641470535) (lf 16980385985)) (node (node (lf 8043492070650799079562) (lf 954848890963263516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 7674728318260832927758) (lf 8120705081) (lf 8120705081)) (lf 1876069) (lf 3211601)) (node (node (lf 106113677910169) (lf 1135023662652391508) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 8707709969688055742500) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1957999) (lf 11543863340))) (node (node (node (lf 1351813) (lf 1144052853146370172) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 122053777408070) (lf 33538393350157) (lf 33538393350157)) (lf 1794243) (lf 206716307161204)) (node (node (lf 954848893111255172) (lf 7895918118056491204636) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 434227) (lf 8707601870102859120652) (lf 434227) (lf 434227)) (lf 123159665344664) (lf 3178765)) (node (node (lf 88521223397517) (lf 9298185919634883772444) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 8781370839695903424538) (lf 105016045559963) (lf 105016045559963)) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 55528357437477) (lf 806222408020246540) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 114361826410556) (lf 12953575599) (lf 12953575599)) (lf 62129722499121) (lf 15302418532))) (node (node (node (lf 40134926082057) (lf 10469965852) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 8781280757807751200776) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 663567) (lf 2072701)) (node (node (lf 14429642887) (lf 6420241642551826022428) (lf 14429642887) (lf 14429642887)) (node (lf 12685058213) (lf 999876089399001100) (lf 12685058213) (lf 12685058213)) (lf 1826911) (lf 3309861)) (node (node (lf 88521357615255) (lf 7822194198753371848744) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 8707800036183045177370) (lf 35738221977629) (lf 35738221977629)) (lf 16174882985) (lf 3391859)) (node (node (lf 125906229469349) (lf 1112485875318915098) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208974138999439392) (lf 8707746005082144538672) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16175177905) (lf 954870333855924252))) (node (node (node (lf 1155085) (lf 11543707692) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 1071931485487415304) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5839167571) (lf 17114816751)) (node (node (lf 12416393353) (lf 9297942725255005323292) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 7674584203072756809742) (lf 2023609) (lf 2023609)) (lf 1585320401457250336) (lf 3277117)) (node (node (lf 8191075032088930599054) (lf 8855301942174068244526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 8707655924293503942688) (lf 103916399665325) (lf 103916399665325)) (lf 1639371844329701420) (lf 3473789)) (node (node (lf 11342766215) (lf 12013830180) (lf 11342766215) (lf 11342766215)) (node (lf 7121298999747529801888) (lf 8781587035567761784900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2056437) (lf 878300894926897196)))) (node (node (node (node (lf 1335435) (lf 954873081494143048) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 16577822828) (lf 11879653541) (lf 11879653541)) (lf 44535120437257) (lf 16980549813)) (node (node (lf 1269907) (lf 131956428636256) (lf 1269907) (lf 1269907)) (node (lf 106114751783081) (lf 6051252709085342334988) (lf 106114751783081) (lf 106114751783081)) (lf 14967038103) (lf 139654889996480)) (node (node (lf 1286173) (lf 963856090218020892) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1071934784022298638) (lf 12953526453) (lf 12953526453)) (lf 13134604257418382426148) (lf 3490135)) (node (node (lf 123708011454617) (lf 1135039055815180400) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 1071946878650204196) (lf 1564735) (lf 1564735)) (lf 69826438291503) (lf 13087703092))) (node (node (node (lf 1006706695) (lf 92369446043676) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 1112518864292118608) (lf 59926403915789) (lf 59926403915789)) (lf 1925259) (lf 2056315)) (node (node (lf 954862087519273092) (lf 711654511084814364) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482931) (lf 107761535320076) (lf 1482931) (lf 1482931)) (lf 16846151899) (lf 3293453)) (node (node (lf 103914386186381) (lf 1080949680529866780) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 129752707727386) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13208400242012120989734) (lf 3424615)) (node (node (lf 10773348923201055662114) (lf 1112496869495832588) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12819325087) (lf 114362363281476) (lf 12819325087) (lf 12819325087)) (lf 1657386792527724592) (lf 1138808))) (node (node (node (lf 1188989886728962057) (lf 102265856147496) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1433647) (lf 7674539163777948139528) (lf 1433647) (lf 1433647)) (lf 909407) (lf 14020088513050675347516)) (node (node (lf 1261025489527685128) (lf 8412490002516081475612) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 466995) (lf 8781650055176219508748) (lf 466995) (lf 466995)) (lf 69825364418591) (lf 3359023)) (node (node (lf 88521357582479) (lf 9297996775047603634216) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 7231862355198526914592) (lf 68723839311901) (lf 68723839311901)) (lf 131956832010408) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 936847139119169562) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 8707800048277673082928) (lf 106115691323553) (lf 106115691323553)) (lf 1974481) (lf 107212853674012))) (node (node (node (lf 147337511141389) (lf 102266661453876) (lf 147337511141389) (lf 147337511141389)) (node (lf 1071961176664227982) (lf 5682236762817187397644) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14698569875) (lf 17114587327)) (node (node (lf 12416458905) (lf 8412553052910864777244) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 9530032142) (lf 1564823) (lf 1564823)) (lf 15101321425) (lf 3440961)) (node (node (lf 1318945) (lf 9298059835337991585850) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 936836688792567840) (lf 139100906021021) (lf 139100906021021)) (lf 139104127639781) (lf 3441023)) (node (node (lf 11745419399) (lf 135800692457508) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1071971067906097222) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 1026927928967725100))))) (node (node (node (node (node (lf 286727) (lf 1144021519279570988) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 12616958003) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 8781650092559614853200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8389599349)) (node (node (lf 7527046286980775231620) (lf 116560715481146) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 8707502790911056789516) (lf 62126769446959) (lf 62126769446959)) (lf 1531287650685304900) (lf 17114833121)) (node (node (lf 1270031589472165906) (lf 7822320292945868685340) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9076653869361316282518) (lf 792711604440793102) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843361) (lf 3227973)) (node (node (lf 35736342732825) (lf 1135009369001230394) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472877) (lf 96768029491236) (lf 139101174472877) (lf 139101174472877)) (lf 139104127393965) (lf 13087473688))) (node (node (node (lf 7158066364012550996100) (lf 1135030264486920288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653513) (lf 1112519961656279088) (lf 11879653513) (lf 11879653513)) (lf 1712329) (lf 991351)) (node (node (lf 12147990675) (lf 138554572243056) (lf 12147990675) (lf 12147990675)) (node (lf 864788446912544936) (lf 7674566187574735667212) (lf 864788446912544936) (lf 864788446912544936)) (lf 15101255833) (lf 3252619)) (node (node (lf 1946378253) (lf 8855446047466539712540) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 8781713106670514438158) (lf 12416524441) (lf 12416524441)) (lf 16443613413) (lf 3293533)) (node (node (lf 1008911880453079192) (lf 9127223304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341807) (lf 8781713118765142343716) (lf 4228341807) (lf 4228341807)) (lf 1144046262788374702) (lf 13423370312))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 1071986465699643500) (lf 130304812916909) (lf 130304812916909)) (lf 15906480325) (lf 16980599019)) (node (node (lf 10671562903) (lf 7822176177757792567324) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 8707655913298387664908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510256157) (lf 3490073)) (node (node (lf 846764701413228684) (lf 9372080982320913285148) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311931) (lf 846761397039104026) (lf 68723839311931) (lf 68723839311931)) (lf 15504023753) (lf 3309933)) (node (node (lf 99517145063587) (lf 846775145766289422) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 15972810822) (lf 1581121) (lf 1581121)) (lf 1974511) (lf 17047249022))) (node (node (node (lf 900812293645844612) (lf 105564659515436) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221927) (lf 9127378952) (lf 131403519221927) (lf 131403519221927)) (lf 1513271053890756680) (lf 16980484285)) (node (node (lf 10268893321) (lf 9371720694350722990108) (lf 10268893321) (lf 10268893321)) (node (lf 516135) (lf 87970459942926) (lf 516135) (lf 516135)) (lf 1144037465621479582) (lf 3424565)) (node (node (lf 87421577519247) (lf 7822257251347178405932) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 107762877497376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16040943843) (lf 3539321)) (node (node (lf 8412526040113757855876) (lf 792721498770374688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 1062952873400778812) (lf 106115557105825) (lf 106115557105825)) (lf 958563) (lf 783718703467708456)))) (node (node (node (node (lf 1204357) (lf 1026927929504596020) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 1466438) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 8389566565)) (node (node (lf 86871016292486) (lf 138551351017536) (lf 86871016292486) (lf 86871016292486)) (node (lf 62126769446953) (lf 6936669403027247153164) (lf 62126769446953) (lf 62126769446953)) (lf 1745093) (lf 17114603713)) (node (node (lf 102815008792731) (lf 8265096193911231774748) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 8191201123528620867598) (lf 8120639541) (lf 8120639541)) (lf 15369789603) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1080980466855444564) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 130852890460196) (lf 139100905971869) (lf 139100905971869)) (lf 9298240007368015970476) (lf 13087522846))) (node (node (node (lf 1155205) (lf 1135033563021803622) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 936856486645727300) (lf 33538393350181) (lf 33538393350181)) (lf 1794253) (lf 2089207)) (node (node (lf 14295670937) (lf 6420178592157042720796) (lf 14295670937) (lf 14295670937)) (node (lf 1080969475564880040) (lf 6936714439023520940044) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14295834777) (lf 3211529)) (node (node (lf 4093911069) (lf 8486529180390187106332) (lf 4093911069) (lf 4093911069)) (node (lf 11585104751533025091634) (lf 720660607472500762) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16443547813) (lf 3514795)) (node (node (lf 1017911383462019235) (lf 135798813409288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341871) (lf 129754184122416) (lf 8523341871) (lf 8523341871)) (lf 62129856946257) (lf 15033524320))) (node (node (node (lf 747680011046158471) (lf 123155772080156) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812884109) (lf 7231754255613330292744) (lf 130304812884109) (lf 130304812884109)) (lf 663623) (lf 17114816699)) (node (node (lf 14429642899) (lf 756690507358601244) (lf 14429642899) (lf 14429642899)) (node (lf 12685090997) (lf 7674728317161321299980) (lf 12685090997) (lf 12685090997)) (lf 191321466372124) (lf 3211553)) (node (node (lf 52229017165847) (lf 9298194927933650157598) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 936833390257684506) (lf 68723570860077) (lf 68723570860077)) (lf 16175112393) (lf 3457393)) (node (node (lf 95119098552453) (lf 720660606197432346) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568160) (lf 129757271130206) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175194289) (lf 783712106397941788))) (node (node (node (lf 1155211) (lf 123156845821996) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 130851011411976) (lf 131403384938639) (lf 131403384938639)) (lf 131956429430988) (lf 14093884496544902398014)) (node (node (lf 10805780617) (lf 8412499009715336232988) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 8781370833098833657870) (lf 1564857) (lf 1564857)) (lf 6510338129) (lf 3359035)) (node (node (lf 122606218043535) (lf 9371900847131911159852) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 130852622024736) (lf 106115557187757) (lf 106115557187757)) (lf 62129722662957) (lf 3391869)) (node (node (lf 6912598055) (lf 936847139521822752) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 8781713131959281877052) (lf 12953526449) (lf 12953526449)) (lf 811059) (lf 1135014319756378152)))) (node (node (node (node (lf 1204359) (lf 1135014320964337722) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 16577593424) (lf 11879653543) (lf 11879653543)) (lf 44535120453701) (lf 7852433461)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661736) (lf 8191048000041778364428) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 12618104422856248672278) (lf 16175079617)) (node (node (lf 8043618172539944263818) (lf 9298113862040845713436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 936826793187917838) (lf 3825541145) (lf 3825541145)) (lf 55531981545509) (lf 3391829)) (node (node (lf 123708011454623) (lf 9372081013107238862932) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 936838887815823396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69826572574823) (lf 13087637548))) (node (node (node (lf 1613957) (lf 1144052856904466556) (lf 1613957) (lf 1613957)) (node (lf 59927477755949) (lf 130853897093190) (lf 59927477755949) (lf 59927477755949)) (lf 1925315) (lf 1693419988264583224)) (node (node (lf 954862087519273106) (lf 8264852999531353325596) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 483379) (lf 8781388846397831544844) (lf 483379) (lf 483379)) (lf 123159665246360) (lf 3195149)) (node (node (lf 103914654638235) (lf 9371972895929856196636) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 7674584209669826576410) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892455) (lf 3457381)) (node (node (lf 55528894308389) (lf 1112477078286237708) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 122058407919676) (lf 12953575583) (lf 12953575583)) (lf 1657386792662171728) (lf 15436636262))) (node (node (node (lf 1188972293469052934) (lf 138548935098396) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025420) (lf 78074452492296) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 778311) (lf 8389615677)) (node (node (lf 7895918115861830975622) (lf 6862963500321660567580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443220149) (lf 1062926485121712140) (lf 16443220149) (lf 16443220149)) (lf 69825498701911) (lf 3408169)) (node (node (lf 88521357615247) (lf 7822203205952626606120) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 8781713113267584204826) (lf 68723839311925) (lf 68723839311925)) (lf 131956832239816) (lf 3424627)) (node (node (lf 99517413499013) (lf 846761396367941658) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 936845484885590064) (lf 106115691421873) (lf 106115691421873)) (lf 16175177937) (lf 1026927927893983260))) (node (node (node (lf 17985404941) (lf 138550008840236) (lf 17985404941) (lf 17985404941)) (node (lf 1071953480082833550) (lf 8707800026287440527368) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14430150867) (lf 17114816735)) (node (node (lf 1253513) (lf 9371729701549977747484) (lf 1253513) (lf 1253513)) (node (lf 1564851) (lf 8191093037137563779086) (lf 1564851) (lf 1564851)) (lf 15101321425) (lf 3309885)) (node (node (lf 8191210140627843104918) (lf 8855446057362144362542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665309) (lf 846764695573987360) (lf 103916399665309) (lf 103916399665309)) (lf 1639378441600868396) (lf 3359103)) (node (node (lf 15503532199) (lf 16577232932) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 8781713136357328388164) (lf 1614019) (lf 1614019)) (lf 2007267) (lf 878304193461829676)))) (node (node (node (node (lf 1597579) (lf 116561319755860) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 15972810803) (lf 101716168319113) (lf 101716168319113)) (lf 1477224663142154308) (lf 16443547861)) (node (node (lf 1728659) (lf 138553498501216) (lf 1728659) (lf 1728659)) (node (lf 132504104607919) (lf 6493974566855176880140) (lf 132504104607919) (lf 132504104607919)) (lf 1108007568553951382) (lf 139654084690112)) (node (node (lf 18143888236557) (lf 9298122869240100470812) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 8191291195521168441358) (lf 12416622761) (lf 12416622761)) (lf 13134604253569890156580) (lf 3539287)) (node (node (lf 864779649745649816) (lf 9372081028500401651824) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 8191291207615796346916) (lf 4362592315) (lf 4362592315)) (lf 140203907735727) (lf 12483387450))) (node (node (node (lf 1543577607) (lf 94568469331996) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723149) (lf 1071971072536854608) (lf 59927477723149) (lf 59927477723149)) (lf 1053962173263921290) (lf 8523849851)) (node (node (lf 2080579607) (lf 9297870667660967264284) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 9395814412) (lf 1532083) (lf 1532083)) (lf 14967070875) (lf 3326221)) (node (node (lf 10805813389) (lf 9298239962830412316700) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 6936768489915630878746) (lf 1548349) (lf 1548349)) (lf 16040911075) (lf 3178861)) (node (node (lf 10773348927599102173218) (lf 1112518859728715788) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114325179) (lf 129755526299716) (lf 17114325179) (lf 17114325179)) (lf 16175194349) (lf 1597560))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060943) (lf 6051252706886319079432) (lf 61026184060943) (lf 61026184060943)) (lf 778255) (lf 16980599021)) (node (node (lf 1261038684137005078) (lf 8486276978811053899804) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516153) (lf 8781713105571002810380) (lf 516153) (lf 516153)) (lf 140202833862815) (lf 3440943)) (node (node (lf 122606352326807) (lf 8486457129393218813992) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 738678304516898848) (lf 68723570810925) (lf 68723570810925)) (lf 131956697792680) (lf 3424633)) (node (node (lf 8412526040113757855906) (lf 1112503467505221658) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575601) (lf 8781587024572645507120) (lf 12953575601) (lf 12953575601)) (lf 1974449) (lf 878296495940796446))) (node (node (node (lf 774704907278172292) (lf 105565196386356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 5903597691702104670220) (lf 1450033) (lf 1450033)) (lf 8043744303020015894674) (lf 140204578824415)) (node (node (lf 12416393353) (lf 8855274910680699322396) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 114358739402766) (lf 2023615) (lf 2023615)) (lf 123710025113761) (lf 3522881)) (node (node (lf 35736342749213) (lf 8855392020763685584954) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 1062937480237989920) (lf 106115557138605) (lf 106115557138605)) (lf 139104396091621) (lf 3473791)) (node (node (lf 15503581351) (lf 936847139790258212) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 1062971565098647622) (lf 55531042054213) (lf 55531042054213)) (lf 2056419) (lf 1080958477897957420))))) (node (node (node (node (node (lf 141839281831942) (lf 837765197531136046) (lf 141839281831942) (lf 141839281831942)) (node (lf 26940786647049) (lf 12617932860) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8781713142954398154832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121131109)) (node (node (lf 3154370575) (lf 125356808634426) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605737) (lf 8781289767206029213708) (lf 35737416605737) (lf 35737416605737)) (lf 14295916741) (lf 17114833089)) (node (node (lf 1270046982769180699) (lf 8265042150715703230492) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543157) (lf 7674638246268285353998) (lf 4362543157) (lf 4362543157)) (lf 15101206689) (lf 3260741)) (node (node (lf 53330676293661) (lf 9372080998813587701818) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 11006427172) (lf 139101174472861) (lf 139101174472861)) (lf 9298240007368016167116) (lf 10470121500))) (node (node (node (lf 9463472261) (lf 1080989267981631588) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 103366106071100) (lf 12416524425) (lf 12416524425)) (lf 14027399305) (lf 1040503)) (node (node (lf 12147990681) (lf 6346382606463792283672) (lf 12147990681) (lf 12147990681)) (node (lf 8855301943827497320616) (lf 8707583855704349605900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14430052505) (lf 3514795)) (node (node (lf 4093878299) (lf 1008892086491807772) (lf 4093878299) (lf 4093878299)) (node (lf 864792845361676440) (lf 87971265249306) (lf 864792845361676440) (lf 864792845361676440)) (lf 15906676933) (lf 3342685)) (node (node (lf 1008911880453062808) (lf 12013600776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 103365904662576) (lf 4228341791) (lf 4228341791)) (lf 1144046262788341934) (lf 14228217940))) (node (node (node (lf 11208302727) (lf 109961632350236) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1071986461673111660) (lf 103915460010125) (lf 103915460010125)) (lf 13758931085) (lf 16980599003)) (node (node (lf 10268893319) (lf 8264898035527627112476) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136882) (lf 846753700457709580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8389402653) (lf 3522841)) (node (node (lf 1302559) (lf 9297942726354516951070) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 8191201130125690634266) (lf 33539064504365) (lf 33539064504365)) (lf 15504023721) (lf 3342701)) (node (node (lf 99517413499043) (lf 1112492471583473678) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260913) (lf 122059750096976) (lf 35738356260913) (lf 35738356260913)) (lf 16175194321) (lf 756690508633669660))) (node (node (node (lf 7379454317793297612932) (lf 109962706092076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 114358336749576) (lf 105015240155279) (lf 105015240155279)) (lf 1080987069898653896) (lf 139104664527037)) (node (node (lf 1253527) (lf 6862972507520915324956) (lf 1253527) (lf 1253527)) (node (lf 516119) (lf 6936696425724523053070) (lf 516119) (lf 516119)) (lf 1144037465621446814) (lf 3359031)) (node (node (lf 122606218076311) (lf 9297996777246626889772) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 10737991712) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16846282987) (lf 3187075)) (node (node (lf 1368103) (lf 1112485875721568288) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 1071960072789737532) (lf 12953559217) (lf 12953559217)) (lf 958547) (lf 878297596123529256)))) (node (node (node (node (lf 1335429) (lf 1080971125033140276) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 2023494) (lf 97318121824421) (lf 97318121824421)) (lf 56630687899719) (lf 8389566549)) (node (node (lf 95667109314694) (lf 131954818023496) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215908654132681343016) (lf 7231817308207136849932) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 2007253) (lf 16980517089)) (node (node (lf 102815008776339) (lf 8412670146501176623132) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 8707709957593427836942) (lf 4362543145) (lf 4362543145)) (lf 15504007331) (lf 3342663)) (node (node (lf 10625756967207516209176) (lf 9298239993616737894484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 6936768495413189017636) (lf 139100905906333) (lf 139100905906333)) (lf 9298226494919463764140) (lf 11275427880))) (node (node (node (lf 11074117765) (lf 1135039060579942512) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 114361222430790) (lf 26941055082509) (lf 26941055082509)) (lf 1925325) (lf 2023655)) (node (node (lf 14295670941) (lf 6862900449926877265948) (lf 14295670941) (lf 14295670941)) (node (lf 1080969475564863656) (lf 738667309400621068) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15101141145) (lf 3227913)) (node (node (lf 4093878285) (lf 8855464061865049227292) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 7674566195271317061658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369543845) (lf 3539297)) (node (node (lf 1351717) (lf 936847137911209992) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 130853695766576) (lf 8523341855) (lf 8523341855)) (lf 62129856946225) (lf 15033983072))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 630578719320277000) (lf 846773498580074636) (lf 846773498580074636)) (lf 778321) (lf 16846250171)) (node (node (lf 10671546503) (lf 9297915703657241051164) (lf 10671546503) (lf 10671546503)) (node (lf 12416622757) (lf 8707745985290935238668) (lf 12416622757) (lf 12416622757)) (lf 191323345518620) (lf 3277089)) (node (node (lf 52229017165839) (lf 9298239963929923944478) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 999883785980395546) (lf 68723570860061) (lf 68723570860061)) (lf 16175112361) (lf 3482023)) (node (node (lf 125905692598437) (lf 10335182874) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779502624) (lf 8707709976285125509168) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1974509) (lf 878297595318222876))) (node (node (node (lf 1171595) (lf 125355869110316) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 999873890375745544) (lf 131404458745999) (lf 131404458745999)) (lf 131956429430984) (lf 14093884494345342271550)) (node (node (lf 12416458905) (lf 8855220867485170778140) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 90169483231246) (lf 1515687) (lf 1515687)) (lf 6510338081) (lf 3391803)) (node (node (lf 122608365592719) (lf 9372080991117006307372) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 7674638256163890004000) (lf 106115557187741) (lf 106115557187741)) (lf 68727060930605) (lf 3416479)) (node (node (lf 11342766243) (lf 1112511164489383968) (lf 11342766243) (lf 11342766243)) (node (lf 12953526433) (lf 999906875724578884) (lf 12953526433) (lf 12953526433)) (lf 111830139851395718072385586) (lf 1144021519011135528)))) (node (node (node (node (lf 1335431) (lf 1144021520219095098) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 14898937907) (lf 11342766217) (lf 11342766217)) (lf 40136939708425) (lf 16980549861)) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 8707556834106585333772) (lf 97318524526761) (lf 97318524526761)) (lf 14967038163) (lf 139654890127584)) (node (node (lf 8043618171440365453450) (lf 9371900838335818137628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 999877188910628878) (lf 8120639529) (lf 8120639529)) (lf 59930162274341) (lf 3359063)) (node (node (lf 106113677893785) (lf 1135033558257041510) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 999889283538534436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 62129856897071) (lf 13087653934))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 135805658841158) (lf 59926672416781) (lf 59926672416781)) (lf 1925339) (lf 1693419988264583224)) (node (node (lf 954862087250788484) (lf 8412426952121298173980) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 417827) (lf 96766418878476) (lf 417827) (lf 417827)) (lf 123159531028632) (lf 3244301)) (node (node (lf 10537361549) (lf 1035913684256079900) (lf 10537361549) (lf 10537361549)) (node (lf 1126004373065261234) (lf 10335338522) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13208400242012121219110) (lf 3359079)) (node (node (lf 55528894341157) (lf 1112479277309526028) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 129754989428796) (lf 17114341567) (lf 17114341567)) (lf 1657386792662171696) (lf 16107266160))) (node (node (node (lf 1188989885655097350) (lf 139648446742556) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1062952877763625100) (lf 639585918575034376) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 909383) (lf 8389566525)) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 16443154597) (lf 1071933684510670860) (lf 16443154597) (lf 16443154597)) (lf 53332690001951) (lf 3424553)) (node (node (lf 105014166282395) (lf 9297942731852075089960) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 90170691190816) (lf 35738221912093) (lf 35738221912093)) (lf 131956832239784) (lf 3252619)) (node (node (lf 125906229502117) (lf 84667093377050) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 999895880608301104) (lf 106115691421857) (lf 106115691421857)) (lf 16175177905) (lf 1035935127148740636))) (node (node (node (lf 17985536013) (lf 139649520484396) (lf 17985536013) (lf 17985536013)) (node (lf 1071961176731410574) (lf 8707863076682223829000) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14698586323) (lf 17114718431)) (node (node (lf 1515673) (lf 7822257242551085383708) (lf 1515673) (lf 1515673)) (node (lf 1466535) (lf 8781388847497343172622) (lf 1466535) (lf 1466535)) (lf 1843423) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 1135002771931463726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399599773) (lf 8191201133424225517600) (lf 103916399599773) (lf 103916399599773)) (lf 1639378441399468076) (lf 3383707)) (node (node (lf 11745419427) (lf 792723697793630244) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 999913472794427462) (lf 1728707) (lf 1728707)) (lf 2007219) (lf 954857688331354156)))) (node (node (node (node (lf 1335443) (lf 1135023663659057236) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 15973376110) (lf 12416524453) (lf 12416524453)) (lf 14027399365) (lf 16443547829)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 6936696424625011425292) (lf 106114751766697) (lf 106114751766697)) (lf 14430150857) (lf 138554573062336)) (node (node (lf 33537319477275) (lf 9371909845535072895004) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 8707800029585975410702) (lf 12416622745) (lf 12416622745)) (lf 15906676963) (lf 3178845)) (node (node (lf 1008894837821505688) (lf 135800021213210) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 8707800041680603316260) (lf 4362592303) (lf 4362592303)) (lf 140203773452463) (lf 13087752250))) (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 1112519963803762768) (lf 103915728511141) (lf 103915728511141)) (lf 14027432133) (lf 8389615675)) (node (node (lf 5838675991) (lf 9371657643955939688476) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 114358605185036) (lf 1466531) (lf 1466531)) (lf 14698569883) (lf 3162383)) (node (node (lf 12684894365) (lf 9372026939125384740892) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 792718201510559770) (lf 35738222026805) (lf 35738222026805)) (lf 16040911015) (lf 3195245)) (node (node (lf 10773348927599370608674) (lf 1112519959240359948) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 13959299142) (lf 12819226783) (lf 12819226783)) (lf 16175194349) (lf 16912572540))) (node (node (node (lf 110511187370119) (lf 95669054717996) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567662002214) (lf 87970057289736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 909327) (lf 16980598973)) (node (node (lf 10330428900450345598984) (lf 8855211860285916020764) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466983) (lf 84671925010446) (lf 466983) (lf 466983)) (lf 140202699579551) (lf 3211569)) (node (node (lf 105014166282383) (lf 9298113868637915480104) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 8707601881097975398432) (lf 68723570810909) (lf 68723570810909)) (lf 16040960235) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 10737836064) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575585) (lf 8781532987974186729532) (lf 12953575585) (lf 12953575585)) (lf 16174948529) (lf 1135014319085289502))) (node (node (node (lf 918820095354028164) (lf 131953475846196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941189365801) (lf 639588117598289932) (lf 26941189365801) (lf 26941189365801)) (lf 1744981) (lf 140203773386943)) (node (node (lf 1269787) (lf 837755300651417628) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 122055320911886) (lf 1368215) (lf 1368215)) (lf 15101321377) (lf 3547567)) (node (node (lf 35736342749209) (lf 9298113878533520130106) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138589) (lf 8707800039481580060704) (lf 106115557138589) (lf 106115557138589)) (lf 139104396091565) (lf 3506559)) (node (node (lf 15503515783) (lf 1112503468176310308) (lf 15503515783) (lf 15503515783)) (node (lf 178126521434181) (lf 1071978764487606342) (lf 178126521434181) (lf 178126521434181)) (lf 2056371) (lf 1080971124496269356))))) (node (node (node (node (node (lf 1106053) (lf 1080959577409585198) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 16577429564) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 8781713150650979549278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121131093)) (node (node (lf 1215997190170861574) (lf 12483231802) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695672361) (lf 5903651734897633214476) (lf 62125695672361) (lf 62125695672361)) (lf 1745107) (lf 17114734817)) (node (node (lf 1270046982634954770) (lf 8412616103305648078876) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 3825639465) (lf 8191147080333092323342) (lf 3825639465) (lf 3825639465)) (lf 6913040483) (lf 3293509)) (node (node (lf 53330676293657) (lf 8412670170690432434248) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 114360215797796) (lf 103915996946589) (lf 103915996946589)) (lf 9298240007368016167084) (lf 13087506460))) (node (node (node (lf 1122437) (lf 125357412778084) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 135802303070268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646729) (lf 974951)) (node (node (lf 14295474329) (lf 8855220865286147522584) (lf 14295474329) (lf 14295474329)) (node (lf 1080961229026328744) (lf 8781370831999322030092) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15101239497) (lf 3547567)) (node (node (lf 33537319477261) (lf 9298167905236374257692) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 6936696432321592819738) (lf 1531963) (lf 1531963)) (lf 15906676901) (lf 3318163)) (node (node (lf 11208532131) (lf 792708304630841352) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 11811733552) (lf 8523341883) (lf 8523341883)) (lf 1144045712696983726) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 116558702215196) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 1112519965682810988) (lf 130304812884133) (lf 130304812884133)) (lf 15906480269) (lf 16980598971)) (node (node (lf 14429659287) (lf 8412471988117571960860) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530148) (lf 8191201122429109239820) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 8389304349) (lf 3162395)) (node (node (lf 18144022454287) (lf 8855392005370522796062) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 8707709964190497603610) (lf 68723570860085) (lf 68723570860085)) (lf 16175128745) (lf 3285391)) (node (node (lf 125906229436579) (lf 135799216062478) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 129756331606096) (lf 35738221944865) (lf 35738221944865)) (lf 16175194289) (lf 878294296783290396))) (node (node (node (lf 900812294652502150) (lf 116559775957036) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458762415) (lf 122054918258696) (lf 131404458762415) (lf 131404458762415)) (lf 123159329734856) (lf 1139548161054703804)) (node (node (lf 10805780631) (lf 7822203199355556839452) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 720654010402734094) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1144036915530088606) (lf 3424567)) (node (node (lf 105014032031887) (lf 8486457131592242069548) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 114359947362336) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1941613) (lf 3219847)) (node (node (lf 3154452519) (lf 846764694902824992) (lf 3154452519) (lf 3154452519)) (node (lf 12953559201) (lf 8707863105269526151228) (lf 12953559201) (lf 12953559201)) (lf 958515) (lf 1080956278874701864)))) (node (node (node (node (lf 1597573) (lf 107214464286772) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 13959299123) (lf 92919941079177) (lf 92919941079177)) (lf 12027736550504451858438) (lf 8389566517)) (node (node (lf 95668115988618) (lf 138551887888456) (lf 95668115988618) (lf 95668115988618)) (node (lf 11216124826914795126824) (lf 693631313126834188) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1761367) (lf 16980517057)) (node (node (lf 6862900449933387776138) (lf 8855392004271011168284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 882783596988366862) (lf 4362543129) (lf 4362543129)) (lf 8634112179769926238370) (lf 3457353)) (node (node (lf 106113677910173) (lf 9372026969911710318676) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 8707655926492527198244) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9298240007367613317292) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 138551552344184) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 135803645329478) (lf 59926672416805) (lf 59926672416805)) (lf 1679499) (lf 2023639)) (node (node (lf 810733705035399300) (lf 7822131141761518780444) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466419) (lf 7674584201973245181964) (lf 1466419) (lf 1466419)) (lf 123159665344712) (lf 3326217)) (node (node (lf 10805813403) (lf 1026906485001322524) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957909018) (lf 8707583863400931000346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 130307497435301) (lf 3375461)) (node (node (lf 29140078370853) (lf 936823497270362120) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 12617039932) (lf 12953575611) (lf 12953575611)) (lf 62129856716849) (lf 15301959780))) (node (node (node (lf 40134925950983) (lf 131951865233436) (lf 40134925950983) (lf 40134925950983)) (node (lf 1062952877965025444) (lf 7674476113383164837896) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 909393) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 9371702679952213475356) (lf 14429708439) (lf 14429708439)) (node (lf 16443187381) (lf 936825693676290060) (lf 16443187381) (lf 16443187381)) (lf 191323345420316) (lf 3227941)) (node (node (lf 52228882915351) (lf 9372080983420424912926) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221977645) (lf 1062934181703106586) (lf 35738221977645) (lf 35738221977645)) (lf 15369576617) (lf 3359091)) (node (node (lf 99517145063557) (lf 792718200235491354) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238511067168) (lf 882802288686039088) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16175177937) (lf 954848892238331932))) (node (node (node (lf 1269899) (lf 131952938975276) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 1062924286098456584) (lf 855780697969049742) (lf 855780697969049742)) (lf 1728595) (lf 115457101795695841518534718)) (node (node (lf 1319065) (lf 783712105122873372) (lf 1319065) (lf 1319065)) (node (lf 1515671) (lf 738668408912248846) (lf 1515671) (lf 1515671)) (lf 6510223393) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 9297996778346138517550) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 8191147090228696973344) (lf 139101174472891) (lf 139101174472891)) (lf 68726792429613) (lf 3441021)) (node (node (lf 11745435815) (lf 11006271524) (lf 11745435815) (lf 11745435815)) (node (lf 12953460897) (lf 8707800059272789360708) (lf 12953460897) (lf 12953460897)) (lf 2023669) (lf 783720902490964012)))) (node (node (node (node (lf 1597575) (lf 1026927930309902400) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 16577708126) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453641) (lf 16980549845)) (node (node (lf 1237139) (lf 138552693194836) (lf 1237139) (lf 1237139)) (node (lf 106114751783085) (lf 8781343810401557757964) (lf 106114751783085) (lf 106114751783085)) (lf 14430134423) (lf 139654890127552)) (node (node (lf 8043618172539877081226) (lf 8265105201110486532124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 1062927584633339918) (lf 8120639513) (lf 8120639513)) (lf 64328208785445) (lf 3424599)) (node (node (lf 123708011454621) (lf 9372081023002843512934) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 1062939679261245476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826572574767) (lf 12080734260))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 1062963873282097232) (lf 33538124849165) (lf 33538124849165)) (lf 1794187) (lf 206716307161144)) (node (node (lf 954862087519223940) (lf 8855148809891132719132) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 417811) (lf 103363488743436) (lf 417811) (lf 417811)) (lf 14967070931) (lf 3260685)) (node (node (lf 12684861595) (lf 9298194926834138529820) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150620029082) (lf 114359544709146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13208400238163494748198) (lf 3408231)) (node (node (lf 10773132750418941878306) (lf 1112492471449255948) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819325103) (lf 13153910852) (lf 12819325103) (lf 12819325103)) (lf 1657386792661942320) (lf 16107724912))) (node (node (node (lf 1188989886728839174) (lf 94569274638376) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8707709976289488437388) (lf 7674485120582419595272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 581647) (lf 8389500989)) (node (node (lf 18143619768329) (lf 8264916049926136627228) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759972) (lf 8707863078881247084556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825498701855) (lf 3457321)) (node (node (lf 122606352326811) (lf 7822257249148155150376) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311917) (lf 6493992592248802672672) (lf 68723839311917) (lf 68723839311917)) (lf 126459139653800) (lf 3375481)) (node (node (lf 125906229436549) (lf 936833390257528858) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575613) (lf 1062946276331012144) (lf 12953575613) (lf 12953575613)) (lf 132507057660081) (lf 85771236081692))) (node (node (node (lf 147337511141389) (lf 102266258800686) (lf 147337511141389) (lf 147337511141389)) (node (lf 8781505959783715618958) (lf 8781713103371979554824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698602707) (lf 17114718399)) (node (node (lf 10805780617) (lf 8264979100320919928860) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 103363622961166) (lf 1564839) (lf 1564839)) (lf 15101321377) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 9372080992216517935150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021037) (lf 8707745996286051516448) (lf 139100906021037) (lf 139100906021037)) (lf 13429788193594314358828) (lf 3408255)) (node (node (lf 15503515811) (lf 98417297113124) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 1062963868517138502) (lf 1859779) (lf 1859779)) (lf 2056439) (lf 1008913530458210348)))) (node (node (node (node (lf 1597587) (lf 1135023667417153620) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 936845484885434416) (lf 11342749833) (lf 11342749833)) (lf 1646789) (lf 16443416757)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 7231844329804901122060) (lf 132504104607917) (lf 132504104607917)) (lf 14430150809) (lf 3162371)) (node (node (lf 2214830107) (lf 8412724189696705167388) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 8707863079980758712334) (lf 12953526441) (lf 12953526441)) (lf 15369789637) (lf 3195229)) (node (node (lf 8265006124671624773784) (lf 135800423866400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 8781587017975575740452) (lf 4362592287) (lf 4362592287)) (lf 1144046262788374758) (lf 12886040640))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 1112519964743286878) (lf 97318390243469) (lf 97318390243469)) (lf 15906513101) (lf 8523833403)) (node (node (lf 5838725143) (lf 6346436651858344083484) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 122055186694156) (lf 1466515) (lf 1466515)) (lf 16846119067) (lf 3375385)) (node (node (lf 103914654638221) (lf 1134992876326813724) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 8191147086930162090010) (lf 35738222026797) (lf 35738222026797)) (lf 1108016365720846502) (lf 3244397)) (node (node (lf 10773348927599370633253) (lf 9529876494) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114325167) (lf 14898937926) (lf 17114325167) (lf 17114325167)) (lf 132507192107217) (lf 16913031292))) (node (node (node (lf 756688309476966532) (lf 98967589650476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11142328850567594819598) (lf 8707583853505326350344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1712209) (lf 16980549869)) (node (node (lf 1261038684137005064) (lf 774704905868115996) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 466967) (lf 6493947546356924235790) (lf 466967) (lf 466967)) (lf 1144037465621479638) (lf 3309873)) (node (node (lf 122606352326799) (lf 9371900844932887904296) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570745373) (lf 96767761055776) (lf 68723570745373) (lf 68723570745373)) (lf 15906726115) (lf 3473785)) (node (node (lf 8412526037914533249156) (lf 12013797408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 936852081955356732) (lf 106115557171377) (lf 106115557171377)) (lf 16174948529) (lf 774711504212951080))) (node (node (node (lf 918828891447050372) (lf 138550545711156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 7674485122781442850828) (lf 62125695688749) (lf 62125695688749)) (lf 5704933445) (lf 9408965512754617893054)) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 129751902421006) (lf 2023591) (lf 2023591)) (lf 1843409) (lf 3178821)) (node (node (lf 53328528793625) (lf 9298194943326812946490) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 8707863089876363362336) (lf 139101174472885) (lf 139101174472885)) (lf 139104127590605) (lf 3539327)) (node (node (lf 8486285992611741450374) (lf 11811577904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 178127595176005) (lf 1071986461069115462) (lf 178127595176005) (lf 178127595176005)) (lf 9224480056518695862450) (lf 107213927415852))))))
set_option maxRecDepth 524288 in
private def p19754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c39e87670dba32e61488cad84b232b2653c4ef194d326e6558c9a996f113c5ff8573196b13bc0958cb38e8232c661f84cc995f13d42714cad8b86168a655cbaf195308cc5e04ca782561332650c06d194132960368be304f62b4c64987670dba0a441498259040202440038015008229bc1028075172e1ae439386f3025a328e1b382c104a60762650c0410115327e09380769937114458b806d17c611345fd8c9b023204945a78c9d813212ec0884c9b88a22c5c03684cd0e461c9c36f8c99852209640474c978cea2f9264acbfb192a2f825bdcb7b16e63256119857299271acc39e857300ea2b4a648c42b191f18bc31584de991b2dec59f8aa09917172c2d14c878cea138a32ec65d0cc217fa3c4c78900e931d611e82a2967f195c59f4b5f8b861a7259fc23b025a2cee2b98b07984201da544c6ad0e451f061ee83ed06051ef615f82bd00451e2661085728f0308140db47738e4e1b7a3b0c72509951bde0ac815d06051b0e27784628d5b1c9c3a14637888a020a319c0350811184e31d86250b2e19a20bec2bb02f90cce2e4846a8327140c34e417d87720cca0bdc42308cd051e03a86b500ae03fe3aa86ac8033051c1f3874f0f7a1e6c0bd80ff031e1e243dc801902f903fe3d587bd098a1e1200cc6030c460f9c3a7879b003203fc3c281950f0202ec18b86330ec21cac36180da82fb1ef421c842f00de01ac59d834706961e5c3c8824d04a607542e6858482f71d3c3cd806f032e064c3c28789069a03fc59d414d84de07ec2cf414796be00660a687bd02f600640bc868502ea051a0bdc14d0f7a1a4400cc79f003205e40bd817d00de01b421b817109be033c0b783b9073213443e0879b0f72189431f83110cd618dc0bfcc750ee505f6037817900da2c1c0bdc79f02fa05340bc806f00d61e240bd87bd073e050c1bc80a7014a0cec3cd87b90f4a1e5c1888607181a1bdc1624019829a006434187bc803300643cf4175886e01bc03684e309be12640ba414d829a19440bc8439086e10bc037806d0f56184c5448147190e1e040bf8789167e0ecc1f8816f070212643c884df0d121ed42c5856d1755321e0a38613029a1eac634849f09821e92634c43718d20ed426f414782f201bc0368171028d2a2654487848c270534328879f00321a620a6c613029a1e7a0a3c1470f112a26037806b023e04a4544414d8d261a2c643817900de01ac3c487c10f6a1ee40a68625075a18ec301866b0ee61ddc3ba876d0ed21bb464581430e9e1e143cd834d065b0acc07f832c99170cec32c856d0f220e041b587850f36047c644c2b30659321e0bc806f00da2c1a59fc06f00da0bbc175816e8c27184c0bc806f00da1e24583c4f502e12b7e3ba87728c270f0c0bc806f00d605141cf817d02f6050c19d80a5014e1e5c3d283050c260b1437b83c8828f01bc036814d167e051c583414d80de01b40a4814d15bd321600d80748e031d9c3804c8398461ac2623c07307fa006e35d86f50e1100660bc806f00360064004801100da320c0b884dd078205bc62387ab030e1e02641c78903021eaa0bec78902fa1e02375c7750dd520161cd839d10093206311863698ff0ef4137417b8f0a05ec3c44c618a3a17fa17cc2f9058909d6630827498fb03dc03042c3856218241614c7b81ee067a161c62306160b0a63cc0ef015d31de1df85a08e2b188c3038c1d0c6a31d438a42c585620b120bdc17b0f3d1c4e3b687128d4b188c36186a50ec218d263ac7750ead31c618a862318e11b5e3a686d698e71be43adc75d0eb51d3e03782bb0e9d31c6105863518df1b5c3a6875e98db15f41294c6b862a188c1588609035e0b0e31a82c305f31b843ac4175876605ba0b8c17105f205d237dc7670d951a9e35386fa8e9f0ebc19946a98d521d3c2f646f78dee1b863b686e08dcb1aa437282e68dab1d7436a47358eea1cd23a5c74d0e9517f62fe830298d310dc037806d00360064008800909c2311c0c8816e98cf104c4d44c638832318a632c2bb0c56192c2ff4c6198c22ee4631c4151779318620c8417176d0b5e15c82d6970703cc0324ab597062eac11c8ab498bf08ec5d24c5d874618f4195c2b30655293e0d8820894971dd438a427580d6292c13a8a609497293c5258413149909d611c8a6884e709cc17b827498b7069c0ff4c5985760cd42fb830298af0aec1994c558c2e199a585ca81025a2c2a60fc02d183d314e09d8c5180d600ac03e4c4f87d60f6c1814c4d80d60924223802d00fd1cfe39f87038eaa1c0a625c6db0eba1b9a624c31f0646068a623c0c30182138421b8022988b01b40464c4389f61392147c22d00ea0a3c35987670db9307e0358c1e988301d4351c6b50d461c0c1ff4c3f8e8e1c8261ec51507fd30ee0fb81f50b4130e621f8021003230de2ae843a986b03ac0574c338e0e1b4639386d0986312dc2ff4c2f897610ea367c6cf00e930b61028c2b882a30a601f8056984f088c031470b8eca1c2a612c5ad0ae116fe21f85bf08d11af63b286bc98471d943634c218e861c9c35c4c1f888201fa367c1b90d6a1d5436742e585be0b941e54c1d88e2124a60dc62d03e60c0a60cc39f03020f3a60bc62b0b3a30560fd853e9827126c06384b49823141c28c4c0f8442084c1814c0d860a0cf41e44c0b8a0e14d2604c1c10396008a318c6230c61) (ReplayFast.packedGroup 6 0x15cc39e87410ece1d1c36e8721099a13a41e3867509c610d465c4cdd802a077266dc08519b3112c5b34cd78d26237264fc44b08ae2bea64bc44b178d097e0f3845508ae0d8c1b382b3060e0e8c081809504bd312e2b9873d0ece325a08ec11d078e08c464f86b90d621acc39387650ece1b7c36386cb05220a4c08181050312079c1d180950626097e1738c4b04bd33562298bc499a7170c6654cb58cea1724215842d169e32ac2cf815b03f61f0200dc075003622661fe84c1113102165d78cb50109334603781571939333e220817a999b108c236441d8bb210f420e8464831b1b340c64ccb8cea1a52394c75b0e51332636387650dfd1c5e3ae8716998f07bc1384cc5893a1382661c2bb0669330633a84f5197f170c34a4cbd8082311265ac657178132be33a8cae995b15942b185fe990f057c5a74bfd80da023a0c5c3c703152d0e3e0869c9543077c16683028dcf04845fc845917e90486227844d17f902165d786e7010a08a4115823315422dea042c085168604825a7c4fd190d048609086e7169e32b422e8cb4997719f42714cb78be617ec3334cb584f6094c43785c9178532b658b8b3f14f932ae2e48ca98cea168a652c5c91947094c46e4c998b92325633a869a969f2fdc59f8ace810b02140958b64955b191c19a46db87ee17fa042cca9155a2d941e381210dce1b6c5e08bbd0ae6110439e87670d962be422e808517862d3c0c546db878e1b6a556caad16f62f042b987430e4e1ae403b8aba99270c841f84c8d858206fa5f2c2cd01692f863e081a294df14141994121824229bc5a1c6e7177a2b46220850502f529be5378be3158a1e2611a878894df04843738b7b14de2d0c08c8ad116f601b40af8c930ece1b745a184fb011e068412c83c305212d0e5fb8789159d29be5a186e716f629bc568c27b15a12f7e129886e95a32b4422c8cb7169b094c2e4886e95a32fec3c48ad0968704843738b7b14de01b40af84fb1926023c3b382590dba0a44595c3c3151f03bc0d14a4d8c960cd2090c06d0dce09ec0908a4d151e2f845f18bdf088232ac2b987410e8e1c84595811901012cae22c8c8d17c92a3e52686e704f62a3c08c812b00da2de4583c441010301f4040802d049d2a3e3738a4d165604845b283c7151e0514583844116862d343b3873d0e3e32542b9845917fe32365a784cc969b110403686cb0dba062c1488259011a001c03e84ed026a2d325a1ca4d0dce04845b28a8f028a2c1c22083c716562d0c64a857308b22ffc5a78c1f83161b2c3b3871f09992d3e2748332960f0f1c5958bf517ee15cc5a7873c951f2d941e386e7149a2cac54746db85221b743b3873d0db529365d78a4d155b04ac6464a4d96f6048458383c7149a05145568c950ae62b4c03b86b3169f1d9c36584ed03152ab61e3873d0ece1b2c0c587430e4e1ae403b84ed15a129be5fb8b3b159d29365bd806d19261d9c36e8291052609640488007002a0104537820116f609ec3a087430e8e1c9c37886b900ee29341028ca3155929be2b98ca482431b9c0908b4f023229bc64c8bde94df2d3c08c81210dce29bc0b48c1f193311046284c1f96f204745a54b738116001c03e4b4f975e04843738b2b14de05140b48b65078e2dcc5a78b4b0ae6110439e87670d96062c274817a96e71b9c59586db16870f1c39d873d0e821d943b387470d8e1b2c36e86f10e42040c0c4829106ce024c06a82590582311400380b508fa133a537c6e702422cac53783c7151d2cae114822b04662a865cb8c1f17ed2a3e36d806d0e7a1d9c36e8c9894df04843738b79146711042ec84f908d50486537812116e604a4562412180da2a3c0b48a33165604845504a8f823204b45508c9d146529be5378be3158a08d459d4a6f80da2dec58383c7168605140b48a6f151e2b4c2b9873b0e7a1d043b287670e8e1b1c36586dd0de2040c0c4829105260d9c0498259058232b465d8a4c995b03541028cad155929be5bd8b07078e01b403b86b90d621acc39387650ece1d0c36f86f30d8e1b2c2b9829105260d9c0c48b4f04b20b040818093196a29bc65dc041011932d606a8205172e32b60188143015d2d0e5bd8b42994f1d1c3784b7b846608c45694b43960e0f1c55d878919492c1e5bd8b071541289637a86ba8dcf1b9c2288af88dcf289422686e702be2efa373ca25195611343738be117c62dcc0b4857316861d043a38721023e13bc26646cd8e8e1b3264bc6dd052128ce093811d151d1b9e5b28cab196a1b6a371c7670e3d1b6e2b98bc08bc317843ae86db04bd178637386e305ce17841634a2588a2113c655844d144a2c6458b8b15161219d42b9873d0e821d9c3a386dd0e42329c57384fd09c610d465682910786289e2e1869a944b113c655844d00da28cc5f08be317ca289c5128c970ae61d043a38721197a2dcc27e8cba997b11345f084ef099a046408f8c9d168532ee27184e50972022c0478049008e09b43e08a34946711345198bbe99371ce43ae87789467113c6558c9b00da13f465d808b011e01240238a330cea09b427184e5097218bc51a8a0b0f8128d631781a301f21a6418185f50ccd28ce51a8a330f8204ec0d04cbb97821e2455d4cb797fe1e2456a4c9b889a2d9464d8cb51929326e5b28cab078e326c2b98cb709ea19d427184351975326e2778c9a9977)) (q (ReplayFast.packedGroup 6 0x23c13686751996138c25c869b18aa0fc4190831901691726359875104f6094c2e481690dd3050c41d45c9803616a40c486b30ea209ec27a86750b22172466546cb844a0c0a27dc4fb0d93137c25884b918a91aee3ab863085cf0b9c37e86e88d67006c22580808cdf04940958b2c8bc3007405a45c989a201b45fe84e314b209b425d84b904a6315c0a1866711a6238c45486010c4a0eb431f866f11be17163bc85738eb618c227dc48f066a1bd424e86c9016a024c08144418df61c7a21ec55b0ab2142429f43358e8a1c342ba85110ab6155420886ca8313006c03b844b010b11545e440818b622f0203bc07717ee113c5ff40778b5a16c45fc401b8036021422b8af700360624042845508a609ec0368077023210f45148be901022b1c2208123168a054c04c808f0222043c13683348883114c0948b74887b01dc08c801b031209ec3788081023205ec199c06d097605a44de417b82f62a7408f8a8a82f704a40918b26823b08d455b407780360624042845508a601dc5f4817b088204720bdc45508a62fa45f3817b158d0a4e35582918ece1aca03bc1891466006c55b801b176a0624042801b00ee05ee2e282350e7901de22a8beb159208d403b86b90d761c9c37a87430e1215cc27c817b08aa10f45ee85d911321044236401b8312021422b845304f60ccc00d8b1f052204640408b0a852308cc229845708aa2c842f0865709d22cec1488a808037062413d82930232020414981190666006c0428457025a04946688a78883b1c843a3870485270624042845708aa006c1998293083a13ec148441d810a115c22a818900360ccc14984fb0cea172420e846d085632445a784df193212740c78cb5121e248c4e489b1098208cc59d429385262b445424293964608cc149433380360624042845508a60ccc08c86f10e750cd625f83348e770464036827b0e760204537842b0e82054c4dec1110026022a3a0c12d024a2a4a39dc505025a333c56c46f189f6057c0ce81a10e7611ac23386890de11cee27d842b09c6138434484a508d90cce0c4801b010a114c1998bcb08a6115439d8741052208cc27485e08e83114c22a873b0b8a08cc39ec27b17bd1cee60382330cae15cc3a187270d722b4403c8ad88de3129462143338312006c1998c8708561072199c189003601b40af808b008e012427d808508aa0ccc5218a470f822a3a199c1890bb208cc0c4801b00da057c0458007002613ec235846d0856138466286570ae61d043a386f106660d9c16084a501690cce0af84fb1655047627f83328037062400d84ff199d006e042845308aa006c0c4811d04f61cec56b823116991cee119808508a6115400d8189023a09ec5a643378cee09b42d1411d980e2cfc56c411385760ee419b401b8312021422a8457003613cc0894081888201ac040411384f604740898291025604b453d4113823201b40898b070dbf04ac36f4113897605a403681110226138c65d82bf14991b7e0968125150d047608c811d0dbe1cec0958aea8e7701ac220816916e51b7e095812516610476095812d154d006e0c484f303120474220833300351b2e299840e8bc3195c2f0441d89f20cca148c4410665047600d8189010a115c20e811d15062ba41188077078e1ae439386df0522096427c85c9195610b4235411d883a006c363818904f61b2c08e46dd85760cda363c231158110760c4801b09f21724235801b0312172433a84f9083a0f1c119842d1956096434a865118951076119801b0312021422b827b0d8e1074365c16902863292363cb3f14f51076119811d84f613e433a85c909c612ec0a18ca280370624042801b08ae11545198145083a29045c08b2315b629140b4811c883b0514119841d0d8e05a459f8a848d8f0f1c11981430cae15cc39d873d0e821d0c3b287670e8e1c9c36386cb0de21c8435c8367099e01dc160847d152e040c0498cdf0165107655382938cae2cea08ec11d16a5006e0c48a33010a115422b801b150a2cfc591401b8312021422a806d19421b745c08adb14ee0f1c11880770d721c9c36f86f305220a4c12c8201040a02445d18007002a012420e84f9003510765238367058228d200dc4550bb210745f9841500351b760c4808508aa195c1198ca100da15cc59d873d0e822a9c4de8a510ece1d1c1e386dd0de20a44149836704b2080410282c101222acc0038015009228d62ec842303be1564290853e8313021422581891761289e0af84fd146906260428c9f03120214229844b192e0214229844b178a021422584551792289c6594a3580da022c02380490cea28d4272862f0f8132ce042844b0ea201b4047825905221b743b3873d178e327632b8572946b01b4047826d0116011c02484fd0cea321c27284b914691ce63ae8738992f057c5e24a59823204b40928c9d1521289e1e1818909fa26be33a8a268ea308cc5e345e1996615ca0c4c085089606245d843078ea217b20c4c08508a6112c5e28085192e021466d8189193d097e0158135013202da0c4c12b197205a40a282330cae15cc39d873d0e821d943b387470d8e1b2c36e86f1078e0d9c1b1845508ae112c14882930312096465e8307135e097c52c4307860e0e8c0f382b101ae08142f04cdf81aa062265cc12b046611542258bc91972112c22a8bc919a713d43288cd29973) (ReplayFast.packedGroup 6 0x19d46454c89804a0182638c50307ce069220ec3fd083a132a078c0f118c30b2c05747bd824601ca2c7c6050c61161e2c3842d0b1d01460288c7081bb037427886458d8a1cb20fac0230f7a07d418146438c86191421d4c4b875619a2624c26d02ba2ff2621c419188130ce3048634985f18fc64446dd875e1b7260fc63b0cd13076306830f06a60b12089c10b02250f2e188863518e60f2a60ac5030961304e2e7843f08c9300e6018bb0981b0f0433f4c0b88f62a220b6c5c704d22ff4046816d02d6303c18183eb0555301e23d85609807112c5d74b3196621d1a369c6d30a312ffe0af81a294f7171c53d4beb886a1622369c6f30da52fa631a8c7307912f9e0948072825f04bc0ab87469513163c2c4864315112f9600286b497c7057c0454bdf8cea13925eec15f09c52e8e0098064970712ec0bb40cd819a012a5c0c55d0b452d0e30e8b428e0f025c18141b987fe1c1c38486d10d5e06e45bac00300ad2d4620a8b50844b03cc1124b738c8e1b725a9cc3303712d4661685150ecd2d3e0158445160d2d3625c843a969314542004b45884e019a5a1c1d505ad2cfe33a859e960f107c5834ac7822a2b1c088464d87fa10743264b33861618d2598c3b902292c8639386588d97145461240fb842a1b2a074c0fb01d20c0a38ecb2109da308c38e46fb81161bec6224b2d84d609b41814b2b82d605b418146fb877a1bea326c4ed0995147e21d81150c9a330a242c405080e147c24241c7838e008a593c0f5034e0c0a590c14902052c7e07a8be49617103c229849282cf011c0248302811f059c0474b0789161012575c0f10dcd169e00a81de8a83168c2a085a695b703d4072830295b3009c5c14ad7892a11ea564c55d00de30ba563c3b903112ade01c805495671a8c0394aad804a01f254bc447049200b40414a93845a01d24d8c02913612a3e057861f01612a2e0af8ca08ac31584544c55f0bfd2a1e32884c8950b11f41fd8c8d016502e61f98443087502ce05c800b01652a0e07c81a4950312f42ff4a7b8e8209a4046815d02b21bdc60783e905551cde61483ff07fa141c0f485350c221cdc37985188ea3054c3a84a79876e062253bc29300e528ce2ae8241146529be1168c2d052601d252cc65f0bfd00d601a852f081529462818a4d8d3a1a6c320867e87770eec325867e948f148c6304a45806614945204a438116011c1814a41883e101a51ac55d146717042c44a298aba16ec2c44a278ac2157c242c485091217fa4edc70913b3289403949c988220ffa4dec5d10a4e162211fc02d047e01ea4d8c21f00bd1d562e18b4f0cea1d5244cc67509bd1dd628184b48edb032406680228ed710d45a747678e020ffa38ec71d09951d96373805e8ebb08641564755886a167a290c1a90a411d4e28184b28ea304bc3a344e189ee13822e5c3ef0b960aaa377c6ef0efd1d36019840a8e8f026408846f587b21bd23a2c26918891d0e11a807481db038407683028a43148429d850e8e8309a45fe473d8c960eec661473b8c5e304a399c627181514de31385368a73189c29c45358c4e14d2197c2b3065d124e31484928e5718a460e46358c4618d2335c6250cd519b6312866c8cd3189433442c785620b1a37ec39b1819062615d8aac8243062422581208ddf1bf437746c58dfa1b122f6c75d0bd91c6639587188e631d34399470f8e9a1c3a183c76d060d1c9e3b6876a8de71db439846ed8eda1bb236cc7750db11a8639386f2800b1d54002469f8eca1a7a2f6c7530bd9001635080048d3f1a7c002463780d618da309c3ab0c2518ce1f98632821f01bc087411580de045208bc06f022d0246036809086730aec19c467f8c5619fa088c06f022111ee1fa847a810701ac041407b80d601ea202c3f308091c863168c148a7f18b429f450f87ee143a201c3f30805102e1f9840a88130fcc204440787e6101a0d5c2bd0355022e036808a80ff01ac03f407d80d601f224dc62f09351c7e16680ae8e031c04355470d8bb61a6a37dc261060514a628f85290bfd1bd61f486e68b93109c2e446f18472145462046e78086011418146c98162004c02f46b38e7e15c2357c6f50d5d172607b80698446019e033800700d115d632b84cc80ef12643e0401b80ee006c5d844fb89ea1a6a00dc01b089616c45f141e3843a0c0a0edc1e3001a076a046c06d009209ac04643358c2a199a047c163060501de00d8077011e335400d8077011e2ef20c4c6e708a61154601408f889611342d88bfa80ef01b40c4815f0116011c024808f0d6601dc5088a2680ef13f400d85a900ee115451d8a3d0f821a6c27e86790ce60c0c5a18c490cce17cc30a8c150aa90626359818902320ccc33741898d661bc40a2818909d22d9c1e38c1f0cae2f1a112c42700c1062635981890de205ac0b685c9066a009465e826b142201045098303044a03ec02f433580361acc0c487510b5219d4378816d02d209ec6658651177a172453284fb16a21a6c1f8832106320c7c2ba802b0d92107c5a489db13b200fc328848f092a127419a80b50dea00743578c2d1666077c30a8543195a167a27dc6f1003616a40c486750d661d440a2827b199619445de8a65007e05b42e48bc700561a6c1f8832106320c7c27d8575896a156c23e8511099e2a242ba46f1803616a40c4827b09ea01b404580070026))) (q (q (ReplayFast.packedGroup 6 0xadc15a80750d621a7c01b810106c206ec1b08005045201d435c86d1020e091c514815686c3041c2eb89fe82af27bc0ab89a2837727744428a02820f041c002822900ea0ad415b86b10d3e00dc09389cf141d049e0b4808a800b282400289be809f01e46538360800b013c00281018116054c083400582020adc15a8037000a1ad44ce4101820e275c28886d3009e040415b82b502a6022c04c803700921a7c67f86ff139216fa027c04f0da610fc4e581bb024e144455984110ba613fc2324127824e279c1b286511399049e03986b90d42049c50141bb825a04a44f3404f93ae1444080804f0a4e275c2888c8313dd013e15a82b113c6267c0948be7013204dc3c08ab30d721ad43688703080211f402781bb13a627d2027c411006e08040278ad9134d275e36986631399274e01882d1016d27362e78586934312fc54046d38da614444d089ca820f041c4e649cf889a28524e5c10113fd2686641852713dd2676080899d00e91b4e2e686d2933f041c4e74751885610d42c646d382022fac2c3865119ca1d443698a1f06ca2ec23a8c107133e0d943a889d286cb0acc1588364933f1d444e746d385660ac436989e313ce0d96118812d06c926764ff8231140522161188127194e01d2369cbe7025213bc65886b6820304046a645eb82be2ff2080c5d10201179e1d7818885c3187416b42d98dee290a157c047011506f631780cf0605058e31685548203040413d82d905c2179c2f582b30ace058c08082b705660ad45018d4300ea2184358869f006e3114132818913de161c28881bc82c706b429382190b0e0a9c132818910c2216444286d3149d0406080816302020abc4ce82a70552024410983d307c6011c4cf8ce6933b0404157826104ca27744d083e3027a03b40cd4163855e267415382a907a60f8c4cf8c0f020e058c4e5499d855e09944ee83e302b2054c1568c0f020e2672080c10102521e0401b808a820304041f282a8820304042ebc4230bad04061328145055e198c1f282ad0d2e04043158163181d27562d186850549040615b82b3025201cc3588c230202275c22589d49a9b28244df4d4b8ca2161a6a4c2d103b5121620f84849a430a2c690471d823e1c72613c425184d341627e8d049a8f181431a4cbb867632ea5c6c2351719317e11a8c5e81e3009c07849bd848226f2125c4470495346e1d08d109a1b0e9c6864b0780662c1a617c3a7185d2b5e25b8ad68d671acc1ff456386fe346a205c445081514862b185209a8b0f8c1564d43846e27ba6a0c5271a27109c2ad41bd846e06f403a4a29884a28a2678c3b104ed320e549822d037b1ae436881bc82a305440cd4c77843e019a630c21f15b101a60798068844b009c1124a0988ae28225f2c0f518c1049e1188126820f048c3de8c83056e0acc0834781856e0ad45f280728d9731dc2cf446d884a01a42ee82231a2611b231bc03119e106f615a82b103790cc6017863682af0ad41588780824f0acc1588127078e0d820aac22f0d9504ce099833102aa043a088c157097604cc088424b849601fa2ebc43f0bae11a263ec04118f934fe14980589a7b028401146db87ea1b6a199c135066529060198a40825f12ec0974d3b8a4a100a01ac44300692d4e5a983fe94f3026408b45018a0211b21bbc37714f11bbe1d3863f06561bbc3344d398132043a69bc60b0c7a15a432c4d2d8c1634b269ac06f00d605ee36f817a81bf135406f4d3383d616543994d318c0a34be18a86349a5b15bc31e834b0cb134ae18b8cc49a530c546404d278c7e0caa692c3111901342e1d38d0a8ae715cc3b7414d887201b40a682729a4702f406d4d21861a347e3048be89a3b180c31a4d1b8632346630c82d69a2f08e45c34d1595be307a689c1990559344631d866a9a1f0edc2d143cb8c060f2a686c63f0cd529de01c8a7700ad342e31f84d70cd50d9603c8365194f329c35b4d098daa0822683c7ad0f56008a682c67902c2138a681c32306053406030855100bd33fe0a98133021e2ff41988270812b025405d8102807b00ec01e4cfd826a314267dc02d048a020a67cc04904e133de219802299eb03cc0334cdd800e3372679c13f00f533c616881d897d710ac5f542e785660e9417345378a0e14da514c5cf087e11a2124c527088e09245144575825613b42ba4cef88320ff2676c26504c203b437b81a299d7022c0d1804700921f02674c4ff08d9276629385868e4b13344ec872488f7027c23d44f9887e13e42e9846499cf303c18183df05493396331858685bf0c2406d40df817e1caa06cc0df05be0362205c02f0815338e07984b499c300fc20a8054807b00f43724cdf803a003405a45e1806217840f04c33841231bc31a42c7858e1b843ac8c3299b706c45ae4cd18de61d622d3c0070b4d333e01880b5199700740ef4cc9867e21ea422c845108e0fec4264cc58c0e18d265ec86b08c2219265dc23118be2eaa65ccb911585030606280c1004532d62e1855a979b332408140cb8196008a5c6c23b04722e325c8cb91179a08dc5c74b91846208b45c84ab184562ac2043c039010d2aae11a822f04662aaa659c435085616f42c24b338c122cca655c75b0e91329621384b2994732141fe4ca1886a3266316862b0b3d325e01c8056991b00c40574707806202cc05882b90e0d019637380649917) (ReplayFast.packedGroup 6 0x281e5c2844b170d281610c85db05590fa6624808d04d208a411d82a907c60fa45038a0505b129c620c841314e226ac4d48a7a95ab17244d38a798bd6099427b815f020a2f8c0248a7895030c546194a7981da0b641f48bfe94d70f8c63a4a1f9426284453d43b797922e2c50f8a6a810f0054006806080af0edc13c403980722adc02b80d50402066c04382a294c318ac2d24a4f85720aec1c74a1f8a2a310a11ec23d1a91268e1f189a28bbf18ac34d45018bbe14024cec503133a1a72507c6f114c127d64d081168f0327d43c085db0a0a1724501c45114c927d63c085c914a5268e11e82ac8f031d546318780933b142430a855a8f031d543c0899d0de2268a4ebc457172526763c0875507de1bc4578844f15ea113428189af15e51e063aa85db07de08644eb899d0f0208a411d8451054a284450989f517611e0601c82190bb60fbc2b380751882328c35a851108fa03fc2818b5f0d361e0432082a5047a199c30c8a4293eb098c13380ed0c6e27be09e82d1149d26764eb875507de26742258503135e113458a499d8a0626bc4ce49d78eaa275c228845d1791275e3aa89c915f5274e295861903b527262278b00934711445c345098ab615642848530810f051412c8086933b2c4c3c4c45316351e062ba869a8eab176c282c50519991d0e08c81a088d710a423547238bb233a238fc5d90ab5174e16885d282a7176427f81528e3b0b5424686208d6716ac359471187fe0ff42888a0e8d4701e428886a28e0b081469f8a9286df13b4266408182be1d5200dc08100362ea2057c5030d3501661b78188803702bc00d808100b22ef45a88b868e03123c069464d80622c7a02cc0810bae299200dc01b0102268a00dc0810bae02bc02c87430d6a03fc11a8c411946144423e8a65177a00fc52182d10035167622c8b9e8aef13d424c8ca482ab13d45ef40af978e02060578413174e02bc209808102a9132e0bf8668866711cc24d415582aa1bec057415582aa02bc2098327889a2efa0aac059064e1d0c35c86ad046a0ccc28a81550aee1944057841319822f0a199c059015e104420983270e861ae4356833308c7113c5e14333846a2e1410f8cc10ca215dc2888cb4864f02bc2098bc082af170c4eb4153896a055c2ad40af945201640578a1e826b08b45cb410986320c0a057c5b1046a1d0c65182910e22118c2608788812708b45c440599392024c02c841113ea132c4ce409393ea00ac2ce89c9012602bc4f78bdb08aa2f4a057c05913ea272409a801b1751024e02c80930116011c0468c491392284c5088332812701644e4809302a62cda049c9f500560164049815f0241024e02c89f513920234380864d027601ec1278a1302ba051437b80ed05960f8405780b3034a024c23e84e907fa1bfc3828c23187e042426483270ca20e4a326c70114261932380c2bf0e011936046815d028a1bdc076813b13a60b3432680b31762024c23e8125179a0ff2380c2b901de1a7e09d80ae8c9b04ec38f459d93922f1a2cdc15f012115d62cd859d0aa9132e0128c7c872b11342258bfa866703b40eb425f889a09162258bbe83af140c5f04149859a02ca09ac24519e50416317862b09c902de38d86c501b5016634f85d7139227d45d48b6714ca2f1c05b8a65020a2f1c02c8bb1078e08cc5e281350aea04ac32b864d0e4611f435083670582097c59b4135976205240eb405994060ccc3848001007e1abc02c847d178a1c7409a8b4a867303540594105820a2d9a199ca030e02015c02a820101aa1e02082c10506662cda082ca65178e041405bc0b7170d04165328a790dfe1c143848c3f0d5e047c611801b01fa09140a082d100b233ec23e842b0996133c2748651072a0e5c19383af020a0ce40a2864b09c529e6501801a8f0305041688781149f007464640b7987a145411782050e122d4c3578b7480b30b440a0802d016602dc06a801d00b208043c04a0387fe280c1fe4a4380aa015c06a8201199d026e243809a93eb2af44e4c69f139227d2361c7110d8527264e48a2988962e9a50ac44b16c9026e04d8ad69393285450f89c908962e1250fc44b178128564e9801a941f11f46674a038a2211f450149d3805a274a504c44b14c5280e016824502820b4405b801d03c127262d889c893ff112c2278ad493eb112c55d472f98221ccc39a872e93df2f242d689c9170d279e1a982c293c70ae415e81de93bb11345ea49d3848a274a2d7c5af0f6d275e33a84fa93a7050403d421b836a0b0a107c21b041e0c0a4e7c137022927362138ad89397030c18140e381c6025c069410d819204324e4c515045e1aca26ec4dd0d3126ae20c8413135526fe1198c9c934f26b420a8a2c8d3f1a7c4d1c5d71339267e27384a309c50e5612282d102820e5209ac135005a091403d499d977a10545324885842a14f42ac4781848a18da0f1c21103c51bee20986d38832298a34fc4130832298c2ebc0410449175629e8c5a8ba7026409b8c8c8ae312ec53c44418a2a08bc2b8410d877204340b941d7825613b42ba84410315071e0eb81c68b7f08dc5c3446594f2050a1b2c42b086a162a1b0c0490df50ade1f4822105590396023816b0932025c07280d2856b1754134855d195106ee16885e103b6055e06a820100b1041e2e889d8820303240618c8c800b28244df80050452)) (q (ReplayFast.packedGroup 6 0x2be2099c5d115da00c410c8527020e0af40b181dd13a606a457d844d071e2bf2078c0850e46115c5e0403980722bdc22b8bae80d314fc2aa403981e201a401c40f181e200e411485dd026608040b5823d02a2066a11ec2010252294c03986b501fe30a457c416b810a29a4078813304021c8c0a8c12914ed04ce01c85dd01e208a4099815102d6066e0948ab300e6144435b8587187e19442118c1309e60dbc533416b81e21acc1148039087e17740948ab314ee14440d88163146a161c22e8a1d0cca116c544809b17410546094843f0bba08a455980730a221adc0b18587187e194433289c106de2a2404d8afc826703c427d808514d20214078872302522acc53b81b108ae2e5a078c13301e22d82099c755007103c601c80f1004e08a4111846d0bba109461382ad04ca0f4c1ef89df0dcd03c601c8133087e03c40b582010eaa29740a88c970a221d9a0b5c0f10bba08a46a2845716c905461148a3508ba2daa099c0f1010a04cc08c813d14be29dc55982010a2206c411e8b5c826703c42ee8085026605ac100871e826708a4042819b054602645b483e30266293c50c8213181e03b40a842a3810a048c59c416b845202146a28a5f02d629dc66d8ab28337177411480850d5d03c62ee850515c5017e5f58c0a807300e419c805f072a088c013822901e217441518119188e2acc23e85110b0e0e2c079819b01690a8e11180270252311c23e80f30d91066e00989cc81e302142288bc680bf0ce401c8395044608a4042845100be17446a28b6680bf009c5be8a37147204f407583e30546017c0cd8013008a010c1de80f106051abe6a28b6886730ce43578af68d67149c11e43398072009c114808504460ce457289c5161a270c07585d100be1bd41564339810a08a41118aff0ba2351457140579a96133201cc03900ae02143578451178e29942e8822902522acc0398c4714ee144435a847d0402161c07f82ad156e0e141bf83388d5f021409486fb15650e562288bb0871f026c0ecc65b0bfd00e601c80579762114457b403980720b4411480850432076c29383950e820b44018821903b2069c09e89a314d60f8c1c785c700ad0e5610c808515d22c7435989a280730e54388803908a22d9a01cc22907c604f41ff87090d5e1bfc35e803914051d062288b7c8e232acc5718afb0246113456e812f15f91ace2e3844f16450e5611485110e220e54359808508a21d021cac51104521acc0428b69010a0e523a0cb9d14e606c453b4723810a2bfa37dc51104521bea38fca7714d10e565e38123167204bc1ca47118a2208a404286fb95fe1ace2e88ce480cf018c57580668d470af462782ac82b30c0c0ac82ab0c6f0ed42d14085810a088c280c42719e9098e4eb8af082b3098c0ac42bd85720af40ec42658c5a1562034c42500d105661338302810b0564132808504323104288843d88461c7a132c265141d005601889e3002a011c55042a588461c8a132c08502b2054e03a86b501fe108c651847d188214440a94109857204220b5c23d05a218dc288801d07fe323438480d50d5e2ada0acc08502b217740948ab30ad6108c4464159847608a40ac843d0bba086415683e516c102160b586b3076e05ac15286a3010a2ff41db82a50d4605ac03a86b51422284c132826104321c0c28080e50605021604286b3978a114c5de4085843201d435a87031882144404282690b8e17540b18a110a022caa042c08517791a8e378816b170d0a960b582a50432345a152c16b04762ec41528d1709f708f4288812915650aa62ed8554854b0aa40b5ca09076e16ac1348bfd0896282c1db82a518861444227844b089a1bc427d82190b5609a42e385d502c605aa280c2cd01ea1c420b5cbbf09ea05ac62789ae89f72e645ca85010b8e19d42d185a5086a14f465786750b8e27dc4fc816b189e13ea2eac0490ba9172e2ed855a8a0309a45cc42a5876e08a411d85010432172c227844b17860a945d745cb84d216ae227859d88962f0a152c5c70549140622586f117090a961f282a4887b1bc40ac8b5487d3126444c43b784422bec15bc45717790aa60ac8b66844311440aec44b15f105662e487550f020adc2b3807107de176c28182ab0432056450f83ef0d361a7432082a90bd630340d0838d04a905660ae8781056e0fbc28185db0d3a194415582210426086415482290822159c1fc8413083229c44d485ab02b21d0c59d42b78b921e04132826904c2057420882b704320fbc2ed8501076e0fa42818ad514990fa62098419135226ac4f843b785e210f215bc78102ba0adc11082990822140437d8a110a06284c67642b782ba10442b383f907de176c4ce415d8b921e040ae85c707d21d1401b8269011a1d041f785cb040208842ce8147134905763aa82b702ba0eda2cec9f30ded0ade15b878104ca1a8c1dbc59d056e0eda2cec7550d6616740aec21907de176c155415982ba056437b8c1b0bde17e429885528d671acc3c08265056e1a8e1f785db0d4629424f9c5030bbd1a8e1f7821917c6057c27e8007034229e408c86a313c51ace3aa859d856e1acc3c0844f13f629e42ce46b38a2a1acc22a8bbc93e30fbc2818cec8b3b16745cd42b784520adc1f785db05510ade3c0826504c208e411483ef15ae177415682b7043227c44f982d895af0fbc1148a050472) (ReplayFast.packedGroup 6 0x256087831d06c218741708527012a17dc31587ab0cce1a5204ac31d021e0d8417080a102b2046402a831d05720a9c1d8810901de0252087c1590232015418e82b904320b5c05485ef00f6043c60743618aaa05640b782a6847f143429f415987de046402a836108560564050811482b30d842168429053e0a743d28119063a0ae40bd823f05c20b5c0b185f30aaa03140ac853e86c304641b087ef98a205ea1b0c11900aa0c7415c80a118a2043c3f7836102111eae25684d88f4b01bc03583ef02f5136626c80ab014a1e143d2885d09861eaa42ec4d9014a1e140cc8d3490b3206c42c885d10ee1fb44338349110521de4388349110d217643b834910b9216642b834910b120fe0f38a80903720e4423883d10a21fb60f387ec89b3176c26c43619a7206441b0877a8e2b15bc42945cb91aa23d41a5891289b3136430e85ef0572156c1ed8c0e89b303bc2e540bf817e136438a480790360d2c47e88e5100e230240dc8bf11a2237c403c1e702ed1fae11d8bba8fd3240c48484c11209172e18e82d70432099418e80a1014a1fa416b80a90572313c3f581d50b951fae0d382a703ba07e43c387668fd30c7416b82b9189e0f6c05080a500aa02523f3c0c50ab1025611f817b06c202523cdc58b06ca301a3bdc3b302b91d3e27287e317650f6631583b5021105be1d8862d03f604220aec09502dd043e1d983d91a7205ea04ac095021d043649888f906962362062c1f70189015618e83af00aa1e6c16b40c583fa07c202ac3af0e9e0c743f383f1014a03140c4873d1986057402a8017021a13d43bd47e5898e1314448477b8bb61a520bbc1a90c061fa202ac1770e9e0c741d78cc302ba1f9c1f880a503ca17dc39e81890ef607c42ed831d07e20ae402a827b035a02ac3f2881f0fd620bc3f6c60715011fa663786308fcb1f9440387d88fcb180c31887570ebe2b7c36b81a90fca1fa430987ec900f131c40d47fb895a156a130c3150e8905de18e83af198605743f383f10e7a062405280c5053609840bb84f50d291fbe3f789b3025626da3f7c129025a27a23f3c191032a03161d780c50e8e315a062c43101891f8e3f187e7122e136449447e789ae135448e47e3916622c426988bc8fbf012404546dd8c8e1b723cdc5f119851e5e3c4884b0982211a3c4c853112e130c44d4781817e0c5438a410d875e1dec0c88177021a012401880228ef7069c62c4767838e0b820f8c0a91a7907b60f881ec8a3f03dc5a2402f80d600ba033c42701f6019a062c42b0a3d02de05b849280c70104046806100c617740628d0280ef170c0ab8753110a01da3aac1c907a11d2619d865883db07b401147458b2e0eac31a817f0cd9140610f85008e87122c67141d98b9a076213bc1ef04ed16260368c368ac319e41de84e28a3b18245998b210eb107660ec85610cbe148c2c341d98b12162c291851d03b1142e28581aa8bf717c42fd85308e8325344a28597129d1af62c887208d3f1d2c3bd451f98ae330c04c84bf0a3d121617b82eb044d1116375871e805f00bc34f844507e62d34242469f885a1af21e8c31b1a310f360f7869e85b70f4416d83cc85f3182417c8b328e3b1c743a087e304fe1f9a3a0c28704fa201a38ec7fb0fbe0a043f746fb8a061bea37accbb0de9175610885d48a5714ac38e472381322cc238fc3a71a4d038e02180e2820f09040834711862a3472384c3d313d51bfe1e98a368a3f01bc28f42d9811a312416c46fb87da2a0a37acc5f17691b2e2138c768d93081464b46bd8aca1212209c6cb04dd0ff620983fc826b08d409a4093846a024a359cb8d17211abe1d883bd03451a7e1de81bc8ccb276c200465388fa2a1a05cca27017105060a08c508bfb16b44df45ed82fe2cca0b4c16909c5157e01882d103c1031606180c50115143e2af850e8bbb31141de808a8b7f04ec556457185720afc63c452f804e30d2282c2410432149c0ed402b85720afc015869e851f081414744fb88fa13e607b84270ee913ce2238c5288db1e6c3cb833d0f3d10fe60b8558884b104c55943ff888614942c2424b8056092a1f1c87b11020d1c44543df8832319a1e9c44b14150e561e18156871f210441f833d10850ce6293855a862702640a142bd8a5a0ade019848b083e1022156c44314890a8e2978443148108f63ad858e846f110c20f8d3a844705a42b842178132273a106c4230bba11a20d4c3150411066e1708d190b0d05ae65e886e82bb17dc2fe40f1825a048c5a340959706045202ac217041a0c0a01cc0f100aa00e422b809502a7116c5df405580720adc228803981e200e402a80750d6a1c0c1ff85110446174468941518ca617b43a485b480ab00e402a815314a5025621184f880ab00e402a8afb089a054403a86b7187e025422584ef0252113c2668cd3163102562258ae680ab00e465180750d6a1c0c1ff80ff0d621c2c611815d14ae2c4c01f8c2908fe01543c48313007e05e40978ae10246025406d86bf0e6a292c58581e908aa1cca0a8c44b162904ce22b8bf6807303c42e88229007208dc0998151006208642938beb03ba05ac61c845708ba2f0a0b5c229007203c411b813308ae11445de415181e2054421f8229007208dc099812d1566144451a845d1715054601c8237045203c409984510b7d04ce099843f15da149c5198b0108aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2ed2086c02d014a012c11f83d900be01540868ba501560c7409588f911d624cc46c827f04fa1bbc49688c70b32151c495412b85c20744095811d0a4e2ed2095c8e111aa238c46988df117e183422287571a5d0436052804b00aa043418e82e103a206b40558055009602942e5825507660e6411f83d9053e04aa130c8fd127e0d2c46f412b85420984183893f119a04ac4704307900e0c1c45488e3117e135c140836199ae235a183c34b04fa2302150c8e511e20d2c468426182960984472834b11e10a7e303860d127d09860a5826111fa0d2c49f42618c6204ac3ab88c1119e2b7c686414b91c2238c46f85c51a2104ae13e883e80bb0c54662402d809609541d98399047e0f6402a80ab063a017430c80a51a3206b454b86670d221a3c31c802d04c2052c09588af11ce2454488890f1186342c0f38315050234243bc4261925223a44858925124623143038597099634ba016c31d1a3200b4052875500f504ae02e868f0d22095402583b3047e0f64095414b915a240447e84d70cd61de43ad858f1a5223e40e888c082570c7468c80a5005a01ec3aa88510c0e20f442a82a9109e098441c405d81e602a418e80a500be017411381c900f5017615c825505f61f04054812b014a012c1d98399047e0f6402a830706c20174052827900f9017618e80ab014a0a8402e843d053e1f8c252840b0296245426089288297189425f892511ee242c459891f11d22414462858f062a0acc1fd81e70eae1b940a5814f165112fe26b8471898222ba205c9271176135c4a1429f97660a7c205893f11fe250c498844982b2163a205c7e90cae29d45dd841918010a7e252840b0cae19546008b7f09de0a7a205c93f1176233448d878112250d8634987fa860f0c745a1807a811323dc04489268257029409542d589da13ac5b642a9909620dc26b8854853f249447b892902ff18c40acc17f1a1904ae02a8255076634e2025c2550766015408c8d390096066408c812b085a1fba095c31d00960664349869102f60a7c0ac8b4302560a9e2238584853f012c0cc817b053e056608c8158853f017c14f831d1686012c34981c90ff50a7e2b3824e8097046412a83b300aa0a7c69c804b02f504ae5da812b024a2cba150c40b16860cc2025c0ab00960a6a02ec5cd0d29012e3478255076608fc08c831d1a3201ac0548c5100f610a45a18755038a2ff42ad81f100ba012a14fc3dd04a90a6e08c87e50f1109e621584e284ab0c7402f819a847f017c18e83b1033703bc1f84095811609ba02fc31d00be10bc21480a103361d9c12a805f014210a4217831d03361d9c04a80a9018a07b4154409580be136425287ab00aa02940508279034e066c214842f012a09ec05583d90e9e08fc14f82a1053606b442c429b863a0b5c0f885f3035508fe3d583d9047e08642b18694847f0f6402f842d0b460284214842f063a066c3b381f1047e155213cc19b188a017c214842f063a02840cd876704ab0a6c14c816f0aa9066e26c84a50f56017c21580a5097e02540cd804907b2137c0fc8bfd0fc6285c0e341f983220ecc0b9419b80be10b40cd83b1053607e40e38c9904f1066e0528255035a066c04a827b0156206a12ac19b063a0ae417082d70bde313c0fe82a8838f0ec40fc81088337136402f80a5063a0a8414e81590432066c20f84230891069e0c8877a80bf176c02f40898696235a02fc05f0ac613642568695094a0c7416b85ef0572313c1ed85f105c20294628809504f602ac60782a90a7a19fc63480c508661f4c3ec83070f8e16140d882550f91017e0d680a5012a09ec05582a700be0864183405f80be03bc02a80a1014a1dec0368089063a0ae40f887670386069c62785db02c5017e04484d9094a12b415382d5035a02840528c51012a09ec055831d0572086418384231806071c28681f10ece07140d3847107b21f8c2728abf0476285c5e585d100bd071e14d816f0aaa1e140e34089843206b4052809504f602ac044836119b9022607784d9094a12b405080a9014a025402a831d1686135414d81f90d460f642f180890ef5178e08287e3142d13560558095014a06b413d881a860f1f1c3e883070c0e05bc54081e90fa911c645f88d50fda2342183c7cd0f8e1fb43e842a7814a314404a84d908220154055831d095a12944928919122223f426a83d91282134c15385e30c221834497893f1686074446f88cb060e0424347862d1a1a24e449a87790b2607a439c8534860f24bc49289191282134c1d9874f09ca2afc296852715661faa153c0a5012a13642568925094a246426a83d91282134c02a88fd0156244415383b31172037c38c877d1a190a9e04a8055014a136447e84d507b2250431f84ad124a129448c84d3056602ac48884710c521f643eb80ef01420c74084862d1a1a24d43bb8779060e1c5c28380df098224bc45c893f16861d9c0e8877b01121a3c15344d5812a015405284d911fa1f643eb80ab1222129448c84ad124a03bc05081a703e201243bd88b901be135438c877d1a1a250434285f7898224fa286c7cf0fae1f143f687ca897f01bc26c8055063a0ae405080a51a7204540c883b30ef610c42158435097e12b42868c4f181e01240628767055114362ed85ef0c560b5c34a89bd0ccd0d8614b881a812b176c04a4159815201ea087c1a703b9) (ReplayFast.packedGroup 6 0x18fc07e875700ba19a43bb86ed185e047c09181e5029604240c681ef015202842d2805f01062a9a0a5c61d0bf226cc168814a831b1a4c0c641e58d161a4c01683d707ca0c7415c862d183604240fe81f680bb00b41bf85970b26079402e897502de26520f2c02d06fe0c7444f82b902de306c4aa40fd8dd62b7c0f84089829e1a2c34984a9005a0da41bf833b041607943ab86eb15be0224263899b03e22602044c98f12f618fc6178d0d011203f426881f9128d082e4cc84c71315079601684a906fe1a4c31886070c0626320a7c02d06760df41f283d70d260dfc1b4837b09521a2c12a823f127224f449d863d029e1d5c12e414f874e188c15986eb15be082c6178d0d0cd223b407e84d10b2207e413888b703ca07bc0a788c9062a1b9211fc02d06760dfc1b4837d06f612a4349868b04aa08fc46f88e111c6180c31e83a704c21d5c56f86690c26164c468816f11b5098631888de847f08fc016833b06fe0da41be837b09521a4c345825504c224fc4898943053e1aec31f83a70dd62b7c105866911e2164c0b7893684c318f42b68659053e180c488423f805a0cec1bf836906fa0dec25486930d1609543b787690ee21d6c375874b047e0984150863d0e22082c477816f05350a8601684a906fa0dfc49f805d12250a6e14387110ada24d44a085930b69098646f871111c108fe3b48adf05720c74016833b06fe0da41be837b09520f5c349868b04aa08fc466894318360e9c31f86690b2624da11fc7690dd600b419d837f06d20df41bd84a90d261a2c12a823f0ed22b7c15c831d005a0cec1bf836906fa0dec25483d70d261a2c12a8c1b04c224d44a083a70b26307a130c76f0eb60976301863084ab234c47d88ff120223d447e856d0c760a7c2b98658847f1c7c467420b87460caa0fac287062a01743ab875f0e6a1b6436b874b03ea25bc0b7897f03d2164c29c820b0b6e105c256897883eb0a1c2cb81e7075609720f8c02d06fe0cec1d3863f011230bc686866901fa13440fc8741129a05bc2c9894a838f264c4c881c70eae34a20e3c63f0dd62b7c0448c2f1a1a252407e84d103f1069e3038630831b12b42ac414b84960cc4298412b8762071c0fa408f87e60fdc214879b0a610216055829b0152102401682d101420214095837b06fa0da41bf831d057201ec0c681a70296023c11f82a103e221142b7811f152908fe5468acd023e1c5415041a7805a0df41bf884d1126131c44e418d831a069c054802d06f60df403d829b08120b44042812b06fe2a7c11f8aa301e6292420c8907130e131c4c4423f954a2a7c28a8a98834f00b41be837f09fe08fa0a5c9bb136a14544dc408f9a72085c0d3808f0862052a0c6c18d005908e655a822f155106360cc8254810b0a6c095802d06f60df41bf83c301aa09842748199054203cc05482d1081206340948b69046a08e45ab8b5914b602145ad418d90a6213442280730ade1adc0c68b76854321cc41d84c710cd021620a8084853712b4130c02d04ab0df40a6c37f047d006600c814d0e3907de01682d3014202a41bd836906fe0ae4316816f021207dc12a82610c9e1b6c062871d0031098621c8cf684ab10dc218802283e3225c44e83fb111d024e0498ab483570b440d581f0829701240a5423f85361e5a0cdc42f087216320a5c2f705fe01b40fa8c44825700b41bf837b0255017e217842903d900b618e805f005a0bdc0cd410d8f6e1e54140878e81130e94196405589ae0eb4688404b8e5213c2016c0a5009602ac01688470c0e2142016c02d0d220294025825507660f6402a810d011104762cb8c4a821b0aa415088408113012c0528850805b0294025825507660f6402a80ab063a02245a1810d005a23e445a8933121a24bc48f84d7053e05fa016c0ab0096029401686050c222442016c0ab00aa017c1ec825507320ecc025802d014a0224086823f063a2d0c08e82610d2a052c0e485cd04ad052e0558307065e052c1b088b8829702ac20588f50296244a205c5f706c318c40bf875711fe2b7c688432f922a13044a143078156102c18384d709822452183c0ab08e10a860bf885484c3242c49288f7124e24a430886310eae2b7c3098c1f12461664490854704c1052e488814b118509864598925118a052c494423d88861d3208ec8e71156239447988eb11d2184426b817f11dd043604480a50096095411f83d900aa1a4c41e831d01560e645a1810d023a24cc486892d125e184c14f85c4823b0474427414b8c7a0acc31181e7062a34bc3ab86eb15be1b94688814f065d047618e83991686043442a86130ef21d6c2c78850821b23fc4a188f1126224ec49f863f0b2e08f43344089805a02940258255076608fc1ec805f00aa0434288811d0542052c04486930b0e0984470893b0ad62eaa130c2610ade09f637a8ac284c3238c46e85970c2615a434f85b4811302ac2e586110112130447f8943081605fc49f414b80aa08fc025802d014a017c1ec810d023a0a8405585cb029609fc130869301121304429426192760d2c47d414b821a02ac02a804b005a029402f83d9047e04742e58611054209541d9839911c222a447182610296235c34988dd0c2608f611e87788297238c26b814a823b1444055811d11c2235447188d3088a1da42608d3706c1047608e812b8b9a161a08ecba5023a)) (q (ReplayFast.packedGroup 6 0x19fc2f8805a83d31edc1fb87b10aa615a429f85910b6906f601687bf0f76180c31887590e4e1d7c3a587570e6a176c3db827b0a9e15243d887b30ad234cc2da87950b220cc414a82990f261a7469684f507761e720b2c3f705c6079c0f484090f2a1ecc3e187210b22307a016c7bf0f1e09ec1fb85db0f6e1eec38887570ebe2b7c3a5802d02ca1a5c3e186130f2a0a5c3c9856d0b6a16443908330836306b40d781b10f320b843d841658f1e176c3db87bb0e221d8c35387590dc20fdc1fa868b0f420aac1548c170f3a15642aa8c65095a129c30e87830f4e30743cc402d8f7e1e3c2ed87bb0c0609ec010800f002e007c683869d0d2a0f941f5820d0f060f643d18409150206b401685430f6206cc3cc82d70c3e102a016c7bf0bb61a7434a87bb0c0609ec3c7840915020cb43ca8017188a06b410687830c560f6c1f783eb0f6e1c443af874b0eae0c5431183f3025610cc01087b30aaa16840ff8595189e286c2da802d0ace1e2c2fd81bd02ca19fa196c1ad0bb61e3c219842907ee0fcc14b8c170f26162c2aa81af065a14c2204c3f703ce07a43ca8c170f650f663dd878f04f6104402883d903ce1e52106c7bf0bb61a741f28021003e003c00b8d070f1e1edc3dd8429041a105c3d184610e221d7c3a5827b0811105e255840b89821e9a204cbb10cae16e2202c3f707e6180430586030a62209a0dec6950c560fdc1fa81bd02e212c466086730a7e17fc30d855485530c341cd8343055110061cd834307910ff627f846a80bb0ed402e43fb88421d0a1a5c34b18b90fa613585d4802b012400a43d987ee10fa1e7c7b10f460fec3d342b383d61e520cbc2b3032e1e1a159c021001e005c00f8d0680bb10cc21882fb075e017213fc30f056609fc0f387b30a8e1e3a1dec3750e790ee630e8530865f00840078615065d0eb621983ab876218da1d4c5690ff10e9603e8252874720942b7882c87330c5c6a343818c56190436d437981de02d21b2c61b0f4d0d86218899e866b07cc29f43318f66164c3e1432f8c32077a196c61d0f310cae19f833d0fe10c8e0528798864310a4007807f070201f218ec799067a1e72183c7a10f7e0d4c3cc430181da0c9217fc0f7084e322217ec2331751008e0e281d300450b9e32280d884ab0c8c12a42d58766063c1f842098516082417183ce857f191c3334169897605a2061c0c70186139a0e3c3210762071c18180c709cd0ace05d839f0dc903ce14c80f285530a2c1e4418d8b020cd2085c10b07720632150c3890ea903461ba80d0853f0654649429b863e0a741f84293873a0f22148c31906f60fc2140c311079e31cc6a34167862e02f469186bf0d8a292c3b184930bca18d2048c167012109fe31381eb0059038605d82e68033038400c42758c5a07ec18142718b3e07ec2d142658b8e19d40ab84f5191616941ed83eb086a14f41f48302847315742dd859e812708e40498ac08473024c11c42618c5e12ca12ec42b08cd09560f781c6829703bc245814a847f0f9c3318192842f15e42bf843a8417091c2af41fd86160be20fcc65b0cbe1b6a0d4c1e7050206a20ddc1eb0b321cca0cdc0c7093503f611a80fc82030a4436140f3863e07bc11340b98a5a107c3194035846a2da401a822d0a4e2d5201ac231045a08a45aa8b610cc6161c01a85cf16cd00d60cd875113c2277c0798b63017200d2079c1010d6a03fc38181f908fa0b442f080f314ba10640dd41f987fa2d92080c9e113be01cc3de8119164a1d1c2e9872305a2157c0808b2683ef17740b941f5884e155a0f8c123083907b62de8ca883cb20e4427828b1085060e0c183ca838f0ef44e5417d857200641bd82fd060203b464940d1821605f2065c0d1019506ae0608018831b0de45b9416f816202d41688142829f1944392414d818a108c674414b883e1dd2095c3d3054a284208fc0ff0a2211f452140a9815201d207ec07518423092062c5d9011d02a61498c2a81430ae415f852e811f0f4c508408990fe0cf4444402d875202ec3724019805a0df405580190299021616a8b6e81070fcc1fb84330a62173402d405f990a100202ec64f0db5016e1f984290b1614c200cc199095200b41bd836907ca1a4c345814f0112016c263805d003218b402f895112d625a44b189670e220e9c2c98d150ead017e263837b06d20dfc19d856d00be28840418365042e2742041c11f02462a6c1258b7080bf0a1c13f895f12ae254c0b786ef0b26256a00cc02d07ae04241bf837b0d261a2c1f2805d003212a4042861d057212b425180a105a2023c3f3405d829e016c2638693005a0f9425480850c3a0dec1bf831d0572074425680a9014203cc11384a309fe0bfc02f808f0f3610140f687f504ea206202dc02d07ae0f94254808506fe0c7402e881d103e020c4ae81d1015202840f68109044e17e402d81aa810700b419d837f0952053c02e836912fa1a2c0e3405d81121a2c016837b06d20dfc02e89651306261404181f512b1020e016837f06d20174409881107ca021418e81d1015202840f680fc80bb02243458693005a0f5c1f2831d00ba020c08482d1018a03f60798226818b12b4132408385fe00b41bf883110660dec4b6831d0152028406281ed0256265c4b085a512ee16541438bac80bb02240a7868b0d2600b41eb8199010a0dec1be833b074e) (ReplayFast.packedGroup 6 0x20c5c7413980b604663c7879903661ec2041c1f30f7d018e26b878a80c31e3c3db828b0f41016e0a087bf0232016c03081190f7e05040be4061839a07ca02dc05b0232159c3df8141005a018412b817c80c3016c08c8567005a10a4007824f00fd016e08c85670f7e05041fb83f300b617d429881f280b7016c04180f3005a0ec40a0800f002e018c2a7825500c1018e3df814103e6046202dc1190ace020c0f78141005a0fdc1f98697182e016c17485f5044e14c4213855280b7018c17781bd00b60e4404181410d2e0efc34e81190ace07bc016801704de022c26d8138837b05043df81190ace00b4109817d82fa1eda031c08303de00b4031822682fb15b43c9405b828204640be805a83430fdc1f983b880b710cc1fb81ff03a2187402d417d8636020c0f7802d002e072411282268233020c0a0817d086610a408c85850d2e0efc19a8323005a331c33883f5011e291a08cc17d037a020c0f78141005a10a4007801703420cb417782eb06361a5c34e809509b604e403f8119072d04e6016821304a20e4c09c813f02e5046608c81410f7e05f4196831b064600b43d083f30f6e1e4c1828799051206d45eb8bd1158610945ec432d810607bc01681bd044e0c8c37f817d00c7050419a808303de00b40078697077e09bc663842700c5084e214800f06ea01f412841a1837a00b41278429001e01fc16e879282fb020c01681bd01e60ec43df8141086610a40078017034216142c5854f0f7601840be879904260cec1b5851d0c7a1e72109c3b1001e005c03082130499068618f80f30762005c0d0832105fe0fc20d0c25103410b765da86b3156232e20dec7bf035a0b740e681d10f761e4c0de8798860b1e843dd89e70f310b763df808302820fdc18282dd065a305c34b43358c561a5a196c1ad0f061e843d887b3061e182c60886f30eb2351c3dd42dd8866050421485850646020c0f7802d07e60b74678801b17a22fcc2d78bee85bb020c1d8831f060a06b43df8141005a0fdc3c187b10c160b7460b86950f761f0c31d83990a061d641f887270e910c161918433028210a42c286ff010600b418283b104a90b7630585910f6630443dd872f0de60b743ac8c8084ab07bc2198017012a331c64c8254860b0c8c21981410852161437f808303de00b400b86970c560efc182432382820ff2182c255012907ce3d885690f6d07a631f819989962cca041c141086607a42d1820d005a1efc3e187950f6e1ecc30987790e721d6c69987b10d2e1a543dd86030c6a2ccc18b87990f060ae40e8861d0332020c02e829083d305040f983b50cf21efc0f487a083e705043df81f30d160c1212dcba904b62bea182c46b0c56005c010800f003e1e543db8d070f76180c191820d060a1ecc33985950c621d5c39a8d330f620cb4230854f0f450cb61fb83f5147617fc26083648647180c3db84330b2216842a485450c621e8c3d8875f08c215a43a585b2860b180c1fb83f30cfe0eec2f8879d041a1ecc2ca86310eae1d7c39a86eb0e9634cc3d8834b0f260734298854f0ace1e8c23085b2841b0fdc19a41f38f7e05043d0830503d31e543db8283073a10cc3dd8603062208342d081f30a92151431a8cab03d108361888603077608343ce430589ea050434e42c787ae094a161c30b058d033e1fa80cf09350aae3078603101d084e214800f00fa0c8414f41eb86da1e1a0c3c021001e005c00f87a11a0e061c3c14141828207ac34487c283d705043df85c304260ebc2a68547005a18ec0f582770f661ec43ca81bb0b32326c62541eb805a07aa109c141063e15342a380c50d261a243e18213105620bc41488131046163c3ab873515be06ec6868d0b1012134c3ee83cd1041084e2a68141063e1a4c34487c30c76151c0628021001e005c00f87b30f761ec43ce8d07074e163c3ab873515be06ec33580550f2a134c3c583cd0f5107ae00b8c450bba170c6634141805a10a400785cd0426050403f81a181261e4a0a0c5c3005a005c0a08c450bba331a0a0c7a10426170c2e6854d0aa2151c0168021001e005c00f81410f7e1ecc3d187bb0f62101418886350eae1cd4139879503d60e740dd87330a6e1f0c12d840d0d0e1ea468382c30f1606041e58ae306a6068419181a2828315443d181410b9a153401682ab060a1ec2155c7a10a8e1ecc01682130b8617342a6840d0f7e1eec3d887a9080a0c4415582c30c6a12143c587570ec609dc39a86a70f2a06ec60c87c30d0e1eb2182c3f3179e14545eb42c387ea033c24d84f509b90aae31780c5001e0fd400b8d01042a0aac0cd414182821e82155c0e909460a4e33c869882831efc10985cd005a1eec202854d0aa2151c214831113ce18d43af87310f661ec43cc85070636146c1e7861f05ae05041284213842607243d087bf0f3206b44f387ba842706b42a685470f7e1ecc3dd87b10f421e4c30183110ade141c31a8cd10a3108361a18be883ff07fc40083a90ff907fe1d1856d0ad620a20dec35b058500b6016827b07ee0fcc3df85db0f6e086410987bb0c0618c43af87630e961a9c0de81e903fe159c2b685310f26187414e82950f321e843ca830506a60a4a0ffc02d04f61efc2ed82130f76180c318875f0e9606f40f485450f661e8c10c87b708660fdc2dc85b508c2164419885950f5a1e5427a8295077e))) (q (q (ReplayFast.packedGroup 6 0x174031c0190c321e6202ec7bb0032197c33086150c0200b459982c306161d640d686e104ae0b1402e87f9069e205a02ec1b50f25012e007801f00962a3c016804b030e069402d801908620e043d687870f86017402a8c8f13d901761fb83f50cba01742ff405b818a11ac3844059805a1e82025c04b005a00840078017003e1e843c38d07030a0164062846b0ae21c2202cc021003e003c00b8d0700b200b43d08787030a006421883f707ea19741c08c8f0f86015407789ec80b3198400c404b803210c400f8ac70095014600d8aca809703bc0bd8786805b014400c8021001e005c00f87a7005a05e402c80ab0d0a1e0c3e187bb0d1e1a4418b87b71a0e01540b387a9093a1e8c230804b1901016602c802d001e007c63c402d803201443d3861700b21e1c214800f00fa016c016837f0f320cec0fe87ba805b0fdc1fa805d00c617fc174802c80c70bc417d83f080b710a4007805900fa014400c843308620fdc01083f5002e007c34786850d220fbc1f2812b0f4e341c3e187870f6e185c02a805d0bfe18b464c8c8f00b50176218801f0c8e04540bd405980b2006434887ac80b3017402c8063015a02543dd87830f321e743c98317068a0be204ac019070a179a02ec05100b90166028805900bb029c3d3405980321a3c05d805100b20a5c3d387830f6e01543dd8795015a0c5c3a286090f31016600c838500ba025406380bb07ee0fd406183f105220bc417481f904ae0cbc2ff864700b1031e1c2829d0536030e17d82f303f20b1a05dc0190d0a1f0a04ac019070a10a467e8063015a1a1436e80838f8601663cc80550f3a056402c406380a21e9a02ec18f032a05e402887a70f061e2c05680bb0f320c2406d86c50ec6016659987ba80a3014400c8021001e005c00f868f0d0a1a443db87c31a0e1eec18a860700aa1d140bf87950f3a0ec402c405b866228fa02ac09500c5014623e80190042003c00b801f0f1e0c7c0288685041a01543db83310d2211ac68387bb0c0e18c43ab875f0e6a2b7c3a5805b0f6218542a780190042007c00780170d22341c342833107ee0fcc1fa87a308c228f451d85b717e212bc25a865d03f217fc13d819b06c2031c00d86470766064416a815c80b708343d980190d0a1f0c00b81bb0e661e541718299076209dc336809501150156347801880a30064347878f063e11f400c8433086210a41f98021001e0fd400b801f0f6e0eb4028859f0a8a152423483cf0f461a4468384611456306c25784b501861cea028c685003100b617983f0803301443df805d0042003c00b801f0f7600b43d080190f0e01542628d0680ab0d6434387c30742131c0c187a709521e0a00cc05b0f1e017402887bf005a1e843dd80190f5a1a1c3e18603062a18d43ab8adf0c760e8433484591a35006602d878f003201743df802d0f420a143c984e90d3201541de84e90f421eec3ce839b09820f2c3d380a7030d015619d83430e7a1e72016c7bb0f7e180c02d878f062a18d43ab8adf00a200b4010800f002e007c34486930f86341c02a878b012a34343ce80830f26033c1af833b06b61e1c16a83190f31033e63584c1098a1e643d380ad0f0d020e214800f06d603441d2405d8b9a014200cc7bf00b61e3c0288021001e005c00f85cd0f760c5464087570ec62b7c353816502ee017468380830d121f0c02a878b00321e74686809589a2134c06787a880331efc0168019174a13140f54019835a016c01683f30676006408c81410bf6044a00cc3b3001e007c18c82d707e20b5430f80190161020e010801f001e005c68381ad00b61e3c3dd83150f7e00b43d0869918321e2c200879d012a0c1c1ab80830f2502560d68ba505b606143c3821306e61e4c0d78798810710a4007864b06e2044c03e825680bb06b43df8051005a1a4c34387a10f860e841e4833b06ae093c3c9405180b60fdc1fa8051012a01743c787bf0f6e1e8418686970d3a1eec27a8c810ebe1d8c3a586a705521e7463283bb0c3a164404185b480d307540d0405d885210cc028805d06f6162c1b4801f08620df408a8321012a00b41f387bf02fa1e1c5b88ac302362d0202ec10d00a20c6415c805b005a0fdc1f882f700ba0eb430e8068821b014418c8131021a02540168429001e01fc3df817d04fa1e4a086c05b00a2043418c8131012a00b409c82570f1e1efc3ca81ad03ce05dc3dd41398852314a086c051063200b41d8810d07e104c621984290b0a2d0c2c5410d812a014402d83f70f1e1efc28186950f76102460b81770aaa06b4170409580b61e3c3df805100b6018418c802d086610a43db810d050e0ec43c9829106f62d0c2c281f3012a2ed43ce834d0f0e065c056840a812b10a40078c5704a604c403e40518f761e640fe805100b61e3c3db82870f26018408683b10f321efc0168433002e0cec0a083470f3a1cf4068808b012a09c4139405180b600b409c81bd035a1e3c3df87b70f761e6415581af00a21e0c0e6833b02820c1c1a3829f075e1e720e6c7bb03fa1e62028c05b0f1e1efc388875715be05943af874b0f261e6402887a30a8607f43cc87bf005a0fdc1fa833b068e1e7412785670a4616d46328330837b016c3c787bf0f761e64599875715be05940bb41b38c120b0a0a0c7bf0f320d743c3413980b6008400781df086610a42c2802d0272) (ReplayFast.packedGroup 6 0xc4c08a417584562e1a0b5c2d1027a32320b3c21f0052109c07b89b100ca01141f082c906010036123800c82cb32cc32f80aa80ef109c07b84f900ee0ccc3a9405d93de0172005c00b199500362de8ce480131494221841f080e003400482370912157406880ab07fd05760958a7882ab0f540aa41318aba16ec64c813082ab2cb4048413180d2321a040c15f02ae02040aa813107da0f7424c82748047109c03484f502ae19d403b8175004504c62e1813082b315740f640238b76157427a8ca90ac2008a0a4c76b195101de07b80768283110c29283ff0ca6100a09cc25702d504c665784351951047633e85a282371dd40eb875302c20cca08cc0ed19d504560a48706822702ac29d8b3e821b091c6a4410b8b76087c6a040e98972159405340e38932038a06fc26900fd036e6508c8e819f002c5d140ab8156033a068c53b0a1d033e64c8c31014d032e328836e804716ec213888501d23304034857701960062007c00f0045032e0078216818f003c3b640c3801e06aa060c00f019502fe00780c08177003c2c440ad801e2b22055c00f0c85029e007843a812b003c6044093848e2762041c17b0dd101fe3168a6080fb2cac048406180c2041a031c09b00c501a625b867500c614ec11c40639982196c52c40618b76157413482410432275202ec5270415016e1c48d1880b309340ec40558706094a025c4eb176100d61e989fa805b19bc5d84021861a02fa00fc3df134d006607d855a802f2d2439f8440801f003c016801908660fdc1fa868d0d06016400b85330b3e1eec18880210572186400f87b70f860cc41d0803507920cec02581f90bfe18e432386690f3a1de419f875b0f26351c034404b85e2288c68c8219140a07542aa40358df21d6c02c8d250f75007e01080590032003c346802d003d008600780190d061f0c3dd80170a66016400780190d061a341d0802100ba018c31f87b70f320cc40cc40218f7600843cc85ed00b20e843dd8311002e14cc00780190d061a343db83310f3a19a45998d1f0bd21d5c1a787350f2614d41bb82b2804301641d087bb0f320c4419e8d1e802f1eec00b8019001e1a343db40178f6618b400b802100b2003c00c868307ee0fd43e187990f1e0e845998d210ebe0d3c18e86d70f260aec32383770bfe1e5430a81190351008600b80210c5a016400780190d061a3421983f707ea08342a285a30256197401a87990f621e4c1a7821a806b016400c8377052a0c745d2402180b2003c00c86830d1a00b4030805d041a018c3e187990b220e6c0f4401f80c20a8402e4017801e006434180590c5a18641fb83f5057217fc32380bb0c72005c3ab8adf0f86047433486bd0f29005e6928058801f00640078429006a01fc03e838d005a10c401083f5002e007c3d08d07009615f43dd86810c4601543cc808305622ccc323810b06ee1d5c62a878b09c61e5452587a701be09fc3d48783094a1cea02ac03500960064214800f00fa01fc34087c3005a1e841c687bb0afa008400f80171a0e186405280ad0cce1e0c3d38639012a34aa025c021003e003c00b8d07005a006423585df00961e6415c861907021a6a025c02d0f421edc0258019001e10a403f807d071a018c19e8055176100d602d803480d301a43d8405b8042007c00780171a0e00b413d801900961e6415c861907021c32025c02d0f421eec188801916661d8c3538c190dfa1e2c3ce810b0f0e06141a882da806b00b43d0802d0126177c235804b0032016c1c68035174a2ec43db80558b622ed41e981f8806b012c02d8093006a05e402a806300320e343ce8647021606343c587b1073e0a043dd406380321e743db837705061e5202ac02d0126177c00c833d00c601540fc82b90f31015604980190096016c1c686670c821edc00c804b00b60e3412b81ad067a00d40bc8021001e005c00f8d070f8601543cc8d0d014a0a843bc877f0f061e3c36a86a7061e082202dc02d0126177c00c83f707ea0174095865d03f2029c30c82bf00b5029e049803502f2012c02e83f5005a177c00c83f7025619745d2832b03f20084007869b070218540f080a701861fe4055839f0501030e1a782dd101a15ac40540ab8fe6042c3ed40a7901e0d3c3ff4093806a012c00c868100b2024c055802d003210c41fa80830216068c27180a703361eec3e1878b0f4e033c3d440838042003c00b801f0106341a055c02d00320e2c05283d10346074408580aa81770e841cd8814815700840078017003e341c3dd87c30f3a015422487b0812702ac02c8019006a012c010800f01760e2c05280ad012607742a587748127006430c8681018a0fdc1fa82d701860bc40fc85ff012618e43ff87e110061fdc3fc80951a6102ee0258035015602ec06340cf862202fa063c035001e007c1bc40bb805a029c09e83250175030e1fb83f30af614c205dc7bb0f261e643c781b1036502ae00c804b071a31b204ac3a10eae2b7c02a866a806b00d43dd405d8f260a243db405b974a1e4c19f879c806b006404a805b006a0fdc1fa89e10cb900d604a805b003200d43c9805d012a016c0168019070231b434d4035806a279454d8ba503f208ec5b84035806a26cc54e81f904662da204ac04b005a061c05380a50f5a1e8400c831103021e9c3cc8cc50f16181c3ac810b0dc21e7419e82c480bb)) (q (ReplayFast.packedGroup 6 0x2001c0010216000a011c06917ea116c58940218dce3182001c157017a000412480b7000e148429385bb0166033c011865f0cb600e404480210422033403186770d06078c00181c90382072c23680bf013e031c0d1806e80072fac00180570f22070c0e780a5018e068c23240638b7602dc0008211019a02f412480070a4202cc03181c908da027c057806e80c7000410880bd049202dc29385bb015e018a066c2fb04de01fa04fc5ff013e025406689f480df1b7c0a1838e80c72fac02b8b8118fe1192010c007017a000412480b700720224011865b0cbe033c29085270b7602cc2ae81630ab615542ff853d01a6160c01086770d0615d4070806300de268405340638dbe050c0f2884b00c62f4a070c17901da00f405387af0f3e05fc3dc88050501008634d80af094e128401089a108f5008636f81710286210c4288855108e212441b80211071034e42b886310de0a2c068c9dd17a500e6011865b017a16ec2ae80088047001c0008249016e02f406785210a4e16ec059855d13b216142158c990d2e1a74338873d004607242ad84a70942140c01c852b08f617fa01cc1430071033e5d88451161102f60008527001902de00082410b761d72025c04b176502ce1e98a2c815b1cac070871a8153057c27040a3942a2de2032c3dd07da03dc032408b892e034a044cbaf174e08c455d40858182126a039c3ab0059018e277808480af015c031835506922202031c8610682218a02bc84110760cfc421403982f621040f2884310a60d0c5d240038072000a01ec47708ea12c201dc48d016500e601c8345199100e643c834f110100b6138826f0b45008e1f1808906860d4c43c401f976204b4016401d8b82099c33b8b808003028c00083d3003a111c2ae806b014e12dc07485bb1932291c153865f02250076003832680131cf46878cc2800b16f434a40018002028a001c85f10c20cf443140018002001c5c24001815200241e98023000e007401c8063000a1064226800109de285400f8205152608b46208705028e1ae465185170a26000c01d86d10d4211fc26184c1036e0c2416f86bf0d821b84162803d026228c201ec03d0d520f141948362803f04c45ea4001800e008c0548009003a00e40318419089a007c1028a93045a051c35c86b1006e00043b98c2300ae01cc50a81290116049c0a28103166901ce2cd8259072a0a3202bc007177d007e2dd800717aa007c50a812919a61c9200fc4190aba32641e9812f167a1ef409181f10d6e2acc23e8c3f00ae007c126406380460024054801d07a6001c226806309de2854156813117d9018e0118039000e15742dd8063040a2a4c35b8c3f00e610440a08bed004605640ab84f501e6216a039ca930d6e30fc11682050b7615740a380030d9e14445db83ff0ca2132423e823c80c716ec2ae8bcf17aa110c03180ad00e500e60038a62803b159c1e980070aba164413d85c10072113405e80050832007450a84ef17ce04a405b86b7144a1d845598c3f090211fc28984cd00ae090c15a8a3102a22eca05ec55d0b820f4c003801d142a13bc0948063056a2fb2031c14f07fd00e6003844d056a29b2004c0070072033c54986b50e0603fc35c86d1045a0f4c0118007017a08140048419037233bc364844d028e1c14288847d138e2c5400180d5036e0b0466f80d100c5002600383d3089a114458780091629033e2288a7c817b114452a40398046001c01c8aba801316ec0044039800e02f401c80cb88a22c0a01cc039000e1b4a05ec007055a2eda05bc10117cd02c60fb808a8047175c051800715f2001c1e985bb0aba008c0a940a9800e2aea02bc51100ad028e0038bbc80fb02c45428201019d01ce0918b3c80d311342288b1480bb03dc638400f82b6038a003c007001e112c22b82b515f5007664c8a7a800f00741248006805b0494548401d88962ea42ae8007088e007403580a70b76157464c844b142201a200ec2ad000e111c2798cfd003a001c225824b176216ec2ae802d178a112c0ba8b871772112c66c8a65040a105461681b90d56144437180cb054d007e07280ef027a057c27b80b3033e0b2c0aa401d8896003c5088182801f112c66a4007830206342258ba9193e0644156844b000e2ee42258a110896299407781790b761574225800f0b4214cc00e8231176201745c3401d882a00fc03a8ca301521ac435a847f040e0072007c415007e16ec2ae8c990896159c2c8826b04da2e1c293800f176204b41188073188e2acc05486b10d6a11f4240820104061c2c07f81151486005439780a3059a103c18186f70e01007638580ff081e338422980bd016d003e123816b003a157a003c2ad030a06442258007057200d44d6801f0e1200fc08f4007811a16ec2ae8c990322112c0078bfd188a16845c083c10026001c023853b060603d403e817314ca06541188bb1026e2f920cac415089602a462082010a22114c00a8b9a801f0234036844b04da2e1c5328b67007e105408f82cd05a20c0c1f88bb1008e025c11883c7001e218a03ec049000e004c04d867d0cf601f42ff848d059e02d20c8c2ad08962ee42258a6f14c906362eb8c9e830f112c5d4418588962ee20c1c5bb0aba008e64c80228303112c55e411f82522f9c6238ab3023e1ad20bfc78d0f6a0a2c3cf417d882616820bbc031016a) (q (ReplayFast.packedGroup 6 0x3e00e844b07a6003c5db400b84be007c00584511391002e12f800b057a002c20f8011003208d403a86b501fe112c2d8844f003e2e64147820504b2311427a803700a6035424584b4803f01c4008827b003208d42d885670b8619d40ab84f5197e01544374019889600645e0400b80160076228801108be09ec02380198896117c0008462802f107c2948402802328a4227859d0442113422582690256171c03f8265177d003e506802e800b170c00240078296175c00780070896032a007c007175100360058bb8800f00740068017000d0036006800b001d0036006800f000e170c4ff400d8022007c007844b027a03ac0068451162e2bbc09a8018803f0044075800f000e05e4026844b003e147c280854d04ae21b441a887101b2181418b86a4803f2dec5da82351589003e007801d800e031417f80430a3e085421380f7004a140c130801c802f010401380eb1a01003e00780118b9a001a007c01f001e2fc42eb845d1621003e008800f08ae2b3a008c5d7000e007c27c847d0b52004400b80210a22017c332812f001a08d40784021800e109c28180f7194a18bc0628029043e01944d8804503ea169c29f800d059a32dc1498020802f00ec00b8262803f170c003401980ea1ad438186b90da2009c3788b49082211f403e400f80a229fa006c0f71362004c0064007800e00e4008802b000f03dc00884fd000e008c1e98027001e026c2138261003e196c52380190cf20f74057402380460044003844b1516032a011c011005a00c400880eb09fa04f41f3819f02c2056c2ef80a10046059c07d84270a1100c60758007007a00c45da403d802213f40758007007a112c5698231084e1b2c09c403d800e03ac018c5b10d9600f2015c4fd01d604ec0d283e70055001e00380310073111c2df4031800e012c0038011005703dc27e802500d600ac629813b192201ec01c824e803f109c0c9803101f60192003c011003e2a2c003845d08aa2c4a00fc01f0022016c0088a8b003e13dc07b84d102f2013402b833b07ce09cc5e4825b00ba16b45e3405d92e625c445384f1061e1cb406e86a705c9015e00f8011157a2ec4096805680b72f6c545845d1609015e1188a8b00ae08c4602865700f21adc61f84fb099d015e03c86b90d5a17f401dc1331639007e00884f701b6003c00f8a0100ed00b627b83fa803f004404d84f701b603dc5458675003e0f9c09e8c7b0142008c0b08cad0059007e008812f004e13dc07b84d102f2013400f8bb104a6015c01d82fd0d8d015e27b80db01ee2a2c02b86af04de0bd417681ef0ec9015e0a4818f192900ee46b88a505ce13c2011c2d300750046013802300220892002c0050005012e09f805c808f112c00d8af8807b095c555886e807303dc28186fb033a06941ee86e70eca0254064820e80631a741da86948047140c07b842709f232940438473010900160188005002a006c2298022800b2ee40028031889a0052002cbc7169e0af424582b7002a00c40028039160e10b42178033083e0fe400a825110ca219c438803d1876142a01ec1a70c0e1d7c3ac870f0e26106c241846f09220214434400590de22544508257067607f443e82cb00b60e1c00288a2807316b42298bf8806308bc11a8aae803b046c0334015848a2f12006c0eb02d5002e2258bb6800f00045e44005898e213a001c187174d00062ae8001000e149c12485bb0a4202cc001806d00c20014005800d0112005400e81890cbe02ac2c18223010500766608004802b19d4036855d09fa057c643827902c9002e136811c8013125405440058006001c05985bb0aba326400080610a42149c00483ab001a001432f865b0d2217fc00a83f119260c7c18c81db0b0600f405d40058002000c0308527001a16ec2ae80090756276400a83f105360a442d3800b067200c400e80048063129c32640158aba16ec00380b30006002464c83ed05b1002600380b3002a197c2dd855d0006326400085210cb617fc293800d066e01841f4824900121a0c018858301762b6c01e40318d06022401880a310d6218c02583c701a100c61f48031043a078c37b8047013a03b4045403199ba00762ba8c448013001c05980150cbe16ec2ae800319320004290865b0bfe0cdc12480090b0602ec23a84bd08f21a6c00e8339095a140c018401d80da078c023809480130004003800300c20924293800d011216ec2ae80150cb600242c8887110c621d4430886d0622351c1d0863f099500562dd80030aba0cdc000852713b2001c0598c990d2e01b400a81c10396078c06382ae802b15d400a8c44800700e42dd855d00ae000c00e867500e5015e00e85bb0006015c2ae868500e5018e2e6823e806300c40b740578006157400e80010b762764293858500e6001c05983ab19321a2c2178057042207040e581e302fa030405f85490965015e0008249003a001c05985bb0a4e000c4ec855d0b0a10bc114855b0822015c03180010a4e000c2dd80930aba27642aa853d049232641d58007016601a41488c9302ed01a63e080e7092e305202bc0730ab610443388c99075608a429085ff00ae018e23e8bb719462aea02bc62103a6071414880c3010a305200ec003003a000428285270b7608640b18241020e00c4087810913a6148400380b30cb61a442ff8adb090e125c25840398546) (ReplayFast.packedGroup 5 0x152802300062d3c0004003801a00e400d4001801e01040008003002e000c0008007002200d424582ad083e2c1c15b802f085610b428880fd000a0062003c007008200fc0018205055a2a4c35a80ff00a6035435c86d10ee608b4019848b056e14440df82c1016a004c04b8099003e00dc12c828d0786055c0164005800a002c27a802b0a8200c40ab4001857a003400080090036149c2b380070042010420a81ad007e04a45f38c470d721ac435a86b708fa1a8438580ff0e061b346158ce1009a0804103820301aa035c314810d199e300c16083c704620d9c02784c108a602b40c5400988aa0072000c00100360052003c009002a001a004c01b0012009a003c0030052052c0038025002f005c0064029829600ec01484f3001d00a600d80288077052c2b3801b0075002e0058042800b002c00240378162011200dc0450016006a015c08d0089007e6228044803b002c01540038016000a00ac2bd0019002e15285db003a005400f8045001604ac0b640278002048200ec4530045002e022801d08aa037c0054025854a0092004c2a500120eda00bca6f140d0026095804902be13f4082803702be13f40828049001212946754009802e0574004804b004e057c27e8105007a10ac0238c5300c6016201ec4fd096a03e400b815d0012012c0af810517ba341433980ed012207bc0fd8557001a291c00d40178012057c27e810500da107c25a8051002e12e401e8bdc80a303e420f800902be13f4082842b04f2341433980ed012214a40f781fb0aad01260af84fd020a33ac0af84fd09ca19e408280ed00922f8a025c15f09fa04142f58ceb009615841df805109c9012e27e815f020a1f7c08c402782be13f4082804b004e1f7c0a68ceb00a234140764051894a0972013c04b004e057c27e8105011e00de24f8cea804f02e40ae8027189a011a013c15d008e2a2c5f180370026012c24781ad09fa01440068027004901460af84bb02d2045c088873c804f003c2b380270d621ad438580ff0e06008c026c41508aa1cdc207404b82ba2f8c27e815f09ca19e40258cf90bd5012e0958080808f006c00640398002007e01c801e808b0a941db404180820092021c675000901062eb83b6805b00b43568c25003d00f625c8649014d00ee55c8ad1001900e622a8022804f1ef40134031838e12d2004c4b70011002e0058a3c805f002c5ce402d80162f1a015c00b17b500a60058bee804f002c59b402580162992011c00b177900860058b66803f002c5e4401d801628ba00cc00b173d004600589fc801f2af4005c00b0bae0882003c5c9000d002e504825f0b56003c225800b1575))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19754 : (runProg 6 (evenMask 217) (s19754,get4 s19754 0) p19754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  intro h2 h8 h21 h38 h39 h46 h52 h72 h74 h85 h99 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s19754 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4364,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,(R (R Z6402 u21 21) u85 85),Z989,Z989⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),Z7809,(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,Z2946⟩,⟨⟨(R Z297 u72 72),(R (R Z4838 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1208,Z6896,Z1208,Z1208⟩,(R u46 Z2134 46),(R u128 Z3292 128)⟩,⟨⟨(R Z639 u5 5),Z5137,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),(R (R Z7105 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2479 108),Z3633⟩,⟨⟨Z787,Z5703,Z787,Z787⟩,⟨Z1540,Z7486,Z1540,Z1540⟩,Z2797,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1033 116),Z6484,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 Z1859 108),(R Z2998 u124 124)⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1245,(R Z6937 u99 99),Z1245,Z1245⟩,(R u108 Z2254 108),Z3321⟩,⟨⟨Z679,Z5173,Z679,Z679⟩,⟨(R u91 Z1426 91),Z7165,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2571 116),Z3746⟩,⟨⟨(R Z827 u72 72),(R (R Z5902 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z7559,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2855 u103 103),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4756 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,Z6701,Z1134,Z1134⟩,(R u101 Z1935 101),(R u121 Z3132 121)⟩,⟨⟨(R u91 Z541 91),Z5076,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R (R Z6968 u21 21) u85 85),Z1307,Z1307⟩,(R u46 Z2341 46),Z3433⟩,⟨⟨(R u74 Z714 74),(R Z5191 u124 124),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1503,Z7340,Z1503,Z1503⟩,(R u116 Z2674 116),Z3814⟩,⟨⟨Z910,(R (R Z6118 u21 21) u85 85),Z910,Z910⟩,⟨(R u91 Z1598 91),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2889,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4801 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R (R Z6793 u21 21) u85 85),Z1180,Z1180⟩,Z2028,(R u128 Z3197 128)⟩,⟨⟨(R u74 Z592 74),Z5100,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1368 27),Z7060,(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R Z2430 u103 103),Z3564⟩,⟨⟨Z760,Z5417,Z760,Z760⟩,⟨Z1521,(R (R Z7412 u21 21) u85 85),Z1521,Z1521⟩,(R u101 Z2734 101),Z3863⟩,⟨⟨Z934,(R (R Z6300 u21 21) u85 85),Z934,Z934⟩,⟨Z1644,(R Z7700 u99 99),Z1644,Z1644⟩,(R u57 Z2914 57),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1011 u52 52),(R (R (R Z6413 u21 21) u85 85) u99 99),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1762,(R u57 Z2950 57)⟩,⟨⟨Z343,(R (R Z4847 u8 8) u72 72),Z343,Z343⟩,⟨Z1216,Z6920,Z1216,Z1216⟩,(R u108 Z2157 108),(R u128 Z3299 128)⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5155,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1397 27),(R Z7119 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2516 121),Z3641⟩,⟨⟨(R Z798 u8 8),Z5777,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,(R (R Z7498 u21 21) u85 85),Z1544,Z1544⟩,Z2802,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z6514,Z1095,Z1095⟩,(R u101 Z1890 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z499 74),Z5058,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1251 u72 72),(R (R Z6946 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2262 108),Z3341⟩,⟨⟨(R u46 Z686 46),Z5177,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1451,Z7297,Z1451,Z1451⟩,(R u116 Z2581 116),Z3760⟩,⟨⟨(R u65 Z866 65),(R Z5994 u99 99),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),(R (R Z7570 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2859,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4760 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6716,Z1140,Z1140⟩,(R Z1957 u110 110),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z550 91),Z5084,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z6990,Z1344,Z1344⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3449⟩,⟨⟨Z728,Z5283,Z728,Z728⟩,⟨Z1508,Z7354,Z1508,Z1508⟩,(R u116 Z2683 116),Z3828⟩,⟨⟨Z920,Z6158,Z920,Z920⟩,⟨(R Z1628 u64 64),(R (R Z7610 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 Z2893 128),Z4132⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4805 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1184,(R (R Z6815 u21 21) u85 85),Z1184,Z1184⟩,(R (R Z2060 u72 72) u103 103),(R Z3233 u64 64)⟩,⟨⟨(R u108 Z600 108),Z5108,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1378 91),Z7079,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2435,Z3579⟩,⟨⟨Z765,(R Z5478 u124 124),Z765,Z765⟩,⟨Z1527,(R (R Z7420 u21 21) u85 85),Z1527,Z1527⟩,Z2764,Z3873⟩,⟨⟨(R u27 Z945 27),Z6308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z7725,Z1649,Z1649⟩,(R u57 Z2923 57),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1019 116),(R (R Z6418 u21 21) u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1818,(R u57 Z2954 57)⟩,⟨⟨(R Z352 u103 103),(R (R Z4869 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1225 u8 8),Z6924,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2181,(R u128 Z3306 128)⟩,⟨⟨Z666,(R Z5162 u124 124),Z666,Z666⟩,⟨(R u27 Z1401 27),Z7129,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2541,Z3690⟩,⟨⟨Z809,(R Z5814 u124 124),Z809,Z809⟩,⟨Z1548,Z7519,Z1548,Z1548⟩,Z2806,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4730,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1109,(R Z6583 u99 99),Z1109,Z1109⟩,(R u101 Z1898 101),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z507 74),Z5065,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6956,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R u108 Z2272 108) u124 124),Z3372⟩,⟨⟨Z699,Z5181,Z699,Z699⟩,⟨Z1476,Z7305,Z1476,Z1476⟩,Z2592,Z3776⟩,⟨⟨Z896,Z6030,Z896,Z896⟩,⟨(R u91 Z1584 91),(R (R Z7580 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2875,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4765 u8 8) u72 72) u124 124),Z161,Z161⟩,⟨(R Z1144 u85 85),Z6729,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u39 (R u37 Z1962 37) 39),Z3158⟩,⟨⟨(R u91 Z558 91),Z5088,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1350 74),(R Z7004 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2382,Z3495⟩,⟨⟨Z751,Z5318,Z751,Z751⟩,⟨Z1512,Z7374,Z1512,Z1512⟩,(R u116 Z2692 116),Z3835⟩,⟨⟨Z924,Z6248,Z924,Z924⟩,⟨(R Z1632 u64 64),Z7649,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u116 Z2898 116),Z4156⟩⟩,⟨⟨⟨Z247,(R (R (R Z4810 u8 8) u72 72) u124 124),Z247,Z247⟩,⟨(R Z1196 u85 85),(R Z6854 u99 99),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u57 Z2067 57),(R u128 Z3239 128)⟩,⟨⟨(R u74 Z605 74),Z5113,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1382 91),Z7087,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2460 u44 44) u64 64),Z3602⟩,⟨⟨Z772,Z5538,Z772,Z772⟩,⟨Z1531,Z7431,Z1531,Z1531⟩,(R (R Z2776 u38 38) u53 53),Z3877⟩,⟨⟨(R u91 Z970 91),(R (R Z6350 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1653,Z7746,Z1653,Z1653⟩,(R u121 Z2931 121),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4554,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1028 116),(R (R Z6440 u21 21) u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1831,(R u121 Z2979 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4885 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1232,Z6932,Z1232,Z1232⟩,(R u108 Z2203 108),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z671,(R Z5169 u124 124),Z671,Z671⟩,⟨(R u91 Z1421 91),(R Z7143 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2563 u52 52),Z3722⟩,⟨⟨Z822,(R Z5869 u124 124),Z822,Z822⟩,⟨Z1553,(R Z7537 u99 99),Z1553,Z1553⟩,Z2824,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4752 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z6620,Z1114,Z1114⟩,(R u101 Z1903 101),Z3105⟩,⟨⟨(R u74 Z511 74),(R Z5070 u124 124),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6961 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2316 101),Z3378⟩,⟨⟨Z705,(R Z5187 u124 124),Z705,Z705⟩,⟨(R Z1499 u85 85),(R (R Z7329 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2619 u52 52),Z3787⟩,⟨⟨(R Z906 u2 2),Z6064,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1591 91),(R (R Z7589 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2885 u52 52) u64 64),(R (R (R Z4038 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z4787 u8 8) u72 72),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1148,Z6771,Z1148,Z1148⟩,(R u39 (R u37 Z1972 37) 39),(R Z3180 u64 64)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z5096,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1362 27),Z7029,(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2401,Z3536⟩,⟨⟨Z755,Z5361,Z755,Z755⟩,⟨Z1516,Z7401,Z1516,Z1516⟩,(R (R u116 Z2698 116) u124 124),Z3859⟩,⟨⟨Z930,Z6262,Z930,Z930⟩,⟨Z1640,Z7664,Z1640,Z1640⟩,(R u128 (R u116 Z2902 116) 128),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R Z4826 u8 8) u72 72),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R Z1200 u85 85),Z6885,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u121 Z2109 121),(R u128 Z3247 128)⟩,⟨⟨(R u108 Z610 108),Z5132,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1388 91),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u128 Z2469 128),Z3616⟩,⟨⟨Z777,Z5670,Z777,Z777⟩,⟨Z1536,(R Z7453 u99 99),Z1536,Z1536⟩,Z2784,Z3883⟩,⟨⟨(R u91 Z979 91),(R Z6368 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,(R Z7774 u99 99),Z1712,Z1712⟩,(R u121 Z2936 121),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4368,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z995,(R (R Z6405 u21 21) u85 85),Z995,Z995⟩,⟨Z1759,Z7810,Z1759,Z1759⟩,(R u57 Z2947 57)⟩,⟨⟨Z298,(R (R Z4840 u8 8) u72 72),Z298,Z298⟩,⟨Z1210,Z6898,Z1210,Z1210⟩,(R (R Z2141 u10 10) u44 44),(R u128 Z3293 128)⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5148,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R Z7109 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3635⟩,⟨⟨Z789,(R Z5705 u124 124),Z789,Z789⟩,⟨Z1541,(R (R Z7489 u21 21) u85 85),Z1541,Z1541⟩,Z2799,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1034 116),Z6488,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u116 (R u108 Z1861 108) 116),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z491 74),(R (R Z4899 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1248 u72 72),Z6938,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u108 Z2256 108),Z3322⟩,⟨⟨(R u46 Z680 46),Z5174,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1428 91),Z7170,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2578 116),Z3747⟩,⟨⟨(R Z828 u72 72),(R (R Z5977 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1564 27),Z7564,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2856 u103 103),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4757 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,Z6702,Z1136,Z1136⟩,(R u101 Z1937 101),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z544 91),Z5079,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z6979,Z1329,Z1329⟩,(R u46 Z2342 46),Z3437⟩,⟨⟨(R Z721 u110 110),Z5192,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1504,(R Z7344 u99 99),Z1504,Z1504⟩,(R u116 Z2676 116),Z3816⟩,⟨⟨Z911,Z6126,Z911,Z911⟩,⟨Z1606,(R (R (R Z7603 u21 21) u85 85) u99 99),Z1606,Z1606⟩,(R u128 (R u116 Z2890 116) 128),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4802 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R (R (R Z6809 u21 21) u85 85) u99 99),Z1181,Z1181⟩,(R (R Z2037 u8 8) u38 38),(R u128 Z3199 128)⟩,⟨⟨(R u74 Z593 74),Z5101,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1371 27),(R (R Z7069 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2432 u103 103),Z3566⟩,⟨⟨Z761,Z5445,Z761,Z761⟩,⟨Z1524,(R (R Z7413 u21 21) u85 85),Z1524,Z1524⟩,(R u101 Z2738 101),Z3864⟩,⟨⟨Z935,Z6301,Z935,Z935⟩,⟨Z1646,(R Z7702 u99 99),Z1646,Z1646⟩,(R u57 Z2916 57),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1763,(R u57 Z2951 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4857 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1219,Z6921,Z1219,Z1219⟩,(R u108 (R u74 Z2158 74) 108),(R u128 Z3300 128)⟩,⟨⟨Z647,Z5158,Z647,Z647⟩,⟨(R u27 Z1398 27),Z7123,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2523 121),Z3642⟩,⟨⟨(R Z801 u8 8),(R Z5811 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,(R (R Z7499 u21 21) u85 85),Z1545,Z1545⟩,Z2803,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4704,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1106,Z6538,Z1106,Z1106⟩,(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z501 74),Z5059,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1252 u72 72),Z6948,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2264 108),Z3352⟩,⟨⟨(R u46 Z687 46),Z5178,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R Z1469 u21 21),(R Z7298 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u116 Z2582 116),Z3763⟩,⟨⟨(R Z878 u85 85),(R Z5996 u99 99),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1571 27),(R (R Z7575 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2862,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4761 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1141,Z6721,Z1141,Z1141⟩,(R u39 (R u37 Z1959 37) 39),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z554 91),(R Z5085 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1345 74),Z6993,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3470⟩,⟨⟨Z731,Z5305,Z731,Z731⟩,⟨Z1509,(R Z7362 u99 99),Z1509,Z1509⟩,(R u116 Z2685 116),Z3829⟩,⟨⟨Z921,Z6233,Z921,Z921⟩,⟨(R Z1629 u64 64),(R (R Z7624 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u128 Z2894 128),Z4134⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4806 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,(R (R Z6816 u21 21) u85 85),Z1193,Z1193⟩,(R (R Z2061 u72 72) u103 103),(R Z3234 u64 64)⟩,⟨⟨(R u74 Z602 74),Z5109,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1379 91),Z7080,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u46 Z2437 46),Z3589⟩,⟨⟨Z768,Z5480,Z768,Z768⟩,⟨Z1528,(R (R Z7421 u21 21) u85 85),Z1528,Z1528⟩,Z2766,Z3874⟩,⟨⟨(R u27 Z954 27),Z6318,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1650 128),Z7730,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2927 57),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1022 116),(R (R Z6420 u21 21) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1819,(R u57 Z2956 57)⟩,⟨⟨Z406,(R (R Z4870 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1227 u8 8),Z6927,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2193 u44 44),(R u128 Z3310 128)⟩,⟨⟨Z668,Z5163,Z668,Z668⟩,⟨(R u27 Z1402 27),(R Z7137 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2551,Z3708⟩,⟨⟨Z813,Z5816,Z813,Z813⟩,⟨Z1549,(R Z7531 u99 99),Z1549,Z1549⟩,Z2811,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4732,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1110,(R Z6594 u99 99),Z1110,Z1110⟩,(R u101 Z1899 101),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u74 Z508 74),Z5066,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6957,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R u108 Z2274 108) u124 124),Z3373⟩,⟨⟨Z700,Z5182,Z700,Z700⟩,⟨(R Z1494 u85 85),Z7312,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2594,Z3780⟩,⟨⟨Z898,Z6044,Z898,Z898⟩,⟨(R u91 Z1585 91),(R (R Z7583 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2880 u52 52) u64 64),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R (R Z4766 u8 8) u72 72),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z6735 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u39 (R u37 Z1969 37) 39),(R u46 Z3168 46)⟩,⟨⟨Z560,Z5090,Z560,Z560⟩,⟨(R u74 Z1352 74),(R Z7006 u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2388,Z3509⟩,⟨⟨Z752,Z5331,Z752,Z752⟩,⟨Z1513,Z7395,Z1513,Z1513⟩,(R (R u116 Z2694 116) u124 124),Z3837⟩,⟨⟨Z926,Z6249,Z926,Z926⟩,⟨Z1634,(R Z7652 u99 99),Z1634,Z1634⟩,(R u128 Z2899 128),Z4168⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z4811 u8 8) u72 72),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z6860,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u121 Z2093 121),(R u128 Z3240 128)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5114,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1383 91),Z7090,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2466 108),Z3603⟩,⟨⟨Z773,Z5568,Z773,Z773⟩,⟨Z1532,(R Z7435 u99 99),Z1532,Z1532⟩,(R (R Z2777 u38 38) u53 53),Z3880⟩,⟨⟨(R u91 Z971 91),(R (R Z6352 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7766,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2932 121),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4612 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,(R (R Z6441 u21 21) u85 85),Z1029,Z1029⟩,(R (R Z1839 u44 44) u52 52),(R u121 Z2980 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4887 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1236,Z6934,Z1236,Z1236⟩,(R Z2222 u99 99),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z673,Z5170,Z673,Z673⟩,⟨(R u91 Z1422 91),Z7147,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2565 u52 52),Z3724⟩,⟨⟨(R Z824 u72 72),Z5871,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z7541,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2841,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4753 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1115,Z6622,Z1115,Z1115⟩,(R (R u101 Z1904 101) u103 103),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z518 27),Z5071,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2317 101),Z3380⟩,⟨⟨(R u74 Z708 74),Z5188,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1500,Z7332,Z1500,Z1500⟩,(R u116 Z2621 116),Z3810⟩,⟨⟨(R Z907 u2 2),Z6092,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u91 Z1592 91),(R (R Z7594 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2886 116),(R (R (R Z4040 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z4792 u8 8) u72 72),Z175,Z175⟩,⟨Z1158,Z6779,Z1158,Z1158⟩,(R u39 (R u37 Z1973 37) 39),(R u128 Z3186 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5097,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),Z7034,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2418,Z3539⟩,⟨⟨Z757,Z5385,Z757,Z757⟩,⟨Z1518,(R Z7402 u99 99),Z1518,Z1518⟩,(R (R u116 Z2699 116) u124 124),Z3860⟩,⟨⟨Z931,Z6264,Z931,Z931⟩,⟨(R u128 Z1641 128),Z7665,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u128 (R u116 Z2903 116) 128),Z4196⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4827 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1201,Z6886,Z1201,Z1201⟩,Z2112,Z3251⟩,⟨⟨(R u108 Z611 108),Z5134,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),(R (R Z7099 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2470,Z3619⟩,⟨⟨Z780,Z5676,Z780,Z780⟩,⟨Z1537,(R Z7458 u99 99),Z1537,Z1537⟩,Z2790,Z3884⟩,⟨⟨(R u91 Z980 91),Z6370,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,(R Z7788 u99 99),Z1726,Z1726⟩,(R u121 Z2939 121),Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z4374,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z1001,(R (R Z6406 u21 21) u85 85),Z1001,Z1001⟩,⟨Z1760,Z7815,Z1760,Z1760⟩,(R u57 Z2948 57)⟩,⟨⟨(R u39 Z320 39),(R (R Z4843 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1212,Z6899,Z1212,Z1212⟩,(R u108 Z2145 108),(R u128 Z3294 128)⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5150,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z7110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u128 Z2481 128),Z3637⟩,⟨⟨Z793,Z5707,Z793,Z793⟩,⟨Z1542,(R (R (R Z7492 u21 21) u85 85) u99 99),Z1542,Z1542⟩,Z2800,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1035 116),(R Z6498 u99 99),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u116 Z1863 116),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z497 74),Z4906,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1249,Z6943,Z1249,Z1249⟩,(R u108 Z2258 108),Z3337⟩,⟨⟨(R u46 Z681 46),(R Z5175 u124 124),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1446 u124 124),(R (R Z7294 u21 21) u85 85),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u116 Z2579 116),Z3749⟩,⟨⟨(R Z829 u72 72),(R (R Z5978 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),(R (R Z7567 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2857 u103 103),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4758 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z6703,Z1138,Z1138⟩,(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z546 91),Z5081,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1330 u10 10),(R Z6983 u99 99),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u46 Z2345 46),Z3439⟩,⟨⟨Z724,Z5233,Z724,Z724⟩,⟨Z1505,Z7348,Z1505,Z1505⟩,(R u116 Z2677 116),Z3817⟩,⟨⟨Z914,Z6128,Z914,Z914⟩,⟨Z1608,(R (R Z7607 u21 21) u85 85),Z1608,Z1608⟩,(R u116 Z2891 116),Z4126⟩⟩,⟨⟨⟨Z191,(R (R Z4803 u8 8) u72 72),Z191,Z191⟩,⟨Z1182,(R (R Z6810 u21 21) u85 85),Z1182,Z1182⟩,(R Z2058 u103 103),Z3202⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5103,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1372 27),Z7071,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2433 u103 103),Z3572⟩,⟨⟨Z763,Z5452,Z763,Z763⟩,⟨Z1525,(R (R (R Z7414 u21 21) u85 85) u99 99),Z1525,Z1525⟩,(R u101 Z2740 101),Z3866⟩,⟨⟨Z936,Z6304,Z936,Z936⟩,⟨(R u128 Z1647 128),(R Z7703 u99 99),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z2917 57),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R (R Z6416 u21 21) u85 85) u99 99),Z1016,Z1016⟩,Z1773,(R u57 Z2952 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4864 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1222 u8 8),Z6922,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 (R u74 Z2159 74) 108),(R u128 Z3304 128)⟩,⟨⟨Z656,Z5159,Z656,Z656⟩,⟨(R u27 Z1399 27),Z7125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2529 121),Z3651⟩,⟨⟨(R Z803 u8 8),Z5812,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1546,Z7501,Z1546,Z1546⟩,Z2804,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z6570 u99 99),Z1107,Z1107⟩,(R u101 Z1892 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z504 74),Z5061,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1253 u72 72),(R Z6950 u99 99),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2267 108),Z3353⟩,⟨⟨(R u46 Z691 46),Z5179,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1470,Z7299,Z1470,Z1470⟩,(R u116 Z2583 116),Z3764⟩,⟨⟨Z883,Z5998,Z883,Z883⟩,⟨(R u27 Z1572 27),(R (R Z7576 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2863,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4762 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1142 u85 85),(R Z6722 u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u39 (R u37 Z1960 37) 39),(R u121 Z3149 121)⟩,⟨⟨(R u91 Z555 91),Z5086,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1347 74),Z6998,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3472⟩,⟨⟨Z733,Z5308,Z733,Z733⟩,⟨Z1510,(R Z7365 u99 99),Z1510,Z1510⟩,(R u116 Z2686 116),Z3830⟩,⟨⟨Z922,(R (R Z6241 u21 21) u85 85),Z922,Z922⟩,⟨(R Z1630 u64 64),Z7640,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u128 (R u116 Z2896 116) 128),Z4136⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4807 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R Z6851 u99 99),Z1194,Z1194⟩,(R (R Z2062 u72 72) u103 103),(R Z3236 u64 64)⟩,⟨⟨(R u74 Z603 74),Z5111,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1380 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u46 Z2439 46),Z3591⟩,⟨⟨Z770,Z5508,Z770,Z770⟩,⟨Z1529,Z7426,Z1529,Z1529⟩,Z2768,Z3875⟩,⟨⟨(R u91 Z964 91),Z6332,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1651 128),(R Z7736 u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2929 57),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1025 116),(R (R Z6429 u21 21) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1822,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4872 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1228,Z6929,Z1228,Z1228⟩,(R u108 Z2197 108),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z669,Z5164,Z669,Z669⟩,⟨(R u27 Z1403 27),(R Z7140 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2560,Z3716⟩,⟨⟨Z815,(R Z5866 u124 124),Z815,Z815⟩,⟨Z1551,(R Z7534 u99 99),Z1551,Z1551⟩,Z2813,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4736 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z6596 u99 99),Z1111,Z1111⟩,(R u101 Z1901 101),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u74 Z509 74),Z5067,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6959 u21 21) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R u108 Z2275 108) u124 124),Z3375⟩,⟨⟨(R u74 Z702 74),(R Z5184 u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1495 u85 85),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2616 u52 52),Z3784⟩,⟨⟨Z901,Z6048,Z901,Z901⟩,⟨(R u91 Z1586 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2881 u52 52) u64 64),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z4767 u8 8) u72 72),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R Z1146 u85 85),(R Z6739 u99 99),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u39 (R u37 Z1970 37) 39),(R u46 Z3177 46)⟩,⟨⟨Z565,Z5093,Z565,Z565⟩,⟨(R u74 Z1353 74),(R Z7007 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2389,Z3510⟩,⟨⟨Z753,Z5338,Z753,Z753⟩,⟨Z1514,(R (R Z7398 u21 21) u85 85),Z1514,Z1514⟩,(R (R u116 Z2695 116) u124 124),Z3854⟩,⟨⟨Z927,(R Z6257 u99 99),Z927,Z927⟩,⟨Z1635,(R Z7655 u99 99),Z1635,Z1635⟩,(R u128 Z2900 128),Z4172⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R Z4812 u8 8) u72 72),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z6875,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u121 Z2096 121),(R u128 Z3245 128)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5129,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1384 91),Z7093,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u128 (R u108 Z2467 108) 128),Z3613⟩,⟨⟨Z774,(R Z5584 u124 124),Z774,Z774⟩,⟨Z1534,Z7439,Z1534,Z1534⟩,(R (R Z2778 u38 38) u53 53),Z3881⟩,⟨⟨(R u91 Z973 91),Z6353,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7771 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2934 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1030 116),(R (R Z6442 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z1855 108),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4892 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1238,Z6935,Z1238,Z1238⟩,(R u108 Z2251 108),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z674,Z5171,Z674,Z674⟩,⟨(R u91 Z1423 91),Z7149,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2568 116),Z3742⟩,⟨⟨(R Z825 u72 72),Z5890,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z7543,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2850,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4754 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z6624,Z1132,Z1132⟩,(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z522 27),Z5072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6963 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2320 101),Z3382⟩,⟨⟨(R u74 Z709 74),Z5189,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,(R Z7334 u99 99),Z1501,Z1501⟩,(R u116 Z2627 116),Z3811⟩,⟨⟨(R Z908 u2 2),Z6096,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1596 91),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u128 Z2887 128),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4799 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1170 u21 21),(R (R Z6780 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u39 (R u37 Z1974 37) 39),(R u128 Z3188 128)⟩,⟨⟨(R Z590 u44 44),Z5098,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1364 27),(R (R Z7055 u21 21) u85 85),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2427,Z3546⟩,⟨⟨Z758,Z5388,Z758,Z758⟩,⟨Z1519,Z7408,Z1519,Z1519⟩,(R u101 Z2729 101),Z3861⟩,⟨⟨Z932,(R (R Z6297 u21 21) u85 85),Z932,Z932⟩,⟨(R u128 Z1642 128),Z7695,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2904 116),Z4248⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4834 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1202,(R Z6892 u99 99),Z1202,Z1202⟩,Z2117,Z3257⟩,⟨⟨Z618,(R Z5135 u124 124),Z618,Z618⟩,⟨(R u91 Z1390 91),(R (R Z7102 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u128 Z2471 128),Z3620⟩,⟨⟨Z783,Z5678,Z783,Z783⟩,⟨Z1538,Z7465,Z1538,Z1538⟩,Z2794,Z3885⟩,⟨⟨(R u91 Z982 91),Z6372,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u38 38),(R Z7789 u99 99),(R (R (R Z1734 u2 2) u33 33) u38 38),(R (R (R Z1734 u2 2) u33 33) u38 38)⟩,(R u121 Z2941 121),Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4406,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z6408 u21 21) u85 85),Z1006,Z1006⟩,⟨Z1761,Z7846,Z1761,Z1761⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z4846 u8 8) u72 72) u124 124),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1214,Z6917,Z1214,Z1214⟩,(R u108 (R u74 Z2147 74) 108),(R u128 Z3298 128)⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5151,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z7113,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u57 Z2490 57),Z3639⟩,⟨⟨Z796,Z5755,Z796,Z796⟩,⟨Z1543,(R (R Z7493 u21 21) u85 85),Z1543,Z1543⟩,Z2801,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4684 u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1036,(R Z6500 u99 99),Z1036,Z1036⟩,(R u116 (R u108 Z1864 108) 116),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z498 74),Z4975,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1250 u72 72),Z6944,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2260 108),Z3339⟩,⟨⟨Z685,Z5176,Z685,Z685⟩,⟨Z1447,Z7296,Z1447,Z1447⟩,(R u116 Z2580 116),Z3756⟩,⟨⟨(R u65 Z859 65),Z5981,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2858 u103 103),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4759 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z6704,Z1139,Z1139⟩,(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z548 91),Z5082,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1331 u10 10),Z6987,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u46 Z2348 46),Z3441⟩,⟨⟨Z726,Z5281,Z726,Z726⟩,⟨Z1507,Z7350,Z1507,Z1507⟩,(R u116 Z2680 116),Z3823⟩,⟨⟨Z918,(R Z6136 u99 99),Z918,Z918⟩,⟨Z1620,(R (R Z7609 u21 21) u85 85),Z1620,Z1620⟩,(R u116 Z2892 116),Z4128⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4804 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1183,(R (R Z6813 u21 21) u85 85),Z1183,Z1183⟩,(R (R Z2059 u72 72) u103 103),(R Z3209 u110 110)⟩,⟨⟨(R u108 Z598 108),Z5106,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1377 27),(R Z7073 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2434 u103 103),Z3575⟩,⟨⟨Z764,Z5476,Z764,Z764⟩,⟨Z1526,(R (R Z7415 u21 21) u85 85),Z1526,Z1526⟩,Z2753,Z3868⟩,⟨⟨(R u27 Z941 27),Z6305,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1648 128),Z7724,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z2918 57),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4460 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z6417 u21 21) u85 85),Z1018,Z1018⟩,(R Z1789 u33 33),(R u57 Z2953 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4866 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R Z6923 u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2170,(R u128 Z3305 128)⟩,⟨⟨Z665,Z5161,Z665,Z665⟩,⟨(R u27 Z1400 27),(R Z7128 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2537,Z3656⟩,⟨⟨Z806,Z5813,Z806,Z806⟩,⟨Z1547,Z7509,Z1547,Z1547⟩,Z2805,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4724 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z6572 u99 99),Z1108,Z1108⟩,(R u101 Z1893 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z506 74),Z5064,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1254,Z6951,Z1254,Z1254⟩,(R (R u108 Z2270 108) u124 124),Z3359⟩,⟨⟨(R u74 Z698 74),(R Z5180 u124 124),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1473 u21 21),Z7304,(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2586,Z3775⟩,⟨⟨Z894,Z5999,Z894,Z894⟩,⟨(R u91 Z1580 91),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2869,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨Z151,(R (R Z4764 u8 8) u72 72),Z151,Z151⟩,⟨(R Z1143 u85 85),Z6723,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u39 (R u37 Z1961 37) 39),Z3155⟩,⟨⟨(R u91 Z557 91),Z5087,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1349 74),(R Z7001 u99 99),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3491⟩,⟨⟨Z737,Z5312,Z737,Z737⟩,⟨Z1511,(R Z7367 u99 99),Z1511,Z1511⟩,(R u116 Z2689 116),Z3833⟩,⟨⟨Z923,Z6245,Z923,Z923⟩,⟨(R Z1631 u64 64),(R Z7643 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u116 Z2897 116),Z4154⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4809 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R Z6853 u99 99),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2064,Z3237⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z5112 u124 124),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1381 91),(R Z7086 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u46 Z2450 46),Z3596⟩,⟨⟨Z771,Z5530,Z771,Z771⟩,⟨Z1530,Z7429,Z1530,Z1530⟩,Z2771,Z3876⟩,⟨⟨(R u91 Z967 91),(R (R Z6349 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1652 128),Z7745,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 Z2930 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4532,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R (R Z6432 u21 21) u85 85),Z1026,Z1026⟩,Z1825,(R u121 Z2978 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4874 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1229,Z6930,Z1229,Z1229⟩,(R u108 Z2200 108),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z670,Z5165,Z670,Z670⟩,⟨(R u27 Z1404 27),(R Z7142 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2561,Z3719⟩,⟨⟨Z819,Z5868,Z819,Z819⟩,⟨Z1552,(R Z7536 u99 99),Z1552,Z1552⟩,Z2815,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4751 u8 8) u72 72),Z88,Z88⟩,⟨Z1112,Z6618,Z1112,Z1112⟩,(R u101 Z1902 101),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z510 74),Z5069,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6960 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u101 Z2313 101),Z3376⟩,⟨⟨(R u74 Z703 74),Z5185,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1496,(R (R Z7324 u21 21) u85 85),Z1496,Z1496⟩,(R Z2618 u52 52),Z3786⟩,⟨⟨(R Z904 u2 2),Z6060,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1590 91),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2884 u52 52) u64 64),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R (R Z4784 u8 8) u72 72),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1147,Z6740,Z1147,Z1147⟩,(R u39 (R u37 Z1971 37) 39),(R u46 Z3178 46)⟩,⟨⟨Z570,Z5095,Z570,Z570⟩,⟨Z1355,Z7028,Z1355,Z1355⟩,Z2392,Z3512⟩,⟨⟨Z754,Z5354,Z754,Z754⟩,⟨Z1515,Z7399,Z1515,Z1515⟩,(R (R u116 Z2697 116) u124 124),Z3858⟩,⟨⟨Z929,Z6261,Z929,Z929⟩,⟨(R u128 Z1636 128),(R Z7657 u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2901,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4814 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1199,Z6881,Z1199,Z1199⟩,(R u121 Z2102 121),(R u128 Z3246 128)⟩,⟨⟨(R u108 Z609 108),Z5131,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1387 91),(R (R Z7096 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2468 108),Z3615⟩,⟨⟨Z775,Z5586,Z775,Z775⟩,⟨Z1535,Z7450,Z1535,Z1535⟩,(R Z2779 u38 38),Z3882⟩,⟨⟨(R u91 Z977 91),(R Z6366 u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7773 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2935 121),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1031 116),Z6461,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4896 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,Z6936,Z1242,Z1242⟩,(R u108 Z2253 108),Z3317⟩,⟨⟨(R u46 Z675 46),Z5172,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1425 91),Z7164,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2570 116),Z3743⟩,⟨⟨Z826,Z5894,Z826,Z826⟩,⟨(R u27 Z1559 27),Z7544,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2853 u103 103),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4755 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z6684,Z1133,Z1133⟩,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z531 27),Z5073,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6966 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2322 101),Z3432⟩,⟨⟨Z711,(R Z5190 u124 124),Z711,Z711⟩,⟨Z1502,Z7338,Z1502,Z1502⟩,(R Z2646 u99 99),Z3813⟩,⟨⟨(R Z909 u2 2),(R (R Z6117 u21 21) u85 85),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u91 Z1597 91),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2888,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4800 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1174 u21 21),Z6790,(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2011,(R u128 Z3195 128)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z5099 u124 124),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),Z7056,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2429 u103 103),Z3550⟩,⟨⟨Z759,Z5389,Z759,Z759⟩,⟨Z1520,(R (R Z7411 u21 21) u85 85),Z1520,Z1520⟩,(R u101 Z2732 101),Z3862⟩,⟨⟨Z933,(R (R Z6298 u21 21) u85 85),Z933,Z933⟩,⟨Z1643,(R Z7697 u99 99),Z1643,Z1643⟩,(R u128 Z2905 128),Z4254⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4836 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1205,Z6893,Z1205,Z1205⟩,(R u46 Z2122 46),Z3263⟩,⟨⟨Z621,Z5136,Z621,Z621⟩,⟨(R u91 Z1391 91),(R (R Z7104 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3632⟩,⟨⟨Z784,Z5700,Z784,Z784⟩,⟨Z1539,Z7480,Z1539,Z1539⟩,Z2796,Z3886⟩,⟨⟨Z985,(R (R Z6401 u21 21) u85 85),Z985,Z985⟩,⟨(R (R (R Z1735 u2 2) u33 33) u38 38),(R Z7794 u99 99),(R (R (R Z1735 u2 2) u33 33) u38 38),(R (R (R Z1735 u2 2) u33 33) u38 38)⟩,(R u121 Z2945 121),(R Z4360 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19754 ok19754)
