import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s22685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035944475614822484) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 8707800026287440527368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101239497) (lf 17114833121)) (node (node (lf 1171595) (lf 8265096203806836424750) (lf 1171595) (lf 1171595)) (node (lf 1564839) (lf 9933275150) (lf 1564839) (lf 1564839)) (lf 15906676933) (lf 3227975)) (node (node (lf 10268876937) (lf 135805524869228) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 11007115300) (lf 1581121) (lf 1581121)) (lf 62129856897071) (lf 3473789)) (node (node (lf 11342766243) (lf 1062957276212330564) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 129755526299716) (lf 1925259) (lf 1925259)) (lf 8389599349) (lf 1026927928967725100))) (node (node (node (lf 1597587) (lf 1080987068958376032) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333661736) (lf 12617678988) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14698569883) (lf 3514795)) (node (node (lf 14027202703) (lf 9372080998813587701818) (lf 14027202703) (lf 14027202703)) (node (lf 8120639513) (lf 129751902421006) (lf 8120639513) (lf 8120639513)) (lf 16175128805) (lf 3473751)) (node (node (lf 122606218076311) (lf 135805524934764) (lf 122606218076311) (lf 122606218076311)) (node (lf 55531042054213) (lf 882802294323183664) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762097385646) (lf 878297595049787416)) (node (node (lf 10920724715757726105608) (lf 936825697434468360) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449862223) (lf 999895880608301104) (lf 7449862223) (lf 7449862223)) (lf 1135041811574325428) (lf 1080971124630487086))) (node (node (node (lf 1105927) (lf 1144046259834699888) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 882795696313892900) (lf 417827) (lf 417827)) (lf 140202699579551) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 1135030259722158176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187757) (lf 107762475499588) (lf 106115557187757) (lf 106115557187757)) (lf 1925227) (lf 3424615)) (node (node (lf 794649) (lf 1112518861339328548) (lf 794649) (lf 794649)) (node (lf 1646665) (lf 12617809956) (lf 1646665) (lf 1646665)) (lf 16175194289) (lf 900827138461597726)) (node (node (lf 12416524425) (lf 1071938084302340104) (lf 12416524425) (lf 12416524425)) (node (lf 15101206733) (lf 8781587035567761784900) (lf 15101206733) (lf 15101206733)) (lf 17114833147) (lf 900827140340645946))) (node (node (node (lf 9740061028098481635332) (lf 9298113868637915480104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6936804533563976614036) (lf 1062946278478807088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6913040483) (lf 3391803)) (node (node (lf 10671562903) (lf 135798813409288) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 15973122158) (lf 8523358271) (lf 8523358271)) (lf 68726792429613) (lf 3391859)) (node (node (lf 99517413531813) (lf 15838666860) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 12617908272) (lf 876623) (lf 876623)) (lf 811091) (lf 954870334661230632)) (node (node (lf 1062952877965025420) (lf 122054918258696) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14295916693) (lf 1139548161054703804) (lf 1080971125838446656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622125) (lf 81373391061006) (lf 35737416622125) (lf 35737416622125)) (lf 123159665344712) (lf 17114603713)) (node (node (lf 9961593097067773902854) (lf 9298167915131978907694) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 738675010813853710) (lf 2023591) (lf 2023591)) (lf 15369543845) (lf 3195211)) (node (node (lf 102815008776339) (lf 135800693096484) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575613) (lf 999889287565262884) (lf 12953575613) (lf 12953575613)) (lf 69826438324271) (lf 3441023)) (node (node (lf 11745419427) (lf 135803645329478) (lf 11745419427) (lf 11745419427)) (node (lf 14027432077) (lf 15838576710) (lf 14027432077) (lf 14027432077)) (lf 8389566565) (lf 1135014320024813612))) (node (node (node (lf 4630585349) (lf 1035953271707844708) (lf 4630585349) (lf 4630585349)) (node (lf 12953460911) (lf 129752305336428) (lf 12953460911) (lf 12953460911)) (lf 794709) (lf 3211529)) (node (node (lf 14027202697) (lf 8412724220483030745172) (lf 14027202697) (lf 14027202697)) (node (lf 12953526441) (lf 8781442890692871716878) (lf 12953526441) (lf 12953526441)) (lf 16175128745) (lf 3162463)) (node (node (lf 122606218043535) (lf 96767358984240) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910645915652) (lf 1071953478673088560) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856946225) (lf 954870333587488792)) (node (node (lf 92919941079177) (lf 666610819303325704) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 8781650074967428808752) (lf 16040730831) (lf 16040730831)) (lf 974951) (lf 878304193998700596))) (node (node (node (lf 4764852231) (lf 1144052856904466556) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 1062939681409040420) (lf 1466531) (lf 1466531)) (lf 9371954918371161129118) (lf 3457321)) (node (node (lf 117108257235077) (lf 9372081028500401651824) (lf 117108257235077) (lf 117108257235077)) (node (lf 139100906021037) (lf 103365100077092) (lf 139100906021037) (lf 139100906021037)) (lf 8255299691) (lf 3178861)) (node (node (lf 15235063971) (lf 1540275) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 122056797306916) (lf 44535120437257) (lf 44535120437257)) (lf 1974509) (lf 1008913529518686238)) (node (node (lf 103915728511141) (lf 936833394015862792) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079633) (lf 999913472794427462) (lf 16175079633) (lf 16175079633)) (lf 17114816699) (lf 1035935129162006586))) (node (node (node (lf 9740205152083657170948) (lf 9372080988917983051816) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9002857884217955877012) (lf 130854501318766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8634112179769926238370) (lf 3408193)) (node (node (lf 10671546503) (lf 16577101964) (lf 10671546503) (lf 10671546503)) (node (lf 8523341871) (lf 1071953478270435376) (lf 8523341871) (lf 8523341871)) (lf 139104396091621) (lf 3408249)) (node (node (lf 125906229502117) (lf 1112496871911751728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 122057602613296) (lf 1679555) (lf 1679555)) (lf 2056437) (lf 1035935127954047016)) (node (node (lf 61026184060943) (lf 8707655911099364409352) (lf 61026184060943) (lf 61026184060943)) (lf 16443416725) (lf 14093884496544902529118) (lf 954873081494143048)))) (node (node (node (node (lf 1335429) (lf 1080981571400237142) (lf 1335429) (lf 1335429)) (node (lf 62126769446959) (lf 103363623616526) (lf 62126769446959) (lf 62126769446959)) (lf 123159531028632) (lf 16175079617)) (node (node (lf 11745353871) (lf 8855446060660679245876) (lf 11745353871) (lf 11745353871)) (node (lf 3825639465) (lf 6493992582353198022670) (lf 3825639465) (lf 3825639465)) (lf 1892455) (lf 3211601)) (node (node (lf 981886983751221386) (lf 2023572) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 869299194305118384) (lf 1540250) (lf 869299194305118384) (lf 869299194305118384)) (lf 110621361578709332567638062) (lf 107213926793227)) (node (node (lf 15503515783) (lf 639588122027474952) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 130855843250256) (lf 1695823) (lf 1695823)) (lf 7852564533) (lf 878307492130979886))) (node (node (node (lf 11074084997) (lf 1144039662764933220) (lf 11074084997) (lf 11074084997)) (node (lf 11879686313) (lf 12617728140) (lf 11879686313) (lf 11879686313)) (lf 1826911) (lf 3211535)) (node (node (lf 114361021612172) (lf 9298239993616737894484) (lf 114361021612172) (lf 114361021612172)) (node (lf 1414197357364863026) (lf 7674728318260832927758) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 15369576617) (lf 3342687)) (node (node (lf 999903581552459926) (lf 12013830180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 1071964473789366340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657386792662171696) (lf 1035935126880305176)) (node (node (lf 101716705222821) (lf 7231763262812585050120) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714383) (lf 129754989428806) (lf 16040714383) (lf 16040714383)) (lf 2023639) (lf 1008913530995081268))) (node (node (node (lf 10134560903) (lf 7822194198753371848744) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460663054386) (lf 13154484292) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 6510338129) (lf 3178801)) (node (node (lf 954862087250813074) (lf 76974941724680) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139100905971885) (lf 1071946881200668708) (lf 139100905971885) (lf 139100905971885)) (lf 16040943843) (lf 3342701)) (node (node (lf 29140078370853) (lf 16577495108) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 8191147092427720228900) (lf 14027399365) (lf 14027399365)) (lf 16175177905) (lf 107212987891742)) (node (node (lf 130304812916909) (lf 846766899026231304) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 1071978764487606342) (lf 14295916691) (lf 14295916691)) (lf 1711436586065756268) (lf 1135014320964337722))) (node (node (node (lf 10268778629) (lf 8486457131592242069548) (lf 10268778629) (lf 10268778629)) (node (lf 1515699) (lf 1071964472849842244) (lf 1515699) (lf 1515699)) (lf 59930162274341) (lf 3547567)) (node (node (lf 1253401) (lf 2023564) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 107762072207428) (lf 12953575583) (lf 12953575583)) (lf 9298240007368016167084) (lf 3506553)) (node (node (lf 8412490009117514285188) (lf 1112519961656279088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 1540166) (lf 1695939) (lf 1695939)) (lf 2056439) (lf 1144021519011135528)) (node (node (lf 131404458762415) (lf 7674728314962298044424) (lf 131404458762415) (lf 131404458762415)) (lf 14967038163) (lf 17114816735) (lf 1026930679290298440)))) (node (node (node (node (lf 1597575) (lf 1026943873429831776) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 10335977612) (lf 62126769446953) (lf 62126769446953)) (lf 1007707) (lf 139654084690112)) (node (node (lf 11879440525) (lf 9298113878533520130106) (lf 11879440525) (lf 11879440525)) (node (lf 4362543129) (lf 12617629710) (lf 4362543129) (lf 4362543129)) (lf 13208400242012120989734) (lf 3342673)) (node (node (lf 4228112399) (lf 135802840580164) (lf 4228112399) (lf 4228112399)) (node (lf 1614019) (lf 14899429470) (lf 1614019) (lf 1614019)) (lf 9372026984762366017742) (lf 138551552344075)) (node (node (lf 26940786647049) (lf 9396355080) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465167) (lf 7674728336952530599984) (lf 5436465167) (lf 5436465167)) (lf 16980549813) (lf 1008901980485607470))) (node (node (node (lf 13221601413) (lf 1144040762276560998) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 122056126595166) (lf 16174817457) (lf 16174817457)) (lf 69825364418591) (lf 3326223)) (node (node (lf 10403094675) (lf 9372081013107238862932) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261234) (lf 1062927584633339918) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1080990369708572840) (lf 3457381)) (node (node (lf 532511) (lf 135800692457508) (lf 532511) (lf 532511)) (node (lf 98530627489893313900199942) (lf 1062971568185770078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194349) (lf 1144021517937393688)) (node (node (lf 12416524453) (lf 792714907404861448) (lf 12416524453) (lf 12416524453)) (node (lf 1513262256791076936) (lf 1062957271447289924) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056315) (lf 107214464286772))) (node (node (node (lf 747680011046158471) (lf 7822257249148155150376) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101716973625493) (lf 15838838892) (lf 101716973625493) (lf 101716973625493)) (lf 15101321425) (lf 3473717)) (node (node (lf 1237015) (lf 882780298319126536) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 1212486) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 68726792478821) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 16577593424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 8707745998485074772004) (lf 13490495625) (lf 13490495625)) (lf 16174948529) (lf 878300894658461736)) (node (node (lf 130303739076749) (lf 12617580552) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933445) (lf 8781713142954398154832) (lf 5704933445) (lf 5704933445)) (lf 16980549869) (lf 963877535526600768))) (node (node (node (lf 13490266249) (lf 9371909854331165917228) (lf 13490266249) (lf 13490266249)) (node (lf 2023609) (lf 1062971567246245982) (lf 2023609) (lf 2023609)) (lf 15369789637) (lf 3293509)) (node (node (lf 84122774184073) (lf 135802840514628) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 129752305074246) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 3375485)) (node (node (lf 1368103) (lf 135802839941188) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 15973449838) (lf 1794243) (lf 1794243)) (lf 2056371) (lf 878307491996762156)) (node (node (lf 855780697969049742) (lf 999873890375745544) (lf 855780697969049742) (lf 855780697969049742)) (lf 14430150809) (lf 17114587327) (lf 1135017070347386952))))) (node (node (node (node (node (lf 90117) (lf 1080980471888609364) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 8707863076682223829000) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101239449) (lf 17114833089)) (node (node (lf 1269899) (lf 954858786567913518) (lf 1269899) (lf 1269899)) (node (lf 1564823) (lf 103364026286094) (lf 1564823) (lf 1564823)) (lf 15906676901) (lf 3342663)) (node (node (lf 12416393365) (lf 130853897338990) (lf 12416393365) (lf 12416393365)) (node (lf 4362592305) (lf 792723704705843236) (lf 4362592305) (lf 4362592305)) (lf 69826572574767) (lf 3359103)) (node (node (lf 11745435815) (lf 1071964470836232243) (lf 11745435815) (lf 11745435815)) (node (lf 8634058124478226382986) (lf 130855037943876) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131109) (lf 1035935128222482476))) (node (node (node (lf 1597603) (lf 123158389522528) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 107762072780868) (lf 11879702701) (lf 11879702701)) (lf 16846119067) (lf 3547567)) (node (node (lf 11879424137) (lf 8265096218100487585864) (lf 11879424137) (lf 11879424137)) (node (lf 12953526453) (lf 130851414065166) (lf 12953526453) (lf 12953526453)) (lf 15504023753) (lf 3490135)) (node (node (lf 105014032031887) (lf 135800693145636) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910847266882) (lf 96767358582832) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9372022478413690945710) (lf 878300893584719896)) (node (node (lf 10920724719606218145800) (lf 999876092217769992) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989263) (lf 1062946276331012144) (lf 6375989263) (lf 6375989263)) (lf 2023543) (lf 107214061633582))) (node (node (node (lf 1006706695) (lf 138551552344184) (lf 1006706695) (lf 1006706695)) (node (lf 417811) (lf 90169349292068) (lf 417811) (lf 417811)) (lf 9371954918371161194702) (lf 3375401)) (node (node (lf 99516071190675) (lf 1135033558257041510) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472891) (lf 129752708055148) (lf 139101174472891) (lf 139101174472891)) (lf 7449976939) (lf 3457383)) (node (node (lf 794689) (lf 12013928496) (lf 794689) (lf 794689)) (node (lf 44535120453701) (lf 107763145932836) (lf 44535120453701) (lf 44535120453701)) (lf 16175194321) (lf 954870333990141982)) (node (node (lf 6789194545579406164104) (lf 738675010411200520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948557) (lf 8707863109667572662340) (lf 16174948557) (lf 16174948557)) (lf 16980599019) (lf 954870335869190202))) (node (node (node (lf 9740205143286557491204) (lf 9371900844932887904296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759972) (lf 107764757135428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15504023779) (lf 3522875)) (node (node (lf 14429659287) (lf 936847137911209992) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 882802293920530480) (lf 4228341807) (lf 4228341807)) (lf 13429734148749317144620) (lf 3473779)) (node (node (lf 125905692598437) (lf 15972810803) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 107763951239216) (lf 876635) (lf 876635)) (lf 679987) (lf 963877533915988008)) (node (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (lf 117112149942421) (lf 2089087) (lf 107215269593152)))) (node (node (node (node (lf 1106053) (lf 1144030866671910996) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 84671925944334) (lf 62125695688749) (lf 62125695688749)) (lf 123159665344664) (lf 16980517089)) (node (node (lf 9961593105863866925062) (lf 9298194936729743179822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023575) (lf 10335928334) (lf 2023575) (lf 2023575)) (lf 130307497435301) (lf 3293515)) (node (node (lf 837756402512576650) (lf 1212467) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 1062939682348564516) (lf 12953575601) (lf 12953575601)) (lf 69826438291503) (lf 3473791)) (node (node (lf 15503515811) (lf 129749620408371) (lf 15503515811) (lf 15503515811)) (node (lf 15906480325) (lf 15972810822) (lf 15906480325) (lf 15906480325)) (lf 8389566549) (lf 1144021519279570988))) (node (node (node (lf 4630814725) (lf 1080989267981631588) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607919) (lf 130851816964206) (lf 132504104607919) (lf 132504104607919)) (lf 1024097) (lf 3227913)) (node (node (lf 96766553849992) (lf 9298185950421209350228) (lf 96766553849992) (lf 96766553849992)) (node (lf 12953526425) (lf 103363623043086) (lf 12953526425) (lf 12953526425)) (lf 15503794345) (lf 3211615)) (node (node (lf 122608365592719) (lf 135801498452016) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172896167502018) (lf 107764757250116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856716849) (lf 963877532842246168)) (node (node (lf 11342766245) (lf 6051171642093026263048) (lf 11342766245) (lf 11342766245)) (node (lf 14027448463) (lf 8781713125362212110384) (lf 14027448463) (lf 14027448463)) (lf 974935) (lf 878307492533633076))) (node (node (node (lf 4764917767) (lf 810731503863889944) (lf 4764917767) (lf 4764917767)) (node (lf 1466515) (lf 1071946880663797796) (lf 1466515) (lf 1466515)) (lf 9371954918370892693662) (lf 3522857)) (node (node (lf 117110136316053) (lf 1144052852273938552) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557138605) (lf 882795696850763812) (lf 106115557138605) (lf 106115557138605)) (lf 16040960235) (lf 3195245)) (node (node (lf 15235080355) (lf 1540215) (lf 15235080355) (lf 15235080355)) (node (lf 1477220814650114056) (lf 130852890460196) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16175177937) (lf 1026927928028200990)) (node (node (lf 97318390243469) (lf 1062934183582466056) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966728) (lf 1062963868517138502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16846250171) (lf 1080971125435793466))) (node (node (node (lf 10268778631) (lf 7822257251347178405932) (lf 10268778631) (lf 10268778631)) (node (lf 516153) (lf 107761535336516) (lf 516153) (lf 516153)) (lf 1876069) (lf 3440961)) (node (node (lf 14429708439) (lf 12013748364) (lf 14429708439) (lf 14429708439)) (node (lf 8523341855) (lf 107764757200964) (lf 8523341855) (lf 8523341855)) (lf 132507057823917) (lf 3424633)) (node (node (lf 125906229436549) (lf 98418102419504) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 129754184122416) (lf 1794253) (lf 1794253)) (lf 2007267) (lf 1080971124227833896)) (node (node (lf 11142328850567662002214) (lf 8781442887394336833544) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1098995421161226388) (lf 14093884496544902529086) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 117660831383638) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 882783601685987342) (lf 35737416605737) (lf 35737416605737)) (lf 1794139) (lf 139654890127584)) (node (node (lf 13892837519) (lf 9298059835337991585850) (lf 13892837519) (lf 13892837519)) (node (lf 3825639449) (lf 846766899428884494) (lf 3825639449) (lf 3825639449)) (lf 61029808365639) (lf 3244369)) (node (node (lf 8043618172539877081226) (lf 135801498402864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 13154598980) (lf 1597507) (lf 1597507)) (lf 132507192058031) (lf 109964249595915)) (node (node (lf 8486285992611741450374) (lf 81373256810504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 130857722298476) (lf 5436465223) (lf 5436465223)) (lf 7852433461) (lf 900827139535339566))) (node (node (node (lf 13221568645) (lf 1080990367493259366) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 107762475434052) (lf 12953460909) (lf 12953460909)) (lf 69825498701911) (lf 3244303)) (node (node (lf 114361021612168) (lf 9372026969911710318676) (lf 114361021612168) (lf 114361021612168)) (node (lf 105016045559963) (lf 8191237152325639897102) (lf 105016045559963) (lf 105016045559963)) (lf 16174882985) (lf 3514795)) (node (node (lf 999903581552459918) (lf 16577232932) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 114359544709190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657386792661942320) (lf 1080971123154092056)) (node (node (lf 97318121808009) (lf 8707502788712033533960) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 130854501072966) (lf 1712209) (lf 1712209)) (lf 206716307161204) (lf 1026927929504596020))) (node (node (node (lf 11208302727) (lf 7822203205952626606120) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530148) (lf 1146950) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 794719) (lf 3309873)) (node (node (lf 7822230218758660702340) (lf 135799082385416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864795044787683500) (lf 11812372528) (lf 864795044787683500) (lf 864795044787683500)) (lf 16846282987) (lf 3285391)) (node (node (lf 55528357437477) (lf 1466438) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 1071960076413943844) (lf 114912455598217) (lf 114912455598217)) (lf 132507057660081) (lf 1144021518340046878)) (node (node (lf 130304007577741) (lf 7231862342004387381256) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1071986461069115462) (lf 14430134419) (lf 14430134419)) (lf 16980599021) (lf 1144021520219095098))) (node (node (node (lf 110511187370117) (lf 954857687056285740) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564857) (lf 122055186694214) (lf 1564857) (lf 1564857)) (lf 13134604257418382426180) (lf 3178821)) (node (node (lf 1677910025) (lf 12617932940) (lf 1677910025) (lf 1677910025)) (node (lf 17114341567) (lf 936856484565352516) (lf 17114341567) (lf 17114341567)) (lf 8855504637150434525356) (lf 3539321)) (node (node (lf 8412526037914533249156) (lf 107764757454916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 13960183888) (lf 1794255) (lf 1794255)) (lf 2023651) (lf 878297596391964716)) (node (node (lf 131403519221903) (lf 8191237149027105013768) (lf 131403519221903) (lf 131403519221903)) (lf 14967038103) (lf 17114816703) (lf 1035937878545055816)))) (node (node (node (node (lf 1335435) (lf 1035951072684589152) (lf 1335435) (lf 1335435)) (node (lf 11216124826914795126824) (lf 90169886736420) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14967070931) (lf 138554573062336)) (node (node (lf 14026924173) (lf 9298194943326812946490) (lf 14026924173) (lf 14026924173)) (node (lf 8120705081) (lf 107761669537806) (lf 8120705081) (lf 8120705081)) (lf 16040911075) (lf 3391829)) (node (node (lf 6375596047) (lf 12013699142) (lf 6375596047) (lf 6375596047)) (node (lf 1728707) (lf 15838953580) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 878288798956634136)) (node (node (lf 31339370061833) (lf 792710509358350344) (lf 31339370061833) (lf 31339370061833)) (node (lf 6375989319) (lf 8191237171017337569328) (lf 6375989319) (lf 6375989319)) (lf 16443547861) (lf 1008913530592428078))) (node (node (node (lf 11074183301) (lf 131950724448368) (lf 11074183301) (lf 11074183301)) (node (lf 8855301943827497320616) (lf 130852219617390) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 105784551419033653416149022) (lf 3490073)) (node (node (lf 14161191059) (lf 1035945570093285462) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 8781713106670514438158) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 126459139653800) (lf 3539301)) (node (node (lf 4362330137) (lf 1112503468176310308) (lf 4362330137) (lf 4362330137)) (node (lf 98531217785703672605851654) (lf 1071978767440527454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192107185) (lf 878294296917508126)) (node (node (lf 11342749833) (lf 103364026236936) (lf 11342749833) (lf 11342749833)) (node (lf 1513271052884099144) (lf 1071964470836248644) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8523849851) (lf 1135014320561684532))) (node (node (node (lf 1122313) (lf 9297996775047603634216) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 15973056622) (lf 103915996881045) (lf 103915996881045)) (lf 1843423) (lf 3359031)) (node (node (lf 2080579607) (lf 882803942382665736) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 13959856208) (lf 1564735) (lf 1564735)) (lf 68727060930661) (lf 3482023)) (node (node (lf 125905424130211) (lf 14899634270) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712329) (lf 1062939679261245476) (lf 1712329) (lf 1712329)) (lf 958563) (lf 878304193193394216)) (node (node (lf 130304812884109) (lf 107761266884616) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852433477) (lf 8781713150650979549278) (lf 7852433477) (lf 7852433477)) (lf 16980549821) (lf 1008913531800387648))) (node (node (node (lf 7379454317793297612932) (lf 9298167914032467279916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564851) (lf 1071978766501003358) (lf 1564851) (lf 1564851)) (lf 15369789605) (lf 3342661)) (node (node (lf 10268893333) (lf 114361222922320) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 1062963871201722448) (lf 12819226783) (lf 12819226783)) (lf 69826572574827) (lf 3391869)) (node (node (lf 3154452519) (lf 936856486645727300) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 13153910852) (lf 1925315) (lf 1925315)) (lf 1859795) (lf 900827139401121836)) (node (node (lf 1071961176731410598) (lf 1062924286098456584) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15101255881) (lf 140203773386943) (lf 1144024269602144328))))) (node (node (node (node (node (lf 286727) (lf 116561319755860) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 8781650052977196253192) (lf 1450033) (lf 1450033)) (lf 14295834777) (lf 17114734817)) (node (node (lf 918828891447050372) (lf 9298113871936450363438) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2023615) (lf 1062930885450235918) (lf 2023615) (lf 2023615)) (lf 16443547845) (lf 3457353)) (node (node (lf 12416393353) (lf 12013649934) (lf 12416393353) (lf 12416393353)) (node (lf 1441187619047669808) (lf 882795697253416996) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 69826438324327) (lf 3383707)) (node (node (lf 11342766215) (lf 1112519962998456388) (lf 11342766215) (lf 11342766215)) (node (lf 14027432133) (lf 13959299142) (lf 14027432133) (lf 14027432133)) (lf 8121131093) (lf 1080971124496269356))) (node (node (node (lf 7158066364012550996100) (lf 1135030264486920288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783081) (lf 9933258822) (lf 106114751783081) (lf 106114751783081)) (lf 1024091) (lf 3383707)) (node (node (lf 14026907785) (lf 9298113886230101524552) (lf 14026907785) (lf 14026907785)) (node (lf 12416622761) (lf 7231916388498450808846) (lf 12416622761) (lf 12416622761)) (lf 15504023721) (lf 3539287)) (node (node (lf 122606218076303) (lf 1466522) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868501719538221060) (lf 936845489851727920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974385) (lf 878307490654584856)) (node (node (lf 10920724719606218129416) (lf 1062926487001071624) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7449731087) (lf 1071953475719970864) (lf 7449731087) (lf 7449731087)) (lf 991351) (lf 1135014320159031342))) (node (node (node (lf 4764803079) (lf 139651063988344) (lf 4764803079) (lf 4764803079)) (node (lf 1482931) (lf 936838891842437156) (lf 1482931) (lf 1482931)) (lf 8265145767599913156766) (lf 3408169)) (node (node (lf 117108257235091) (lf 9372081023002843512934) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399665325) (lf 11007066148) (lf 103916399665325) (lf 103916399665325)) (lf 7315742819) (lf 3506535)) (node (node (lf 1297089473536049176) (lf 16577331248) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 40136939708425) (lf 11006427172) (lf 40136939708425) (lf 40136939708425)) (lf 16175194289) (lf 963877533244899358)) (node (node (lf 1417261) (lf 10335879176) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 8781650085962545086532) (lf 15101206729) (lf 15101206729)) (lf 16980598971) (lf 1008913531397734458))) (node (node (node (lf 9740205152082650513412) (lf 9298167911833444024360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424759956) (lf 12617613382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369789603) (lf 3350935)) (node (node (lf 10671546515) (lf 1112503466297262088) (lf 10671546515) (lf 10671546515)) (node (lf 8523341883) (lf 96766955929648) (lf 8523341883) (lf 8523341883)) (lf 13429788193594314407980) (lf 3252619)) (node (node (lf 125906229469349) (lf 15973376110) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063621130) (lf 11811733552) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 111830139851395718072385586) (lf 1008913530189774888)) (node (node (lf 26941189316623) (lf 130851011411976) (lf 26941189316623) (lf 26941189316623)) (lf 16443416773) (lf 69827243663455) (lf 1135014321366990912)))) (node (node (node (node (lf 1138821) (lf 1026938375871692886) (lf 1138821) (lf 1138821)) (node (lf 35737416622121) (lf 738668413609869326) (lf 35737416622121) (lf 35737416622121)) (lf 117661972889752) (lf 16980517057)) (node (node (lf 9961593105864873598986) (lf 1135002771931463726) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 103364428939278) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134705543946405) (lf 3342667)) (node (node (lf 981871590588432522) (lf 1466516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559217) (lf 1071946881603321892) (lf 12953559217) (lf 12953559217)) (lf 110621361578709332567834702) (lf 3506559)) (node (node (lf 11745419399) (lf 135805524607046) (lf 11745419399) (lf 11745419399)) (node (lf 13758931085) (lf 122059750096976) (lf 13758931085) (lf 13758931085)) (lf 8389566517) (lf 878300895061114926))) (node (node (node (lf 9463472261) (lf 125357412778084) (lf 9463472261) (lf 9463472261)) (node (lf 16174686383) (lf 90170289389604) (lf 16174686383) (lf 16174686383)) (lf 1024085) (lf 3326217)) (node (node (lf 114358739894408) (lf 1035944470581657684) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416524441) (lf 1071960074937548814) (lf 12416524441) (lf 12416524441)) (lf 16175112393) (lf 3277151)) (node (node (lf 855771350710796430) (lf 12013748294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 107762474860612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129722499121) (lf 1008913529116033048)) (node (node (lf 11879653543) (lf 78074452492296) (lf 11879653543) (lf 11879653543)) (node (lf 16040845519) (lf 107764756561988) (lf 16040845519) (lf 16040845519)) (lf 2089207) (lf 900827139937992756))) (node (node (node (lf 4765048839) (lf 7895981169550786134046) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 11812306992) (lf 1482805) (lf 1482805)) (lf 9371950412022486253726) (lf 3359023)) (node (node (lf 810731505810817156) (lf 135805524607027) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139101174472885) (lf 999889287162609700) (lf 139101174472885) (lf 139101174472885)) (lf 15906726115) (lf 3244397)) (node (node (lf 1017911383462019235) (lf 2023612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1477224663142137864) (lf 7231916400593078714404) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16175177905) (lf 1035935127282958366)) (node (node (lf 130304007577765) (lf 1071941382837223432) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1071971067906097222) (lf 5839167571) (lf 5839167571)) (lf 9372081034554964132026) (lf 107214866939962))) (node (node (node (lf 11342520455) (lf 9297996777246626889772) (lf 11342520455) (lf 11342520455)) (node (lf 516135) (lf 999906878811783236) (lf 516135) (lf 516135)) (lf 59930162520133) (lf 3473729)) (node (node (lf 14429642887) (lf 16577151116) (lf 14429642887) (lf 14429642887)) (node (lf 12953575611) (lf 12617678918) (lf 12953575611) (lf 12953575611)) (lf 139104127590573) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 135801497763888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 130853695766576) (lf 1925325) (lf 1925325)) (lf 2007251) (lf 107213658980392)) (node (node (lf 97318524477583) (lf 882808890184990728) (lf 97318524477583) (lf 97318524477583)) (lf 1761367) (lf 14093884496544902398014) (lf 963880284506996808)))) (node (node (node (node (lf 1204359) (lf 1135024766928781398) (lf 1204359) (lf 1204359)) (node (lf 62125695672361) (lf 78074721386510) (lf 62125695672361) (lf 62125695672361)) (lf 778331) (lf 139654890127552)) (node (node (lf 7600842271574514024582) (lf 8855392020763685584954) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 7231862345302922264590) (lf 8120639541) (lf 8120639541)) (lf 61029808136231) (lf 3260753)) (node (node (lf 1302559) (lf 12617932948) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1261638) (lf 565315) (lf 565315)) (lf 140203907735727) (lf 123158389325835)) (node (node (lf 1384489) (lf 84671791693832) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 103365904744496) (lf 6376005711) (lf 6376005711)) (lf 16980549861) (lf 954870335063883822))) (node (node (node (lf 10000375941) (lf 126456924405862) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 10335912006) (lf 16174686381) (lf 16174686381)) (lf 53332690001951) (lf 3260687)) (node (node (lf 114361021595784) (lf 1135023662652391508) (lf 114361021595784) (lf 114361021595784)) (node (lf 138001394393243) (lf 8707745986390446866446) (lf 138001394393243) (lf 138001394393243)) (lf 131956832239816) (lf 3375461)) (node (node (lf 999903581552427150) (lf 882803944261713956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630687899719) (lf 130852219371590) (lf 56630687899719) (lf 56630687899719)) (lf 1657386792527724592) (lf 107212585238552)) (node (node (lf 11879653541) (lf 738671711876317192) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 936856480001867844) (lf 62128917192777) (lf 62128917192777)) (lf 1693419988264583224) (lf 1035935128759353396))) (node (node (node (lf 10134610055) (lf 9297942731852075089960) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447589) (lf 13959790672) (lf 103916265447589) (lf 103916265447589)) (lf 6510338129) (lf 3326257)) (node (node (lf 954862087049461892) (lf 98416626565128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9298023808194401697964) (lf 1540244) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1941613) (lf 3309935)) (node (node (lf 55528894308389) (lf 2023494) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646789) (lf 882795691616272420) (lf 1646789) (lf 1646789)) (lf 1974481) (lf 878296496611885096)) (node (node (lf 103915460010125) (lf 8191093033839028895752) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 8707863116264642429008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980598973) (lf 900827140743299136))) (node (node (node (lf 11342651529) (lf 9298113870836938735660) (lf 11342651529) (lf 11342651529)) (node (lf 1515687) (lf 130851279847494) (lf 1515687) (lf 1515687)) (lf 13134604257418382426148) (lf 3195205)) (node (node (lf 3825410057) (lf 16577429644) (lf 3825410057) (lf 3825410057)) (node (lf 12819325103) (lf 1062957274131955780) (lf 12819325103) (lf 12819325103)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 135802840907844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 14899707998) (lf 1925327) (lf 1925327)) (lf 2056419) (lf 878300894926897196)) (node (node (lf 131403384938639) (lf 8707745983091911983112) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568553951382) (lf 17114718431) (lf 1080973874818842696)))) (node (node (node (node (lf 1597579) (lf 1080987063388209163) (lf 1597579) (lf 1597579)) (node (lf 11216124835161333678124) (lf 1212556) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16846151899) (lf 3162371)) (node (node (lf 11879440521) (lf 9298239979323086733370) (lf 11879440521) (lf 11879440521)) (node (lf 3825541145) (lf 9530032142) (lf 3825541145) (lf 3825541145)) (lf 16040911015) (lf 3359063)) (node (node (lf 6375858207) (lf 114361222987856) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 15973171310) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 878294296514854936)) (node (node (lf 89462576903014139050622984) (lf 882782501905924104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7449731143) (lf 8707746005082144538672) (lf 7449731143) (lf 7449731143)) (lf 16443547829) (lf 1026927929101942830))) (node (node (node (lf 13221666949) (lf 131954482544752) (lf 13221666949) (lf 13221666949)) (node (lf 434227) (lf 11007000612) (lf 434227) (lf 434227)) (lf 105785658228184424664121374) (lf 3277089)) (node (node (lf 10403111059) (lf 9298185957018279116896) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998078618) (lf 1261716) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131956832010408) (lf 3359079)) (node (node (lf 6509813785) (lf 1062939679261089828) (lf 6509813785) (lf 6509813785)) (node (lf 98531217821732469624815622) (lf 1071986464021921900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974511) (lf 878300893987373086)) (node (node (lf 12416589993) (lf 882786899952435208) (lf 12416589993) (lf 12416589993)) (node (lf 1513271053890756686) (lf 8191291225207982391364) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615675) (lf 1144021519816441908))) (node (node (node (lf 22541666164743) (lf 8265096200508301541416) (lf 22541666164743) (lf 22541666164743)) (node (lf 134702859460757) (lf 882802293383659568) (lf 134702859460757) (lf 134702859460757)) (lf 15101321425) (lf 3522871)) (node (node (lf 5838675991) (lf 1112496869227397128) (lf 5838675991) (lf 5838675991)) (node (lf 4362592315) (lf 14899380318) (lf 4362592315) (lf 4362592315)) (lf 62129722662957) (lf 3539313)) (node (node (lf 99517413499043) (lf 15838576691) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 8191291207615796346916) (lf 14027399305) (lf 14027399305)) (lf 1007715) (lf 878307491728326696)) (node (node (lf 1062952877965025444) (lf 9127378952) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1531287650685304900) (lf 16980484285) (lf 1026927930309902400))) (node (node (node (lf 122891) (lf 9372080991117006307372) (lf 122891) (lf 122891)) (node (lf 1466535) (lf 1071986463082397804) (lf 1466535) (lf 1466535)) (lf 125909316706469) (lf 3162439)) (node (node (lf 10268893321) (lf 135803645821008) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 1062971567783116894) (lf 17114325167) (lf 17114325167)) (lf 62129856929839) (lf 3416479)) (node (node (lf 6912548903) (lf 1112503470323793988) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 114362363281476) (lf 1925339) (lf 1925339)) (lf 9224480056518695862450) (lf 954870334929666092)) (node (node (lf 1071953480082833550) (lf 1071931485487415304) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15101255833) (lf 9408965512754617893054) (lf 1008922877850550356))))) (node (node (node (node (node (lf 548871) (lf 1135023663659057236) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 8781713103371979554824) (lf 26941189365801) (lf 26941189365801)) (lf 15101141145) (lf 17114734785)) (node (node (lf 1171471) (lf 8855446057362144362542) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 1071938084704993294) (lf 1368215) (lf 1368215)) (lf 16443547813) (lf 3162443)) (node (node (lf 828746454143238280) (lf 16577052686) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 936838892781961252) (lf 106115691421873) (lf 106115691421873)) (lf 61030076833839) (lf 3408255)) (node (node (lf 15503532199) (lf 114361222430790) (lf 15503532199) (lf 15503532199)) (node (lf 15906513101) (lf 14898937926) (lf 15906513101) (lf 15906513101)) (lf 8121131061) (lf 107213927415852))) (node (node (node (lf 2483101701) (lf 1144037463741677664) (lf 2483101701) (lf 2483101701)) (node (lf 11879702697) (lf 122055723941982) (lf 11879702697) (lf 11879702697)) (lf 8389402709) (lf 3178761)) (node (node (lf 14027202701) (lf 9298167929425630068808) (lf 14027202701) (lf 14027202701)) (node (lf 12416622745) (lf 8707655914397899292686) (lf 12416622745) (lf 12416622745)) (lf 16175128777) (lf 3195229)) (node (node (lf 122608365592731) (lf 2023578) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940559313576148996) (lf 1062946279418331184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129856946257) (lf 900827138058944536)) (node (node (lf 97318121824421) (lf 1071933686255829000) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966989007) (lf 8707800048277673082928) (lf 14966989007) (lf 14966989007)) (lf 1040503) (lf 1144021519413788718))) (node (node (node (lf 1543626759) (lf 1144052853146370172) (lf 1543626759) (lf 1543626759)) (node (lf 1532083) (lf 999889286625738788) (lf 1532083) (lf 1532083)) (lf 9371954918371161194654) (lf 3424553)) (node (node (lf 99516071190661) (lf 1135039055815180400) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021045) (lf 792723704303190052) (lf 139100906021045) (lf 139100906021045)) (lf 8255283307) (lf 3539303)) (node (node (lf 11208532131) (lf 1540147) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 114360215797796) (lf 44535120453641) (lf 44535120453641)) (lf 132507191877809) (lf 1008893184392585246)) (node (node (lf 59926672416805) (lf 103364428890120) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174948553) (lf 8781713136357328388164) (lf 16174948553) (lf 16174948553)) (lf 17114816731) (lf 1026927929907249210))) (node (node (node (lf 9740205152083657170950) (lf 9298194933431208296488) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9002839869819446395028) (lf 122058408296542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15504007331) (lf 3375425)) (node (node (lf 14429642899) (lf 135799216635918) (lf 14429642899) (lf 14429642899)) (node (lf 4228243487) (lf 1062946279015678000) (lf 4228243487) (lf 4228243487)) (lf 13429788193594314358828) (lf 3375481)) (node (node (lf 125905424130181) (lf 16577839214) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695949) (lf 114361021104176) (lf 1695949) (lf 1695949)) (lf 2023669) (lf 1026927928699289640)) (node (node (lf 61027123601455) (lf 7231916385199915925512) (lf 61027123601455) (lf 61027123601455)) (lf 14295802005) (lf 69827243532351) (lf 1144021520621748288)))) (node (node (node (node (lf 1204357) (lf 1035945575126450262) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 9530605582) (lf 62125695688745) (lf 62125695688745)) (lf 123159665246360) (lf 16980385985)) (node (node (lf 10671480967) (lf 9372080992216517935150) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 90169483231246) (lf 4362543157) (lf 4362543157)) (lf 9003074083391570215076) (lf 3178833)) (node (node (lf 981886983952621706) (lf 1212535) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953526449) (lf 11812421680) (lf 12953526449) (lf 12953526449)) (lf 110620845065368920025317422) (lf 3539327)) (node (node (lf 15503581351) (lf 1112519965682810988) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 129756331606096) (lf 15906480269) (lf 15906480269)) (lf 7852564565) (lf 878304193596047406))) (node (node (node (lf 10000343173) (lf 1135032463510175844) (lf 10000343173) (lf 10000343173)) (node (lf 106114751766697) (lf 1261708) (lf 106114751766697) (lf 106114751766697)) (lf 1567320846489043028) (lf 3162383)) (node (node (lf 936845489046913160) (lf 1080980466855444564) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 864792845361676440) (lf 882783596988366862) (lf 864792845361676440) (lf 864792845361676440)) (lf 16175112361) (lf 3318163)) (node (node (lf 999886538786652302) (lf 135803645935696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 1062957274534608964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657386792662171728) (lf 1026927927625547800)) (node (node (lf 11342766217) (lf 846754804398145544) (lf 11342766217) (lf 11342766217)) (node (lf 14966972559) (lf 1071964476071067716) (lf 14966972559) (lf 14966972559)) (lf 2023655) (lf 954870335466537012))) (node (node (node (lf 9597689991) (lf 9371720695450234617886) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741530148) (lf 1540236) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1843297) (lf 3457327)) (node (node (lf 954846693886673028) (lf 76974941167624) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139101174472877) (lf 1062939681945911332) (lf 139101174472877) (lf 139101174472877)) (lf 16846266603) (lf 3309933)) (node (node (lf 1351717) (lf 13154803780) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 792723699068698660) (lf 14027399365) (lf 14027399365)) (lf 16175177937) (lf 1080971123556745246)) (node (node (lf 103915728511117) (lf 90169080578056) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 1062971565098647622) (lf 14430150867) (lf 14430150867)) (lf 2072701) (lf 1135009370007896122))) (node (node (node (lf 92919001325703) (lf 8265096202707324796972) (lf 92919001325703) (lf 92919001325703)) (node (lf 93696104730989123072213014) (lf 1062957273595084868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 55531981545509) (lf 3522881)) (node (node (lf 7895918115861830975622) (lf 1466508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 130854501384302) (lf 12953575599) (lf 12953575599)) (lf 9298240007368016167116) (lf 3473785)) (node (node (lf 8412526040113757855906) (lf 1112518862144634928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 13154877508) (lf 1679499) (lf 1679499)) (lf 2007219) (lf 1135014319756378152)) (node (node (lf 131403519221927) (lf 103363220389896) (lf 131403519221927) (lf 131403519221927)) (lf 12618104422856248672278) (lf 17114816751) (lf 1008916280780783688)))) (node (node (node (node (lf 1335431) (lf 1144031966183538774) (lf 1335431) (lf 1335431)) (node (lf 62126769446957) (lf 1062927586781134862) (lf 62126769446957) (lf 62126769446957)) (lf 745555) (lf 139654889996480)) (node (node (lf 9597722761) (lf 954865383637680186) (lf 9597722761) (lf 9597722761)) (node (lf 4362543145) (lf 96766553096206) (lf 4362543145) (lf 4362543145)) (lf 13208400242012121219110) (lf 3293521)) (node (node (lf 2080563215) (lf 107764153221188) (lf 2080563215) (lf 2080563215)) (node (lf 581699) (lf 13959905360) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 125357412614155)) (node (node (lf 26940786663433) (lf 738667313829806088) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 882802288686039088) (lf 7449747535) (lf 7449747535)) (lf 16980549845) (lf 963877534318641198))) (node (node (node (lf 11074117765) (lf 1135033563021803622) (lf 11074117765) (lf 11074117765)) (node (lf 12953460905) (lf 114359545200720) (lf 12953460905) (lf 12953460905)) (lf 69825498701855) (lf 3293455)) (node (node (lf 10134659219) (lf 1144030862041350228) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 8781532962685419290638) (lf 855787295844221082) (lf 855787295844221082)) (lf 131956832239784) (lf 3391845)) (node (node (lf 253977) (lf 1112496871106445348) (lf 253977) (lf 253977)) (node (lf 98531217821735768226848834) (lf 1062963871604375632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194349) (lf 1135014318682636312)) (node (node (lf 101716168319113) (lf 9933225992) (lf 101716168319113) (lf 101716168319113)) (node (lf 12396716473473078771784) (lf 999906875724578884) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 206716307161144) (lf 1080971125033140276))) (node (node (node (lf 11208351879) (lf 7084360464600666636328) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447573) (lf 14899314782) (lf 103916265447573) (lf 103916265447573)) (lf 794705) (lf 3391797)) (node (node (lf 954862087250813060) (lf 12013600776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1135012671898730676) (lf 13154549828) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 68727060930667) (lf 3441009)) (node (node (lf 55528894341157) (lf 13960110160) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 8191237164420267802660) (lf 13490495625) (lf 13490495625)) (lf 1974449) (lf 878297596123529256)) (node (node (lf 130304812884133) (lf 96766150443016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8781650092559614853200) (lf 1744981) (lf 1744981)) (lf 139105067180221) (lf 954870336271843392))) (node (node (node (lf 13490135177) (lf 9371900847131911159852) (lf 13490135177) (lf 13490135177)) (node (lf 1515671) (lf 999913475881549904) (lf 1515671) (lf 1515671)) (lf 15906676963) (lf 3227973)) (node (node (lf 1261038683667218440) (lf 107764153155652) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325087) (lf 1071964473386713156) (lf 12819325087) (lf 12819325087)) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 107764152582212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 15839232108) (lf 1695883) (lf 1695883)) (lf 2056403) (lf 878304193461829676)) (node (node (lf 131404458745999) (lf 8781532959386884407304) (lf 131404458745999) (lf 131404458745999)) (lf 15101255893) (lf 17114718399) (lf 109964249989192)))) (node (node (node (node (lf 1335443) (lf 1080987063388209219) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678120) (lf 96766956503088) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 14967070875) (lf 3326211)) (node (node (lf 14026924169) (lf 1135009369001230394) (lf 14026924169) (lf 14026924169)) (node (lf 8120639529) (lf 114358739402766) (lf 8120639529) (lf 8120639529)) (lf 1108016365720846502) (lf 3408215)) (node (node (lf 87421577519247) (lf 129754385776748) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 103365905432624) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 878296495538143256)) (node (node (lf 10920724719606218145828) (lf 76974941323272) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302181903) (lf 8781532981377116962864) (lf 5302181903) (lf 5302181903)) (lf 16443416757) (lf 1035935128356700206))) (node (node (node (lf 13221798021) (lf 1135039060579942512) (lf 13221798021) (lf 13221798021)) (node (lf 483379) (lf 792723703766319140) (lf 483379) (lf 483379)) (lf 140202833862815) (lf 3227941)) (node (node (lf 14161240211) (lf 1080987063925211232) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187765) (lf 96767359221808) (lf 106115557187765) (lf 106115557187765)) (lf 131956697792680) (lf 3408231)) (node (node (lf 532505) (lf 1062939679999754276) (lf 532505) (lf 532505)) (node (lf 98531217821735768159698950) (lf 96768029491236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175194321) (lf 878307491057238046)) (node (node (lf 11879653513) (lf 1062930885047582728) (lf 11879653513) (lf 11879653513)) (node (lf 1513271053890756680) (lf 8707800059272789360708) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8523833403) (lf 878307492936286266))) (node (node (node (lf 40134926082057) (lf 8486457129393218813992) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322458773) (lf 999895883695505456) (lf 134702322458773) (lf 134702322458773)) (lf 1843409) (lf 3359035)) (node (node (lf 5838725143) (lf 98415418064904) (lf 5838725143) (lf 5838725143)) (node (lf 4362592303) (lf 15838904428) (lf 4362592303) (lf 4362592303)) (lf 68727060930605) (lf 3359091)) (node (node (lf 125906229436579) (lf 15839158380) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646729) (lf 8707863092075386617892) (lf 1646729) (lf 1646729)) (lf 1007667) (lf 900827139132686376)) (node (node (lf 1062946280693858444) (lf 114358336749576) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14295916741) (lf 139104664527037) (lf 1035935129564659776))) (node (node (node (lf 1155211) (lf 9297996778346138517550) (lf 1155211) (lf 1155211)) (node (lf 1466519) (lf 738671712278970382) (lf 1466519) (lf 1466519)) (lf 16443613413) (lf 3211591)) (node (node (lf 101715094446217) (lf 122057804316766) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 1071986463619268716) (lf 17114325151) (lf 17114325151)) (lf 69826572574823) (lf 3441021)) (node (node (lf 6912598055) (lf 1112511166905303108) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 122058944790596) (lf 1794187) (lf 1794187)) (lf 2007157) (lf 1008913530458210348)) (node (node (lf 1071961176731410574) (lf 8191291192222633558024) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14430052505) (lf 17114833137) (lf 1026937276360065108))))))
set_option maxRecDepth 524288 in
private def p22685 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5c19e433b862e0cea046c07d0119094e11e8252811301f40444339862e0ce2359c2dd17bd19c61238c888ccb2f341c98bd08cc719c4331464b8ce2192a004c665001118e6332863886cb1bdc1b246a38d661a8a35cc6db0d711a1636d86848d6f1bf437046a98dfa1bea345c6fd0d6d198637e86608c9b1c1432646818dca1a0230fc6f50c3d187637a861c8d131bd435445658dc615921b2c68906c91a1e34583648c3f1a1c1b240098c3e002230ec61d0011330e1b5810c97e30e7c03e8bf098cb00cc197444780fe111a5f2c2e918c9215e14f8856821f020c087410b8106042a088c0830221044e041811282cf02040b3409581020252425c29b10950af612382bc8577091c15d45fd8b5a17f2086c08302190f5618d83d4810b01fc042432d86320cb2060c24b01810996122826497c716bc5f1449f8b5e127a0dec591037911a618e846886570c64195433386320cca198c31906610cbe18c832e829b09240a643f58b620fd245dc5a511751b4e18c8be48d5b1b4c35646d58cea18a2357c6af0da9121623c84850af932fe0288cbe9983124425c4cbf80a60a3265ec4c30a21304e609819e99773014271462d8cca18b265cc347077532de1ad840e996b116c30c417783720a320b7c177002205ba659c31117af0a8c15580cc823f047c1464bcd979a0e6c1ce8bd68cbb0704146426f84de19c432e4cb1803e034a657c2a9062132b638486eb0b6532ae1f083e90af9300e20884bf180612d2641c4bf097a118c24f4a698122147a533c319070a0cb21c8cb71073e2a646528b7107360e4404d8a6687230e446528b71073a026c5348a3108b2320a654c4590795329e1eb8410991f0c6401f832e98f7020c63d45f78bee07dc28f4c83883e0494040810d021e1124647824b19051bb63aa8779041a1dca360c6ed0d81195633286548d97002c36543cf879e15f2652cb7107262dca370c6e10ac9328e01a80b901a9328600b81708d97005c0b640698d961bdc348406780d200040334c9d8aaa0e1464e4c9f85060c4264ec34f079531162aa8c449937060c0fd42b9848e0ae264cc5f508b6325e29e861298ff17d463f4c95863200cc1ab832e979b2f445e683a117912f461cb839517a1324e0108382992303c40674c8f8bf61122646c56b0aea1782645c5f50a3d32262e282b8990f0c742be4c8585560c42641c5c90571320629e85ef0a3d18f6369863c8d4f1bdc3534c7f88b6112263ec319071a00e4244832e98f702e420f810c98f30dac1b38c778b6216b42214c758a821472639c5450a3d31c6019807a8bb717542ed857c98df0f9c0674c6d86d20dbc635c24b04920092329c6af0ca531a60e080ff00f5319e0be8bdc8d9f115c1df444b8d5e1b3a223c38d01090ade2258373088d098e12382c504ca098c15b803b02ba02e40124c658b76169c28185ea8c5f18bc37a862698c712740c9468d8d1a0d92630c6750d2118ae372862a98871524277470398861c0a62fc63118b31bdc3654c1780fe020403b80aa86ef316460b855506ed31761e3840e86ef0dbc03f837701020f2c1ae80aa98b709dc139812c98b3117c60b4c5780ea02aa62ac66718a71c143814c518c6219d637b8674989f14fc1e54c4d8d021b94319465f8e0a197a2dbc5a50b6d312e17d81f898930bbc6244c1f88ee15f2099c13304a1267e60f899e9893060c11281f8988f0ddc1b78c4586b60f2a127c23d0b0e169414a824e98630bf428e469d8202034a00dc5a50b0a2fac2da8c430d39003600d800d1862099c165817084a308f4128469b8dfa1a6a61ccc3901ed310e38286e698830a7c61ac5a5186930fe61981a28c931b6c3244c3d887e18ea61dc66b0dd71bb43754c398c421bc2134c24504d130de28a81fc985b020c1238c2c986b068c2da8c338c921b6c3774c31848a0a8c1324c2f853e169411e858702a2093e2da824f0267195c374412f825e0a0c099466f810601fc50c46238c4619ba616c2ed056d1b7e35086c38db61b0a312c6250dbe159232bc6fd0cad196e312865b04dd191e37686468d7b1c1435e46d98db61b62615c579051930a624e828c984f16741334c258686237a31dc0ef05191886310863a98430d246104c23848e16b42e4857c983f307c5be8c21868a2e1260fc349183b0d1c5bd4c1b848a098a133c24504cd3066080807a982f020403f80b0982b054c0cf4c138d7a1c143214c118e0a1a724cfc07f03ff26844ce8343133d07f60fe828103fd303e0a38192981b091c15c857105190986122826090af0a6c14a88569817091c15b4c098b2e17825f9c26f17e6199a603c30f06160a32602c6cd0cef1b9433b4be580722f92327c70b0db6193a601c2ad17cd300618a8471064d19e618a847100560c9a320c6790d5e19025ffc2fb05192ff60f4808a97f7107c1c14bf9805606641a28bf7808a0192045c07d01151a7e1f785650d3e1bf4370467d8dea19f25fac52909c52fce382865a97e301240454bef8dea18ba31fc6e50c7d2fb616e82b1847e0ac25f5c3cd07dd2fa61d6852097cf16bc0c3828c82cf0ec404a415b82b6059c0124be5871a0cba28bc5ad0a2e2f8e0c7849e97c30fd40718410851f118423a41bd851e08f40ab824e835b06f40d6828c917716a42d588ba97bf0a3c1824bdd88c2125a2d9c5a50b65212e14782991095) (ReplayFast.packedGroup 6 0x11c08b8088998f331c0314ca1801632826f3c6b10c7202226f2cd4900c9378e12d816c9bc306a40a3816c9bbf11441ca83bc9bbb00cc1984ddb823636a263ac3b103e631d26ecc3970a4e0ef2649c08308460ad46494d83873e360a647c385191d159626184c90ac933a6241838f03b23332045c04917de19f4674808a9baf00a41a483249b0719f45f78049067202241f68d829bab011419d4dd38ad60faa6e8c48309e1373e05f83d49b9b0e1c22e854f0795372e06f86da8bd316ec2f44dc9871a0cb26e3c075055a041a199c039066535566aa80629b8b1bf42044dc3808a0d140314cb1807632c40ba4dc1833e36fe61985b49adb094c32b86e91ad936f6021839917c218bc6d24dbb846e12fa6dcc3c9097d36de0b981dc9927324c0884db586920ee26d9c3970a560eea6d8c03b01a6007c0b94d3185ba34c26d7c39f067136b62c285b49b57032406280249b53010c66380649b4f071c5a04d9d819636726d2c3490052018a6d1c53d097d332e122824b199535960148027126914e629c8d649b43039c0124d9f86fa0dcc2d785ad0a4536762cf82668abf314c2d382e91ae6157c32d4d9b98c20eea691c5871a45366637586d69b2f197c37c4d9586be103a6c9c393077536461be83731b1f16bc2d685189b1b010c0324d8b807603326c4ccbf00f5313e1d48c4e9b0f130c1cb861e9b0b14b41de4c738bea31ca6c1c1150889360620a839506c935fe024833a8673012419c4d7d8686352a6bdc0ff04af095c0664d79808a0ce26bbcc61064913de2c185b289e313c41b684f697ff107c0874189804a31ac0c4828c8af315e42b8818f17fd35d604881349ae70ba42f54d718016005c0ba4d6f86860ee26b6c5870b6935ae2df82b08b1716ec2f542998b160a641284c65870a31926b4c5851ab10d861b086930775359e1cc83bb1aa2022a6b2c4cb09e9358e2a58d61870e0f2a5f4c5f517d1354e6a386fa95572dcc6a98aab13b1311617f85fc9803311424b4aab949e30041c98399172a02645554c0198022d845bb81d315aa357e01a808498030d046af8c0116c1357e33b86931a9530060148c011682072e01b81cb010935761ea8cee9ab718ac6484417808a105420b46598c921962690cd2117d519160cf84750d1619126acc5b51aaf30ec1824d559a920ee2664c3ad1991331e66386269aa70d545b74d518c721a626a7c61f0d1d35363478bef17c1352e22b83b89a9318b434c4d478d021a4a6a2c3af0889350e62c84e28ca32fbc32846d18ca60882366cbef1a55195600a807a8c7f107c09a41598cea0c92002c6cd0da218ac31f865502b20884002813f00c13506265851e98a300a41cf834517c231441934d3f824a31ea049c37301262faa693c59d1a4d34f600280649a6f0d140148d368b970ae42e5838299cf339c21d4687838e130c3438d1a8c8319040ac4d3b8c5a019269cc45b081534de5fc8471190134d6231857c9a6700d41c68d048d0f112c3434d3184de1bca697c41d070534b60158471065134ae024839f0111324601483251922018a20bc419082e00a41a2833900c603746954c9187ae3242695c325064e0ce419d83db08c21a7a694c2870269349e0b48c1a99bb0d6466e4d0586aa3412692c1e9011933de0888cf702192ff61d28bfc9a470a542da4d2185ee044268fc6a90ba1347626883de9a3711c45fa4d198826187a5fac4c317e919760d7865c9a2f041407e828c9a2b0a9c1324d1386421f72688c1f503ee0a32687c12902560a3219bc3ed066d343605c81109a170e0c08885cb05713426196832f08f20f7a23ec15f00490cf619d833d07360fba091c03f06d6108c210847d0665047e091811e9a0f044409186709a07340c03d4d0587ce0cb2681c1bf0161340628f84a10a4533fe08180fb05191a9607a826f0d4933f608a8088983300bc60c4cfb8746046c0444cf987e20f525fdc08317f533de17b867099eb010c0314c4d867631340444cf3871e076401b808499bb0e2c66e4cf1819a167c0674cef899e13342be4ced819a033c675c59f183533a619d81e309221472673c3650d5533960ca806498df00f46374ce187163382671c01f02e133862458c8e81af0cec6268bf081a3035c00780d099bf0bd43384cdd8902319266dc48119b30d543694cd7807e122c1994cd58c3618642e085fc99a70be42e485fc983f11fc60f456588ea1ae42b24cd186ea13ca634c3a518d13336265853709e50f9666684cf099a0f7e1ef83e50af9333e2a6848309e5322601983e7191133361c5854d090213ca665c03501a933262fa8442998f2fbc0444cc58b360faa65cc57b091d2fee1d68bfa99130d5c1964c818daa0c9a634c04317f92f7e0a48bde98cf17ec1464c458d6e1afa334c6610cd10cfe1f6833e8e1f1054346466383c60252246c6630e1d11f623e848d0af92fae05c810c97c3010c0444bdf88f6126c2344bdd837601ea5e8c449179b172417c82b88e0b07a45f846fd8b622f8237dc39319710036151800c8bef0ec42fb46f788be311237ac4d319011b960178c688dc716a463346e18b522f7224cc5a90931125e2d48496864b0c541924329862a0ca2191c31506450c9e18a832687df16ac1f746db8b562faa2dac5a50b6917b62d385ec8bd3169c2f445eb8b4e17aa19fc317067d0cde18b8336867b)) (q (ReplayFast.packedGroup 6 0x1a4434786930cea18ac0cd8029064e11ac6eb83d70cfa14b401b816f15aa2c445b880b9008a32420b7c1d50c4a339401b81d51cd20e5c56c86fb1baa06542488abd02de338c12a8ded1cf6330a0cdc0290d2219d4193846b1bae0f5c5bc862515c1047635d83230a5a1b3c27c86910d1e1a4c33a867d0d1218ac31d8029064e11b46eb858f0a5a0e4422b83d9128e252c5b886fb1af2375471a84170336065c37080f30d7e1b1436386b70d4609bc1f785e7023a10f231dc03703aa00a43488675064e11ac73486930c5633946eb83d719621a3c33e84f90a5a2b64485890f07261bec6bc8dd51c6a06540cd819707da1b8407880f302de05c467186c704aa051c1378abd023e0b6c31d46bb86461aec5c9814f12c225740f38b888d770c8c6c386bb1c3e14945d88a690722352a5d8cd7d179d29a61d885f508b637b41b5836d14d2112235dc029029e13e4347867d0d2618ac3488675064e375c2c784d90d762ec26c3c6cf0d2219d46eb8029064e163c349862b0d1e19f427c814f09b22e2235dc6910cea375c01483270b1e11ac1eb86930c561a3c33e84f9029e189457c84d9872601146ea806506c7065c14743238646278c1b089ce8647278c29686cf13c61a4435d8003136e276422b83151b0e0c8c1eb8e0c86470d8c33a86a7064613642174e0d9cb627126c3cd8113c234fc4e246bb8d2219d4192832707ae11ac4db89d90c4b00dc0ea825b0bcb035400f81748acb096405a44959c1a124e36186ee86c314b41b041e7805236cc3488675064e0c942c786930c561a3c33e86970d5e14ac1cb8e351baa35e4249849508ea03d407983cd0d6a1aec1378565182218940f385110bca0fba147c28f0dc21af435a4259812e361a07fc0ff04b1361e7188a5497bb00c41af8bdc876f361c1db4cbb805611c40e38cba97430e4c1ca8ba09c63025c7184cb58bea32d219bc40d09220cda718ca591c622932745c35f183138c673a8a53072614b473086910cea19e47188a3c9d0f1a8c36d4e318376013c1af8c191439096612c8d8a82130d7c71840b781f202dc07740e581ca042233bc5e319790d8633c802b08e2071c33b8361197539c61eb832291cb110430b41b7806206dc73848e191c223941a2898891c30d241a188e09cff238c1a289869ceb39d473f8e869d1311341fe84489d0702e401b825b1bda03341b5810317d6023c7414e87970a0d144ef4e85823e127473d4e83817200dc040836906d600945f58147023d39fe04b8e7e9d03345c2084687862a1a1a73fce7514a939f60d7849d097939ee08f8091181d361e6c3868e9cf307546324177835605da73ac343069239d44ee4e7781e2103273ac0970686294a739c49d181d39c612c816c9cdf02e40674e6d8172362a673c41508a6339a72ac41f1ca939ae23881c709c50bde178831082130bdc084813088fb05ac23e4ce3801e338a734c245049205d2672c04119ca3282733c36b06fa13d2205c43f0882102a094c05502520fcc05b80fb01dd39961ce8d789a0f02e46838bea9963096c658816f01e206540334dd18a9a3742731c24b048e0442730c3430775364e1a18d929cbf117c1e54e5d88b2112272dc0b90076096c06a4c61864a31841df4e598026008c0b64e57875e025272ac0b90225394e2ce8c1a9ca316bc25b4e4f8a3e180c11d4e4d864e318470f4e4b84b605ba320c02b0c8135a614d8d689a130d546844ddb8746376a6bec3931af90ce61cf83389c93160c2da4d7b805e35ea6bac2fb1ae9333e0e68cce9bc300c46f04e0185c237e26bfc39f1afd37ce1728df29b9b0e9c6e64d05807a341267cc2e51ad5106e20d8cf8997732ec1934dc9859a38026cec0391b910cce1c6833297bf0a9c6ce44d189a22f7a723c3bb1c8b31841934e43890639061af84be9c7f11ac25f4e3d85ee38ee07081349c730bbc100450f8a52143a71bc415087537f6281843c84af040c12b4c31986214626f1c0311bf9319601d8de28d330e6418a807d04860904021834900520eec0048698888f00e4223435386a6319271ac0451b4938ce1c983471ba9346e0e38d1a867f124419f84449c63345c03d4e2f868619e2716c0c30049387e1ca8e1e9c57010c67d4c878636321a714c0b91921389e1aa8c7c9c4b08145554c8f872e149c1dd435186a212246474e23862e10541cd861e9c4300e41c5835109020cba195c4810655335e1c58cd69a9b0e646a68d4a8c8319041934e1f88aa0ee219cc3450671379e08d83a308a610546f34e1d8ab202aa70dc3991a9534ee69d867a99bf0b2466f452185ca16fc28dc2b1091a17aa1bac52106ea146a70cc38f0109385e05c810a9c2b0fcc2224e138b220942708c08300fe28c268ac59f01963452707c17f0a021b82006c59f01960032706c5831c170a7c2da4e09854236b2703c29f0b6d35662c38d589c0b16042da4e038b1a0942700c2a31bff166460d46dd8c461b726fec1b302e137ee629858a9bf316ec2f642f585ea0af26fbc6671beb314c2f54df38b7e17b26f8c2a50b3a0594133408b873e022a2a8c5510bba13d26f3cde708751ac631c86b098d309540dc816c8ca331a40f48651043537b601b8dec9bdf115c1de4ded83aa02126f5c2ad03851bee02283470df5379614381c28df7379437d4261854e09826f4c37b0049353e6a783b6808f) (q (ReplayFast.packedGroup 6 0x23541d988d70492081405989310332359408e89810a5a23aa486c8d5040a0ecc059891f1c3200d4486491f91aa081412488d7076604744c0893511b614b40cc802711d71bec4bb424991ae235410283b30492091401b80b311d605d4241891e91d708140ec88ea923f235410283b3016623ae08e894e91af092412280391292235c0ea848902e9235e46b88eb009e246e31f892491af111c49888d711aa252466581db004e066448f891b0a5a1bea665c3e7199523564a18e7b11a923ae03f8319007231aa46ac8d51209237e1f38d9c91ab23ac05188d50732249474380490086237a743cbef048e092c0448cfb125b0454089841f12b523563478e870c7e235470d834712593a1e05188eb91d618fe13d827f048e092c085863f1cc53a0e61288db068e25da612c3491849362e13e827b04e209fc6c548ed84fa09ec138827f11d939ee4a1827d04f609c413f80991b1514ee0f983b1099614ec28e4e7783b63862738c483097d300e2fc8c029cdb02e415a81109c97018c5294cbd83c632f26cdc59d0af933260da8ae480c702640318d9a964711ac73844cd890613340b881471991018e04c8a55149e0e741a38d4b0d2618ac3478e4b16460d541f38e6d14aa0d1c33e8e6507da011451e802700c539d62448e73807a0f9c1aa833096472c8c5284c65807607240da825b01aa007c6324e6d836a122449f4b2381322954014804506860e746a586910d1e1a4c33a867d0c560c9c719806508d612440ca8b229cd30d546ce4e4b81322872718c44907ee11326a2c41f024a3512672c04506861a4434786930cea19f431583271c6601942358491032a12da1f2c48119ca0f941954e2986aa12e2706c5f10af9373622d861a86570e2c1aa832a9b830d1c5be4db58206047a6d8c29f033d366e04e8998921f1dd40aa878080d301a448745e78bce19e2476c8ed11d60a326c5c8f111de0a324aec5af0ace15cc4ae4d8782aa093a615c5711855320e5ca8c828bcb096c01d85e4836318fc08841a78362069c14645e5864e0c9423583d70bc935be1c98d6e9aef06240c6828c840709d41014d3d8832187a101c273040534e61ad8dcc80c739dc0314ce5846212fa660c46b1981332624f84b6998f0e8c4a54cb182021902648c25b18ca007c08080cc98db32842d14c138ba615f2604c11b1a552f3e1af84b883cf05fc37081e70d892ec65ca8053190507c6179851e83df07bc0f84ba9861a09625d0c245049205b25cac5af097907c60f8828c96b711ac34fc35b0d3d2d3e0d684be825309140944b3388b63322534c55714d12c8e2ab84b68bdb314c2f64b1f80ae39ca572c557097d29a6186823a931b0fcc664496d853e37024b5c281093d25860e4823a92bb123c25d494b8086331a4a3c5ad06e9250674386c4927f0724725493d8b5a1862272c4c30a4e1392487c4c30a4e138a485cd77077523363678595097d1b561eb81588d9f12fc25e8463091d1b1e24386bb88f615f235bc1030b4f0fa4208450d8b4e16a4286469f8aaa12fa33dc45f0821190612d8e6c8c770c24312c5f90c31179e29383971b35168e0808bdc85870bb416186708acb0c740a4802489b30fd4206446d88b60fcc6ca441b8b2a123a20bc5b7077f1c0c2f5439187da1032137c3431711096629e8cb482530a8c146411d9cea096408e856516ce277c5c7826f13be2b6c5b98035025237b4020804518da2ccc4c48e82825300a409486d500ca018c0ca80f1064509be1378b468647096c73c801f1b150ade261839d06c909be014867908e2071c0cc867b0c8218b469e41e78d46372a0cdc3db07b21a7a0b7c6a307dd019e12d803701a20354078801f00ce065473c4129864e0c9423583d70c4902ee1f080ba823b096473a8565023a04a40b7839707262e920b7c11d02de04a40f382b7033609ba15bcd4b0d2219d433c8ac71a7e2c0a0f3c11d02de04a40f3803713ae00a413786910d2619d43158dd7064e0f5c23582b715a6189405c8c91008a2e5215bcabf0c4a2c7a137ce1f0776149c5d441e795a634fc587412983ce04740b78129174213e415b8d4b0d2219d433c826f169d0ade27c814f1742352c5d08b6504df00a43488675064e1a4c315868f0cfa01146ea8e3500ca0956371817d01ea304a094c16f023a04a412a839316c9097e292861884ab352c0cdc6910cea19e459f412983ce04741d8819b072625b44b5845715ca04a412a8691077e149426885f508b6326430c826f056e11241f8837d083a176c2fb85e118120c440bb825f090e040c6d8426f824a2c8a12ac39315ca00a433a8dd7064e0f5c23586251729066e22b8db50d221a3c34986750cfa18ac6eb83d703362d920f3c11d13ad05be08e8b6a817702ec20d411d864604740b7836112660c8c08e816f0a5a1b3c34880290cea0c9c2358dd707ae2444312894c82df15cc2b3828904f216bc014831f131a05bc0e1848f1282066437d8525096d05be46685a30052053c0f38d7d0d221a3c34986750cfa18ac6eb83270b1e136208ec323023a05bc29686cf064604740b786910cea1a4c3158361168a0d840228ac5006a38a4580419b9c6a35e407883ed1a7105be0b78d7d171105be349862b02de2fe45c4416f80521a4433a83271bae163c349862b0d1e19f449e893f16b6079c26c411d86461aec296811d0d9e) (ReplayFast.packedGroup 6 0x37fc679805901ca057406180c71a2a09142e1807502c2048c04283891d69170e7088ea505e2057407280590c1a0a9c6ff859919e617842e18c8d00fe030c0638d15048a19bc091808506ce0da41c48eb308fa01ac75ac0b3023a2dba759c4bf194201dc04a80b28cdf016430682a71d4a349c25f807706b612dc05985f7093d057675282f1185a0394153826504c2041c018866f0ada345403b806b08121bf41308bff1d4e0304510808502ba00941b883790891217642e842d10c93a9e1b3836b08913a9615380590621384602c82a70ae30bbc1884467854e098460d81850ad605320d8c2a7030a00941308031020d0636178813082170bbc0c6812881830a9c06180c080b3155c02c40df828e05c202cc237054e119c2ce8e53090601642b885ad1d6617843094059854e08dc233859d04ca030c729816b0466384406f80e500ee042c14081b1010a02641b4805908f9042e06f8237054e119c729859d04ca01dc1ff840701ca08cc11480c31d4a128c0b58e11068204a47538c0f010a0264020836706d63a4c085844516e62dd46b28a8c88cf12dc72882331c22037c07282a7185601dc083835b018e3ad4042809906ce0da41b681ed185a016428f818508ce127a75ac0c3054e091451880ad1c2e044408f837903d93ace20380df9c22037a758c17b12d93aa60bd8ea89d5f127c25d40df8aae037a74fc4391b95037e74f859d0ace091425f830b0359006e06f843900353a7e1538c1b036a2e5474f4ead9c0e30cc6d84e9f854e306c1228c07028e0c2c13280c3018e03941198ea502e23a7c75381cb06d23aae0f684bc9d3f02740518e9e9d4f02b4518805702220de46fe4123888e048c5184ea5814e02840d88e9f821628c26aec4f51cce3572749c2f10ce1048e47a812302210f561ea85cd0af930b62d682f30251067614f8dbf033930ae17785af031e04a241dc83b107a11f2338c10b025906c61788e1714610306132856d0181042e0d8810a83db062c0f640e5854e0bb40728e9f18350ae6216842b0ff907b60c8818481cb0bb461682a706223a4c3388bcd057230ac0f6801901ca116c2ab8612981b36c42c08ea683db07b461682a705da0ae461583110ad209940bc8571179a19c460681850aae0a9c1888245034e08140a78d151d4a20243b788431d5316144b64ea7986616ca752cea30b0216cc37386ef18a619246d887570ed62f943b84ea3885a2012115c407097d07b615382ed057230ac1888bcd0ce23a4c11581ed026a3a8622d86129d273a841768e9317d6302a749c37306f23a4a750c2a705da099474fc569057138b67168b9f0a4e2e62716c52d0a522f02072c2ed181a04d4072831100ae0274012803b020d30360a38c0c9bfb11f47294185818e38b20c0c18503012fa60c1809117d137961568dc700ea3792104c2df0411145603f8e8c83f714540fd46ab823610541cc84570c621a44355808d1bfa37ba74ec65d1b11327622e8c9c9d3707742234e9386d63a4a68fc0431bcd331e31c8e2a909f046c66340d780920e7c06b4669823631fa24dc161109d06060c08024841308245f6866906090026120824300110f7e1ef849b096933be2c38d231827347c374447788ee33bc2ec847f09e111de27984f508fe11dc6094e9988ca05322bac5690aea123a74bc0e1087e04c26cccd990b693a562df85ea8e17117c30c46d78a0617ac29986d90e151b0628085330dae1b0437584970ab616d2749cc0b057202e42118d0a9d230a0413981c28b97107c5f58d0d024e37b42e54e8f9a5635446b74d5b8cea356a746c0391a5f354c1c683ad1a5d01a60348dd89a4b01146924e87874e0f2a697c3191a5e34226a9c36d1aa539ee0fb81669cdb108c21084849abf0e3c0ed8d5e9b3336642994d978b7a17446cb82b0982b05ec1038c1490f315d42bb83f5050e127a427c2a51bfd21362c381338266348a21ac435109a10cc4274435886a10dc43c4d659c3e354467d4bf799f635446ef4b1f804e06645fb41ab83562c7a33dc35b0cf5348604d8d648a7302e469040b7871e14e2028c051016d37460e68dd09c0b0a7c7024d7581c235d2685c0831a15313e22f8c4e9caf17bc28c49538726254c3824e298172107c08a810c9b6701242fa83ad01af147c28c81e30922035a639c3ad18e531f61ac8c7c9ad3009c0cc80649acb026408e4d618776352467a4d5586aa12f26a9c4d31a1134961c983471aa933960ec84f29997153c22f8d6099170d140454965807a259263fc3a51a492fa617d820094cf0b846b4498194d601245094965869e0f9c533495b884639b2057c11d015d254e2958bef0d1e37ba4a7c125089114e60ed85dd0a71196622e8c4e877b14ac1cb83bc84a7013c72b41a184a619640d041758076096c0ba494984260c1249ac3ad18fd039e1e980e7018124c6124897a925b354c7194925875a322a48fc09d023924361aa8ce0920b120471448eb8052339246bc38b090213ba46ac20504970ecc05a42499b16092446b88d5129e254c12580971209092e1a18393040a09f413d8087009207e4125863317de1a043478d7f1cc2387c6d984910a4a256c5f489648497091c12588ea86c30d0c1b048eb99f60224496892491b713b4247424991ae235410283b30166243412488db11d60472124c90d049223ae0ed89488493)))) (q (q (ReplayFast.packedGroup 6 0x676702829f187d037e0ce8581116e037c67c88ad0cc230ac3838be5110506762de85d11b2e1bfc17286eb116e3814431414d842a082c431885910a630ac29084ff10bd030e428887710e621ac702829f0b76160417286e70dde1ba462986490d5217ac0d185290ba10306008830902520b341658611061a048c1bb8403001a16741538245020e101c1fe80c304b60304755412380de10b43088011061a100c006859d05960b34153824502ca37c420380c70186048c0e183fd08be0a242b580c1065a06044cf87e8824700340808df081bf0b9427f8cf9091a162a037c01106120c34201800d059a0a9c06f88071012048c43081651be2031c06181810252070c2b9806f0299048e00882cd0806037c15f88990c1208aa06fc3d50c12004416582bf059a037c436889f1142048c183885a8247004416682bf01be1f443e7830d001a0a9c0b28df1018e030c0c081ec81bf0f54304861100220c2418682cd054e048c465858501be04a42d788c5033a096c0d481ed8202070a0d4c4071729067600882cd11960b2c43e800d054e309c6f88107029e21a402d821502fa067206fc011059a232c165887d001a0a9c0bc80df1be2041c434805b042a310206fc28900220b344238849059621f415380c7018607b40c080df118a21a41ba888f0a0208545b6412387aa0044184830d05ca16fc0d486e70a360044166850309fe14cc091888d1856230a299c00d00220b3415385331116219c0b2818300ea070a299c24518562f9c42a43d58c1218442018011057e0b3429983d50dce197c326842d119233e444e464d916633e444a4533918e10b445743d58022100c16686110b6616142c088b0860f085414f81230dce1bbc35e864d0c921b64183887f1856226c0be84ff0932068c2998347080e224a183c2150a0605ec17481ea845722e445a81a90dce381a0d4c65f19f106262c285b28217357c223848e81bf0bbc085818881830c6418e83691aba123a039c0b310ea02aa038c0310351003600882cb00e6032c6e38bdf054e041c03880df19420034671856500ee0302039c011059a0b2c153887b018e030c12d8865010a0c1c4538889048a01cc1ea885d04560404442430780220b2c43d80c710ca02141b4807f00e60cc412d822b046e257418348a780ea15ac0e14889802201cc16682a7048a22a41eac30907a92196039887b018e004412d80c3059a0a9c4448865114e22a2432c2a710f6030c063801104b62224039833105960b344328a4110ba229e6dc8101097e08e405a48658456004443d825b00e6031c15380c3111223044328db9114d219616582cd10ca0c3445148c18456004443d825b00e6031c15380c311120b2c1668a49118236e442ec86502a62172460c2a710f6030c063801104b62224039822b114f0ffc11c84be914b027c48f430790f601cc0088307046e08e409481ed0971228e52681c714792206440842d0852229a440c8a50856228a43dc011059621ec16680731182219243dc881054e041c6e380730456004451480a311820b3425d8c2b10ba21ec1038ae69183371c30884be9103371c0398011059a12ec25f8c2b0c2224dc454885d09c2054c460858303622202460c8c1085222d249bc2cb059a2192444c075046e315c0e180b5075615ac37b43ff816a247c05843d58c2222f2039c011061a101c115801105960afc16682a700ee01cc083825b04ba219445483d5038621740a983fe910b111c0428389016634845a143ff985a00441538077020e096c16582cd0612184c0948467078e111c0598d21126d0f56203807707fe0f54303888506b602d2442c0c3182e02141b4856b03da12da1eac2890186305c03b82450c26119c1e3808501660da41b5836d00ae0f540a5818490f721ec440c8890852221243dc42d08562202039c2a7018e01cc083487587120212437c3991ac12196432887510f52196216842b10dd2176432842b10b92196430842910c921d6214887487030e046f4437f86fe0de401248bd897e2f9c25a41a98352037a0a6c25b029a0612115c011059a0b2c11543d187a20faa2b5c36f06d2060202cc43705d637e2008c2a700b20044278c2810621119e03b83c701690cce7538e8684c3140c6b9422b8a9213c20d8c2071d61048e14f8dac81cb2dcc4f68347175903066d18eae80233a941788e11185a039415381230c22004470b810f04ca0dcc1be856b0b3a101c28f849f096900460608a3100fe09841bd836d045602140058011036108ae091805904c20dec1538a3100fe3a94693822b08ce1844203806b1d2212fa130c2a700b2384409186110c1e28c475282f1066609846938b7711570e3c2774261818209841c784f48667016470881230c2228c40608ea505e213544558261854e3454199807f16de098401b8d21010a0da41c480b300ea01ac6fe83671d65098603f82a704c2306c063856b010a05341b483891a42061403580b2915701640ae822b854e349c091861102c208aa0aec4d503b9048e75282f101ca057470b8123146122a64548429085622aa454c8a9085a22f2199c3331a4e111a091c15d0202048a646c1490af9170e03a84ba8247170c68a812302ba031c6168059054e32341c7838d1d693ade08e80b2991b02140598d2706662dbc08e866f8a92184a2e1c123185a15543094123854e) (q (ReplayFast.packedGroup 6 0x366a5f6c5ad0c292fa609780ee97bf1b642974ba7876a14ba524c31d10e927b614a8d6c933f0c6c07583f4931b0a842da496f8a1635ca4a7c1831c7125262de8bec9287210c724882e91cb2e642388ba691370c6c07583f508b62392270c4e10f12226c3c244e189c2137c26e882e926f0c7418c857f0b121604247882c92571fdc32687ac88f7038423d49138a0220e23cfc4ff0f3d17b62c08e0b0b760bac21c85ed0dcd243e37986230dad232632687b68fd30a5c464866b0dae1fa43e681a31866381236bc2970dad1fa614b826d0fd123be3f187df11970a7c702817d187d232637586471c0a068c0be88348daf0b743f4468d85ba0c1217ec2e90dad05460a7815083f70bf40fd412385e6048a328c0291b85133e267868c8b270ab432845518b260942233c29708cd07460e88550860f08b418348c7874e3272458c0351cdd07d61138be8835707d40d5408f811e3a12446c39f1b650ade18b82b682af22343b3875902ae1d523fec8b10ff907b615f81ec82470dec1bc828505da048a462c809064220ba461c7fb10620c8440548c18f3a0c843ca48b98e960c843a148b78fe612a43af48b585fe3a5a459c403027e1cd2458c321103122be4158321100522b618c831b0b3e0faa454c89707d5229e18c8a32914308347584153866a20ca0a8c31d063205440a987bb105e227e2ce848e83e30dec1b882ef03e122761ad80c29137136c3c0489986d2004c1198084912f004c01080cd08060352270c82b09c220fa44ac3191701224e1bd837906360a1417982ed0b9a307a447c31916f9144e18e851317c52236487815102a61eca445c0230026120c0b945df9536177c5b1488986f60da41b885370a3a129427748858b5a170464348838ed605543db487f86322e0a43ec31914a121ee00980191a05217e1bc885e90ef0de41b88e8890eb061c24f487386be02d2438c6311ab618ca436cd130fad125624a86e290d70dec1b4848319c921a6045868e90cf14ac73048658022190c0cf41a5853e0692431c2ad114d218606e82a1187216d242fc021021921762f785cc90b700a41a48e4c90b313ec1b2485598761f3a429c2ef04523212426c2a1109921460db801f01fd06966df81a4908f0a8461c8dac900f0284031437f883e0ebc4a74225844a0dfa3f4c21906090ede1cb83b689370b4424d422f855208bc18847cf85be0c12386c2a305960c42383c35718e10a4e1498e02834316440aa81a085ef316c17b46ab8a32063c28f44fd882a0e6403e84570d56360427e84fb011a1aee358843c834f0a340d38c0f031605b234ac5410bea096422d8c7306ea0c2c187837d093a2634146418d81c20632346c5490ba613ba2efc1e91705175e4518a58891716c420743d588a210541ca81f307620f5421e8115012a010419d8d471c3d0f5635683d482eb175c2ef8cd709160f8c6468174800f2fbc261861f000e2ff2330c27704e604d2328c0e105fe2f9a2b9c37b06d2076c2b984f483af0da41b886f682eb075c0ba464d852a2132317c37b063a0c6c1b884870946395c2be45d98ba6176464345738bae177c643456b9d2232ba0d4c199004e06a2299c03508ca02ca290c393068e352a28dc1cf088d12360bd820f1b6111f60bf850b0dc111ee178813488cf05ec106819e81130e640448d511c3511960e98e188883114420a8d4e8847107c08643d58d2a387a1e9c3ad16e90f467368bea830b071c0cc8184878717d45ba4381852e25221bfc2a90306070a1bbc3a707860e0a183c091186d0b9e0148c811b190b361af84ba8353010c6c6862f17f90616294865082d70fcc096415f879a0f720a6c43905d63a7c6fc86a30e1903b60768da082530d146ea410b80ae250c05388ee81cf130c1d2868c818f0dcc37b40c3874e32a203bc4010c3501ce6a1863080df155402b406b84f609c418840578492255a008c2e701b6196a006c2a700220b34165800d0b3a01bc03581070196096c03b80e7018e01cc0408309018604a402b818508ca042c05a89650756123c1c386f681cf16c42b985ad0812042c233861280ef0c34008406b80220afc18680770352039c1bb806a81cf096c0108379017f044450c406b80d60a9c00881a904b600340b5815f00ee0c24186806f057e0b34012815f02ca120c244847b06be0dfc0a68b950c261674122830701ce027c0968135017e38320a6c4a10aaa05341ff88f886ff30ac25e855501cf0ffc51140c386320c741bd848f0a92030203bc00d0b3a004416582a700fe00b4042806b06d201dc61380c3021501de00882cb005a02141b4806b088e01fc006859d04b611f41e8801104b60b2c016808506da0afc035800d00fe0da423e836b00ee025c184806f0b3a0b3412284090b62039c1e9810f026a11042e686ba860f286405f810f08462e542ce82451a6a0532115c31b06320faa0f6c16b02be1674122847d07020dfc09141a9801a0a9c0808c26829b09140948cbf0325048e2e68c8681bf107c68640c388ca0612060c31906d213d4247406f8806004416582bf061a184430483d500de10b409180c10b5e030c428887710e621ac4388e0505ca13fc6fd86e6818710b416582bf059a137c0a6896f1cce24ac68689128183048c037842d07aa1824008830908060b2c15f812902f2030402d80c309be053406f8859112e) (ReplayFast.packedGroup 6 0x16b460785ef093e05e452485f10be617242dc831903461f8c3ae85811c0a0a7c0ce8c0d0dde0d240a786d9187d068e32787cd0eda0a5c36b82090cd619b43c386470db2316c0d184d5069214d2327c581053621542da45ff845a16b418e883f10861eec60785ff0fca17cc2f7829b0c9e1b7428b8a490f4a1dbc10887cf1876381a36ec843053620fc1bd8369106e1eb462d84d503a212f464d87a5042214043e786dd0a61193e32787ad1a4e0a9425e47ad8b3a0dec18e80c102ca12f2327c5ad181e17bc3f2883f063a145c24f8a490f4a09d41088d2704762d822ffc22d107e01ac1bd836900260dc4304882507960ed45b98571861a0b2c27a84f0845b181c3028571045a193c2ff864d0f611a362cd822a8bff10ac2b845519a5a301473542b18f860c843e3422d8aa217fc15885710d1a01ac3d6813904590ac62b885510b5a303c2e4864f08560ac23d6c0cb11590ac62c0829b0b721f1416e85b50dce197c158468d885604fc396464f8856208a2b8c5510bfe050c412455180de01ac2a887e519260534436455d8fca154621587da860f172417a830710bd119e0c98d1685cf0384207422d85ce22e20a6c595110901ae0a6806b04590b9e44d8408845b1f540a187ee83d71d044cf87ec80d708b4301822d0c1a07ac116814d06d20dc41e5851300d608b43fd87f50fee0dec1b882e708ce1e4c28f8503041e082c3af877b1492126c3f987ad02fe348c37386bd18a6125c2ae826088cf08b40f58371029a0da41e5851308ce0aa42b8451386d2004c16785dd09e302141ff4467845a05341b88369079607ac18e80130636006427842e7845a1fec0a687f506e20da41e581eb063a004c18d801905ce13ac23384f1972a17642ed811d10a601ec05944eb863a13e427f8be30fe5119e154837b063a0c6c1b885710bb6363c4b842e7845a1fec0a687f506e20da41e581eb06f60c7418c831b0f26147c28189710bb2176c08e8aa908ce065452484b508d61654173848f037627aa233cc83058709d427841eb845a081411c8229046e1fd43c9875f02f60b0c3e082e30c061fec28185bf1ae6193c0f543c9830612f2149c23706f60da403a8c85016602d408e81db09e908b60a687f908561fba0a6c22d07921fdc14987fb05de0a6c15082950faa1c9c3d6860f080600343fc87eb01c603843f6814d0e810bbe3fb87f50ff6119c3ea82370c1e1fe42c085bb0b6a1b9c3748c530d522f943c982ef0ba2137c3bd870d1255119e3fb87f50ff60c0430a85b70dce1bcc32f862305c20c1410882170f261dec66f8d6b0f810a4e1e487f70c0218243fc87d50b020a6c2da86e90de6195c31184eb08ce0a9415687ad05261c9a275c205044e1f3c3c944678792119c03a87f7045a1fd430487d5053618043fc8581063a0c6c2da86f30c4613ac289848308fe070c61181830f821e4c108868c8a2708b43fa83c90fee18043fc86090faa160414d85b50dd2195c27585510dde1b6403a85130ef6085c5d1853513d222de4758d7c8aa3135426f877b0a27316c12887ac89d71fdc2c0829b0b6a1bbc36c84eb0fe9119e3fb822d0fea0f2430487d5053618043fc858108ce1fac2da86ef0db213ac3fb86010ff2160430487d5053616d4373865f063a0c6c2cd8c2312921f02233c7270faa1fe43fb87f507ae382437786e90db2195c14c87ad08ce13ae3f884db0fea0c7425a851714921e4c27c82110a61119e0098021019e37c21e4c7f7045a12fc11687f50ebe0f243ea860f0c121fe43fd85811c0a16ec37386e918a61aa45f2879308be0bbc11487f9045a174426a811d088312f40fc849d03f90f263af829f045a1fd410c83c90ff218043fd82e11aae16da1e4c301053e1fd418e831b0b9e38145f686150dd21bcc32b86230dae1f042e48c23181e166c3d685510fd508b61e488b70ebe1fdc14f86110c1618143ea87f90ff60b842c085b50dce1bbc3798c530c92188c700858b045a1fc42758304845b1fdc3af829f08d608b425d83a10a4a1c4c18c83130a261e4c2a48467041a142422088e4845b08b411a8793182a1dea45bc7f7032a22dc308860b0c0a1f543fc87fb053616042dd82e10b6a1b9c6298e010bd625bc27c879303ea1d0421c87ed07fa04ec39344eb8a4a182c3fc85810c2218143ea87fb042616ec170877b09d6316c3d68e0b19de093c3738cbb18a6130c2f54d5b900a1fdc190882c9a871c9c190872e9a6b058c24748db82c6236a3e9c2450b3215f23e5c7cb0fa609843c74d039a061eda68ac8311d2a1f1a689c599110a1862681c7bd063a09842f5878d09f213fc5f187b48ccf1acc5b98b770cce149c6fa4cf985c20b743e94ce5863a0c64274848e993b0c7418d85db193a15f266bc0130042033c5104cbf8de616da5ebc01300422f5a654c279050a0c4264ec379004217140888a309927165c44249ff868a27fa646cc110db505563dc81551059244e646891310813236281850b1065320617880e10ce131c613d8310986b0a7c0be8c3498b705a444f4c5786f60da42778d2709e930fe29a8d9909aa13e42ba85fc986f05f46d84c3386f60de41b4831d06360dc4010811119260b045f6857c985b19f46ea4c2b8ede136c3b54c27984e136c416824f0f65309e3db824f1079305e3ba824f0f0d227e18e8319113d303e18e831b048a))) (q (ReplayFast.packedGroup 6 0x5062c881410ede1db43b2873b195a01620a0c291034104f642288310f7a361c3b840eb802208f4309824d002208f430b861304721524116837906360dc407581bb05060bc4184844916ea2ddc5b08da703ba0fd421a877e81d7004411e86170c2608e429e8549023a253c254806f02ba0da40098021045a0ffc042870d019a08ac2b3857f081e19740758819052604f439a8141104504f62d986e70d7a314c137813c85271e8c390884d0f1904f64138739027a1d4a137c47d106e206c02c874c847b00441bd836906e209bc308823d09de12fc108811d1892147a137c15d080601ac008815d0c2a1524126829304de2e3a149c6150a92155c11681bb03820ffc037837b06f20da418e8013063602143df84710526167c67582c50b9a15f449d834312710a4e14987e3049e1eaa149c8b3049e04fc391426b97b20d0c5e9424d8026006403d8ae5045908f63088dba845b02d405985491a4105760358011118605741168557118a356c2aa8549023a08f4436861108561ff211ec06b0b020de4010829b0b6a1b9c6298e01086204e445c813f025e0a4c71e8110845b01ac0ae860d10da182c0a187fc837b16c4204415d8022230c6ad806b06f60dc4457815d045a21b414d82e1042213e46c7851f047a0c8472486e70dd2314c32b85eb0b7216fc0ce82b10f5e337c0de877c847b0b8414d87ff03121b9c62985eb1a2a16e466f819d0f021ecc10b8d58845b0574008860f06e20da41e5837b0422147c114851310a61042108c4bf149212d20aec4b51ab601ac46285810022230c2dd88af097e292427c815d0ffe136c2e886ff0df21bac6298e4904d6162a0aec42d1189004611e815d0022356c035822d115e16b418e831b00320dc425f84b50a2e292427c824d012a22e430485ef10da0a6c4608211021615f409d857f0526366403a83b30f9e02ca149cd430e51093611e845f047a10fc4cf815d045a12d425f801100d6103403a8593184a39fa11ec011045a14d41b483710796201430d82f305261042008c15d06f608b41b4853509de16b4035831d06360dc43e183cb0c36093417987d3023a20141548293096a22f428b8a4909f217bc2be857f0b3e215420780eb10f2208c41087b10f361d2439685a50b6608f414a86e70dde004436c852f0a620d0c0f28ab890f321e43a8813d0e6921e62d986ef0db22e9c399813d0e9d20663978819027a1d2a42ac7c302ba215443c842b103121e642a815d045a16b43e1824d063a0c6c40284b5149217bc2be859f08e2309a42ac15d045a14d42d687c3049a0c7418d8805096a29242f7857d0b3e15fc421882f0f7611c44f6480582ba08b425f47d3845a14d430d815d1b751f0e3e1845f08061f3c04e80a310f51f3e0ae837b045a0da429a84ef00d612fc11884e10f8b1f141a2834314011f164fd834917951f0e304822d02ba14d436e837b06d213bc2d6831d00260c6c00c845f08060474059807b0f7e1f0c25a81af093e17bc2be859f0f8a22cc3f147c58b1216cc37486570f8a1eac14a8e128f8b04fc32687228f871f9409f87368f7f1f7409f872e8dbb09142b7857186320c6c45445358c02057411685ad00d60da418e831b06e20f2c1268c930bb622bc3fe83b516e509361b8822d06d20f2c0ae831d063609fc13e84bf096a127c2fa83f5049201ac4c3834511c601d4207419d863a0c6c3e9415d82ba0534116824d0b5a170460787b7033a0da41b882490a6a18041e5424d845a06740ae814d021616b42e08c0f0b2a0da418e831906e2093410c82170c020f2c12485350eea236c3ac45358b2a0c7418c824f16e6053c2ee848e849b09340ce815d0b5a1704607864d0f550936301815c833b05740a6810b045a01ac41e859506d20c7418c83710c02180c1e588230fc60ed410c821716e61db43c385dd1a69057618e831b02ba09340ce86090dba14d42b888050b36308c16b47a98122312a29ac15d085a14d23c7c0751bd51b76035815d033a0934326845f0bff0c64009831b00422dcc1a1834913de17fc40284030b361a7606683ea8bff004c01083d70d3a2bb22c6c83d09be1e1a2b8c64d02b906760ae819d0a6b1934421419d82ba10ac411858d1a461ba432b829504a105762ff815d0c12067421587b0833b0dc4116836902ba18241e585ad06f6004c60785f10bde15c4151859d1836349c0b287ad190621e4143800d081d05762ff822d0b5a01ac29a815d0f56303c2f7878f0339057629a85ff0dba1ee42ff853502ba1b7611685ad181e17bc36e878f8cda349a36ec22d00d606760ce87ac8cdb09d41528c8282bb17fc29a822d0dba19b40b18231179a1ea42de815d04111b763db837b06d213d43ba84df16ed14d62ff85350f5608b43db87b9063a0c6c336878f0b7a1ea436e8c228f1f0c7418c820909aa137c3ba8163091e1b762cd842d0f5d19b63dc87b7063a1d6425e82190a2e193c3c64535845a16b4035837b06d2303c2dc85c90be617bc0ce87ad18b613540e884bd193614d43c882090f4514d629a87e30f7e16041718d968a6b082441e8835042214045b642098b020a6c60985b4833b16b460785ef063a145c524819d0fc220f43d0876b03470834327419d8b5a303c2f78a49063a145c2e4819d0f221e8c3c78757121e38120cec5ad181e17bc524819d0422083c3ae419d863a) (q (ReplayFast.packedGroup 6 0x23842ec827104fa070a117ccaf0c2906e60cf801d00b200442438483037606e40fb822f03da1862117c36906e2183c1e58eb683ef185418881a584f6048a0cfc20502160da40b2837b033e13d42ec801d172a01ac0df88e1014e23d20cfc2050216059402c8011063a0c6c0fb81a5033e167444f8b95097a053c2be85b9045e185411d85c517c613e4135829f197e188c3258db104de09b43f383810f1509be14f8db104da105a135c8450fc61e1c67c85eb18aa0e02117c059034a067c2ce820502160c7418d801103ee2e542be85b9113e053c25e806b06f6004c00c8371004208a428f849f050e05e4006807b1d5a20ec42287a30e6a140c17e805f068627f20d2c01100b207dc102810b02ca01ac1bd831d06360dc40d287550eda1dc43b5859d172a12f42be822f0c2a1dbc11484df0a3e1d5c281826a845f16e43b582050b8a1d6c117860f04521d943ab83b505f908be1728205063a08ec3ae8be3053613e46fb830483ef0c7418c82370c2a16540da848e834b0c64011801302da1db4466828a833f059400e805900220dec18e83190046004c1b8819502da123c25e88cd0b3618543098229061e147c24f8287033e0c6c22d83f5081a041c0518a20833f0c740ca805906320594011801302da12f4008837106f6233430a82290a3e127c0bc8613091e15fc102806b0032117c60c87c506423084620416580b200440b2859509da316c11786190ae201640b28595063a0c642768011045e06942478163097a0dc41bd82230a3e127c0bc8b9506360814085857d0b8a16e40a78c5b003a186422f819f0ee21d5c3ad875d0eb21dac1748666833f067c3f187d71d521e420cfccf9052e067c321864718a619ac3e586b31a050696008822f0c3201640b2859509da316c22d857100b20594276801d04de00441b8837b0b2a0c7418c848f02c60a04641851f05f607dc27c8b95063609ec2be85b905b60a0c1178619029e316c03583f50036075c059805b05220a5c2ff85b7034a1b9c6fa880a834b06242c286e7034a314c10c85eb10810a4614a876080371f8c3eb87d90fce006c39f426f802208bc02c81650b2a0c7418c84ed091e058c25e8b9518b60074235806b06f6004c00c837104de01ec45282910882147a148c619114a113c0e28379063a0c6c0108be3093e0a1c13e857d0b8a078405281110ce221dc1fa840305222c941a18ba300d22e92148c291052a083c41e88411022006c3a742958eda1d8c3b8873b0037215c00d420f841e08643c842918ec21f5c106879484df01640b284ed003a078469081d7016508be02c831d02ca165418c84ed091e058c00e801106f60da41b8860f04660f2c08e822f1906147c0f88440845f08cc1614165803a0164008861504660594117816304f6224c0ee4165803a004430a8233058632a402c837b06e2320c28f81f1062209c40b2837b06f20c7418d8c0b0b9a15f460f848703b905961bc80210f5204320aec37b063a0dc44298c850a3e25aa00ec059002201ac0ae86150c2600740b28163061a0c24386820b08fe15c414a420b863a0c64179848e82cb1854186837b06d20dc427a81650afe167424384a50a3210d421f88c9041620dc41c87b504de1e0a105c37b06e214641b484f5052221243d2878909fe082c5b6429186e20dec28c847b09fe09ac26f829088f70dc41bd85190f4e1e2c48984df04162eaa21fc94f114a0892135c36906e21bdc135443586e20dec28c836909ea210c422883d106a0c842dd84ff0ba209ac38083b317bd0c862c6884282cb0da41bd84f5063a0dc4060814f02ca06ec2528c170a3210d41278843108a20f441a858d064110d61b8837b0a321eec3de87b70f6a137c190c4ff17a60d14503401d802205743098b95003a091436e8294803b00440ae8615061a0c2402c837b06f20c7418d801d0e1a0b042e6857d05e7166c14ac29505633a8c42142958c9a0a4e3d7842d0f750076008815d0c2a0c3402c836900260c6c23b801d113e02142eb8787052319343ba428b8ede1dc43aa87590ed609be2dd84df19dd07b622f8eb6803b007400c802103da39620aec059063a0c6401180130b2a1774247823d02ba08140da81c914d2042c25e8b9518d207bc5f1415d80b2165418e83190bba123c1b483710dee057211ec31d063609fc14585da82bb1774075c3691bda0ffa02cc0590aaa0dc402c83691cbd0166008826f01d608f4137815d00b2165c008837b06d20c64009831b06e2008420183eb0c1612fc25a82110b5e147c11380b50166047427985d903b633a41388cec81d703ac02c426f80b209bc2d784b50c160932137c26f02ba01642cb831d0632004c18d80190042176c1f586e50202168c676425184a21f8c3ec87250b062182128c84b04a21cd409d875084a3160c27b86e70dd2314c32b82511a0509be0ae80590b2e0c64009831b0042091403784bf00ea1a72126c5af0b86122a075c60d097e084411b82a901d508f630c85570459068641687dd0536016c25f861900ea1cbc1fb85b7101a050637880dd0c4203da075c1f10a260c4202cc01102ba0de418e802300260dc411e86130c2e08e42a4853d023a08b402d80eb07f201d422184bb08f6127c1438179001a05cc09e8059028220b4406882f0ece17b43a540598f761ee43d887590e7a24dc02c87031c15) (ReplayFast.packedGroup 6 0x188c139827b0ede30dc41b427b89be1de43bb86d70ea909ce3b58c37106509ae404880309be1df2116c01b06f60da427a801106d209aa0e8c01b002202bc30a84a303a209cc1168bcc84e7006c0578dcc84e30be4123837b004600641b880210a3a064c61e8cd2845b0be42e4801b015e0dec1b885fd0a3a08b4048813505b20a1c11181f8845b217c17a41d18042006c00880af0c36101c00980d303a208b416b8b72845b006c057801105ae006c057861b089e1854258834117da11ac5bb82710d2219d41168e59122a0714317806915dd09c664783b91ade0e541e18bb2845b19e456441d18042006c00880af0c36101c00980d3089e1854258834117da11ac18d888b03a22dcc1248c1f0be217bc33283b90d2219d4193802b1591074600d837b06d213d400881db03a2059210bc0491bcd02be057823900221524109416586d20dc437b8872815f0594008840500360da400983710042085c2cd868d019a2f5c1168c571a4e021437b835f15560814057422d86f60c74165825b0181085e00d836900220dec277821716ee0c34109421780361384119801106d20dec277821282cb0594304801b0361084e1b483710dee09c20d8c2b9101210a441241a586f60da411c823309e905462708321094605440d287a109be1dca0d2c1b109be1e2c3be871f0b76069413041b19082200c39988330b7625bc0d2c7031c1105463b788090f4a1e240a88585036105960b28011080e004c01080cf034a0c3444c8a20834b06940b28011078a09c20d2c01106be059400d8011078a101c1bd83690c2213d411984ef08fe0694386846b016a116c0ed80210026034c5b989bb10b62dd20b2c01100360594309823906be08b2103c277193d04be1b48013025d059600d83c70c25006e00d835b002104ce37682070ed6085c3ae401b803605941bc8021026618641098899061a33dc51842138022084c138c35f1d6d04ce10981330aae3ada132c72d027e1f6a109c5490036059430c81f78bba07dc10985d91952226447a421384e2042c1028310817f09fc1fa401b8042006c00880bf05a2166420084070026033c132827904d209142ec83690032084c69081cb17ba02ca109c0210036004405f82d10b3210042038013019e099413c8245193902fe0088407002610041b4808519ae006c0108011080e004c20080cf06d202141bc82c7017d081e10982070f2108be57d89bf077223ac57c401b8022101c00d822f00220da40098021019a09cc2ea8a21157e028c5554273803609cc2ea8b7284e7008400980cd003608bc307860b04e614b42e98ac284e71f8409f87328037004400980210036101c066826f8492247200dc22f0c1e0594008837b06e2182c00d8d8f0a3e14642ec84ab06be0064010840707f6116c75b82af03de07cc5f4401b80220da418e831b00360a242ec85db04d704cc7128eb680370c7424f860b04d6183c1b48013003609bc139808505a6293a139c2311d6e02d42ec81d904f2070a137c4b70b2a321c4a68595063a0c642ee82d31d6e123c111896080370c7424f826b0c1e004418c807904de165413985dd05a6006c24742738b2a2534643426f8c1612da135c22f048e0c7418d82bd05760a142ed422f86f20084088822f059233da117c3791cc6008418e831b045e176c67b422f86d2004c042889711d1082e1028eb683db042c2ed419f863a0c6420d418f8f561d64106878c82cb063c0b285ad0b820674008819f0b2e004c01080d506be06e475b8099144106e61b48e250165067e0b285c10bc1063e2d6831d0636015c2ed41658b5a015c2ec415d910620aa099c35f002103ae1bc83710be2110a02cc05906860d244fc405993fe2f2200ec83f0fca08643b7401b839203aa008c3690026016400e8557002213a42aa818f003a01642ab801109d216542578ce50046004c0b681c50aaa173c292846b01d62ddc273844b0d2e2dcc6528dee80230da41b886f7003a15240b2815d06d2004c00c83ff1d6e01ec00d801105da3214097c2c1010900460ae8013003201ec0088617080604bc3f2842d0fad04be158815d00d60a4c2c38297026501ae3b7842d0ec1006e0b28eb702ba004c00c807b183204740cf801100b200740358379004204440dc861708b6100c1fe812f003617fc32681390e7906e618d80210c22320434688771b89067e0b28059033e0ffc0ea820a833f04740b2815d003a01bc02c831d0632008c009801902da0b54250853d091e25740fe86110612166c0c98e811d6d063e62d84f082cb01640b28c5b06d2004c27841658a9200720aec01d095e016200ec01106f60da40098019003a05940cf81b9097a063c30a861309ea057403d81ec831f05941bd81b900b216541178e591ce212f40cf801d00220da400c83710dee063c28f866d04d5063e1b483710dee047400c818f03f209cc135c2651d163ada117c1b9172a0da418c8371119a176412486f712ad07de142827b0bb106e613581c100ea067c00e805900220c6c0dc861303ee08bc22d859b050613620dcc1b9003a016413581c100ea067c18e83190b2a123c137860f091631c42ec426f80b20c740dc83190b2a123c1b483710dee007413581c11ca601d4008861900ae17642d88571081909ae0dc8059033e0074008806b063a0c64748822f0b2a123c2b5861908be))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe004837b06d20c6405f87f50182165c2cd83e90ff213bc3f884db15e9030605f814100120c640098019024603ac227845b08061fdc39382a1031a0bbc060807b177a27cc1c983b9097a1a3c2488c2c831b182409f87d4818302fc07584030e4e1fdc15083f70fda03043fa81410022321c2dc801300321fec177843900f61d7c3a08e070dce314c130879309d602442f580b305c208a43ea40eb818202fc0a08011190e002418c87ef031a324c2e287fb0f8207440758bbd086610dc0f540eb886203ac6f983f90e121fdc39386eb0341074605f81a388ae1fba0d0c2a10b6d063605f87ef08ae030405f81410022321c0c683190fde00242298bbc831b17c4309414186d20dc472f41238182002418c8977190e0c6c0a040bf8182002418c831b017e25dc0918c8702830fac0048319175a256c5964123817e0c6400483e915e102fe1b48371017e100c1e580090632048c49884bf0b3612f41b4837108060f2c1fc80c1063a0c6418d8c8701d606846418be3050e09d41408cd5028204041f5414187f2321c0758379063a0c6c00c83710042041c0a08095031a256c0888d071846184a0a0c0b3113202b2091c36906e202fc20183cb01820dec18d80750246050423b85d90462186c2778893190a15cc05a414186d20dc405f8403079601d409183f90182002418c80db02820d1c0e882110342321c1f489bc83430c7418d83710bde06840d141d180120c7418c859b091e129464381b502a608bc716414186d20dc405f8403079601d406d812307f20304004831d0632050464381d1045e123c25281b51c5a054a0e8c36906e202fc20183cb00ea048c0608141190e0c7418d821103ea17bc0d0c6f50bb6214c30c414187d2068206dc009063227d41a38bbe817f0da41b880db0796002418c8b7d017e0d1c0a0412380120c64741897a817f0da41b880db0796002418c8013003201ec6ca81c1037e074405f8931024608aa05fc00906d20dc41e580c106f20c6418d8211096a02fc10983f504b217d471882f112622f9a109c27f050608f464983110c3102fe18d81a3193202fc64341d184260fa40e8412381820fa46438013003201ec1b4831d06320c6c2d181bf091e174c23b861b0246004c010870d019908be1bd83710bde129428c421386d20dc406d83cb030d07d610881a38bde325a06dc0090632117c06d81a315e607461b4837b06320c6c1f585970b3613bc0048af50026006403d831906360fac2cd8597115a0024270823115c614b407b41a380120c640d0834713790686004831915e5036e22f80db030f002444740db868e036c0a0417b80922fdc08d84fc8283002418c89da81ef232441e40db868e002418c845f126203041f48c870b720fdc18e831b00320dc460c80db030e29242d186e5094a06fc37a85ef01ee22f42bc82db03e218542ed81a11bfe094207bc01900420a0c077809103f1036e1a3837b06e2054c0a088130e560a842db86e70de2314c31080f701b2036c3a28e570b7207d43cb8261102e17cc32e4141868e0cd441a8731054205042db40c180120dec18c831b00320dc42d885af0ace25e46c7801b130a0fac060848b08be25f41a388dd183206fc4b4852b02a7054c40840c186320c6c2b383eb003600244bc836906e2100c08083cb015f23741a3897c80ef05cc0ae8b5480371fd4004837b06320dc42d785ad1b1e1fcc3fd84ff13090046004831912610026004801b00f2004200dc011047e006c057861b001212ac1a0836906f6030400d823f09de004c1b88021089e101c1e2807708b6084c118822709c2147433280cf045d002611f80c1003602bc18e8615096e145c00487dd105e20b43b381a30f39002618e823f003602bc30a80c1096e145c004858902f630ac23884db0fc21e84450883c82f708fc06084b70922004400d80af0c3618542f1844f06820da41bd84ef02f609f40e8828b00920d7c22d8213140626cc1ea88071a42269a0e8c011047e006c0e8836906f60304277835f14010a2e1c98d6f1a8e0cea13ec011047e006c1b4837b018213bc1af89fa82f708fc00d80af0182004430d840706d20dec2778013004201dc0bd80cf15f105ee11f801b015e186c00881d100ee101c227834106d20dec06084ef0026008402e80cf15f501761c988eb0771002618e823f003602bc30a80c1096e145c24880110c360fec203834106d20dec27783130e321f943b78843003a1cdc40a87a5052e1694724858301ba0b7c0bd86e712da3104608865b005611c402e856313160024341833c84f708343d042738fce04fc39c426b853616d43818e00847f00442a485570425030606084ad002103060608077803602bc03b8010845b08643f440c186d20dc437b80c083a3006c0578011078a186a060c01b015e2fb418e831b002212c4251861b0c2a101c1fd88bb03a216746078c230b720304116826b0fc61db441e873510261f3441a829701ba08fc36b82dd02fa2fca135cc5b09aa004425880af04d608243ae426b8b02316c26a8c131c1508b645d801b015e1f9440487370ede210c40a88370fa20a6c2c2898d01ba05f411f8d308183006c05780110c2a2fb40e88c0f0be217bc332831d06361674611861b089e128c258834106f60da427a80c1029e08b412d835f042608bc102832104d6062437786f30c92) (q (ReplayFast.packedGroup 6 0x6c29287130fde182c30286110ff21fdc3fd87d50b0216ec170829b0b6a1b9c62985eb015f0c4c1048415076d01ae00d8009063201ac089801b015e02fc00483190a7a2eec1a389f6815f02bc05fc1a3017e006a057c3b300360e5c261811300de1494004831d06320c4c18d80af025e116c6f784570d221c5407283650bb61094412412f80120c644f98347176d044e00d80090632044c2aa85570a7a04bc5db8bbd17362f14536809712a62aca097c00906322dec00d855500120c645be801b0a4a377c3478bef181204bc00483190273025c54d412f801221f205fc60b0c0a184405f41138012116c18c801b0a922e042aa853d0aae149400c8371025e04e41ce8113173237bc34b868f16421abc5f7814106fe04942f18cbd012905060048319154a04ee2ef8bf08273006c29e800910fd044e097801b0aaa002418c8a5116fa025c06dc9531535030610687e2817f1fec3fc87f70faa01d62c0826a80d715245c0405f80120c6429e8b30803b002418c853d173d006e00d81410012030422d801d07da02fc1fe806b02261bbc3428371133e006402f809500ea036c1a583930b6200442278319002604ec55989f317ba21ec03d8b57014606545cd895302722f145e185d9111104ee00d81410012030422d801d07da02fc1fe806b02261bbc3428371133e006402f809500ea036c1a58319042e2a6a09cc52d1b0a071c399874f0d2e04ec36840db80120c641a38bb71a3e2aba03ac00906322ef41a68d1f1561017e00d80c1003a0ff418d800908b60fd41438277133e0504227831903c6017c0ca822701b6016c05a8075038621ac5be800906320d1c5db8bb9072a14b46c287330e9e1a5c09d8653043d036e05f801b018200741fe806b02261bbc342800901b60d32089c1890b6e0a8439440db817e030400e83fd08b601ac4cf80db0e661ca438d858503121b9c3748c530d52044c09c87248227183c30487370e7216ec17585d10a4e17aa06dc0c1003a0c6c22d83f501b201ac1508c390b6d017e035831b0182116c00d801d07ea0a1c4cf83fd0b62050400880bf063a004c00c807b097a320c28b831900120c7418d805f045218542ed80e480bf13e406c80db0e361d0c39d805f108d036e03a81370e661ca439c871d03120bac10c86e70e4a314c307858b0e6d01ae060845b003a267c1fe8751026e1cd200ec0c10226182430080bf081a0504008845b0036007406d8153031a12fc035800906f20c7418c831b00320dc4010818f015a025445a81111846167444b8a22831f002418c81cf01c901ae0358074831b0dec1bc801906e2008411880b3012a164c45a851d19a604420a9c0db022602fc206831d0a2e063411184bd096a058c3c740db803605040608009003a044c3048601017e103418e83190636036c28b818d097a12d43d682ad044e070c072848718460b5206dc6090c020da400980db040a021405a40db86f60da427a800906320dc403a823b025e036c27084a5031e14740a989f10a4e27da0c7c00906323702097c00906322dea03ac0090632279c5cc8347172d007606081130c1202fc206831d00ea12f428b81a7003a29a4099812e803b02fc20680751c820404082801d0b3a05a4133401d863a044c05f840d00ea12f428b81010182002430486010632007442f806b037a002418c8b2080d70684035401d863a044c05f840d00ea12f428b80fd0182002430486010b5a0504008845b06320bfc68b81351cfa02742fe85b9025e00740c781a10ed61db47168cee8343083c13d87e0825f02fc20681010341044e05f840d025e01d45ca81130282004418e831b0bb6069e004831916dd04be08981410022006c18e831b015e176c004831901c902be0048319015e25e2089c0bf081a05041b48615034e044c11b80b5025e371c6f28ded040d04be009802101f604ba089c141034e02fc206861505560044060845b002600845ca84bd0226320c1438107025f003406a411380120c64155837b06f20dc4010849d0a3e07c411488531aea0a3405a80fb025e044c56041a78c2a02fc20681410022004c00c8075172a12f4720846b034e12740f88108834f0404004831903a2069c57b41d180120c640dec0a31445069e004861501fa0034080807501820504227831903422bcc295883d0ed61edc420883f185e16ec0348cee8343002418c8ae2818302fc1b481bd06e20f2c00880c10361063618e85170791048e0518a50818302fc18d80c1190e165420484110dfa038c601837906e2186422482ab05e222f2060c31b063a176c2ec85690b820302075c9130f42244c3cf87a6818302fc18c80130636006420484110c321bf407188770556003442982f1062208dc11981a70d9d006e05f87eb0fee16143fa80c1003605042d980110dce321c62985b901d622142e287fb0f820984172879309d617aa075c7f9017e10b43f540c18fee15fc2d986e90d361bbc35c87f50afe006c05f87eb0012004c01080c107ba15841e687ed01d61fe421387ef07fa034c2ce87f109b611ca075c569002600840ce80d4818305043fa856f0036002418c80c10b2a17643f88af515e6137429684bf0ef608c457140c182821ba434d87f70afe02fc3f5800906320c6c3fc8af115e60f742138393079a1fbc1dc87ed08b61a3c1fe83f50cfa1c9c06c8d79108d) (ReplayFast.packedGroup 6 0x2d400ec15318b6002418c8b7b0032006c1a0800906320e4c035801d009608cc04c804d089e0ee4347867d1c6635fc4d8404d848a344c30d404b8632006c1a0800906f6279c719892d0d0238b4349804b154a223470f8b9a8097006c1a0800906f60c642fb870d1c3e09645cd401d8726006400d834100120c64102852d107a20ac419892d0776169427b84ab11b21a3c373876b0cfa0a7c19d804d0096196c16d83030e1a1f8200cc01901b2006c1bd83690182152400e836906f60364277816901ee315c151859d0036186c15382690026008420080ce81ef00741b4837b01b213bc2ce82450012004c73b8c33114d036600e8245092200642ee85d904f237fc2a484830282126c25b40c1825e050200cc01902a5007600e80af8036004c010807581aa1014066401d803200241bd836906320c6c48b891915ea17642a484ef03ae11fc57983eb00120c641b4837b0a92245c48c85d909de120c565801b003a0d7c4de401d80360d04004831915e20e4c48b89190bb206c422783b90d2618ac00980451ad2288c2328ae28033006c00e84ad003a13540728019107a1e1462d88c88033007400d84b1003a1244004837b06d20c641b88075003203041b48371015e0532060c51900bd006600e84d500ea067c0a780e50036081400c822904461e1c3aa811302fa05346d886190c96100420386f30efa382438f4019840a007426a8075033e053c248800906f60c641b8851d0032316c0e480d901821d5c2808b8281b30dec24883710a3a002418c87a30a022eba060c17d1b62190c32586bd0de6348c705878d0ab6140424b4019804600642488193003a135403a819f029e03943c3875502261dcc11d829f02fa0534280848d06160c3c3c580790c860a3406c855e80eb039400d8075040a03041d983c50c3608a411987870eaa1dcc14f817d0d81030603a80e50b521244004837b0632008c00c837100220304309861b0b5a0c3411482330a3a064c3c387890eaa1dcc6038e05053e05f42808bcd01b21b9c4c1877705c6196a060c075040a007426a80e50922006c20380c100b6100407b822904461de43c387890eaa1c7c3be8e0502fa1ba46068657029e0a6444f877481ef006c200840709aa0dec1b8851d01ee0544304823a81ef006c22d820506d208cc30a8aab063200641b881c9039e15d40568c450129030600d840700ea081400e84d50922030462d8223046618545f682af07f609c407b876d0ede1d74327875681ef124407b88430f76161c61a40f7845a23ba060c0e50f0e1e24465875480eb007426a8491003600241bd831d06320dc403a848f113e159c2b7859b03ae38b428c851d0362101c30483fb055e03041af80b2818300640108d11012203ba03ac01d003600241bd831906e2075c0088e2d1b1e18ba035c35f0035017e37b8e2c803b069c1b4831d06360dc400e805f00d601d403c85db015f1bdc008407980120dec18c83711b1e261203ac05f063a0c6c294852700ea0c340f6801b00120c644be83c5127901d6004831d06320c6c4b481ec80d7039441e878505a2232202fc00900360d041bc831d06320c4c18d83710a4a01bc1e3860b0bb625f463b853d12fe261422884150e2a0eda00ec491003605840a78079096604c40358557003a02bc02f80f70aae006c259814f09aa039414d80750dce1af432f8c5301821d9c3b787570dc205e413681fb0b161dc2060c52502fa1b8c24b84990e2e20bc3ce84c509c61b2471185e9129220c418387c680bf12440b0814f00f201ac00d84b301ca0de4010876d0f0e0554162811100bd02be05780c10ed902be05780f78fba12543ae40af82fe083414d87671c92124c370406b826212440b0814f00f201ac285801b015e18142038272815f006c0d88405015d01ae00d849102c2053c03c83c7027a130c292806b0bc603dc288413d80120c641cb839d176903de00d834100120c643578164815f15740a1826480eb250c49b85b480d704c400d8617080e09cc2278131092205840a780790a4a0394057806b040a113c27c814f09aa039407b86910d2e1a3c62c865317de139410d80750332077c004831913b62dec04b8705153502be057801b078e002418c8557173102be27c852500120c6407b869118b2139403a823516c501d62dd801b06821e1c3bc8711015e01d2098c01b092205840a7807909660f1c29280e500120c6411c86070a7a04f45b1830100120c640c18bc101ee1a5c329821d0442066409841838602006c1a080090632142c10e865302cb1a5c6478b7c827b1e2c165813c8263002418c8a7113ee025c2ef40f780360d040048319191e0eec1c98bba80f3138400d831d063604c403c82c10c36185461184010b4101e62708131096e08c400d807906f60da41b882d7044a147437b8009063238b407b4131896e08c400d80791d220de400c837100420b2c15282c50c36070c08883c5050e060c22d80b3026202520b0c00906322d0c0b284e1092212dc0b08c271086093c3dd41658aae002418c8b430046006c259801302e207540b2801a82a7002444a414186f60da42a484f2825f12b427a4113863a0c64009856f1742123a072c009063207141b48013010a294205fc0090bba0c644b989750bb101ae2aa81868037006c2aa8187022601ac0048319183a276a035c06b08aa))) (q (ReplayFast.packedGroup 6 0xcda000c537099613e41a1838f000200ac04b8d7d0d221a3c33a8bef0cfa0c9c192846b07ae22ac66681db02be01246b2808917e235fc0f38dae82bf2a340af8a8282c3329c19240018a6e132c1a18d7d0d1e000404b8a910092359404583ad16a100066be868f0a6e132c1a181610002059404b8a7f1aca022c1d68acc82cb35f43478343000214dc2658d5f012e2a4c6b283d3011505866be86910cea13e41a18327064a036404b8a8e82b7055c0ad83430a6e057422b816100ba266a0b0cd7d0d2618ac5fc899882bb05544cb415b82b60d0c29b815d02c2115c02e89b882c300ac1c783431afa1a4434986750c560c9c5fc846b199a076c4dd415d82aa26d20adc15b1abe2d8429b8d5f09960d0c0ae8d7d0d221a4c33a862b064e0c945fc846b07ae22ac4e3815f9162328c1538dfe82bb357c0aa89d082af055c0ae802b147a025c59f8b4b01822a3a0aec157068605746be86910cea0c9c192815f02c228740ab815d1afa1a441a18675064e0c940af8101005e05841eb8e6f145d05860b08ad30182025c5404161868635f43488675064a0f5c193846f020222c40b08165012e2a5a0b2c3431afa1a4433a83250d1e19f45f78393062e01f40248d65008e2fc46bf8daf009624a42838d3d033505860608d5f012e2a620afc3d702be28ac01781011cde28ea0afc15f15d2036404b8a8682bf0f5c08088b11652357c06c8097155903666be868f0cfa2fbc1a180491aca02245f88d7f01b236ba0aec3431afa1a4433a832507ae05740af8a3f158e04044588b0282bf03040af8a1b005e04047378a2c82bf057c04b8a7e82bf04044588097151105765258ad11abe2d4a0adc0290056273a07ac343008a3494719806501ea11840be828f0a5619120abc155136e26646af89d882ab35f42a488ea82a7150425f4151876602c2048c51f01223a9a076c357009e00cc1d88081191204041f38e730dca30641b681af095e12946c78c31081a0a3474c80ec801300241bb414d801235da076c00901d9050e00485ca828300240c0413f801231aa09ec0091a1504ce0048bfa826300240ad412f80120e0a08fc00906b200cc0dd807b091237746d5814702923aba089c195035e070410d811f0cc503de1af84bc81d700bc64840e9809e168a060c3990181039649f8b2318c9038673680dd9aa6342415a85d510b903666e581e50dbe1b82069c101116103063828d5110cd02fe2d78946815f24b40bf83470df621bc14e886480f3018c056404d809a374203bc037071e074c2a68ccf036a33a4266406b87260d1c6c98e47121624b434786930b1e11840be867d0c5611d41478e650ca21ad406e8c8c8073002401c8d53071a01fc0f983b107060e3401c83551a121b4c2e38d0080bf1044012840e809b0ec429b84cb03e607340da8e4e80970904121861c804b166c1e7402380520ca2010c009017200d4686810d0a7204d433080e101d233c413180cc803702e40528b470036007608a811b08462d2200dc45700920224747834111be2d0a00cc009031606440124013868e2c7a008c385069e313a004c01b06f60da4008801d0012004c25184ee802715240084009803a004c00880090a92186a004c019106a004c3ef829b0012007441b858100360fec40785b50dd21a6c0af84011001007605f8010802700440fb801306d20dec008860709de007400884d50032006c18e831b08fe128c6118835106e1ed43e485bd19dd004e008801b0026101c33740138022004c2a4801d85460dec1b484f50596315a009c0110036004c2a484010c25004e008837b06d2004c01080d318860c6400881a500122b8c00d835f0022006400d8009063226f424184b109462b2c0cc87688023006c00884a70032007441b80110046184402540238032007441b801100461814025c42b1035008e00c87df0036185c203813f0e61007600880190c1a182c40d81430fbd004600c801b0022007425884ab10661e0c41484dd02a500760088019003600241bd836906320dc400e84a3022620cc3c1815309be20dc0a685190096008c114805e8047004400e81130032006c251878310661da40a984df106e008c009819f02da053441c8215106a1f7c026840114ce2002025c37b06e21464004831901d62e0a00ec011003a13840a9401d8022394425b801d0026008c0b8801b063a0c6c0258245033a16646e485db0b72171460d804d04ea0a9c20080e5093e1c7c3be87870f161de427c8e0919f20efa025c0110026008c0b880090632055c5a1401d8026008c0b88009063a0c642e086030a2e0674099823b02ae2d32008c1d700120c6400e8011015e2bd2008c319003601ac0c3801d003200240088a6b009614b40608b968097006c00483190046004c41984ab094601da008c319003601ac0c3801d00320d04004802300260044347867d1c6635fc4ce89b10132279c29688330956128c0b9815d13a500460c383930632006c035801d068200241bd831d0046004c18d8371191e0ee41dd8079089e14b4008804b01b22e7c07b86130a3212ac2ed84a31b6d03de00483190bea11445cd40d9803603060e780990371012e004837b063229c452e822318e61144536401d830e006400d8009063200740258233009a113c1af8a6b00360d04004831907260ee4347867d1c662672025c01b06be) (q (ReplayFast.packedGroup 6 0x2fc426081e3163a017458c404b8492012c0518b3e809701244a9852d17ee01fc4998b4b1d1a2d22015c01b00260e341ac8c95012e3674545824915022a6448381648037011c009804b0036038401580a316c503865a1804908ae0d0c7478d65022a03840518ac718f62d42070c0a31605006e0248457005a0e4c12489530a5a36145fb868f17de34ac5f8811503c6006c0158b1316fe2dbc5ff842312a22e0c1598015003e02f432e8c630211006e580801b1589012e02580e10272056409c8a9a82b302745b1413988e205a2070c3b301c2247c0518a9081c32a5404e8b4c8097012c1b0813880970ecc547891f1685011e00981670096011c0518b6a808f0924023852512a608141c6808708ae00b41c9824906b232546ce815902e2105408d8c090c6a1ab40ad8b77087a178c07085af050a0a240fc837482e309241ac815912a60e3464a83591b3a081403f815b19122bf44908e8c82b7263c57f81651d35056646f8ac2808f254c1c98def0d1e2fbc6958bf1022a078c1c68c951636011c06c8beb15bd03666cf8e6c808f263c1e88afe805700ac023404b82ce056c00980d9009600ac09dc0a31739036e0448115027500ae0248457068605a40158d7d1d1e0a2c6b286910d1e045c33a8bef0cfa0c945f88daf1282383a025cb81008f0e4c6f7868f17de011c5f8867d00922fdc03e8457062e0d0c0b4802b051631846d7846f009616a40bf86db03361a8420c86c301b6353a06cc15b1702254c1a18169005635f434880d902b105b60248457178e0d0c7478d6515fe04545ed8c7b1679056e024845716b20d0c7478d65022a056a0b3c013012e2a820b2c3e312b6121202ec53d12490076185862480270174009801d13b60ecc04389d902bf146c059401d80920d1c6a68d65022a04dc0af816512a62c0400e8ac70a362d020b2c13700920d1c6a68d6500fe09240b2801d15a224247468acc803b02e400e416580fe092458689231d1a2c220afcacb160a31ec5ab41378a420d1c349862b1a9a009c09b8cf482b72b3c5858c7b16bd04ee57a8b2f18f62f0a009c05d0026276c69989b680270ecc1a380450a421a3c349867d0c5638cc248813b0026009c032819502b6057c0b280631a66146c54141659a66026454385411aa9057e0098d3315a5056e5b18099153504f605c8539027904ee5a1838d1a0a2b1203cc3ad1b2231da02ec3930686115c6be86910d1e19d45f7867d00ba01f40248d6501122fc40238d7f1b5e045408c817f0b52048c09d8e2f137e272c63d8a0280bb35f4348867500f20174717815b13c6150445b415d80c6281a0adcd7d0d2219d471783b31542018c5c9405d9afa1a4c315868f0cfa1a4433a8457040a017427c89cf02070d0c02280291a4a38cc0328255064d01766be86910cea115c1d9805d00c62d2a057c049191e149c3478d6717de02bc695407986860e4c22b8d7d0d221a3c33a8bef0cfa01e4081807d009235940448bf1008e35fc6d78115023205fc2d48123027726d44ea8c7b1385048e18b80291a4a375c02586a51b95040e33a83b3023a017203ccd7d0d1e19f45f786910cea0ecc08e834307260c5c0b4802b1c5e11bc192807900fa01246b28bf1008e35fc6d7804b0db616a40bf819b0d421064361836501b7132424b40799366004c553405d935629fc0148d251bae2a2407880da8003000402e80790205003e00786548207337409140799afa0d0c1c9854d037e0274051835f00f200ac0af804100923a2c5044079814628f202ec00102ca01742a6824900f2040c469899d06aa0f92081c4cb0a9a0d1c02285210d1e1a4c33e862b1c66056c24880270a7601940ca89051426359409d40798766040c03c89a6820715341a380450a421a3c349867d0c5638cc0ad8491004e01940ca890514a101766be86910cea1a3c1a180010a9a059422b824902ba00ac19283d702da132c02e8993020626440248d6501160eb44d1410391a60d0c2a681f3076214ec6a08491093a178c14583d50082268c0b3840b0206343a02ec3430a9a01720b6cd7d0d2219d41a1802b064a05a4237868f0cfa2fbc1c98317076605b446788d1134e018c4c8807d009235945f880471afe36bc0cd850708320d920b6c3430a9a115c02e4169868635f40158e4482cb074c2a68cdb013205944ed8457068e01140b480271a4a2a6c09b808882d30ecc2998aca82cb0e3c1c9831707660d0c6be86910d1e19d45f7867d02aa05940158327064a11ac23784f3098205a403e80491aca011c6bf8daf00960d942d48419033505a629989a882cb0ecc29989b482bf1a4434786750cfa0c9c660833a8277022c1d68a6c81b70f5c45840018002036c09d815f19ba29420afc0b719ba2bac66e8d5f16dd04ee124813b02be29741c58d05143d057e29b815706aa0e2c2408d050656286c00988d3099e0f7a0abc99d0026290209dccdb16c6336c5a18cdb13b6004e2908d490025036e000815719ba294466e80db16c6115c66e83bd1705036e66e868f16c62fbc66e809701b604ec55b41578002055c125415b94820e2c6828a1a82af336c22b81570a42279c1de89f682af336c5b18b430d2618ac00989da8003055c0ad83430766000451e802b1afa1a4434786750cfa0c9c19280b107ae11ac29b84cb072609241d88d8f06be17dc73e84b51a2e) (ReplayFast.packedGroup 6 0x2241a18ce9170102260dd8ce900920e4c6a580890d1e04545f7867d17e235fc0f1849116362b7c02ecbeb01b2385c1b9837d179a148a015c02b06860d1c4fa402b8092021c6b2802b017a280a015c45700ba00aa033c41d09a604ba009ce27002613e40a78ce9156a2a1402389b3037603645bb40479afa1a4c315868f0cfa1a4433a834308ae011408180291bae38cc193806507b60d8a009ce2719d202641d9811d1701000e00080030026011c507845714b6254c6ec868f17de2fc40f18077149a06cc52781c914d1011e713806700fa115c0608dd90d221a3c15b8bef082634ac08a804715ae2fac589404788ae37643478bef1a56045403e8691056e104c4a9804701b603740518ad281bb2fac0518b0e81b727145f589b68183019c57080c10376030406c8b788183012406089f716620d1c6a68d65022a2f1420f8beb15ed030622b804900fa0d0c6be828b1d1e3594348868f0b52045408b81190cea2fbc33e8bf11b5e05fc09189cd138231ec502406784922a8c03381bb01822a0206cc1d501d5030654c81d51bda0c8c73c8851120e2a2c1b580f9028e02b629c828c80cf01ac54d84571bb21a4c31586910cea2a041a18067135e01c60da80e480cf0d0c0228dd71b4a0f5c078806711622a32035c3b30165004e00180010026038400080030026296400080030026120c03880770376296c05681cd0a9a01aa056c953149901de1d980ac80e3120c5098a0902aa26440dd8151039a31b2035cde300e2052424f8bce8027389c0358317002601dc0608bc302f62ad2060c393062e0d0c6be868f17de19f4550807d009202246b28bf11afe2ce408a8afd0a0e34645f5406b80d6004c03b80bd01822ad44a9813a8183028c22b8aa112a63a3c5938e2915cd02f622b89b313ea3a3c08a89cb18f626fa03bc16d1575004e1d9801303b2120c038803700fe06ec6508ce30aca127c166406b8862053c1d9805b068e011422b805d002600ae06d8ab4802701dc05940038002004c001802b01ea01ac4cc811f143901ae07a83b300b603a4089402b8002004c00180e10002004c00180c1076600040098003005601ac537402b8002004c001815514a1000e05e8e2709aa0ecc00180dd0056036206ec0ed09aa0ecc08e80dc8007135422b83170766148434880ef0a4e130c0158b7f1b02000c69286fb01e2065456b832316dd03be29086930c561a3c33e86910cea135422b814f170602be1d980af023902f671380bd076633cc0158b80817b02641d98cf3023a2f1a03dc6910d1e03bc349401388ae02f40008013072603d452d8dd90d2e1abc1d98e4b0a4e122401f83af016a0d6464a804f0376377403d836b07f228bc0928253089a078c33b411f8102013c08f4113891239cc51540f589aa0ecc07a802b14a103d622b814f076629c46be811d114a1a443478693040a269c077c6750cfa18ac08140e980c602d205ec0bd0002004c070c489121a39cc51440bd8002004c05e80010026030650e80e9133102f622b8431029e01745284013802602f41c680c101c20ecc03180ed813a2792070c4d50766047406c40dd812e27da060c0bd002602641a383930a421a3c33e8d7907da0e3426a83b3023a03740608ac081bb13541d9811d071a34fc58940bd8026389c26a8d21017a37b457540bd89aa34846f68d3f1655004e00980bc81b3025c4ed40bd817a0e3c1c68af51a7e2cba05ece270179030622d8d44817b0ebc0408b1302862b5a009c431029e0ecc05e838f0026115c02e40bd88ae025c1d784310102053c02e89c5028626da02ecd6f0d2618ac347867d0d2219d41a1802900ba375c19383db01e902be102810280d700ac53e405d805201ac37d40478182130c1c985270686323c34b86af0a1a179c0148699015d00ae031811c8027247c0ae811c800300040098047005601740708137133228bc0258a1c8127021c0a8405d8002004c51e404b820202e463740478002004c507804b0002004c023809d1499011e025802b0002004c02e82490726115c6c286970ca60274451852d11e2011c50e405d8056012c02e80010026092404980ed1431024e22b83931b0a1a4462c852d147628b426181c709c611ac7398a1880bb00ac000801300ba283409c8a1280bb0ecc00080130096247c5284047809e3a2c04980468097115c015800100260e4c0258991141a0d1c2908139004e1a3c5098d250cfa0d540788d7900ba2822025c02b0002004c06c804b11aa02f44cc85210d1e19f4719849118ea0db46828a1c817b115c1c9899b147e0d1c29080270d1e349433e835501e202f2025c04b01ba265c09c899c81bb13e422b85210d221a3c34986750cfa18ac06e80e18272294206ec103148103661d9824b00c6296a05eca1f1af201761f3839080970ecc102811d02ad011e0278112805700040098a588037042468b865d07e602f407740138026011c00d802b009601741c68c9506b2367406c846b08ae00b412480e10a3625142238e6d038a01a406e8b6c81c30e3464a83591b3a03640518b6081b311ac024808708ae0e4c124820512a614b46c281c717ee1a443478c5917de138c5f884c103c6111c1c6807f03ba038409980d900422b72070c96702ca2b8202ec38d192a11ac0518b0f0092115c1c989530a5a36140e38bf70d221a3c62c8bef09c6)))) (q (q (ReplayFast.packedGroup 6 0x43e0f48a4c80030004497410d80022dca084c00111f5041600089a08207000451b40fd80022e3a07dc00117a903e60008a7681eb000456d40ef80022562076c001162d03ae0008b3681bb000458340db8002272206cc00113bd034e0008b8481a3000454f40c180022e4205bc001179102760008988812b00045ae407b80022d1a03bc001148901a600088fc80732954000c0ef000100b60168c7b0172107c29c81211af63a72000c001171200e403480768073025403d80b70182027401c8001162a2dc46588ad8813b0ecc08e80dd0072000429683991bde1a4462c8675168a11c40e38d1b1a5a139c1eb85cf013a034c56c409d99322cd204ac0390146000401c809d037e025450a845714ca03443478bef146a289407a8e8a81a337645d480d8812b0e4c06d407b80f600e405b835711be0342034c0b7014600e607e800114a602540008b7b06aa389c369846b01d6115c04a8039000203e407681c700d22e2a075c0fb012a000412480eb16f503f604a803901f2081426a807681f7025446a803881f300045c480b7012a336c03d40f5802a010467e8422812b00044ee80ef0766082c04a40ef816e03bc6af80d081df00045b84095812a0302076c0011689025605b809901ba00e405b809501a3000456c4095808600041a480951aca2e1a04ac001162a0e64014834918f604546de8be101e218c436a88b0807300e40604077876600fa031c203029900e603d8039012a01dc1d98062812b01dc04c8a528073034403d80ed0216025400081f30a8202fc01c8a34812b00040f98541017e00e41aa83b1144a299401e83e70172095c6a980cf012a03ec057409583e60ec404a80150016330c19640ed80ee01ea068c001171501de068807681d7255428a40e9883e04f2073cd1b18be31fa05ac0b517d5039617682f11ca9038603d8b7c81bb000454e40db8732285202ec25d00b903660008a74807f00fc02340c180022d9205ac5391c761902027c4c30aa100fe027803f0181013e5c7803f81b200fc05a807a807f3adc06c8093007e04742968001153a00045fb80410b462b6201fceb701b2024c08e852d082a377c00086910d1e19d43448b45153a2b64696835f009e040401f40d9816a2df475b80b501b22df2044c315011219a206ccb850126047406c8b7315b632c458b40d9953e0364024807d0736105418a835f08a6085c67d83ed0c621a9c1b284d7085e0f5c206810115b5036654f8049168e33ec0e384710c62316433a84e7085a34b2060c001171102d606080b501a3092466c8e6900022dc40008955162a059456c40c1816a02de0008a52816b02d41aa80b6817b12d443a84be816b02d452a8359016f237c56d40b18d6238da057c51d00a230a2049cb8d00022e1a047cc7f011318e4033407b80022dea023c04716c901ae07e846c804b16c4012400780fa001a033c07d01cd01761f480d080a30bfc17d851e809f0e6408d8455087500de02780b7006e2dc2027c03714a500fe1eb8390806f00fc01b80011abe2dca026c65d0211011e0008b66807f000452a403780022b6a018c0291a760c9a015c019093d006e19f851c802705bc3624003875a019a000c0010006004c00d802b037612241ac8153076602c42448e73143212241ac8ddd037600c412481ab009e1c1c2018105049a04240478e7a8057006c0008003002600ac6be8a50805700ac1a18a50805700dc2a0802b0d1e19f46bf8491037603da01bc093005700dc015809d141d00ae0158a0e806f00dc50b88a514dd00de29b81bb1c85006e0008003002626641a385210d1e006c0008003002600dc244803f06aa0cbc1b3836d0a7a022a01bc04908ae0ecc01b899d03fe26547478d651326045463d89a2806f012403e845707260d1c2908d4d1aca1a443478115022e046433a8bef0cfa2fc46bc8e3302fe16ac0918a3314da31ec511401b88ae000400180130726006c2908d7d1a9626741a0848919c226946c28cc91335006e00080030026006c01b80010006004c50e8e75000100de349862b006e26445098e35141203c45088641141500de349862b0d1e19f4348814f1332135433a845709f202bc528402b89aa0ecc08e8a508037000400180130492006c4738991142e055426585371426282446b81751421006e347867d0002000c00984f9029e092400d804d134a24047198047092228a45378c750076354a00dc0030002092c009c0130146006a00fc25904521a5200dce270026150401581cb06ce0db400d89db068e21a4290401b86da0d9c1a188691af9004e009802b00d631f400d801f17de1a3c6be8b62803f3024695811516d22c3c20f8beb15a5006e0dd8c7d0092115c01b8393049214b46c28bf70d1e2fbc33e8bf11a56078c08a805106862c4c4a88b7f16de107c087810d0566005400f8c63003501460248bf7037609246d78d7f07da124402881bb0492244456a8abd15ba37b41d6836d17fe108c291835f05f2005400f8467001d0146028805d1622249c58c81d504b637b41d68de110a20db4633852280d7021c035402b8056028c7138099029e13e41028457153626b403d8d7c8057389c01581bb012e2a0406c8a988057004c01584d507662b5c08e8a808057135412483b301663adc0d5895116de37b41b58b130c8236d45f540139c4e33a4009814f0056) (q (ReplayFast.packedGroup 6 0x29444b28a1c803b003c5268315001e043c20a8007074a01f4334811b0c6218d41b286ad087a13ec2a7845f110d004669c8006801f00040078019134e004453880070aa634e41ad8a7b0236054453a40198152001a008c00f0002001c4b28a2a801f001c52980a91332003c69c8a56801f0e9400384151c56000c50e863312ca1a04528801f0a0a04a2003c0070071003622d801c800f03d40038087006a003c08681cf0a360214051836b01da2fac29c8011026a01fc01a80070a36028c0e7808506d60db40768beb002214e4102810b0002021c028804900a602ec203800d04ba0062024c035039e02141b58539017204441b6807f00ba22c406683e1057e100400ccc7912b602e42be804900c6050400c814b047612b423440118242004407e80d901260384261801e804719d40114053817201d4028400f806a1194003c011008e03d401a80ed0172014c003841f18f6044408a810d00a201d412d82c500f6111c07380e0800f03b407a8087021a001c03d800f1bd9001e049804700a6021c0598415000d014e07e80f51abe0432003c1c700220e9403e8687000e1b245fa846b06be1b4c070401d8aae0072028c41f007201fc043863f01de03d401a88df18f602e429c80e1022a048412b80d3009201c40a080d902023622025c10d0072357c07a40498172095c056403f9c3a00fa004c965001100fe1c2834f018500260048b82807b13142638c00806f00045b64033870e358c2a5848319a100b60008b8a8023000406040038746046c0458e2a800300440048037010e00b4059800300120d5c01980390012237c000826f001201fc6978010800700e40088009071a03bc02b8002806f0e1409e402d801200440168385069e151c061402d8072043400480a3010e057a001c3570066020c099832d00063472008c0090022002407a8d3301ea03e4081810900d200241f3803d017200b40828d1f07da044c086895b1cb631bc06a807701e20974013884f0afa0d0423c8330805b012c004401f80fa0e8c663815880370e7c0248c4c802f117c0558101196d0026043801f0036002400b802c8013006c00f8009005a2dbc5b1813916fe0e240528ded0746276c5a18199004e36a41a08c4e805b0024528401f8012006c0538a5080370024070400f86d602d2004c037026e00dc043801f0012003c02d8153001e016c75b400f810e003c00bc0a502a5003e00d801701b60d7c0808087001e116c2d3802c801f00d40438c9904b20b3c184808506d6003a016cc9904b2178417b841d1269005e00d80d9010e18fc080835f002e03bc016401780a20962004c01f006e005c0048038801f2ccc0b589348013006c0438153020200bc09e800906d6116429f807906b6014c01f81bb001e03fc6c4405384fe04b449a403f820204f400484590a7e01e41ad805307e632da00bc087003600dc20f801f075a00e422c81530a7e04f41ad8079024a0db40048017007e23cc029c101005e19746c486b70d9d00fe017841f0172020c1d680df17d635ec123814d015d005e09e800906da006c0438153075a107c22c81250a7e32c42d1801700a606ec01783ad03f2078408c8ba1036e02ba00fc037003e029c02c803f01d600fc00d80a701a6029c1d68541021a0d1401480a7006a073c042836d191619cc33c85e501b900fe00d8c7b0242045405c80a7006a081408583ad00e2027401f80e906da04ea038c043068a21c46954059803e029c0aa403f8a8200d40e78257010a07bc091401f8a8200dc102810b003e00e201bc03702ae033c02c803f014e043202cc01b01ae00fc01a805b014e073c2a080fb010a0d9c1b680b700b2322c339867900e2025206bc01b01ae00fe097803e81af00d405381cf0a8202141b3836d1c5618d4356811b07461054229843d0bc6035c0694157819e016c04380ab02ae295a0a8c345073e00a45f08c511b5218cc23581950d02054425c41578072151c1d48e2b0c6a1ab431986810c72046c1d1807d082a114c0ac843d0982055a0acc3150e1d055e2f18519092204a452940cf806e055c0978999145e296400d8a4f017204040178641019e0f5c52b811b147a34b433986cd14a5055e01c803f02ab028c06c408b88a61aea01bc03706b6022c01b41379a7200da045c3a91995006e56b808b01ea04dc22c8029027a0d6c29f838900362892092c1211c29006e1a2801b024a19cc078816082a704f41c480aa803f116403c801e824b0eb41a28651024a189a045cadd01ea04dc20a853f07520d6c56c8029068a022c31386731b1a0c9c0ca8e3e81af0d1406b4151892204a20a4c3890ded051e0ca8b5a825f0d6c0974143810e02aa00dc53f06b6006a09ec53f113904de09b89b6827717d42a283ad0d56301c65a413982362dfa00dc4590752030c1b5836d003504de07a80a51439006e024839f17de19f46958bf1022a078c00d412f8712313a045c39f062e01f430f84c1011504966c1837d1915048e1b680ae823f15b465c40e582362cea028c0350172039465940098bf60db41b5836f075200241e080511d4d03a61d680e8811310540444073898614a438281c700e502c61d2811b016219a208cc41f17a2395205fc4c30a1d02be05f80ae81230ec4048403f806e00fa089c4211b9d017e245805e8043020c0104007874a001a027c529009d) (ReplayFast.packedGroup 6 0xf665b80268037006c013403b870e009a01cc543004d00d600c8a5080531554013402386b6009a005c45f004d0016013804508be155400d835b004235e409483ed0922103c2048007096a032406280cb009e058c00580048043009c014867f0d0619d43168327028e0192006c027001a296200cc019004d0076028803280270d6c00e8019006a008405e40118026004200ac00d004d002e0788029002a002c020803f0d9635c46e3819508d6035403083d7004618a2019c05b020d004e0198012800300740004025803a009200bc0170075000e22f8002806f00f46c74027804e03d201ac411097e0ab425a840901c62f9a017c0170dee0dac018835b0aaa17c475080030baa00bc01b402b806a0034015401b80361bda013c0271a6600e2013c0e10096011a000c027000100c60188000803f007c000400f801e081a027c00f10c501360078de4809306ac00040478002003c08e40438bee0002002c005026100fe02a8000807b0ec40004037801e0c4201ac00f008d00ce04f80008057003c526401b8756000200cc001070a00aa007c019001e00e200cc0990001003e0508000801b026c00040058102000600d800f07120d6c627801b00320014000800c803f150c00f4031874e04ac2fc8e5c805f09d41548c82803f117400f865880272664009809b01b100b600e8056803f0db400f402b87561bda013c53f0bee17bc012ccff195619ea00ec06f003a22741c48d8a803f17d4048401d803a0ea400f81490035007e00e835b0136313c1b58e6311d90076085845f00de246c1d5809b06b6358c1e583851206257c03782450a5223fc47b83a1082a114c40e88910d0e093c45f4017875e0e9c0074001802e357c0004009868a00aa002c00f003a00241ad8025000a11ac23886d3003d00160cc8027038e14a40028bf48013029c004401d80020e246f6801c804b0094009402b808a00c2012c0a5001d00862bd8dd28023004406c400180022a6200fc001153500760008a8e80370004507401980022a8a00bc0011501004e00089ac802300e404b800f80020342006c001154100260008a96800f0d6c00840038aaa1862000c007001a029c004800d000e0004001800f1c4234e4052801308be005c00c81a9170e0d145bf4019800e003c69c80011691005e0ec801c80270004003800f1a722782007c0190002003c59c8007001a0e2404386f706e62bf401a8021010900462aa84bc801f00240018001001e00645ba8185000e00341c48ded1691003e003800d0712005c0008007001a02944f0400380322da4000c009074a0004003808708621054229811b08be000c04686390022019c3cc800f0e8d0046009801116d5004e008800d16c2357c569400380120044003800d014a10541d2807d13ae000c7158ad30a1218e44b2815916c5004620a845300120e9408d8c7f0c6a1ab421e81e9000e0004043845f03fa00440098555110d004e180845f0bc6097a008c087023600240f48453000e117c00081fd0f3210541d28c7f0c6a1ab421e863d01620fb4318807d028a03c40088859110d004622f8c5c801f0bec69482008013004401b8001000e00341c480250032002408a80e5018e2faa004c00f0012004c0cb8199005a0d14014839f0002258c695801b18a2252c31886330b521b8c23080f30cea1a0435f86c5064a0ce434586a307b20f6c23a83ef007a007a004c00700120092009c02d073e003c0218029068a00c46d480651bb6045c31486270cea2fbc33e832517e204a419c83d903ca11840098496804b00045704019800e0e9c0a4800c801f000400789e4802f0e9c37b4011800e029c006400f801a0294003400d800e003c00889651452001c006801112ca02a450f80070aaa005c008800112ca117c00c8a2a802f001c006801106a611ac00080a906a2231c5238a7b14be01cc5394011800e117c00680a9002e003c000808714e229bc47b88f914ba0e942aa81e914c60064536806b0c76260432e8bfd002218dc24886af017d0066294841508a6046c40f808e802f00cc00c8017143a00340178101063e001c1ae800f0002021c22f85550cf6122c62383d707d200941d3806b113a0dac01586cf035e01b409f804d0bf218ec2248619024e0bda015c1bb1762168a012c00d0202003c53c8a5f009e28e4523864116e9006600c800c802f003400380a90002296c2298007001e021c0128a6101620fb400b8a28804b046c1d18315000e01f404384c30112339c1f68017143d00462aa80f6801b00440068a56802300fc01984c30286001c2ac89990022105400f800314c6178c024400d8022050c102810b001e000400380870056050c003855906b611640618c7900220814085800d074e0dac01d81ad097a2d3c2318999010e04b419984450be20fc4012857d0b2a2204529834514a100ee1f982e71c2900ae00684590ab20d6c0618c7906d60e9c09281ad169e00ac01d810700a309d4641403b88b232dc33d83f1198900ae2ac835b08b2030c63c800d074e0dac09281ad097a2d3c2318c47017200ac01d88cd0c26186c1868bcd1d2631ea024c30d0e1500fe0078a588023003c52c80110067000452d4011800e021c01f8a57082a001c4b2807d132638ac31882b71449003e0008011001e295a00ec35b0065003e2298a5b010e003c0fe801d000e))) (q (ReplayFast.packedGroup 3 0xac0068a7314ea290c20a84530a520e8440e8686800b002c01180290036007c1b58c79005e005c0188005007e001c0208c8308c600b413a804f017600ca002c01b06d600c4011800b002e007c014800d09aa001400980190096011c026801c800b008c00a801f005600345298d37068a0014010c39d149500261a28045004600840948491000e12d40ca846b00110036006803b0035004e0098026805f00bc013402d805a1b1a000c001004d00960128026806300c4013401f803e009a003c007004d000e00180268033006408f4051805a33fa027c02d00bd012e00c8cc4808f19ec01340418d3e009a01fc02d02ed) (q (ReplayFast.packedGroup 2 0x45134003802a294a000c03900360db40218037001601242688051004a000401e85770006325c1fa85d5001d001e002800b005600340148015000e053c0098a7314ea114c29488bf14ca093c448825b1449004e0148015000a00241ce839b14f5001e0148015000a002c015800d000e34dc0108008800f) (ReplayFast.packedGroup 0 0x440008015006900060028007007200ac00680150006002469b839b148e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22685 : (runProg 6 (evenMask 217) (s22685,get4 s22685 0) p22685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  intro h8 h14 h16 h21 h38 h46 h52 h72 h80 h85 h99 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u16 (R u14 Z675 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z684 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z686 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z687 14) 16) 46)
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
  have good : Claims4 f s22685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,Z6860,Z1199,Z1199⟩,(R u108 Z2260 108),(R u128 Z3293 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5552,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1387 91),(R (R (R Z7040 u10 10) u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2579 116),Z3645⟩,⟨⟨(R u108 Z606 108),(R Z6092 u6 6),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1606,(R (R (R Z7307 u13 13) u21 21) u85 85),Z1606,Z1606⟩,Z2813,Z3877⟩,⟨⟨(R u91 Z964 91),Z6558,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R (R Z7594 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2947 57),Z4348⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z6906 u6 6) u10 10) u30 30),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u101 Z2320 101),Z3337⟩,⟨⟨(R u72 Z389 72),Z5707,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u27 Z1404 27),(R (R Z7104 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2674 116),Z3721⟩,⟨⟨Z763,(R Z6224 u10 10),Z763,Z763⟩,⟨Z1726,(R Z7333 u13 13),Z1726,Z1726⟩,Z2857,Z4068⟩,⟨⟨(R Z1013 u52 52),(R Z6723 u6 6),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1972 37),(R Z7655 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2998 u124 124),Z4408⟩⟩,⟨⟨⟨Z88,Z4720,Z88,Z88⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6949 u6 6),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2427,Z3495⟩,⟨⟨Z455,(R Z5850 u124 124),Z455,Z455⟩,⟨Z1528,(R (R Z7178 u10 10) u13 13),Z1528,Z1528⟩,Z2700,Z3787⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z6392,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1818,(R (R (R Z7490 u21 21) u30 30) u85 85),Z1818,Z1818⟩,(R u116 Z2892 116),Z4216⟩,⟨⟨(R u116 Z1035 116),(R Z6762 u10 10),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u72 Z2052 72),Z7746,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 Z3132 121),Z4476⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5388,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1354,(R Z6979 u6 6),Z1354,Z1354⟩,(R u57 Z2490 57),Z3591⟩,⟨⟨(R u91 Z544 91),(R Z5996 u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1560 27),(R (R (R Z7225 u10 10) u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2771,Z3835⟩,⟨⟨Z920,(R (R Z6439 u21 21) u85 85),Z920,Z920⟩,⟨(R u37 Z1880 37),(R (R (R Z7567 u21 21) u30 30) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2926 57),Z4280⟩,⟨⟨(R Z1145 u85 85),(R (R Z6813 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u108 Z2147 108),(R Z3209 u110 110),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1203,(R (R Z6884 u6 6) u10 10),Z1203,Z1203⟩,(R (R u108 Z2270 108) u124 124),(R u128 Z3300 128)⟩,⟨⟨(R Z322 u8 8),Z5570,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),(R Z7054 u13 13),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u116 Z2583 116),Z3663⟩,⟨⟨Z656,(R Z6180 u10 10),Z656,Z656⟩,⟨(R u128 Z1636 128),(R Z7315 u13 13),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2821,Z3883⟩,⟨⟨(R u91 Z973 91),(R Z6572 u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1935 101),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2951 57),Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1235 72),(R (R Z6914 u6 6) u10 10),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u46 (R u14 Z2342 14) 46),Z3352⟩,⟨⟨(R u72 Z398 72),Z5796,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z1425 91),Z7116,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2680 116),Z3750⟩,⟨⟨Z768,(R Z6247 u13 13),Z768,Z768⟩,⟨(R Z1737 u38 38),(R Z7341 u13 13),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2863,Z4088⟩,⟨⟨Z1018,(R Z6731 u10 10),Z1018,Z1018⟩,⟨(R u101 Z1987 101),Z7680,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4424⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4732,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6956 u6 6),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2432,Z3512⟩,⟨⟨Z500,Z5871,Z500,Z500⟩,⟨Z1535,(R (R Z7204 u10 10) u30 30),Z1535,Z1535⟩,(R u37 Z2714 37),Z3810⟩,⟨⟨(R u65 Z866 65),(R (R (R Z6406 u21 21) u30 30) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1831,(R (R Z7496 u21 21) u85 85),Z1831,Z1831⟩,(R u128 (R u116 Z2896 116) 128),Z4228⟩,⟨⟨Z1132,(R Z6771 u13 13),Z1132,Z1132⟩,⟨(R u72 Z2057 72),(R Z7771 u99 99),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z3144 121),Z4496⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5417,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1358,(R (R Z6990 u6 6) u30 30),Z1358,Z1358⟩,Z2537,Z3615⟩,⟨⟨(R u91 Z555 91),(R (R Z6036 u6 6) u10 10),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1571 27),(R Z7236 u10 10),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2790,Z3859⟩,⟨⟨Z927,Z6456,Z927,Z927⟩,⟨(R u101 Z1890 101),(R (R Z7573 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2931 121),Z4296⟩,⟨⟨Z1158,Z6826,Z1158,Z1158⟩,(R u108 Z2159 108),(R Z3232 u64 64),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1210,(R (R Z6890 u6 6) u30 30),Z1210,Z1210⟩,(R (R u108 Z2275 108) u124 124),(R u128 Z3310 128)⟩,⟨⟨(R u72 Z334 72),Z5634,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1396 27),Z7083,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2594,Z3690⟩,⟨⟨(R Z669 u78 78),(R (R (R Z6184 u10 10) u21 21) u85 85),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z7321 u13 13) u21 21) u30 30) u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2830,Z3914⟩,⟨⟨(R u91 Z982 91),(R Z6713 u6 6),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1958,(R (R Z7610 u21 21) u85 85),Z1958,Z1958⟩,(R u57 Z2955 57),Z4380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1239 72),(R (R (R Z6921 u6 6) u13 13) u30 30),(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2382,Z3384⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5812,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1469 u21 21) u30 30),Z7129,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2689 116),Z3757⟩,⟨⟨(R Z773 u80 80),(R (R Z6350 u21 21) u85 85),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,(R Z7360 u13 13),Z1762,Z1762⟩,(R (R Z2881 u52 52) u64 64),Z4104⟩,⟨⟨Z1026,Z6738,Z1026,Z1026⟩,⟨(R u101 Z2000 101),(R (R Z7702 u30 30) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4444⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R (R Z6961 u6 6) u21 21) u85 85),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u46 Z2437 46),Z3545⟩,⟨⟨(R Z508 u78 78),(R Z5955 u6 6),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1544,(R Z7213 u10 10),Z1544,Z1544⟩,(R u101 Z2738 101),Z3817⟩,⟨⟨Z894,(R (R Z6412 u21 21) u85 85),Z894,Z894⟩,⟨(R u116 Z1856 116),Z7507,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u128 Z2900 128),(R Z4244 u124 124)⟩,⟨⟨Z1136,(R Z6795 u30 30),Z1136,Z1136⟩,⟨(R u121 Z2100 121),(R Z7789 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3180 u30 30) u64 64),Z4508⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5476,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u91 Z1378 91),(R Z6999 u6 6),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2560,Z3620⟩,⟨⟨Z565,(R (R (R Z6052 u6 6) u21 21) u85 85),Z565,Z565⟩,⟨(R u91 Z1585 91),(R (R Z7248 u10 10) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2801,Z3863⟩,⟨⟨Z932,Z6488,Z932,Z932⟩,⟨(R u101 Z1894 101),(R (R (R (R Z7579 u21 21) u30 30) u85 85) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2935 121),Z4312⟩,⟨⟨Z1183,Z6840,Z1183,Z1183⟩,(R u108 Z2197 108),(R u128 Z3240 128),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1219,(R (R (R Z6901 u6 6) u10 10) u13 13),Z1219,Z1219⟩,(R u46 (R u37 Z2284 37) 46),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u72 Z382 72),Z5678,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1400 27),(R (R (R Z7096 u21 21) u30 30) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2619 u52 52),Z3696⟩,⟨⟨(R u16 Z732 16),(R Z6196 u10 10),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z7327 u13 13) u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2853,Z3966⟩,⟨⟨Z1001,(R (R (R Z6718 u6 6) u21 21) u85 85),Z1001,Z1001⟩,⟨(R u37 Z1962 37),Z7644,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121),Z4395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1247 72),(R (R Z6927 u6 6) u13 13),(R u72 Z1247 72),(R u72 Z1247 72)⟩,Z2401,Z3390⟩,⟨⟨(R u65 Z437 65),Z5816,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u85 85),(R Z7142 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2696 116),Z3780⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z6368 u99 99),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1787,(R Z7389 u13 13),Z1787,Z1787⟩,(R u128 Z2887 128),Z4120⟩,⟨⟨(R u116 Z1030 116),(R Z6752 u10 10),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7738 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3105,(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5354,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1347,(R (R (R Z6968 u6 6) u21 21) u85 85),Z1347,Z1347⟩,(R u108 Z2466 108),Z3568⟩,⟨⟨Z512,Z5989,Z512,Z512⟩,⟨(R Z1552 u78 78),(R (R (R (R Z7218 u10 10) u21 21) u85 85) u99 99),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2758,Z3829⟩,⟨⟨Z906,(R (R Z6420 u21 21) u85 85),Z906,Z906⟩,⟨(R u116 Z1860 116),Z7528,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2904 116),Z4264⟩,⟨⟨Z1140,(R (R (R Z6807 u21 21) u30 30) u85 85),Z1140,Z1140⟩,⟨(R u46 Z2122 46),Z7815,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u128 Z3195 128),Z4524⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5487,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1382 91),(R Z7028 u6 6),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u116 Z2570 116),Z3639⟩,⟨⟨Z593,(R Z6064 u6 6),Z593,Z593⟩,⟨(R u91 Z1592 91),(R (R Z7262 u10 10) u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806,Z3873⟩,⟨⟨Z936,(R Z6536 u99 99),Z936,Z936⟩,⟨(R u101 Z1898 101),(R (R (R Z7586 u21 21) u30 30) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2941 121),Z4328⟩,⟨⟨(R Z1195 u85 85),(R Z6851 u99 99),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2253 108),(R u128 Z3247 128),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4608,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1200 u85 85),Z6875,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2262 108),(R u128 Z3294 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5556 u124 124),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1388 91),(R (R Z7042 u10 10) u30 30),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2580 116),Z3651⟩,⟨⟨(R u108 Z607 108),(R Z6094 u6 6),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u16 Z1614 16),(R Z7308 u13 13),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2815,Z3880⟩,⟨⟨(R u91 Z967 91),Z6561,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1904 101),(R (R Z7595 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2948 57),Z4352⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4664 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z1230 72),(R (R Z6907 u6 6) u10 10),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u101 Z2322 101),Z3339⟩,⟨⟨(R u72 Z391 72),Z5754,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1421 91),(R (R Z7105 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2676 116),Z3722⟩,⟨⟨Z764,(R Z6240 u13 13),Z764,Z764⟩,⟨(R Z1733 u38 38),(R (R Z7334 u13 13) u99 99),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2858,Z4072⟩,⟨⟨(R Z1014 u52 52),(R Z6726 u6 6),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1973 37),(R Z7657 u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2999,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4724 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6950 u6 6) u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2429,Z3508⟩,⟨⟨Z488,(R Z5866 u124 124),Z488,Z488⟩,⟨Z1530,(R (R Z7185 u10 10) u13 13),Z1530,Z1530⟩,(R u37 Z2703 37),Z3789⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z6402 u21 21) u85 85),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1819,(R (R Z7491 u21 21) u85 85),Z1819,Z1819⟩,(R u128 Z2893 128),Z4220⟩,⟨⟨Z1036,(R Z6765 u13 13),Z1036,Z1036⟩,⟨(R u72 Z2053 72),Z7760,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u121 Z3136 121),Z4480⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5389,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1355,(R (R Z6982 u6 6) u30 30),Z1355,Z1355⟩,(R u121 Z2516 121),Z3596⟩,⟨⟨(R u91 Z548 91),Z5998,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1564 27),(R Z7228 u10 10),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2776 u38 38),Z3839⟩,⟨⟨Z922,(R (R Z6441 u21 21) u85 85),Z922,Z922⟩,⟨(R u37 Z1885 37),(R (R Z7568 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2928 57),Z4284⟩,⟨⟨Z1148,(R (R Z6815 u21 21) u85 85),Z1148,Z1148⟩,Z2152,Z3211,(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1205,(R (R Z6885 u6 6) u13 13),Z1205,Z1205⟩,(R (R u108 Z2272 108) u124 124),(R u128 Z3304 128)⟩,⟨⟨(R Z323 u8 8),Z5579,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1392 91),(R (R (R Z7055 u13 13) u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2586,Z3668⟩,⟨⟨(R Z665 u78 78),(R (R (R Z6181 u10 10) u21 21) u85 85),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1641 128),(R Z7317 u13 13),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2824,Z3884⟩,⟨⟨(R u91 Z977 91),(R Z6589 u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1937 101),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2952 57),Z4368⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,(R (R Z6915 u6 6) u10 10),Z1236,Z1236⟩,(R u46 (R u14 Z2345 14) 46),Z3353⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5805,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1426 91),(R (R Z7119 u30 30) u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2683 116),Z3752⟩,⟨⟨Z770,(R Z6248 u13 13),Z770,Z770⟩,⟨Z1759,(R (R Z7343 u13 13) u30 30),Z1759,Z1759⟩,Z2869,Z4092⟩,⟨⟨(R u116 Z1019 116),Z6734,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1988 101),Z7685,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4428⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4988 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6957 u6 6),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2433,Z3515⟩,⟨⟨Z501,(R Z5872 u124 124),Z501,Z501⟩,⟨Z1537,(R Z7205 u10 10),Z1537,Z1537⟩,(R u101 Z2729 101),Z3811⟩,⟨⟨(R u65 Z872 65),(R (R (R Z6407 u21 21) u30 30) u85 85),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7499 u21 21) u85 85),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u116 Z2897 116),Z4232⟩,⟨⟨Z1133,(R Z6776 u13 13),Z1133,Z1133⟩,⟨Z2058,(R Z7773 u99 99),Z2058,Z2058⟩,(R u121 Z3149 121),Z4500⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5445,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1363 27),(R (R Z6992 u6 6) u99 99),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2541,Z3616⟩,⟨⟨(R u91 Z557 91),(R (R Z6038 u6 6) u13 13),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1572 27),(R (R Z7238 u10 10) u30 30),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2792,Z3860⟩,⟨⟨Z929,(R Z6458 u99 99),Z929,Z929⟩,⟨(R u101 Z1891 101),(R (R Z7575 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2932 121),Z4300⟩,⟨⟨(R Z1170 u21 21),Z6827,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2168 u110 110),(R Z3233 u64 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4640 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1212,(R Z6891 u6 6),Z1212,Z1212⟩,Z2276,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u72 Z335 72),Z5670,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1397 27),(R Z7084 u30 30),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2606,Z3691⟩,⟨⟨Z670,(R Z6188 u10 10),Z670,Z670⟩,⟨Z1659,(R (R (R Z7322 u13 13) u21 21) u85 85),Z1659,Z1659⟩,Z2839,Z3934⟩,⟨⟨Z985,(R (R Z6714 u6 6) u10 10),Z985,Z985⟩,⟨(R u37 Z1959 37),(R (R Z7630 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2956 57),Z4384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1241 72),(R (R Z6922 u6 6) u13 13),(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2388,Z3385⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z5813,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1476,Z7132,Z1476,Z1476⟩,(R u116 Z2692 116),Z3763⟩,⟨⟨(R Z774 u80 80),(R (R Z6352 u21 21) u85 85),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1763,(R (R Z7362 u13 13) u99 99),Z1763,Z1763⟩,(R (R Z2884 u52 52) u64 64),Z4108⟩,⟨⟨Z1027,Z6745,Z1027,Z1027⟩,⟨Z2011,(R (R Z7703 u30 30) u99 99),Z2011,Z2011⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4448⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5331,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1331 u10 10),(R (R (R (R Z6962 u6 6) u21 21) u85 85) u99 99),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u46 (R u16 Z2439 16) 46),Z3550⟩,⟨⟨Z509,(R Z5956 u6 6),Z509,Z509⟩,⟨(R Z1547 u78 78),(R (R (R Z7215 u10 10) u21 21) u85 85),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u101 Z2740 101),Z3823⟩,⟨⟨Z896,(R (R (R Z6414 u21 21) u85 85) u99 99),Z896,Z896⟩,⟨Z1857,(R Z7520 u30 30),Z1857,Z1857⟩,Z2901,Z4252⟩,⟨⟨Z1137,Z6796,Z1137,Z1137⟩,⟨(R u121 Z2106 121),(R Z7794 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3186 128),Z4512⟩⟩,⟨⟨⟨Z182,(R Z5478 u124 124),Z182,Z182⟩,⟨(R u91 Z1379 91),(R (R Z7004 u6 6) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2562 u52 52),Z3632⟩,⟨⟨(R u16 Z570 16),(R (R Z6058 u6 6) u30 30),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1586 91),(R Z7249 u10 10),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2802,Z3864⟩,⟨⟨Z933,(R Z6494 u30 30),Z933,Z933⟩,⟨(R u101 Z1895 101),(R (R (R Z7580 u21 21) u30 30) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2936 121),Z4316⟩,⟨⟨Z1184,Z6843,Z1184,Z1184⟩,(R u108 Z2203 108),(R u128 Z3241 128),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1224 u8 8),(R (R Z6903 u6 6) u10 10),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u101 Z2313 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u72 Z383 72),Z5700,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1401 27),(R (R Z7097 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2621 116),Z3708⟩,⟨⟨(R u16 Z733 16),(R (R Z6198 u10 10) u99 99),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7329 u13 13) u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,Z4056⟩,⟨⟨Z1006,(R Z6719 u6 6),Z1006,Z1006⟩,⟨(R u37 Z1969 37),Z7647,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2980 121),Z4396⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4710 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1249,(R (R Z6930 u6 6) u13 13),Z1249,Z1249⟩,Z2404,Z3437⟩,⟨⟨(R u65 Z441 65),(R Z5829 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1498 u85 85),Z7170,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R u116 Z2697 116) u124 124),Z3783⟩,⟨⟨(R u16 Z783 16),Z6372,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1788,(R Z7390 u13 13),Z1788,Z1788⟩,Z2889,Z4192⟩,⟨⟨(R u116 Z1031 116),(R (R Z6753 u10 10) u30 30),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z7739 u99 99),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3106 57),Z4464⟩⟩,⟨⟨⟨Z141,Z5361,Z141,Z141⟩,⟨Z1350,(R (R (R Z6969 u6 6) u21 21) u85 85),Z1350,Z1350⟩,(R u128 (R u108 Z2467 108) 128),Z3572⟩,⟨⟨(R u27 Z518 27),Z5990,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1553,(R (R (R Z7219 u10 10) u21 21) u85 85),Z1553,Z1553⟩,Z2764,Z3830⟩,⟨⟨Z913,(R (R Z6430 u21 21) u85 85),Z913,Z913⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7536 u99 99),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2916 57),Z4268⟩,⟨⟨Z1141,(R (R Z6808 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u46 Z2134 46),Z7846,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u128 Z3197 128),Z4528⟩⟩,⟨⟨⟨Z191,Z5492,Z191,Z191⟩,⟨(R u91 Z1383 91),(R Z7029 u6 6),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u116 Z2571 116),Z3641⟩,⟨⟨(R u108 Z595 108),(R Z6070 u6 6),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1596 91),(R Z7269 u10 10),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2808,Z3874⟩,⟨⟨(R u27 Z941 27),Z6538,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2942 121),Z4332⟩,⟨⟨(R Z1196 u85 85),(R Z6853 u99 99),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2254 108),Z3257,Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4612 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,Z6876,Z1201,Z1201⟩,(R u108 Z2264 108),(R u128 Z3298 128)⟩,⟨⟨(R Z298 u78 78),Z5557,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1389 91),(R Z7050 u10 10),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2581 116),Z3656⟩,⟨⟨(R u108 Z611 108),(R (R Z6118 u21 21) u85 85),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z7310 u13 13),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,Z2817,Z3881⟩,⟨⟨(R u91 Z970 91),Z6564,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1932 101),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2949 57),Z4356⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1232,(R (R (R Z6908 u6 6) u10 10) u99 99),Z1232,Z1232⟩,(R u46 (R u14 Z2339 14) 46),Z3341⟩,⟨⟨(R u72 Z392 72),Z5759,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1422 91),Z7108,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2677 116),Z3724⟩,⟨⟨Z765,(R (R (R Z6242 u13 13) u21 21) u85 85),Z765,Z765⟩,⟨(R Z1734 u38 38),(R Z7335 u13 13),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2859,Z4080⟩,⟨⟨(R Z1015 u52 52),(R Z6728 u6 6),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1974 37),(R Z7658 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4416⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4728 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6951 u6 6),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2430,Z3509⟩,⟨⟨Z489,Z5868,Z489,Z489⟩,⟨Z1531,(R (R (R Z7202 u10 10) u21 21) u85 85),Z1531,Z1531⟩,(R u37 Z2706 37),Z3791⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z6404 u21 21) u85 85),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1822,(R (R (R Z7492 u21 21) u85 85) u99 99),Z1822,Z1822⟩,(R u128 Z2894 128),Z4224⟩,⟨⟨Z1095,(R (R (R Z6766 u13 13) u21 21) u85 85),Z1095,Z1095⟩,⟨(R u72 Z2055 72),Z7761,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z3138 121),Z4488⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5401,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1356,(R (R (R Z6983 u6 6) u30 30) u99 99),Z1356,Z1356⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨(R u91 Z550 91),Z6000,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1566 27),(R (R Z7229 u10 10) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2777 u38 38),Z3854⟩,⟨⟨Z924,(R (R Z6442 u21 21) u85 85),Z924,Z924⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7569 u21 21) u85 85) u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2929 57),Z4288⟩,⟨⟨Z1154,(R (R Z6816 u21 21) u85 85),Z1154,Z1154⟩,(R u108 Z2157 108),Z3225,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1206,(R Z6887 u6 6),Z1206,Z1206⟩,(R (R u108 Z2273 108) u124 124),(R u128 Z3305 128)⟩,⟨⟨(R Z324 u8 8),(R Z5584 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7057 u13 13) u30 30),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2587,Z3670⟩,⟨⟨(R Z666 u78 78),(R (R (R Z6182 u10 10) u21 21) u85 85),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u128 Z1647 128),(R Z7318 u13 13),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2827,Z3885⟩,⟨⟨(R u91 Z979 91),(R Z6592 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1938 101),(R (R Z7607 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2953 57),Z4372⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4684 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1237 72),(R (R Z6918 u6 6) u13 13),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u46 (R u14 Z2348 14) 46),Z3359⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5808 u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1428 91),(R Z7126 u30 30),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2685 116),Z3754⟩,⟨⟨(R Z771 u80 80),(R (R Z6258 u13 13) u99 99),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1760,(R (R Z7353 u13 13) u99 99),Z1760,Z1760⟩,Z2875,Z4096⟩,⟨⟨(R u116 Z1022 116),(R (R Z6735 u21 21) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1998 101),(R (R Z7688 u30 30) u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5214,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R (R Z6959 u6 6) u21 21) u85 85),Z1307,Z1307⟩,Z2434,Z3536⟩,⟨⟨(R Z506 u78 78),Z5942,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1539,(R Z7210 u10 10),Z1539,Z1539⟩,(R u101 Z2732 101),Z3813⟩,⟨⟨(R Z878 u85 85),(R (R (R Z6408 u21 21) u30 30) u85 85),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7502,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u116 Z2898 116),Z4236⟩,⟨⟨Z1134,(R Z6777 u13 13),Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R Z7774 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3155,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5452,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1371 27),(R Z6996 u6 6),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2547,Z3617⟩,⟨⟨(R u91 Z558 91),(R (R Z6040 u6 6) u13 13),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1580 91),(R (R (R Z7239 u10 10) u30 30) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2797,Z3861⟩,⟨⟨Z930,(R Z6460 u99 99),Z930,Z930⟩,⟨(R u101 Z1892 101),(R (R Z7576 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121),(R Z4304 u124 124)⟩,⟨⟨Z1180,(R Z6829 u30 30),Z1180,Z1180⟩,Z2170,(R Z3234 u64 64),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1214,(R (R Z6892 u6 6) u99 99),Z1214,Z1214⟩,(R u46 (R u37 Z2278 37) 46),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z352,Z5676,Z352,Z352⟩,⟨(R u27 Z1398 27),Z7085,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2613,Z3692⟩,⟨⟨Z724,(R (R Z6190 u10 10) u30 30),Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7323 u13 13) u21 21) u85 85) u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2841,Z3946⟩,⟨⟨Z989,(R (R Z6715 u6 6) u13 13),Z989,Z989⟩,⟨(R u37 Z1960 37),(R (R Z7634 u30 30) u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121),Z4388⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4700 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1243 72),(R (R (R Z6923 u6 6) u13 13) u99 99),(R u72 Z1243 72),(R u72 Z1243 72)⟩,Z2389,Z3386⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z5814 u124 124),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1483,Z7134,Z1483,Z1483⟩,(R (R u116 Z2694 116) u124 124),Z3775⟩,⟨⟨(R Z775 u80 80),Z6362,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1773,(R (R Z7368 u13 13) u99 99),Z1773,Z1773⟩,(R (R Z2885 u52 52) u64 64),(R Z4112 u124 124)⟩,⟨⟨(R u116 Z1028 116),(R Z6750 u10 10),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2028,(R Z7733 u99 99),Z2028,Z2028⟩,(R (R Z3076 u44 44) u52 52),Z4452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5338,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1344,(R (R (R Z6963 u6 6) u21 21) u85 85),Z1344,Z1344⟩,(R u16 Z2444 16),Z3551⟩,⟨⟨(R Z510 u78 78),(R Z5966 u13 13),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1548,(R (R (R (R Z7216 u10 10) u21 21) u30 30) u85 85),Z1548,Z1548⟩,Z2753,Z3824⟩,⟨⟨Z898,(R (R (R Z6416 u21 21) u85 85) u99 99),Z898,Z898⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7522 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u128 (R u116 Z2902 116) 128),Z4256⟩,⟨⟨Z1138,Z6801,Z1138,Z1138⟩,⟨Z2112,Z7809,Z2112,Z2112⟩,(R u128 Z3188 128),Z4516⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5479,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1380 91),(R (R Z7007 u6 6) u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2563 u52 52),Z3633⟩,⟨⟨(R u16 Z582 16),(R (R Z6060 u6 6) u30 30),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1590 91),(R Z7254 u10 10),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2803,Z3866⟩,⟨⟨Z934,(R Z6496 u30 30),Z934,Z934⟩,⟨(R u101 Z1896 101),(R (R (R Z7583 u21 21) u30 30) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2939 121),Z4320⟩,⟨⟨Z1193,Z6845,Z1193,Z1193⟩,(R Z2222 u99 99),(R u128 Z3245 128),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4657,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1225 u8 8),(R (R (R (R Z6904 u6 6) u10 10) u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u101 Z2316 101),Z3317⟩,⟨⟨(R u72 Z385 72),Z5703,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z1402 27),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2627 116),Z3716⟩,⟨⟨(R u16 Z734 16),(R Z6202 u10 10),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7330 u13 13) u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,Z4060⟩,⟨⟨Z1010,(R Z6721 u6 6),Z1010,Z1010⟩,⟨(R u37 Z1970 37),Z7649,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2981 121),Z4400⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4712 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6946 u6 6) u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2406,Z3472⟩,⟨⟨(R u65 Z443 65),Z5841,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1499 u85 85),(R (R (R (R Z7175 u10 10) u13 13) u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R u116 Z2698 116) u124 124),Z3784⟩,⟨⟨(R u16 Z784 16),Z6389,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1789,(R Z7395 u13 13),Z1789,Z1789⟩,(R u128 (R u116 Z2890 116) 128),Z4204⟩,⟨⟨(R u116 Z1033 116),(R Z6754 u10 10),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7743,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3112 57),Z4468⟩⟩,⟨⟨⟨Z149,Z5383,Z149,Z149⟩,⟨Z1352,(R Z6972 u6 6),Z1352,Z1352⟩,(R u128 Z2469 128),Z3579⟩,⟨⟨(R u27 Z522 27),Z5992,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1554 27),(R (R (R Z7222 u10 10) u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2766,Z3832⟩,⟨⟨Z914,(R (R Z6437 u21 21) u85 85),Z914,Z914⟩,⟨(R u108 Z1862 108),Z7541,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2923 57),Z4272⟩,⟨⟨(R Z1143 u85 85),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R Z2141 u10 10) u44 44),(R u128 Z3199 128),Z4532⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5508,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1384 91),(R Z7034 u6 6),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2577,Z3642⟩,⟨⟨(R u108 Z600 108),(R Z6072 u6 6),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1597 91),(R Z7284 u10 10),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2810,Z3875⟩,⟨⟨(R u27 Z945 27),Z6540,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z7589 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2945 121),Z4336⟩,⟨⟨(R Z1197 u85 85),(R Z6854 u99 99),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2256 108),Z3263,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4614,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1202,Z6881,Z1202,Z1202⟩,(R u108 Z2267 108),(R u128 Z3299 128)⟩,⟨⟨Z300,Z5568,Z300,Z300⟩,⟨(R u91 Z1390 91),(R Z7051 u10 10),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2582 116),Z3661⟩,⟨⟨(R Z612 u80 80),(R (R Z6120 u21 21) u85 85),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1634,(R Z7312 u13 13),Z1634,Z1634⟩,Z2819,Z3882⟩,⟨⟨(R u91 Z971 91),(R Z6570 u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1934 101),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2950 57),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z1233 72),(R (R Z6912 u6 6) u10 10),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u46 Z2341 46),Z3351⟩,⟨⟨(R u72 Z395 72),Z5772,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1423 91),Z7115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2679 116),Z3743⟩,⟨⟨Z766,(R (R (R Z6244 u13 13) u21 21) u85 85),Z766,Z766⟩,⟨(R Z1735 u38 38),(R Z7340 u13 13),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2862,Z4084⟩,⟨⟨Z1016,(R Z6729 u6 6),Z1016,Z1016⟩,⟨(R u101 Z1986 101),Z7664,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4420⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4730,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6954 u6 6),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2431,Z3510⟩,⟨⟨Z499,(R Z5869 u124 124),Z499,Z499⟩,⟨Z1533,(R Z7203 u10 10),Z1533,Z1533⟩,(R u37 Z2708 37),Z3792⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6405 u21 21) u30 30) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1825,(R (R Z7493 u21 21) u85 85),Z1825,Z1825⟩,Z2895,Z4227⟩,⟨⟨Z1108,(R (R Z6768 u13 13) u30 30),Z1108,Z1108⟩,⟨(R u72 Z2056 72),Z7766,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z3143 121),Z4492⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5410,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1357,(R (R Z6987 u6 6) u30 30),Z1357,Z1357⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨(R u91 Z554 91),(R Z6032 u6 6),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1570 27),(R Z7235 u10 10),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2779 u38 38),Z3858⟩,⟨⟨Z925,(R (R Z6444 u21 21) u85 85),Z925,Z925⟩,⟨(R u101 Z1889 101),(R (R Z7570 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2930 121),Z4292⟩,⟨⟨Z1157,Z6819,Z1157,Z1157⟩,(R u108 Z2158 108),Z3227,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1208,(R (R (R Z6888 u6 6) u21 21) u85 85),Z1208,Z1208⟩,(R (R u108 Z2274 108) u124 124),(R u128 Z3306 128)⟩,⟨⟨(R u72 Z331 72),Z5586,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1395 27),(R (R Z7082 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2592,Z3689⟩,⟨⟨(R Z668 u78 78),(R (R (R Z6183 u10 10) u21 21) u85 85),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u128 Z1650 128),(R (R (R Z7320 u13 13) u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2829,Z3886⟩,⟨⟨(R u91 Z980 91),Z6704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),(R (R Z7609 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2954 57),Z4376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1238,(R (R (R (R Z6919 u6 6) u13 13) u21 21) u85 85),Z1238,Z1238⟩,(R u46 (R Z2350 u38 38) 46),Z3382⟩,⟨⟨(R u72 Z402 72),(R Z5811 u124 124),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1446 u124 124),(R Z7128 u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u116 Z2686 116),Z3756⟩,⟨⟨(R Z772 u80 80),(R Z6264 u13 13),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1761,(R Z7359 u13 13),Z1761,Z1761⟩,(R (R Z2880 u52 52) u64 64),Z4100⟩,⟨⟨(R u116 Z1025 116),(R Z6737 u30 30),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1999 101),(R Z7695 u30 30),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5221,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1329 u30 30),(R (R (R (R Z6960 u6 6) u21 21) u30 30) u85 85),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2435,Z3540⟩,⟨⟨(R Z507 u78 78),(R Z5953 u6 6),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1541,(R Z7212 u10 10),Z1541,Z1541⟩,(R u101 Z2734 101),Z3816⟩,⟨⟨Z883,(R (R Z6410 u21 21) u85 85),Z883,Z883⟩,⟨(R u108 Z1855 108),(R Z7503 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u128 Z2899 128),Z4240⟩,⟨⟨Z1135,(R (R Z6793 u21 21) u85 85),Z1135,Z1135⟩,⟨(R u121 Z2093 121),(R Z7788 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158,Z4506⟩⟩,⟨⟨⟨Z175,Z5474,Z175,Z175⟩,⟨(R u27 Z1377 27),(R Z6998 u6 6),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2551,Z3619⟩,⟨⟨Z560,(R (R (R Z6050 u6 6) u21 21) u85 85),Z560,Z560⟩,⟨(R u91 Z1584 91),(R (R Z7246 u10 10) u30 30),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2800,Z3862⟩,⟨⟨Z931,Z6484,Z931,Z931⟩,⟨(R u101 Z1893 101),(R (R (R Z7578 u21 21) u30 30) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2934 121),Z4308⟩,⟨⟨Z1181,(R (R Z6830 u30 30) u99 99),Z1181,Z1181⟩,(R Z2193 u44 44),(R u128 Z3239 128),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4648,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1216,(R Z6898 u6 6),Z1216,Z1216⟩,(R u46 (R u37 Z2281 37) 46),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u72 Z380 72),(R Z5677 u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1399 27),(R (R Z7095 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2616 u52 52),Z3694⟩,⟨⟨(R u16 Z729 16),(R Z6194 u10 10),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7324 u13 13) u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2850,Z3950⟩,⟨⟨Z995,(R Z6717 u6 6),Z995,Z995⟩,⟨(R u37 Z1961 37),(R Z7643 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121),Z4392⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1244 72),(R (R Z6924 u6 6) u13 13),(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2392,Z3388⟩,⟨⟨(R u65 Z434 65),(R Z5815 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u85 85),Z7135,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R u116 Z2695 116) u124 124),Z3776⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z6364,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1786,(R Z7374 u13 13),Z1786,Z1786⟩,(R u116 Z2886 116),Z4116⟩,⟨⟨Z1029,(R (R (R Z6751 u10 10) u21 21) u85 85),Z1029,Z1029⟩,⟨(R Z2032 u38 38),(R Z7736 u99 99),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1345,(R (R (R Z6966 u6 6) u21 21) u85 85),Z1345,Z1345⟩,(R u46 (R u16 Z2450 16) 46),Z3564⟩,⟨⟨(R Z511 u78 78),(R (R Z5978 u21 21) u85 85),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1549 u78 78),(R (R (R Z7217 u10 10) u21 21) u85 85),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2755,Z3828⟩,⟨⟨Z901,(R (R Z6418 u21 21) u85 85),Z901,Z901⟩,⟨(R u108 Z1859 108),Z7526,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u128 (R u116 Z2903 116) 128),Z4260⟩,⟨⟨Z1139,(R (R Z6806 u21 21) u85 85),Z1139,Z1139⟩,⟨Z2117,Z7810,Z2117,Z2117⟩,Z3193,Z4520⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5480,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1381 91),(R Z7011 u6 6),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u116 Z2568 116),Z3635⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z6062 u6 6),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1591 91),(R Z7255 u10 10),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2805,Z3868⟩,⟨⟨Z935,(R Z6534 u99 99),Z935,Z935⟩,⟨(R u101 Z1897 101),(R (R (R Z7585 u21 21) u30 30) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2940 121),Z4324⟩,⟨⟨Z1194,Z6846,Z1194,Z1194⟩,(R u108 Z2250 108),(R u128 Z3246 128),(R Z4580 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4659,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1226 u8 8),(R (R Z6905 u6 6) u10 10),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u101 Z2317 101),Z3327⟩,⟨⟨(R u72 Z386 72),(R Z5705 u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1403 27),(R (R Z7099 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2646 u99 99),Z3718⟩,⟨⟨Z761,(R Z6222 u10 10),Z761,Z761⟩,⟨Z1712,(R (R Z7332 u13 13) u30 30),Z1712,Z1712⟩,Z2856,Z4064⟩,⟨⟨(R Z1011 u52 52),(R (R Z6722 u6 6) u99 99),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1971 37),Z7650,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2982 121),Z4404⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6947 u6 6),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2418,Z3491⟩,⟨⟨(R u65 Z450 65),(R Z5847 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1527,(R (R Z7176 u10 10) u13 13),Z1527,Z1527⟩,(R (R u116 Z2699 116) u124 124),Z3786⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z6391,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1791,(R (R Z7489 u21 21) u85 85),Z1791,Z1791⟩,(R u116 Z2891 116),Z4212⟩,⟨⟨(R u116 Z1034 116),(R Z6761 u10 10),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7745,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3118 57),Z4472⟩⟩,⟨⟨⟨Z161,Z5385,Z161,Z161⟩,⟨Z1353,(R Z6977 u6 6),Z1353,Z1353⟩,(R u128 (R u108 Z2478 108) 128),Z3589⟩,⟨⟨(R u27 Z531 27),(R Z5994 u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1558 27),(R (R (R Z7224 u10 10) u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2768,Z3833⟩,⟨⟨Z918,(R (R Z6438 u21 21) u85 85),Z918,Z918⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7558,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2925 57),Z4276⟩,⟨⟨(R Z1144 u85 85),(R (R Z6810 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2145 108),Z3202,Z4536⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5530,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1385 91),(R Z7039 u10 10),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2578 116),Z3644⟩,⟨⟨Z605,(R Z6082 u6 6),Z605,Z605⟩,⟨(R u91 Z1598 91),(R Z7290 u10 10),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2811,Z3876⟩,⟨⟨(R u27 Z954 27),Z6552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R (R Z7592 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2946,Z4344⟩,⟨⟨(R Z1198 u85 85),Z6858,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2258 108),(R u128 Z3292 128),Z4600⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22685 ok22685)
