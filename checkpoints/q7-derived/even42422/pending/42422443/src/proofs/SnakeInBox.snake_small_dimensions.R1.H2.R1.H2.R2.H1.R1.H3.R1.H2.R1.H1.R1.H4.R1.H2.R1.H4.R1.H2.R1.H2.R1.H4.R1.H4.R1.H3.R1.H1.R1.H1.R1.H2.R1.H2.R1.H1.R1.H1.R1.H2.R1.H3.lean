import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 999902480496558088) (lf 57349)) (node (lf 53328528793629) (lf 810740301231980584) (lf 990882084149657636) (lf 53328528793629)) (node (lf 12416622745) (lf 8412490002516081475612) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 135804585312264) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 84122371432581) (lf 3244321) (lf 9396289548) (lf 84122371432581)) (node (lf 125905424130181) (lf 16107266120) (lf 882808889648119868) (lf 125905424130181)) (node (lf 9298023808194401697964) (lf 6420241643651337650206) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13208400242012121219110) (lf 98416626106394) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10403111059) (lf 3424599) (lf 7231970431693979353102) (lf 10403111059)) (node (lf 59927477723149) (lf 1134993977180651550) (lf 59927477723149) (lf 59927477723149)) (node (lf 125358554259588) (lf 1080969475228434476) (lf 125358554259588) (lf 125358554259588)) (node (lf 13503516619794991923246) (lf 2023504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4093878299) (lf 95667176431662) (lf 8781713113267584204826) (lf 4093878299)) (node (lf 132503030800529) (lf 131955623592020) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916741) (lf 1117024661466447930) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 129754385612908) (lf 974951) (lf 974951)))) (node (node (node (lf 1204359) (lf 3326211) (lf 1071978766232567816) (lf 1204359)) (node (lf 106113677910173) (lf 131952939196460) (lf 14899609648) (lf 106113677910173)) (node (lf 1126004373065261234) (lf 6862999529118679597084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 846775145632071692) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3359023) (lf 8707854071681992327180) (lf 1155085)) (node (lf 11342766243) (lf 131956428857440) (lf 120954869743696) (lf 11342766243)) (node (lf 12953575599) (lf 7822194198753371848744) (lf 12953575599) (lf 12953575599)) (node (lf 16175112361) (lf 16577200160) (lf 16175112361) (lf 16175112361))) (node (node (lf 10182981059645553180676) (lf 3424613) (lf 1071978766635221006) (lf 10182981059645553180676)) (node (lf 1062952877763625100) (lf 837764098355052588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794253) (lf 1080987067414741036) (lf 1794253) (lf 1794253)) (node (lf 9372022478413690945710) (lf 98418102501424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103914654638235) (lf 774702708119928856) (lf 792721500716531744) (lf 103914654638235)) (node (lf 1466515) (lf 1117019161089736806) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 1117015860944044104) (lf 15101255893) (lf 15101255893)) (node (lf 8389615675) (lf 78074452492296) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 6493947545257412608012) (lf 4630814725)) (node (lf 8264866511433774596240) (lf 98965375221812) (lf 13154385988) (lf 8264866511433774596240)) (node (lf 35738221977629) (lf 131951864905756) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1112473779885522958) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961448981879698046982) (lf 3440955) (lf 693632416530776078) (lf 9961448981879698046982)) (node (lf 10920724719606218145828) (lf 702645114417414168) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 70922862567457) (lf 1008898681950765096) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846282987) (lf 11006271524) (lf 16846282987) (lf 16846282987))) (node (node (lf 2214797321) (lf 3285391) (lf 107762474844186) (lf 2214797321)) (node (lf 131404458745999) (lf 131953073455150) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097415308) (lf 8265006131814288850990) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 122058944995396) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 711654512359882780) (lf 1071944679627030560) (lf 18144022454287)) (node (lf 417831) (lf 6346436649659320827928) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 1135039062526099552) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8781343808202534502408) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 8781370831999322030092) (lf 11208302727)) (node (lf 55528894308389) (lf 131953878720570) (lf 8117414165925346115632) (lf 55528894308389)) (node (lf 103916399665309) (lf 8486529180390187106332) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681093) (lf 1112519959374577678) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 88520417992841) (lf 3375433) (lf 999889286759481358) (lf 88520417992841)) (node (lf 11342749833) (lf 1008892088102420508) (lf 11342749833) (lf 11342749833)) (node (lf 7121298999747529801888) (lf 6862999537914772619308) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 1071955128611618852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957988797898440714) (lf 3219847) (lf 8781496940485470027802) (lf 85232590957988797898440714)) (node (lf 106114751783085) (lf 131953878761530) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580936) (lf 9297996781644673400884) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131061) (lf 122060555386931) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421577519247) (lf 774706006654812190) (lf 14899511332) (lf 87421577519247)) (node (lf 1368215) (lf 6862945485923151052828) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 1112466082901360648) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703836) (lf 999889286356828168) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 90119) (lf 70927023808609) (lf 8781532959386884407304) (lf 90119)) (node (lf 35736342732825) (lf 1008898684836642856) (lf 90168544067620) (lf 35736342732825)) (node (lf 16711688377) (lf 9371720694350722990108) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 98415418540040) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 6198790635083801870468) (lf 3522851) (lf 999895883695128588) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 1008922874092453972) (lf 999920076709396548) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 1080958479172468766) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892579) (lf 135804585459738) (lf 1892579) (lf 1892579))) (node (node (lf 1946361875) (lf 3195229) (lf 8117450176030667472910) (lf 1946361875)) (node (lf 130304007577765) (lf 837761899331797032) (lf 130304007577765) (lf 130304007577765)) (node (lf 15436726406) (lf 131952938647596) (lf 15436726406) (lf 15436726406)) (node (lf 132507192090799) (lf 1818803) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51131384569883) (lf 9664815176) (lf 8117306070738196004896) (lf 51131384569883)) (node (lf 8855234388183685070992) (lf 1117010364996714582) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416773) (lf 1144019866924679232) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 5903588682303826657288) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335443) (lf 3514795) (lf 5682236762817187397644) (lf 1335443)) (node (lf 123705863954577) (lf 810743599766863918) (lf 107764756545596) (lf 123705863954577)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 70925010214945) (lf 990890333708189708) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1206988891270258698) (lf 3211569) (lf 1071978766501003276) (lf 1206988891270258698)) (node (lf 11745419427) (lf 1144037459983581280) (lf 1071986461069115472) (lf 11745419427)) (node (lf 12819325087) (lf 9297933724652820332584) (lf 12819325087) (lf 12819325087)) (node (lf 131956832239784) (lf 846775146974248992) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5838675991) (lf 3408231) (lf 87971265249306) (lf 5838675991)) (node (lf 61027123601455) (lf 963864887921655852) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925327) (lf 9150611975841031946284) (lf 1925327) (lf 1925327)) (node (lf 16175177905) (lf 882808893070671932) (lf 16175177905) (lf 16175177905))) (node (node (lf 121508719730843) (lf 864774700667502616) (lf 8781442900588476366880) (lf 121508719730843)) (node (lf 103916265447589) (lf 1135043455203901560) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255833) (lf 139654083887176) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 999877191728742408) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 8117261023746805940236) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 1026919680415924276) (lf 15972810832) (lf 8265006124671490523280)) (node (lf 68723839311901) (lf 8412670146501176623132) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 12013649934) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3309885) (lf 6936696425724523053070) (lf 87420906365063)) (node (lf 10920724719606218129416) (lf 83572547977240) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 96718788228421268288241712) (lf 1080981569588084776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930565189677) (lf 846766897885577252) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805780631) (lf 3391859) (lf 129752707727386) (lf 10805780631)) (node (lf 1071961176731410574) (lf 837768496401563700) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 8265096203806836424750) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 107764153057348) (lf 2056439) (lf 2056439))) (node (node (lf 10551816850933027127318) (lf 810733704162213916) (lf 990879887542419488) (lf 10551816850933027127318)) (node (lf 93696104730989123072213014) (lf 1080958478769815576) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 9372081019704308629600) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 6936696422425988169736) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1171591) (lf 3522841) (lf 7231862344203410636812) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 105562444988480) (lf 8781532981377116962864) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 9371972895929856196636) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 806234503587856410) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316510998665) (lf 3195211) (lf 103363622961166) (lf 97316510998665)) (node (lf 12416524425) (lf 1116978479159509020) (lf 12416524425) (lf 12416524425)) (node (lf 869299194036617376) (lf 1080962878158569516) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104127590573) (lf 90168544387108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407194820755) (lf 3441021) (lf 8707745992987516633114) (lf 120407194820755)) (node (lf 97318524493969) (lf 1008911879311720512) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698586323) (lf 1080969475765305396) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 1071977669606621276) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 864777999202385950) (lf 792723699739787300) (lf 122608365592731)) (node (lf 4362543157) (lf 8412471988117571960860) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 720650710592782344) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 96766150443016) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286739) (lf 70926889590849) (lf 1062924286098538504) (lf 286739)) (node (lf 10625612834976808796184) (lf 1116985075893731368) (lf 1062971568856858660) (lf 10625612834976808796184)) (node (lf 11584834534455804051482) (lf 7895990175650529263644) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202699579551) (lf 1112473779751305228) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 756688309946753158) (lf 3375401) (lf 999902480764993548) (lf 756688309946753158)) (node (lf 8412526040113556504708) (lf 1144030862913814612) (lf 1062971571004342340) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 1080959578684112926) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1112519960179884058) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704491033) (lf 3342685) (lf 122055320797198) (lf 5704491033)) (node (lf 103915460010125) (lf 963862688898400296) (lf 103915460010125) (lf 103915460010125)) (node (lf 180324806459400) (lf 7896161321232462676012) (lf 180324806459400) (lf 180324806459400)) (node (lf 140203907735727) (lf 15838666860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477261) (lf 126453502009446) (lf 103364830920736) (lf 33537319477261)) (node (lf 1466419) (lf 131956428898400) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 9371954901322555981888) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872528070710259515448) (lf 7231754255613330292744) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 73733) (lf 3457287) (lf 6493893502061884063756) (lf 73733)) (node (lf 123705863938201) (lf 1035923581135798318) (lf 129754989428796) (lf 123705863938201)) (node (lf 68723839311931) (lf 8412553052910864777244) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212065) (lf 135804585345036) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112711552868493) (lf 3359031) (lf 1071933685718958092) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 131956831510630) (lf 122060555681884) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 990879885126164512) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3178861) (lf 8117288053041151606810) (lf 10268893319)) (node (lf 11142112670088899641358) (lf 1116987275252531244) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925259) (lf 1117024660526923820) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 1112510066856788028) (lf 958547) (lf 958547))) (node (node (lf 121508719730829) (lf 1026904287253135384) (lf 882793493264105504) (lf 121508719730829)) (node (lf 9002857885867424759972) (lf 6198808653873847435288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711852185) (lf 8412724220483030745172) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 5903651732698609958920) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 3293455) (lf 693631317019148300) (lf 1105927)) (node (lf 15235063971) (lf 1135006071473012788) (lf 130856648556636) (lf 15235063971)) (node (lf 95509714830349899919687724) (lf 9371900838335818137628) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13134604257418382426180) (lf 882803942785318926) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 6420178585566483398790) (lf 3522881) (lf 999887087736193038) (lf 6420178585566483398790)) (node (lf 97318121824393) (lf 774704907478728732) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228420168508112928) (lf 9298167911833444024360) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1639378441399517228) (lf 90167940087844) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 12416458905) (lf 3375481) (lf 792718202181648410) (lf 12416458905)) (node (lf 35737416622125) (lf 1008905282241953844) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 1080987067548958766) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 14899634256) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615247) (lf 954848892238331932) (lf 8781713116566119088160) (lf 88521357615247)) (node (lf 1515671) (lf 1117024659184746520) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 1135043461646352504) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792886373586534460) (lf 999887087333539848) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 96766418878476) (lf 40134926082057)) (node (lf 99517145063587) (lf 1026926277485690944) (lf 1071953475720052784) (lf 99517145063587)) (node (lf 106115557073053) (lf 1144046257217454108) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369543845) (lf 792718200235491354) (lf 15369543845) (lf 15369543845))) (node (node (lf 720655664502898824) (lf 3178833) (lf 14899331086) (lf 720655664502898824)) (node (lf 26941055082509) (lf 774706006990356510) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042054213) (lf 7822257251347178405932) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298240007368015970476) (lf 12617932860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 122056126103578) (lf 8043618171440365453450)) (node (lf 106114751766697) (lf 1144019868133081152) (lf 106114751766697) (lf 106114751766697)) (node (lf 981902380739747986) (lf 1080987067951611956) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980549861) (lf 129757271711852) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 1026907585788018718) (lf 846766895268331556) (lf 8191075032088930599054)) (node (lf 4362543145) (lf 9371702679952213475356) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 16577003528) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634747966) (lf 120955406614536) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 8707854069482969071624) (lf 1138821)) (node (lf 10625756967207516225560) (lf 864785695783780396) (lf 103365904662576) (lf 10625756967207516225560)) (node (lf 105016045559963) (lf 1080959578549895196) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 12013633548) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 221195) (lf 3506473) (lf 8707745985290935238668) (lf 221195)) (node (lf 3154452519) (lf 1144031962425442390) (lf 1071964472044535876) (lf 3154452519)) (node (lf 8523341883) (lf 1080987066475216926) (lf 8523341883) (lf 8523341883)) (node (lf 16712081639) (lf 806234503990509600) (lf 16712081639) (lf 16712081639))) (node (node (lf 10182981046451145162756) (lf 3514795) (lf 8707854072781503954958) (lf 10182981046451145162756)) (node (lf 846773498580074636) (lf 1116985076229275688) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 647179) (lf 9150539918246993887276) (lf 647179) (lf 647179)) (node (lf 9372026984762366017710) (lf 1048627) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6241361933) (lf 139647641542782) (lf 14899478560) (lf 6241361933)) (node (lf 417811) (lf 131956697333860) (lf 417811) (lf 417811)) (node (lf 1827031) (lf 1144030862041055304) (lf 1827031) (lf 1827031)) (node (lf 2039993) (lf 8781280757807751200776) (lf 2039993) (lf 2039993)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 8707502790911056789516) (lf 2483134469)) (node (lf 106113677861009) (lf 1116988374428614702) (lf 120959433146436) (lf 106113677861009)) (node (lf 33539064438813) (lf 9371783744745506291740) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859683) (lf 1112519959240359948) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3506487) (lf 6936669404126758780942) (lf 7527046280383705464964)) (node (lf 26940786663433) (lf 139654083993726) (lf 129757271294060) (lf 26940786663433)) (node (lf 35738356260897) (lf 9297996775047603634216) (lf 35738356260897) (lf 35738356260897)) (node (lf 16040960235) (lf 135804585508896) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429708439) (lf 3309933) (lf 999889287564787738) (lf 14429708439)) (node (lf 105015240155279) (lf 837765197866680366) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 9372080991117006307372) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 107764152664132) (lf 811091) (lf 811091))) (node (node (lf 8117414157133615939724) (lf 131951596429336) (lf 8781532972581023940640) (lf 8117414157133615939724)) (node (lf 466995) (lf 6346391613663047041048) (lf 466995) (lf 466995)) (node (lf 1117015867253227672) (lf 9298276022413756923988) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 693629114774667272) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2617368583) (lf 3227925) (lf 7231844329804901122060) (lf 2617368583)) (node (lf 55528088969251) (lf 963872584167505978) (lf 1818752) (lf 55528088969251)) (node (lf 106115557187765) (lf 1080987066340999196) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418382180388) (lf 1112510063769780238) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7600842271574514024582) (lf 3227973) (lf 6493992582353198022670) (lf 7600842271574514024582)) (node (lf 97318121808009) (lf 864776900026302492) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 9298275998224501112872) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091627) (lf 122056796954660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 32437673631771) (lf 3473785) (lf 8781442897289941483546) (lf 32437673631771)) (node (lf 1369129474381430828) (lf 1135006071808557108) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 1135039059170656302) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 129750358917200) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326807) (lf 1116978478823964700) (lf 103365099356196) (lf 122606352326807)) (node (lf 1466519) (lf 1080950782456741916) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 135800423866400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 90169080578056) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152083657170950) (lf 3440927) (lf 120955675049996) (lf 9740205152083657170950)) (node (lf 99517413531813) (lf 1135012668542779456) (lf 1062971569662165040) (lf 99517413531813)) (node (lf 139100905971885) (lf 6346436652957855711262) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705543946405) (lf 846775146571595802) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 792721505079361672) (lf 3293521) (lf 8117360104038119899150) (lf 792721505079361672)) (node (lf 59926672416781) (lf 1008893187614048286) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 9297996777246626889772) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324271) (lf 16577495108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888236557) (lf 85771571781660) (lf 8781641055673546145818) (lf 18143888236557)) (node (lf 132504104607917) (lf 138548129792072) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327672045637) (lf 9298023806540972556346) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547829) (lf 14899634304) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 1134993976845107230) (lf 999906880422182948) (lf 8191210140077751713934)) (node (lf 8120639529) (lf 7084324429206577840156) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 990866690986631176) (lf 139103322218653) (lf 139103322218653)) (node (lf 1148555360443678942) (lf 9127854088) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155653) (lf 70927023841401) (lf 8781496930589865377800) (lf 155653)) (node (lf 35736342749209) (lf 837761898996252712) (lf 122056797192228) (lf 35736342749209)) (node (lf 16711622837) (lf 1080958479038251036) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 1062947927477813256) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 92918464454789) (lf 3277089) (lf 6936768482219049484300) (lf 92918464454789)) (node (lf 99517413499013) (lf 136348770959432) (lf 8707854098070271393852) (lf 99517413499013)) (node (lf 9298023808194401697948) (lf 6641602572536254922782) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1612353544697692198) (lf 990890334647713818) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 14161207443) (lf 3490135) (lf 8117414147233648443406) (lf 14161207443)) (node (lf 11068316686594672459788) (lf 774711504548495400) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1026937276964839556) (lf 9298023798844391161900) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538449985582) (lf 14764703795) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6241361947) (lf 98965711314996) (lf 90170691190816) (lf 6241361947)) (node (lf 132504104607889) (lf 1117009265485086804) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330785989) (lf 1135039059975962682) (lf 121510330785989) (lf 121510330785989)) (node (lf 974935) (lf 130850474614894) (lf 974935) (lf 974935)))) (node (node (node (lf 1335431) (lf 3416479) (lf 122054918537224) (lf 1335431)) (node (lf 88521357598865) (lf 1116987274916986924) (lf 129754184122416) (lf 88521357598865)) (node (lf 9224227824150620029082) (lf 7084360458003596869660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 882803942651101196) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 24740957888517) (lf 3440943) (lf 8781641047976964751372) (lf 24740957888517)) (node (lf 11745435815) (lf 131956428505155) (lf 129757271130192) (lf 11745435815)) (node (lf 12953575583) (lf 7895981175048344272936) (lf 12953575583) (lf 12953575583)) (node (lf 16711983273) (lf 792721498770374688) (lf 16711983273) (lf 16711983273))) (node (node (lf 1237015) (lf 3457381) (lf 122055321190414) (lf 1237015)) (node (lf 8707709976289488437388) (lf 864785696119324716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925325) (lf 9150593961442522431532) (lf 1925325) (lf 1925325)) (node (lf 16175194349) (lf 990888681219186736) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506840682651) (lf 783709907374686232) (lf 8117360113933724549152) (lf 121506840682651)) (node (lf 1482805) (lf 136355549151352) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 1135030259721961544) (lf 16711868629) (lf 16711868629)) (node (lf 8523833435) (lf 6936615357632695353352) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 6936669403027247153164) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 954862086377865268) (lf 14764703824) (lf 8265006124671624773784)) (node (lf 68723839311925) (lf 1116978477548503068) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 738668407637180430) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961593097067773902854) (lf 3473723) (lf 6051252710184853962766) (lf 9961593097067773902854)) (node (lf 10920688686960707141640) (lf 756688309945958424) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 70922862534705) (lf 1144006672785145896) (lf 70922862534705) (lf 70922862534705)) (node (lf 1126030764565946594) (lf 12013830180) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 3825410057) (lf 3309935) (lf 10335420442) (lf 3825410057)) (node (lf 855780697969049742) (lf 1116988374764159022) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 131953072865326) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 135804585803844) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 756690508633669660) (lf 87969520812064) (lf 18144022421519)) (node (lf 417815) (lf 8412471985918548705304) (lf 417815) (lf 417815)) (node (lf 6241869851) (lf 1144046261780856928) (lf 6241869851) (lf 6241869851)) (node (lf 70926889361469) (lf 693629117995892744) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1122439) (lf 3424537) (lf 720652914783420428) (lf 1122439)) (node (lf 55528894341157) (lf 1116994971498381370) (lf 8117450194722365145136) (lf 55528894341157)) (node (lf 139100906021045) (lf 1080989265364287516) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 98415821193230) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 97316511015049) (lf 3490121) (lf 8781388847497343172622) (lf 97316511015049)) (node (lf 101716705222793) (lf 1026906486611935260) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 7084360466799689891884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057823949) (lf 1071946879254511652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87421711769747) (lf 3375485) (lf 882790194729222170) (lf 87421711769747)) (node (lf 97318524526737) (lf 1116994971833925690) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 864790089333997620) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 122060556099676) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076311) (lf 783713205909569566) (lf 129753378816036) (lf 122606218076311)) (node (lf 2023591) (lf 7084306414808068325404) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 806222407751811080) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703804) (lf 8707601867903835865096) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 155655) (lf 70927023808577) (lf 882780302345797640) (lf 155655)) (node (lf 53328528777241) (lf 1026913083346157608) (lf 999920074561912868) (lf 53328528777241)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 806222408020246540) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 684626317392527492) (lf 3195173) (lf 8707655913298387664908) (lf 684626317392527492)) (node (lf 8412526040113757855906) (lf 131955623551060) (lf 8707854102468317904964) (lf 8412526040113757855906)) (node (lf 1564735) (lf 9150359766565317345310) (lf 1564735) (lf 1564735)) (node (lf 1958119) (lf 1062947928685772826) (lf 1958119) (lf 1958119))) (node (node (lf 5704458259) (lf 3244381) (lf 999906878945787918) (lf 5704458259)) (node (lf 103915728511117) (lf 864783497096069160) (lf 103915728511117) (lf 103915728511117)) (node (lf 15436791942) (lf 1116987273641525292) (lf 15436791942) (lf 15436791942)) (node (lf 140203907735783) (lf 2023646) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214830093) (lf 116557897359444) (lf 999889287967440928) (lf 2214830093)) (node (lf 8855301943827497320592) (lf 1135024763506229334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134705007206597) (lf 1080987068756918336) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 6051162634893771505672) (lf 2023639) (lf 2023639)))) (node (node (node (lf 729663413244969092) (lf 3547567) (lf 5903597691702104670220) (lf 729663413244969092)) (node (lf 123708011454623) (lf 837765197531136046) (lf 12617121852) (lf 123708011454623)) (node (lf 35738222026805) (lf 837755297430192156) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088905760) (lf 1112510063635562508) (lf 1585337444088905760) (lf 1585337444088905760))) (node (node (lf 9887652997285959254020) (lf 3309873) (lf 122055186972684) (lf 9887652997285959254020)) (node (lf 15503515811) (lf 131956697292900) (lf 130850474541136) (lf 15503515811)) (node (lf 17114325179) (lf 9371720700947792756776) (lf 17114325179) (lf 17114325179)) (node (lf 136354878750888) (lf 1112492472791433248) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5838725143) (lf 3424615) (lf 6493974574551758274586) (lf 5838725143)) (node (lf 61026184060943) (lf 1008900884195442732) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695883) (lf 9298185928430976794668) (lf 1695883) (lf 1695883)) (node (lf 132507124990128) (lf 1112496872717058108) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 103914654638221) (lf 954846693215076376) (lf 7231970441589584003104) (lf 103914654638221)) (node (lf 134702591025317) (lf 1144050654458658936) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868569) (lf 1135043453861691464) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 8707502788712033533960) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 999883789067042828) (lf 13221601413)) (node (lf 2617548835) (lf 1035926879670681652) (lf 1048656) (lf 2617548835)) (node (lf 33538661785629) (lf 1080980469271134236) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520133) (lf 16577052686) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 96216999387271) (lf 3326269) (lf 7231844330904412749838) (lf 96216999387271)) (node (lf 97318121824421) (lf 1008889889079164952) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241696) (lf 8412724196293774934056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792429613) (lf 882803944261713956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893321) (lf 3473779) (lf 130852219371546) (lf 10268893321)) (node (lf 1071961176664227982) (lf 864790094165835828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827023) (lf 9298113871936450363438) (lf 1827023) (lf 1827023)) (node (lf 2023651) (lf 120952453726259) (lf 2023651) (lf 2023651))) (node (node (lf 10551816850933027094542) (lf 837755301926486044) (lf 1062971568588423200) (lf 10551816850933027094542)) (node (lf 1515699) (lf 1143997876692123672) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 9298276031209849946212) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 7231844327605877866504) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1237127) (lf 3162395) (lf 738667310071709708) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 954868683447631936) (lf 990888681219424304) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 1080990364875931676) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676901) (lf 10335182874) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773261) (lf 3260747) (lf 107761669537806) (lf 97317584773261)) (node (lf 6789194545579406164104) (lf 1134992877669023772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 869298094524989600) (lf 9297969755648862617644) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9298240007368016167116) (lf 11811577904) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 8781532969282489057306) (lf 6862900449933387776138)) (node (lf 106114751783057) (lf 131954281414720) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916691) (lf 9298023803242437673012) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 1071977665580089436) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 954849991749959710) (lf 8117360116132747804708) (lf 122606218043535)) (node (lf 3825639465) (lf 1080956280014962716) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 806234502379896840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139544861982818492) (lf 103363220307976) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 548883) (lf 70926889394241) (lf 1071931485487497224) (lf 548883)) (node (lf 10625756950164884652056) (lf 1134999474403246120) (lf 1071978768111616036) (lf 10625756950164884652056)) (node (lf 11585104751533025091634) (lf 8264925057125391384604) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699514015) (lf 1112477078286237708) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 756688309946753156) (lf 3408169) (lf 882782498147827724) (lf 756688309946753156)) (node (lf 8412526040113757855876) (lf 1008923973604081750) (lf 1071978770259099716) (lf 8412526040113757855876)) (node (lf 8523358271) (lf 1080969474288910366) (lf 8523358271) (lf 8523358271)) (node (lf 16175128805) (lf 84670985691162) (lf 16175128805) (lf 16175128805))) (node (node (lf 5704687641) (lf 3318163) (lf 1062927584633421838) (lf 5704687641)) (node (lf 130304812884133) (lf 1008898685172187176) (lf 130304812884133) (lf 130304812884133)) (node (lf 1477224663142137864) (lf 8265096202707324796972) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203773485287) (lf 15972810803) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129505521677) (lf 16107307147) (lf 107762877497376) (lf 51129505521677)) (node (lf 434227) (lf 1117015862554853472) (lf 434227) (lf 434227)) (node (lf 188024407908374) (lf 1117024661869101120) (lf 188024407908374) (lf 188024407908374)) (node (lf 1693419988264583224) (lf 8117197971152999383048) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 2483101701) (lf 3490055) (lf 6936615359831718608908) (lf 2483101701)) (node (lf 106113677893777) (lf 131953072652299) (lf 130854501072956) (lf 106113677893777)) (node (lf 33539064504365) (lf 1080966175619760156) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321377) (lf 1062947927746248716) (lf 15101321377) (lf 15101321377))) (node (node (lf 95118293049477) (lf 3408183) (lf 6051225688587089690638) (lf 95118293049477)) (node (lf 1384489) (lf 1135033559263707238) (lf 1062970466929311836) (lf 1384489)) (node (lf 9371810785588751483038) (lf 7084387486198430908456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449976939) (lf 990890335050367008) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 3195245) (lf 6493992588950267789338) (lf 10671546515)) (node (lf 11142328850567662002214) (lf 1135001673762045996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1053962173398220938) (lf 1135039059036438572) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 958515) (lf 122058407641139) (lf 958515) (lf 958515))) (node (node (lf 846764701413228684) (lf 1035911486507892760) (lf 8117450185926272122912) (lf 846764701413228684)) (node (lf 1098981675520925874) (lf 6641530511643681980440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950489) (lf 9150611997831264501844) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 84671522357256) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 87970325725196) (lf 1006706695)) (node (lf 1017911383462019235) (lf 1144013270727770164) (lf 14764998748) (lf 1017911383462019235)) (node (lf 95509714830349899919687708) (lf 1080981568782778396) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13134604257418382426148) (lf 1112496869630050318) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7600770206283894702214) (lf 3547567) (lf 8707583856803861233678) (lf 7600770206283894702214)) (node (lf 11879653543) (lf 783712106733486108) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421873) (lf 9371954888128416448552) (lf 106115691421873) (lf 106115691421873)) (node (lf 13429788191944845590572) (lf 135800692539428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12416393353) (lf 3408249) (lf 8117360110635189665818) (lf 12416393353)) (node (lf 35737416622121) (lf 1026919680751468596) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 9298167915131978907694) (lf 14966972559) (lf 14966972559)) (node (lf 1859763) (lf 16577708112) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 1008892087766876188) (lf 1062937481580478496) (lf 105014166282395)) (node (lf 2023609) (lf 1135039057694261272) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1144050660901109880) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 8707583853505326350344) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9740061028098481635332) (lf 3326235) (lf 103363488743436) (lf 9740061028098481635332)) (node (lf 125905424130211) (lf 1035933476740448320) (lf 999920075367219248) (lf 125905424130211)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079493) (lf 806241100657721370) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 792713258540826760) (lf 3211601) (lf 129751902421006) (lf 792713258540826760)) (node (lf 59926672416805) (lf 783713206245113886) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953868501719538221060) (lf 8412553061706957799468) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298226494919463764140) (lf 12617441340) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8043618172539877081226) (lf 3539327) (lf 1071941381092147226) (lf 8043618172539877081226)) (node (lf 97318390276241) (lf 123154966773832) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 9298185932829023305780) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 130856782774323) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 1035914785042776094) (lf 8117414159328276348964) (lf 8191210140627843104918)) (node (lf 4362543129) (lf 6420241642551826022428) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 846775145363636232) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14093889002893577470014) (lf 14899281928) (lf 14093889002893577470014) (lf 14093889002893577470014))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 8781641045777941495816) (lf 1204357)) (node (lf 10625756967207516209176) (lf 954857688331354156) (lf 107763951239216) (lf 10625756967207516209176)) (node (lf 138001394393243) (lf 9150368772665060474908) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 9396215820) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155211) (lf 3522857) (lf 8781532961585907662860) (lf 1155211)) (node (lf 6912548903) (lf 1026943869671735392) (lf 122060555386960) (lf 6912548903)) (node (lf 4228243487) (lf 6862963506918730334248) (lf 4228243487) (lf 4228243487)) (node (lf 16175128745) (lf 10737836064) (lf 16175128745) (lf 16175128745))) (node (node (lf 10182981059645553180690) (lf 3539297) (lf 8781641049076476379150) (lf 10182981059645553180690)) (node (lf 1062952877965025444) (lf 1134999474738790440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 9298113870836938735660) (lf 876635) (lf 876635)) (node (lf 8855513644349823500462) (lf 1466496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6241624093) (lf 702645114081869848) (lf 129753110380576) (lf 6241624093)) (node (lf 1482931) (lf 1117018061578109028) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 1026943867054456904) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 630578723212591112) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 8781289767206029213708) (lf 4630618117)) (node (lf 123708011454617) (lf 1135002772938129454) (lf 14899773508) (lf 123708011454617)) (node (lf 68723570860077) (lf 1080969474154692636) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 98415686975500) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980976582794) (lf 3522871) (lf 7231817309306648477710) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 1135043454868357240) (lf 130856782921838) (lf 26940786647049)) (node (lf 70922862583857) (lf 8265006128515753967656) (lf 70922862583857) (lf 70922862583857)) (node (lf 15906726115) (lf 1062947929088426016) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 8707601877799440515098) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 864786795630952494) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 1080962878292787246) (lf 15906611405) (lf 15906611405)) (node (lf 811059) (lf 990899682174271556) (lf 811059) (lf 811059))) (node (node (lf 990895282651873420) (lf 1116976279800709144) (lf 882793496485330976) (lf 990895282651873420)) (node (lf 516153) (lf 6641539518842936737816) (lf 516153) (lf 516153)) (node (lf 136353804877976) (lf 9150612004428334268512) (lf 136353804877976) (lf 136353804877976)) (node (lf 2072701) (lf 8117261021547782684680) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9666265043505212620807) (lf 3277077) (lf 8117288045344570212364) (lf 9666265043505212620807)) (node (lf 55528357404707) (lf 1008908580441292858) (lf 130857722298476) (lf 55528357404707)) (node (lf 106115557187757) (lf 9150593952646429409308) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676963) (lf 122057804333070) (lf 15906676963) (lf 15906676963))) (node (node (lf 79724190736521) (lf 3260741) (lf 6936714440123032567822) (lf 79724190736521)) (node (lf 11879653541) (lf 85771571232796) (lf 11879653541) (lf 11879653541)) (node (lf 106115557171361) (lf 9372080988917983051816) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057873069) (lf 122057804513316) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50029859676187) (lf 3506553) (lf 7231970438291049119770) (lf 50029859676187)) (node (lf 1369129474381430824) (lf 864793392700719162) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513262256791076936) (lf 9298276001523035996206) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389599349) (lf 130853897093200) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282383) (lf 1134992877333479452) (lf 107763145932836) (lf 105014166282383)) (node (lf 1564839) (lf 9371657643955939688476) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 2023475) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 7231862342004387381256) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205152083657170948) (lf 3473695) (lf 14899314700) (lf 9740205152083657170948)) (node (lf 95119098552453) (lf 1144019867797536832) (lf 1071978768916922416) (lf 95119098552453)) (node (lf 139100905971869) (lf 1080956280149180446) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074083391570215076) (lf 1112492472388780058) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3342673) (lf 999895883829346318) (lf 1204243)) (node (lf 33538124849165) (lf 1026907586123563038) (lf 33538124849165) (lf 33538124849165)) (node (lf 125358554316997) (lf 9371783753541599313964) (lf 125358554316997) (lf 125358554316997)) (node (lf 69826438291503) (lf 655411) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537319477275) (lf 86871083409438) (lf 990876589007536154) (lf 33537319477275)) (node (lf 132503030833297) (lf 139647641436232) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241820741) (lf 1144016568389795898) (lf 6241820741) (lf 6241820741)) (node (lf 16443416757) (lf 14899216503) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 1144001176099864606) (lf 8707745998485074772004) (lf 1318945)) (node (lf 8120639513) (lf 774704902646890524) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 990890333439754248) (lf 139103053717661) (lf 139103053717661)) (node (lf 1148555360443678910) (lf 999895883426693128) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 882780299124572168) (lf 286725)) (node (lf 53328528793625) (lf 864783496760524840) (lf 1062939679261327396) (lf 53328528793625)) (node (lf 12953526441) (lf 9150359765465805717532) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 1071955126732570632) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 92919001325701) (lf 3326241) (lf 7231916387398939181068) (lf 92919001325701)) (node (lf 125906229502117) (lf 138547794247752) (lf 1071978769722228796) (lf 125906229502117)) (node (lf 9298023808194401632412) (lf 7822194193255813709854) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1612353545167495206) (lf 122056125866010) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 14161240211) (lf 3391835) (lf 999902480899211278) (lf 14161240211)) (node (lf 103915728511141) (lf 783718703803252776) (lf 103915728511141) (lf 103915728511141)) (node (lf 15436792014) (lf 9371810775139363586092) (lf 15436792014) (lf 15436792014)) (node (lf 13503584176538181550126) (lf 14765416540) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537051025421) (lf 102264246198330) (lf 6493992592248802672672) (lf 33537051025421)) (node (lf 7084346957107568115856) (lf 1135023663994601556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804037) (lf 131954280824896) (lf 14832804037) (lf 14832804037)) (node (lf 2040055) (lf 5239505895649074839560) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1062924287440945160) (lf 1204363)) (node (lf 106113677910169) (lf 1135001673426501676) (lf 130853695766576) (lf 106113677910169)) (node (lf 1126003273486450842) (lf 1080962877084827676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555735073) (lf 98415686582284) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1206980094170578948) (lf 3457327) (lf 990868892426141708) (lf 1206980094170578948)) (node (lf 11342766215) (lf 1117015862219309152) (lf 130856782774352) (lf 11342766215)) (node (lf 17114341567) (lf 8412490009113151242280) (lf 17114341567) (lf 17114341567)) (node (lf 16712081577) (lf 792721503333777440) (lf 16712081577) (lf 16712081577))) (node (node (lf 2080579607) (lf 3506533) (lf 8781713106670514438158) (lf 2080579607)) (node (lf 1433647) (lf 94567664255020) (lf 1433647) (lf 1433647)) (node (lf 1679499) (lf 9298167914032467279916) (lf 1679499) (lf 1679499)) (node (lf 132507192107185) (lf 122057602261040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914386186381) (lf 810731505138958360) (lf 999895885037305888) (lf 103914386186381)) (node (lf 4094074917) (lf 138554572406908) (lf 4094074917) (lf 4094074917)) (node (lf 14430150809) (lf 1144037459110920264) (lf 14430150809) (lf 14430150809)) (node (lf 8523833403) (lf 7231763262812585050120) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 7231817308207136849932) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 963869285632622644) (lf 1818704) (lf 8265006124671624773776)) (node (lf 35738221912093) (lf 1144000075715379228) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 806234502782550030) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105863866925062) (lf 3522875) (lf 87970459942926) (lf 9961593105863866925062)) (node (lf 10920724715757726105608) (lf 810731505474502680) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 70922862469153) (lf 8265096200508301541416) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941613) (lf 846766893926080548) (lf 1941613) (lf 1941613))) (node (node (lf 10330428900450345598984) (lf 3342703) (lf 120956614574106) (lf 10330428900450345598984)) (node (lf 1071961176731410598) (lf 1135002773273673774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449747535) (lf 1135002771931070510) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1062957276212330564) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 774704907143184412) (lf 999920074293477408) (lf 34636831121423)) (node (lf 516119) (lf 1080956279746527256) (lf 516119) (lf 516119)) (node (lf 12765696388745191374874) (lf 9298276029010826690656) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68726792364093) (lf 6051252706886319079432) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 90169349013516) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 1135009370007896122) (lf 999906881227489328) (lf 88253503491431971867082756)) (node (lf 103916399599773) (lf 9150611967044938924060) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 720660606197432346) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 97317584773263) (lf 3539273) (lf 738668412804562958) (lf 97317584773263)) (node (lf 12416589993) (lf 1035913685866692636) (lf 12416589993) (lf 12416589993)) (node (lf 869299194305118368) (lf 810742495758942252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132507057823917) (lf 90168543830052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008792731) (lf 3391869) (lf 8117450182627737239578) (lf 102815008792731)) (node (lf 132503030849709) (lf 1135009370343440442) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 7896071253637961613364) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 122060555608156) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 810734803673841694) (lf 130852890460196) (lf 105014032031887)) (node (lf 2023575) (lf 7822176177757792567324) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 1112467182413004808) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054572732) (lf 8781388844198808289288) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286727) (lf 70927023611969) (lf 990866690986868744) (lf 286727)) (node (lf 53330676293661) (lf 1035920282600914984) (lf 8707854084876131860516) (lf 53330676293661)) (node (lf 9150449853405299277976) (lf 7084333436405832597532) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 1112467182681440268) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 756683911430455428) (lf 3227941) (lf 8781442889593360089100) (lf 756683911430455428)) (node (lf 8412490009117514285188) (lf 1117009265149542484) (lf 8781641078763290329156) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 9297933719155262193694) (lf 4362592315) (lf 4362592315)) (node (lf 16040911015) (lf 1071941381091909658) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704491027) (lf 3277149) (lf 8781532962685419290638) (lf 5704491027)) (node (lf 130304812916909) (lf 92368640999464) (lf 130304812916909) (lf 130304812916909)) (node (lf 126458200178822) (lf 1135001672419442732) (lf 126458200178822) (lf 126458200178822)) (node (lf 132507192058063) (lf 15838576691) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4093911069) (lf 123154967126112) (lf 8781388857392947822624) (lf 4093911069)) (node (lf 8855301943827497287824) (lf 1026943870007279712) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098999269653364932) (lf 9150593972437638709312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 76974940848136) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3383707) (lf 6051171644292049518604) (lf 1089541)) (node (lf 88521223381137) (lf 864786795295408174) (lf 120958896275516) (lf 88521223381137)) (node (lf 35738222026797) (lf 7822257242551085383708) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088807456) (lf 122055186341900) (lf 1585337444088807456) (lf 1585337444088807456))) (node (node (lf 95117487743109) (lf 3326257) (lf 8781713105571002810380) (lf 95117487743109)) (node (lf 11745419399) (lf 1117018061242564708) (lf 1062971572614955100) (lf 11745419399)) (node (lf 12819226783) (lf 8264925063722461151272) (lf 12819226783) (lf 12819226783)) (node (lf 136355549855912) (lf 87966299349024) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10268893331) (lf 3457383) (lf 6936696432321592819738) (lf 10268893331)) (node (lf 61026049777679) (lf 1026915282704957484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 9371972904725949218860) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 990895278289027123) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682637) (lf 963853892469833752) (lf 8117414157129253093408) (lf 121506840682637)) (node (lf 134702859460773) (lf 1144052853481914492) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950549) (lf 1144050653250650184) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 8781289765007005958152) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 8707556834106585333772) (lf 13221798021)) (node (lf 10699552943005363372067) (lf 131953476067380) (lf 14899970140) (lf 10699552943005363372067)) (node (lf 68723570810925) (lf 9150539909450900865052) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328745918533) (lf 846754799298174990) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 96217938927759) (lf 3350935) (lf 720654011073822734) (lf 96217938927759)) (node (lf 92919941079177) (lf 711654512695427100) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288176160) (lf 1080987067146305576) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639378441399517284) (lf 90165322604580) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 101715631349897) (lf 3539315) (lf 6936768489915630878746) (lf 101715631349897)) (node (lf 1450033) (lf 98965710766132) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 1080981569990737966) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 120958292295760) (lf 2056419) (lf 2056419))) (node (node (lf 10551816850382935736334) (lf 864776899690758172) (lf 1071978767843180576) (lf 10551816850382935736334)) (node (lf 1564857) (lf 1080980469002698776) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 9372063007504822370404) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672121417788) (lf 720650712538939400) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1368199) (lf 3195163) (lf 8117306059743079727116) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 963875882702389312) (lf 122057602498608) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 1117024659453181980) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547845) (lf 12013748250) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773257) (lf 3293515) (lf 9530114062) (lf 97317584773257)) (node (lf 1417261) (lf 1144000076923781148) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 7084387488397454164012) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 12013928496) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 882790197950447642) (lf 8043492070650799079562)) (node (lf 132504104607919) (lf 1116998270368809024) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 1008905279020531764) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 120954869743667) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592719) (lf 963857191004717086) (lf 999895885305741348) (lf 122608365592719)) (node (lf 3825639449) (lf 9150341751067296202780) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 9127223304) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 107761266884616) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926620958785) (lf 74775381278728) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820312) (lf 1144006673658003496) (lf 122056797585444) (lf 87046201075363972919820312)) (node (lf 94905178124558541550665754) (lf 8412499009715336232988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 806234502648332300) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 106507) (lf 3424553) (lf 8117450174931155845132) (lf 106507)) (node (lf 1368103) (lf 131955757768790) (lf 122058945069124) (lf 1368103)) (node (lf 4228341807) (lf 1144001175227007006) (lf 4228341807) (lf 4228341807)) (node (lf 16711999717) (lf 98416626499610) (lf 16711999717) (lf 16711999717))) (node (node (lf 5704687645) (lf 3375457) (lf 78073916162062) (lf 5704687645)) (node (lf 130303739076749) (lf 1026913083681701928) (lf 130303739076749) (lf 130303739076749)) (node (lf 745551) (lf 8412670155297269645356) (lf 745551) (lf 745551)) (node (lf 140203773452463) (lf 15973376110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384602653) (lf 136349106659448) (lf 10738073632) (lf 51131384602653)) (node (lf 483379) (lf 1135030261064368224) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 1135039060378615872) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623416) (lf 999876092217098248) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8117206980551277395980) (lf 4630585349)) (node (lf 123705863938193) (lf 131953073414190) (lf 12617515068) (lf 123705863938193)) (node (lf 33539064504349) (lf 9150422815860589019164) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304993) (lf 1112518859728715788) (lf 15101304993) (lf 15101304993))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 84671925010446) (lf 6346382602072256233604)) (node (lf 26940786663461) (lf 136355549110392) (lf 1071977666184069212) (lf 26940786663461)) (node (lf 1581121) (lf 8412553059507934543912) (lf 1581121) (lf 1581121)) (node (lf 7449960547) (lf 1112510064977739808) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429642899) (lf 3244397) (lf 6936714446720102334490) (lf 14429642899)) (node (lf 97318524477583) (lf 1144008873016803372) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1144046258291195948) (lf 14832738501) (lf 14832738501)) (node (lf 1007699) (lf 1071960077420576828) (lf 1007699) (lf 1007699))) (node (node (lf 990879889489084556) (lf 131951596077067) (lf 999906880153747488) (lf 990879889489084556)) (node (lf 1098979476296319140) (lf 8264843990133075312664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354475983060) (lf 9298185950421209350228) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846250171) (lf 6936669400828223897608) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 6493974566855176880140) (lf 2617319431)) (node (lf 1351717) (lf 864793392365174842) (lf 15839510636) (lf 1351717)) (node (lf 95509714816837451367415836) (lf 8412724189696705167388) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134568224772871192612) (lf 98415820800014) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 8781370833098833657870) (lf 7600842263877932630150)) (node (lf 11342766217) (lf 810733704497758236) (lf 11342766217) (lf 11342766217)) (node (lf 106115691421857) (lf 9298185926231953539112) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639378441399468076) (lf 990890335318802468) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 828750302635278472) (lf 3424633) (lf 999895884634652698) (lf 828750302635278472)) (node (lf 35737416605737) (lf 1035926880006225972) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714383) (lf 9298185929530488422446) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 129749620490291) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326811) (lf 1026906486276390940) (lf 1071944680835235872) (lf 122606352326811)) (node (lf 1564851) (lf 6420178592157042720796) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 1144052859924365436) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 8781370829800298774536) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9740205143286557491204) (lf 3359007) (lf 107761535320076) (lf 9740205143286557491204)) (node (lf 99517413499043) (lf 131954281373760) (lf 8707854091473201627184) (lf 99517413499043)) (node (lf 139101174472861) (lf 9372062967922403770396) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079461) (lf 792718204798894106) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 792721505079378060) (lf 3244369) (lf 130851414065166) (lf 792721505079378060)) (node (lf 33538393350157) (lf 810734804009386014) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940559313576148996) (lf 1080966176693501996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007367613317292) (lf 13154803780) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 3309953) (lf 84670985928730) (lf 1286173)) (node (lf 132503030833321) (lf 126453501706312) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995625029) (lf 1135039059573309492) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549813) (lf 130856783339630) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 131951999672350) (lf 8781496945983028166692) (lf 8191210140627843104910)) (node (lf 8120705081) (lf 6641602571436743295004) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 882803942382665736) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204578824383) (lf 129751499767816) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 990866693402886152) (lf 1335429)) (node (lf 88521357631641) (lf 1008900883859898412) (lf 11811815472) (lf 88521357631641)) (node (lf 138001528610971) (lf 9297942725255005323292) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918370892693662) (lf 16577036300) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1171595) (lf 3375405) (lf 990868890010124300) (lf 1171595)) (node (lf 3154436131) (lf 1035951068926492768) (lf 1062970465587003472) (lf 3154436131)) (node (lf 8523341855) (lf 7084324435803647606824) (lf 8523341855) (lf 8523341855)) (node (lf 16711999657) (lf 12013797408) (lf 16711999657) (lf 16711999657))) (node (node (lf 10182981059645284696068) (lf 3375461) (lf 990869991937769486) (lf 10182981059645284696068)) (node (lf 1062946280693858444) (lf 783720902826508332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12175328519692063621130) (lf 9371900847131911159852) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372026984762365821102) (lf 846773490995847216) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51131384569869) (lf 711652313336627224) (lf 130852622024736) (lf 51131384569869)) (node (lf 1532083) (lf 1135032460087623780) (lf 1532083) (lf 1532083)) (node (lf 1761431) (lf 1035951066443415624) (lf 1761431) (lf 1761431)) (node (lf 8523849851) (lf 5682236760618164142088) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 303109) (lf 3178765) (lf 5903651734897633214476) (lf 303109)) (node (lf 123708011454609) (lf 837768496066019380) (lf 129755526299716) (lf 123708011454609)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778806307) (lf 135799082319884) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 8707556835206096961550) (lf 7527046286980775231620)) (node (lf 31338833158153) (lf 1144050654123114616) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738221944865) (lf 9150449844055423057960) (lf 35738221944865) (lf 35738221944865)) (node (lf 16846266603) (lf 1112519960582537248) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3162479) (lf 96767358402586) (lf 1253401)) (node (lf 131403519221903) (lf 1026916382216585262) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 8412553062806469427246) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 122058944577587) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282853224588) (lf 1134990678310223896) (lf 122056528756768) (lf 990895282853224588)) (node (lf 466967) (lf 6862900447727854010392) (lf 466967) (lf 466967)) (node (lf 136354475983000) (lf 9298185957018279116896) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926889607277) (lf 999883788798607368) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 999887087601975308) (lf 9597689991)) (node (lf 29140078370853) (lf 1026922978950807610) (lf 15838740588) (lf 29140078370853)) (node (lf 139101174472891) (lf 9298167905236374257692) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789637) (lf 1062947927880466446) (lf 15369789637) (lf 15369789637))) (node (node (lf 88520417992845) (lf 3293509) (lf 738668409583337486) (lf 88520417992845)) (node (lf 101716168319113) (lf 954848892573876252) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557105825) (lf 7084333445201925619756) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127639781) (lf 122056797511716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85231410240267290920763402) (lf 3539321) (lf 8117414153830718210074) (lf 85231410240267290920763402)) (node (lf 1369129474381414440) (lf 1008908580776837178) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184723389923400) (lf 7084387492795500675124) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121131109) (lf 8590590003) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326799) (lf 1144000076588236828) (lf 11006509092) (lf 122606352326799)) (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 135804450734131) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 738665111048454152) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 84122371432583) (lf 3178785) (lf 129751768203276) (lf 84122371432583)) (node (lf 99517145063557) (lf 123151745351691) (lf 8117450201319434911804) (lf 99517145063557)) (node (lf 139100905906333) (lf 9297915704756752678942) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 882803943590625306) (lf 1892455) (lf 1892455))) (node (node (lf 221203) (lf 3391829) (lf 8707655914397899292686) (lf 221203)) (node (lf 59927477723173) (lf 131951999713310) (lf 59927477723173) (lf 59927477723173)) (node (lf 116561924366468) (lf 864785691287486508) (lf 116561924366468) (lf 116561924366468)) (node (lf 13503584176538450182222) (lf 1466448) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51129505521691) (lf 92368641548328) (lf 1062971568185770010) (lf 51129505521691)) (node (lf 106114751733905) (lf 1008922874427998292) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879364) (lf 1080987068354265146) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991351) (lf 16577708160) (lf 991351) (lf 991351))) (node (node (lf 18144022470681) (lf 774711504212951080) (lf 8781532974780047196196) (lf 18144022470681)) (node (lf 12953526453) (lf 7822194192156302082076) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 122054917906440) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443547838) (lf 7231970428395444469768) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 548869) (lf 70927023841345) (lf 999906878543134728) (lf 548869)) (node (lf 53330676293663) (lf 954855489308098600) (lf 1071946878650286116) (lf 53330676293663)) (node (lf 12953526425) (lf 9297933718055750565916) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 1112519958971924488) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 92919001391241) (lf 3359011) (lf 8117360102938608271372) (lf 92919001391241)) (node (lf 125906229436549) (lf 139647305891912) (lf 122058944675908) (lf 125906229436549)) (node (lf 9298010295745849426076) (lf 8412490003615593103390) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040911075) (lf 122057804431386) (lf 16040911075) (lf 16040911075))) (node (node (lf 945853788618670227) (lf 3178845) (lf 8781496933888400261134) (lf 945853788618670227)) (node (lf 97318390243469) (lf 810740301567524904) (lf 97318390243469) (lf 97318390243469)) (node (lf 14362984582) (lf 1008900880974020652) (lf 14362984582) (lf 14362984582)) (node (lf 110621361574202983892762670) (lf 1818675) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 51129237069837) (lf 105562781081664) (lf 738678305187987488) (lf 51129237069837)) (node (lf 8855301943827497320616) (lf 1008923973939626070) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 1116998268757803072) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 5682227753418909384712) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1071931486695702536) (lf 1335435)) (node (lf 106113677910161) (lf 1144008872681259052) (lf 11812208688) (lf 106113677910161)) (node (lf 1126004372998078618) (lf 9297969746852769595420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 990868890009886732) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1206988890263601156) (lf 3178801) (lf 1062971567246245900) (lf 1206988890263601156)) (node (lf 15503532199) (lf 1135030260728823904) (lf 14899216464) (lf 15503532199)) (node (lf 12819325103) (lf 1080958479843557416) (lf 12819325103) (lf 12819325103)) (node (lf 136355549855972) (lf 846764694902824992) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1677910023) (lf 3359079) (lf 1071934785230585870) (lf 1677910023)) (node (lf 61026184060967) (lf 954857688666898476) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794255) (lf 9371954890327439704108) (lf 1794255) (lf 1794255)) (node (lf 16175194289) (lf 122057804611632) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506572230797) (lf 837753102903230488) (lf 8707655924293503942688) (lf 121506572230797)) (node (lf 93091568025198314593337380) (lf 139654084034686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950551) (lf 1144039658134208584) (lf 16711950551) (lf 16711950551)) (node (lf 17114833147) (lf 8117206978352254140424) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 693631313797922828) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 1008905281906409524) (lf 15838576720) (lf 8265006124671624741008)) (node (lf 68723839311917) (lf 8265096193911231774748) (lf 68723839311917) (lf 68723839311917)) (node (lf 1053968771944571042) (lf 9529876494) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 9961593105864873598986) (lf 3277117) (lf 6493974567954688507918) (lf 9961593105864873598986)) (node (lf 10920724719606218145800) (lf 837753103238774808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96716463925156082222497824) (lf 9298113868637915480104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68726792478821) (lf 846775147242684452) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88520954929289) (lf 3482023) (lf 14899429402) (lf 88520954929289)) (node (lf 1071953480082833550) (lf 1144009972528431150) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465167) (lf 1144009971320029230) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 1071964475467087940) (lf 2007219) (lf 2007219))) (node (node (lf 17044242358287) (lf 783712106397941788) (lf 8781641058972081029152) (lf 17044242358287)) (node (lf 319511) (lf 774702703623634968) (lf 319511) (lf 319511)) (node (lf 14967087323) (lf 9372063005305799114848) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419804) (lf 87970057289736) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 6936714439023520940044) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 1144016569262653498) (lf 8707746005082144538672) (lf 88255274414894044227608610)) (node (lf 139100906021037) (lf 9298185919634883772444) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443613413) (lf 1112477079225761818) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417976457) (lf 3162443) (lf 96766553096206) (lf 88520417976457)) (node (lf 11879653513) (lf 131951865495580) (lf 11879653513) (lf 11879653513)) (node (lf 869299194305052832) (lf 8412526040109193527340) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139104396091565) (lf 98417297588260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120407194837147) (lf 3416479) (lf 999906879751094298) (lf 120407194837147)) (node (lf 106114751783081) (lf 105562780532800) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1062970470351863900) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 837756401438113822) (lf 11006902308) (lf 122606218076303)) (node (lf 9076653869361316282518) (lf 8264898035527627112476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 806229004821676040) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548160517701820) (lf 738665114269679624) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548871) (lf 70926889590881) (lf 122054918144008) (lf 548871)) (node (lf 53330676293657) (lf 131952670761000) (lf 8781641061171104284708) (lf 53330676293657)) (node (lf 1531963) (lf 7822203199355556839452) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 806229005090111500) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 756688309476966532) (lf 3309861) (lf 8117414146134136815628) (lf 756688309476966532)) (node (lf 8412526037914533249156) (lf 1135023663659057236) (lf 990899678751719492) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 9371720695450234617886) (lf 4362592303) (lf 4362592303)) (node (lf 1892519) (lf 1071955127940530202) (lf 1892519) (lf 1892519))) (node (node (lf 3557007385) (lf 3293533) (lf 882783600880680974) (lf 3557007385)) (node (lf 130304007577741) (lf 954855489643642920) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 1144008871808401452) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 15839158380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6241394717) (lf 125353990381668) (lf 96767761055776) (lf 6241394717)) (node (lf 8855301943827363070096) (lf 1035951069262037088) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1540295949585891350) (lf 9298167925027583557696) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1693423836756623476) (lf 6936606350433440595976) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 872488965) (lf 3424519) (lf 78074720927756) (lf 872488965)) (node (lf 106113677893785) (lf 1008901983371526190) (lf 14899707964) (lf 106113677893785)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321437) (lf 122057804316684) (lf 15101321437) (lf 15101321437))) (node (node (lf 95118293082253) (lf 3391797) (lf 1062926486464200716) (lf 95118293082253)) (node (lf 15503581351) (lf 1144039659006836836) (lf 1071978771869712476) (lf 15503581351)) (node (lf 17114325167) (lf 1080959579355201576) (lf 17114325167) (lf 17114325167)) (node (lf 136355549839528) (lf 98417028759584) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 10671562903) (lf 3539303) (lf 7231844337501482516506) (lf 10671562903)) (node (lf 61027123585039) (lf 131952939237420) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794187) (lf 1080990365949673516) (lf 1794187) (lf 1794187)) (node (lf 958563) (lf 990895284127760444) (lf 958563) (lf 958563))) (node (node (lf 121508719763613) (lf 1008889888743620632) (lf 999902482107170848) (lf 121508719763613)) (node (lf 846777897163571364) (lf 5829873772398985314328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101239449) (lf 1144052852273938504) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 639585922467348488) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696314450053) (lf 3260687) (lf 8781343810401557757964) (lf 882795696314450053)) (node (lf 11208532131) (lf 1116991672963498036) (lf 129757136912476) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 9298113862040845713436) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 59930162274341) (lf 846775145766289422) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 113810124972175) (lf 3440961) (lf 8117288046444081840142) (lf 113810124972175)) (node (lf 11342766245) (lf 756690508969213980) (lf 11342766245) (lf 11342766245)) (node (lf 96718788228421268019740704) (lf 9150593959243499175976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639370194860933164) (lf 98417297195044) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10805780617) (lf 3252619) (lf 7231916395095520575514) (lf 10805780617)) (node (lf 26941189365801) (lf 954862086713409588) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695887) (lf 8412724199592309817390) (lf 1695887) (lf 1695887)) (node (lf 2056403) (lf 120954265763920) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 85771235688476) (lf 122056529149984) (lf 88521357615255)) (node (lf 1515687) (lf 1080987066072563736) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 9372081021903331885156) (lf 14967070931) (lf 14967070931)) (node (lf 114852565098911132447113276) (lf 8117288043145546956808) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1122313) (lf 3244315) (lf 999889286625263628) (lf 1122313)) (node (lf 95119098552483) (lf 1008911878976176192) (lf 1062946276331094064) (lf 95119098552483)) (node (lf 139101174472885) (lf 1135039057962696732) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547813) (lf 16577151002) (lf 16443547813) (lf 16443547813))) (node (node (lf 6493974569610265067656) (lf 3342667) (lf 120955809267726) (lf 6493974569610265067656)) (node (lf 33538393350181) (lf 756691608480841758) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 837764093523214380) (lf 1613893) (lf 1613893)) (node (lf 8855504637150434525356) (lf 12616958003) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 990876586591518746) (lf 8043618172539944263818)) (node (lf 132503030849681) (lf 1135012668878323776) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1144013269854912564) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 120958292590684) (lf 16712114357) (lf 16712114357))) (node (node (lf 7010483411371519295630) (lf 1008893187278503966) (lf 7231970443788607258660) (lf 7010483411371519295630)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 12013600776) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023825007) (lf 9127460872) (lf 70927023825007) (lf 70927023825007))))) (node (node (node (node (lf 1106053) (lf 14167680482238152835136) (lf 999920072682864648) (lf 1106053)) (node (lf 10625756967207516225564) (lf 810742500255236140) (lf 1071946879858491428) (lf 10625756967207516225564)) (node (lf 11585104750433446281242) (lf 8486285986010308657180) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8265145767599913156766) (lf 9395658764) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 122891) (lf 3457321) (lf 999906878811570188) (lf 122891)) (node (lf 2751782947) (lf 1135024763170685014) (lf 1062957272789778500) (lf 2751782947)) (node (lf 4228341791) (lf 8412670147600688250910) (lf 4228341791) (lf 4228341791)) (node (lf 15504023721) (lf 738678303241830432) (lf 15504023721) (lf 15504023721))) (node (node (lf 10182836931263069306884) (lf 3440993) (lf 999920073085517838) (lf 10182836931263069306884)) (node (lf 130304812884109) (lf 131952670801960) (lf 130304812884109) (lf 130304812884109)) (node (lf 876623) (lf 1080980470344876076) (lf 876623) (lf 876623)) (node (lf 9372026984762366017742) (lf 16577839214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4093878285) (lf 138548129915004) (lf 120957017227296) (lf 4093878285)) (node (lf 417827) (lf 1144037460319125600) (lf 417827) (lf 417827)) (node (lf 1761491) (lf 1144046259633373248) (lf 1761491) (lf 1761491)) (node (lf 2040053) (lf 8707493781512778776584) (lf 2040053) (lf 2040053)))) (node (node (node (lf 106501) (lf 3211529) (lf 999877191997177868) (lf 106501)) (node (lf 123708011454621) (lf 131953072824366) (lf 13153992772) (lf 123708011454621)) (node (lf 68723570860085) (lf 9297996768450533867548) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095008) (lf 1071955127001006092) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7526974222789667537028) (lf 3473719) (lf 6493947546356924235790) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 138554572365948) (lf 1071986468585324652) (lf 22542605918217)) (node (lf 35738356260913) (lf 1080966176425066536) (lf 35738356260913) (lf 35738356260913)) (node (lf 8255299691) (lf 122056528519200) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546503) (lf 3260781) (lf 738675006653104154) (lf 10671546503)) (node (lf 131403519221927) (lf 810743600102408238) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 9298276000423524368428) (lf 15906480325) (lf 15906480325)) (node (lf 1007667) (lf 1071960073394044988) (lf 1007667) (lf 1007667))) (node (node (lf 990895282853224602) (lf 131951597019160) (lf 8707745996286051516448) (lf 990895282853224602)) (node (lf 1098981675319574692) (lf 1080949682676662296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123159665344664) (lf 1135039061720793172) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846119099) (lf 7231817306008113594376) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 6936696424625011425292) (lf 1543626759)) (node (lf 24741763391523) (lf 954865384912748602) (lf 15973728366) (lf 24741763391523)) (node (lf 95509714830349899516968988) (lf 8486511165991677591580) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604253569890156580) (lf 990890333842407438) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7600842271574581174410) (lf 3195205) (lf 90169483231246) (lf 7600842271574581174410)) (node (lf 101716705222821) (lf 837755302262030364) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691323553) (lf 1117024660258488360) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057873125) (lf 990882085961695268) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1269787) (lf 3449251) (lf 8707655920994969059354) (lf 1269787)) (node (lf 1369121227842879528) (lf 131953476108340) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53331750412361) (lf 1117024660661141550) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 129754385449040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 131951865454620) (lf 96768029491236) (lf 88521357582479)) (node (lf 1466535) (lf 6641539521041959993372) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 135800021213210) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 720650715760164872) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205152082650513412) (lf 3408159) (lf 9395896332) (lf 9740205152082650513412)) (node (lf 125906229436579) (lf 1116998270033264704) (lf 8781641067768174051376) (lf 125906229436579)) (node (lf 103915996946589) (lf 9372080982320913285148) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497435301) (lf 846761396367941658) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 792721505079378056) (lf 3260753) (lf 9530507278) (lf 792721505079378056)) (node (lf 59927477755949) (lf 86871082860574) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910645915652) (lf 9150422824656682041388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 13154312260) (lf 1957999) (lf 1957999))) (node (node (lf 2214830107) (lf 83572548526104) (lf 999920073890824218) (lf 2214830107)) (node (lf 106114751766673) (lf 16107307080) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933445) (lf 1080969476167958586) (lf 5704933445) (lf 5704933445)) (node (lf 16443547861) (lf 135805659758702) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 1116979578335592478) (lf 8117450188125295378468) (lf 8191210140627843072142)) (node (lf 3825541145) (lf 6862963500321660567580) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 98415418146824) (lf 123709890928797) (lf 123709890928797)) (node (lf 140203773386943) (lf 130851011411976) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1062971566977810440) (lf 1138823)) (node (lf 88521357631633) (lf 1026915282369413164) (lf 120958090969136) (lf 88521357631633)) (node (lf 855787295844221082) (lf 9371729701549977747484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 806241099718197260) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1269899) (lf 3391789) (lf 999920072951300108) (lf 1269899)) (node (lf 6912598055) (lf 131956428505099) (lf 1071977664975962192) (lf 6912598055)) (node (lf 12953575611) (lf 774711499716657192) (lf 12953575611) (lf 12953575611)) (node (lf 16712081637) (lf 10738393120) (lf 16712081637) (lf 16712081637))) (node (node (lf 10182981059645553131524) (lf 3391845) (lf 1062971567380463630) (lf 10182981059645553131524)) (node (lf 1062952877965025420) (lf 810742500590780460) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695949) (lf 9150548925446248644652) (lf 1695949) (lf 1695949)) (node (lf 9372026984762097385646) (lf 96762392371248) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223397517) (lf 756688309610414104) (lf 10738466848) (lf 88521223397517)) (node (lf 1466531) (lf 131956831551590) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 131956428505160) (lf 14967038163) (lf 14967038163)) (node (lf 8389615707) (lf 5903597689503081414664) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 565253) (lf 3195149) (lf 84671790792716) (lf 565253)) (node (lf 7084274890716363292816) (lf 864790093830291508) (lf 130855037943876) (lf 7084274890716363292816)) (node (lf 35738221977645) (lf 1008892084880998428) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 806229005224329230) (lf 7181492323) (lf 7181492323))) (node (node (lf 1171471) (lf 3391803) (lf 8781343811501069385742) (lf 1171471)) (node (lf 89462576903014139050622984) (lf 1144052853146370172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 70922862567473) (lf 9371810772940340330536) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040943843) (lf 87969520574496) (lf 16040943843) (lf 16040943843))) (node (node (lf 1677910025) (lf 3211631) (lf 103364428267546) (lf 1677910025)) (node (lf 131403384938639) (lf 1035923581471342638) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 1080966176827719726) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 122058945486916) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1143997877564981272) (lf 1062937480238071840) (lf 1302559)) (node (lf 516147) (lf 1080950782188306456) (lf 516147) (lf 516147)) (node (lf 136354475966616) (lf 1117024664016584800) (lf 136354475966616) (lf 136354475966616)) (node (lf 70926889492573) (lf 8707556831907562078216) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 8707583855704349605900) (lf 10134560903)) (node (lf 55528357437477) (lf 1035930178205564986) (lf 15972958318) (lf 55528357437477)) (node (lf 103916399665325) (lf 9371954881531346681884) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789605) (lf 1071955127135223822) (lf 15369789605) (lf 15369789605))) (node (node (lf 97316511015053) (lf 3342661) (lf 8117306060842591354894) (lf 97316511015053)) (node (lf 12416524453) (lf 963856091828633628) (lf 12416524453) (lf 12416524453)) (node (lf 106115288670369) (lf 8264925065921484406828) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639725) (lf 1062947929356861476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85232590831888008332066826) (lf 3187075) (lf 999902481704517658) (lf 85232590831888008332066826)) (node (lf 97318524526761) (lf 1026922979286351930) (lf 97318524526761) (lf 97318524526761)) (node (lf 184724396580942) (lf 1080966177230372916) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131093) (lf 8590909520) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365609119) (lf 756691608145297438) (lf 120957285662756) (lf 122608365609119)) (node (lf 2023615) (lf 6420223628153316507676) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 806221308240166920) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 8117306057544056471560) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 92919001325703) (lf 3211553) (lf 130851279847436) (lf 92919001325703)) (node (lf 125906229469349) (lf 125353654517832) (lf 8781532987974186729532) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 9371702681051725103134) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1612353545167495266) (lf 1112496870435356698) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 1812127763) (lf 3359063) (lf 8781442890692871716878) (lf 1812127763)) (node (lf 59926403915789) (lf 1116979578671136798) (lf 59926403915789) (lf 59926403915789)) (node (lf 125358017388676) (lf 8265006130714777223212) (lf 125358017388676) (lf 125358017388676)) (node (lf 13503584176538450182190) (lf 974928) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1946378253) (lf 94567664803884) (lf 1071978767440527386) (lf 1946378253)) (node (lf 132504104607913) (lf 1026937272937513044) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804051) (lf 9150611983537613340730) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 1112519965682810988) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749213) (lf 783718703467708456) (lf 882795695508586532) (lf 35736342749213)) (node (lf 12416622761) (lf 8264916049926136627228) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 122057804283912) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1148553160883421374) (lf 8117414143935113560072) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p39955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a29a8c52f0a4a027c04d81b5036611ec2fe486392ae218a9a7c49f083d284604f809d027228429a6c3fd0ef60e6c23783b2a697251c49653498a5e14940d785fea68f259c457534587a20f3404f809d03de18cc0fc53438f661ff29a0c82d11620f2299fc95711294cf64b689269313009c00f87fb0ffa1c44385859b13114cee04e809b0c6603c299cc4a50f4e4bfc3fe5335813e27744fd8a27266a299a99bc47503714cd60ac8439227d4cce1fb82c7028a225c4a38864a663009400f859b03b204ea97fc52f0a56027c04e8027003e006430b92ff044a07ba997c77907694cb604f809b03694cae2d98994a2df007c00c8aa5829e023a546c10f148d28e60788986937704ec1f3498985620f9a387c17703163e1a1b7c989069a0dbc298852b0e1e26ec37b8727141e2ad438d871d0f321e5c34a868d14722a3453a8aa515564cac130916ea657123c1f8829926530b04448882d11420cca552c02700320c141478a9587360eca546c37713252a0e414886694732aac292801909fe2a045078027003e28841c48387051a097c2528a39136e023c9954a398f0a027404d85b104722a2c07884f102963b2c1f3470f8a56007c51c870f146926ee4c48a95156a26ec5414a118c2207e24ddc52b003e26ec349850893774ca45088027003e00643558aad0f1213c4546899506f60e0c1468a2304be2a9404789bb265701c47ec4aa594ee14bc29585a50b5e2a9455e881315761e9c3fc87fb0962185a994c52b0a4a007c00c85090d2613fc9958aad1422009c00c9328a6570dec4ca5329851a288c12f91da952b26241b7852b003e1c3c54a532787aa1d5a50fca1f04be09745244a1f943e098450b531794e2097c50c43b187360ec254aca0f152a4c5c2d88a8100e226da98bc09b013a01bc4c980f10a5e14ac292801915162a0427e8071136e16ac2d98223045a2a8430b89d70bfe179494d850f251145be52683b587360ed254aca0f05320d3400f8019152a16cc2d689b7011e2a2c1fb82c7112e209c432931713252a561a6809f0136007c00c8aa1152a16ac2d88a8b264e02340769329036a275c2f291970c5245bc0bf909ca65314bc292809f013617f42ff81b308fa11d41c35327954214bc2958525013a026c7f78623132603c4111822d0c2e17fc80b4a95941e0a6400f8019136e023c1fb82c7112e209c4328fef0c52264c0a2931702522a2c2d18a94a62f027404d80f103f60514092811113ea087c4eb498993124c5a992c5e7243d4c8e04d9321a3ae488c17f9070a63f125498ec7a108270e542094989813a026c00f8019263a1a644ca80f32636023a387c6990a110dbe1b78989262e1c3c98ec01f0a56142298dc09d01364c6c0795317813a026c00f8019262e023c046931b829e03d298bc09d01362ac6079899293130dbc297852b013a026c19d8727141e2ad43c2898900de2a0403889b7132616ac2d9836b154229d4078880d1026088c55c8ab70c2e1e9c3fe499184be0b024c4c72715021c9c507834d0dee262434a8ab10f020a6c4c9836b14ea0fc416388910d0b20b4493868493131c9c00f80190d521c5455c8989011e02342d9836b1542263e4068a7493132ae44c48aa1101a26424c4caab0a4a006427f85ad151613c47f6436f8a5e14ac292809d003e00641a38989131e1e24157834b094212bc256836f141e2ad453a8695262e13fc5558aa10b6616b42d3808f136e2a2c30f807109e2401a1b7c36f0d3226524c4c09d068e2a041b78988932329d41b58992931f02741a3834d131e26445078ab515620a6c3c2878113260dac53a83f1262e2a842d985ad0b4e26dc5458a9500e204a42b182c70b22224498cc96d11fd4c5e409880d156e2ae425793158f4e1fea4c8c36f0d3e26524c7c34d0d520dbc1b2836d132225f414d8781131e261c4bf83f104be0b04448863b105a0d264938682868f0d1c1ed8348a62732cc08c4dd1849e0ac2659c8db10b7250442d4cb18b9a05b21d7c39b075d1fae3f587410fcd2f8e5f18cb1086a32ca65fc39d0f5a109265ec39d083d13ae3b987e889cf13ac1e684e6997732fc65d88091979364e6c98dd1100e374a693c1ad009602da67fccff1016349a988c4a50ff94c3e9878543261a4482987c5430a8a4444986c5990a0d4c2e04d83150a7e012405c5309926a23664a788d8a60f0f6c27145938f06164a963c04b258d4c164ab88b4a607026c025853901712af655e8aa5101a29da980c307017122964a388a4a5ff04bc096861725fb14bc01552fb813a035297cc03905e2029c97bc35725eb20fc4b088a8a5e7027406980d5011a022c09c84ad08164b2240fc0a71082207c46c84f4a5e3210c977c94112194bb6276864f008213d2975c8dd111f244c44752e98b9e1d5a973c4ad07cd4b9619580c4a5c7174c299488d80722234053c095014d031604b80c4a5c30b9c04652df92da22c296ec2d901194b6e01192d98d16142296bc14104254b56170808ca5a720f4968c95f1091051e0a383e6a59f257c43552cd9272244c422488d84d20f16420894f11190ef61de83c509954b2e2b1858ea5931e2415383e68503155406c427384e60a0401552c78a7213fa962c491040e133a961c63b0ca50fa61f4839304c610fc1d352c185ca0b4c1f352bf87d210ac26452bd8c761a023c7c77d0f1d) (ReplayFast.packedGroup 6 0xd3c24a83331142228c416882512a224ac9cec7930e5e1a029c6c36f112a47cc9bbc47508de4e328f9c2ed013e026c0138019269e4ddc4078809273a47cc5098a03142a1fac3d386e10fca06ec1468a0b0eea270c500843904c644d28f9c2ed26ee203c404939d269e47cc5328a67094a4e8a8f9c2ed26ee203c404939d004e00649d091f3094a4e8c4ed84392752138c1fe828926da097489a53a98706265a89ac09f013644d29d1c7870fd61e9c9d151f385da027c04d80270032277455f84390fd61b841468aaf04be44d68f99135030e419a9d0c09b013e06ea9cec5310a4a2ae455b87eb0f4e1bbc9bcc7710fc94dde9bb93af269e296c04f89d308722a849a8937907fa4e5e27184a313de056489f537993a62824176802700320a24523825d274d4dde2738aa126a30e0c4c6512d90122ae41bc8a26912b0dbc3c688950b72149429785fd0bfe027c04d912d269206cc9a8823312fe026c9ce831f0fb24e3c9cb535181364e7c9a88a1d155228449d08246a6a3026c0138019102a4d8c50c87750ee21f641478320a69311d423e9376a25b0dbc3c688950b72149429785fd0bfe027c04d934903664d44214847526f2205489653498a4a14bc2ff934910124ebc9cf5349813e149429785fd269232fc0fd85ff0efa4ea45048a891552296c1fc875f142227bc24b93b114de0d5421693b3898e233c41289550f254ec6292852f0bfe4ebe119898ca75b0514541895aa75320549d487410f4e26fc53d938f04664eb29d4c2ed004e00649d487d9275e29d4370828d225a0ede1cd83b6a75f027c65f938f04664eac9c793ad9316044c4c153a9813e32fc3f18775225a08cc9d493ab933e269499189a6a7534e149d2ca010226281a9c2c983130a4c8e219936aa25b29ac4d48113147d22561b7857f0b0e225489681af26e61f7c9918243270a4e7e404880b14dd4e161b7878d273e4e14554539f86de1e3440a8a7b270b28442de53238852009c00c846f08e61374144938506de4c8c4049379a6f22822991d323013a4e341a7936b149a294c51493958e220d1a896c027003244b4176939f271e0a249a793a5101e20249ca8a131402283c50a85fb27521e9c4e187e3274e1b841318a0aa72b0bb4013801905124eac9ca93a923b14eae9d5936ea69f027c1ce934ea753027c2fd8cbf27264ea44e453ab813e294455f8433094a32f453253a9887228f29cac2ed04ba287c526939514a54e9e04f809b226a05fc83353a5941226bc52d8a4708664dbc08785fb13a54e7e04f93650bf632fc12193a514de4e7c4058aa115521e1c3d384b10fc61c943fd53a59012205453d8a750f0e1e9c25887e327471c8c3fd539f813e026c5048a6f13a6296c1aa842d229a05fc841512d813644b450e939f26ca17ec12493a195420dec9c5539f8136009c00c938f273e0c6418f828f0dca2a829cfc37713194e6e16387932707225c4a38958a25b14bc292880f10124d8c9c7912d02ea180c9c1939b06ee4e761bc8992a73728841c1897ea70747c43d387e327064e5e04d802700320c64374828ea3e3026c55c938b144d44b689691f0a71f0e6c1fe83b2a6c74e3c9b151f1813647c42fd89d7138a4e2e373831ea3e3026c0138019144a2adc18c831f0dca0a3a896d39b0bf628941bc8ab6912b14bc292809f013622540d9860323e244b49c5938f09ce4e5c9cc810f2737275c1bc89c4a73326841bc89b6a72f285c1bc8a4ca717027c04d81b3271544b604f8cbf013606cc04e839b07660f341e883fd03de4e3c4d789d314b629bc4f78209085e44b29c7c809102a29ec50c8a750f4e1b9c3f151f1813e1494297809b0366180c65f809d004e006417691f107360edc1d9828d079a0f441fe81ef271e202440a8a7b14ea4e563d393918dc21f8a9c7c09f135e274c52d8a6f13de1114104912d82b244b28f8c09f0a4a14bc04d81b30c064e2c176802700320a2404f8cbf013606cc4048815271e4e448f89380a7231e9c529939326d547c6273809f197e026c0d987e3272209748c1862923e24e4e225843313954e465268a530e4a1e1c25287faa71f027c04d81b3271b267c9c3d387138522569b985fb0fae1f7c44a899f1412270c40a8a0508de4e1e0878a00912b22549be93872717291c4d79389821e274a9c3c815270211cc9c2c9c5270726840878a16a70328fc4d4810f13994df6237847926ef286440a8a1c912b0fe421482ed26ee0e6c237846326fa26bc52d8a6f13a6202c104848d06aa2a8455484c70f0e233c3ab8825112a4e041da9323079a1c9c3fd538187f2009c00c8255051a190454e829b05814df61cd82ed004e0064404881514f626a452a89cd0f0e082c3ab937d26ff0ed432f828ca6fb027c04e83cd07a207bc4f4937b82b244a29bbc2ed0852009c00c828926ee4de69b58a46a6ef026c9b589a51392082c9bad18323360bfc8295373885214bc292860326ca11c49b0937108da4dba9b8ca09101e284a9b7d36b26db291c4078a50a6d70fe43be83930ec209749b4c793074e4d9e9a38952a6cb4d8c553881114dd4d8e407881514f14d8650e880f144907d625881ee83e307c41ee81f4a6bf4d549aec19926b7060c81e53398f0e4ce29acc96110fd28462588a1091a31e9c3f2482b905623429abc38301e94d5604f809b20b605fc8985353894a)) (q (ReplayFast.packedGroup 6 0x280c4ff8a0d072a125414f83c9116a20944518333069a03d44be49bb8f0e4c4430493af094a44cc3fd870b0f1a44d41fd86f70d020e441c989bb07fa24b2340c77d0d0228c452f8299092a4e22340c77d05361e4c4a8882d116223fc49383c90d021ce42c78a59092e27b2496c77d145228f414c8495072a4e22481c96d12a122e63ac875d0ec21f943f0846f0dc229223c6c77d133e26744d189a7135a0fe414c8495072a04ac1e488b1117220b4414895112061a163c987310b1d116e3c385b906de1df451284a508b644cc31a862f230a4c443ff879b0dee29cc9d7870b0f1a1d6c496899f134626cc1fc82990f261a144a8492d8efa28ec4ef89e313e624b414c868494771df40928ab3140628ac52f892d0532126c4168a3b124e1cec3404ab3824a0fec3be8395092e28ec4ff8a0d053e4e2251dc3fb0efa24b441688b107920a6c14c8a30925b0fec3be935c8f1b1df450989bd0f1a28ec53289f915660fe41ca8497079222c445b882d104e2544496939c94e716e41b78a61156e0e5450783f90efa027404d89b713ea049424b8993267603d414c837707922884459843b104622fc2094a2586de289455b881114e928962dc836f207a28945398a13137a29e41aa9395276a01c454253b594761e34999539583f6080c8c289f89477027414a829b05322acc51d93178e1612bc1a54a7386de0274408875b140a26a498b8a73069a0d3c9ca8a2ca62f01c45344a7387f21df43c98959104e225c9cd82c905364c5c3498a72a7370fe43be939aa07b0dbc81e89971022261a9aac947112d45be04e8365272940f604e809b06f603d48b780f2944b28644088a2488b716e404e809b08b640f4510897f047a4d5a81ec4a50b7240f499d89930b72129481e933b275e260299dc09d013608f499d935714694cee04e836b09d20f3c1a1503d8b720dbc81e9355047a027404d801f0032023c0778383141e16e411e809d0136007c00c808f01de4cec1c18a8100e23fca9aac4a522660fec3be8997130a1d6c21d87a1092a104c9c088bca30b027c04e860b03e126ee3c38025003e1fec3fe89892746182c4dd5133813e0e743d98426a07b116c25285b9136e4ebc4d18aa91342267c1a7903d070625da81ec9a1133e027c04e8027003213a41fe9345051226944ce825d21b246140e0913288b716e404e809b003e0064176845b27322aa404780ef12ed2aa611e897688b72aa423584710b720dbc4fe846b08e2116c252809f01364ebc1bc9387269213a49a293b5147a27944e481fd02b24d540cc903ca76b0fec3be83930ec2043c4e389cb13820a6424a812527130f244589381905a4d764a88792a69308f44bc810f13052aa62528aa905da26dc9cc889507fa138a554c4a50b722aa41fe84e509c60de44955135825204944f64aa99552225604d8379112a0c7a554c09f013624ac0dc89fd949a043c4eb49af8ec21e4a495c23d1325225604d802700320de4372828f063116e61b7809b004e006444a892b0b7226bc50e89fd15524d949d084a506f244d418f831909c61b941fe828ea26b4d94235847127124db2554ca1d13fa26bc3d38aa10dce1f9c9be93492712291a4fecaa715524e7c89a8aa08b7324ac44a836f101e20249c089fd0b7244b49ae8a2708e647c24feca1313fa283c89ac473142f1b9c3f545b9a70212941b7880f125622543be809f07f216e451293a1137a0de49d78a3b05321e3450b9135276a217c41688b107921254532839d08b6107a9dac09f013605140fd820b036a276a89ac09f07220e4c1ca936d14ca11ac20f4a17813a026c03780f3132d1e360948125152e28444fc45b9a70224ac44a809f0136009c00c87a70b722884239934f0fd61f940dd8a610dd21dd44eb828f1556293421a8261226916e69c084a50f0e1e9c3fd889506de1e3450b85b927671dcc9c6c7230fc1285e9c084a50f0e1e9c3fd892b112a0dbc04e809b003e00649c68a170ee61f943f0808f08e61c94079897ea71b12943c3839b07fa262250bca1714371c8c3f54a17a69211cc50d89c5022a285a9c0c36f102a2024495889526ca286453a8a7b0dce1e9c3f3847d26fa4e02495c36f12564e7c9c693b194f62054554538d86de24ac9b288950f4e18e450489af14de2a841aa83f90efa4d4452387750fca1f84214846308f61b8452d89d315361234104875d27654dbe4ab8954a6a310fc9b5463986de4d94176809f102a29d45028639147e4dac2148433197e295231cc3f90f4e1e1c3be852f0a560e6c3ba87e10d8a1b8498b8a710eba1e4c4a98823123e194c31c863b0eae29cc38587fb0ff247ce25885950c2d24ae44a836f23e624ac553936f101e4e3423683fd26a2276a9b7c36f12564dc444a91f308524dbc553846d07fa4d444e94aa7a6ba2aa44018aa6a6bb203c4048abea6a34e849b8809f01364d4440789bd04164ebc51d93a909ba4d748cb53af813a0db49ca5351894a02749a884dd27524e5451753a9813e026c1a7921f227a061c83853a3804e007c385871105614d469a884e8a7432a844078ab6a71b4dc48f9842926dd24ae1b7889523e610a423a846f08ba4e349d0892b26d628f29d0ca4b27422024546ca8d135d4e864df810f14a5292e4e9880913b924ae3c384a50f4e1fec450d36b0dee0fe43be8a4d0e161c445258a290536) (q (ReplayFast.packedGroup 6 0x4e84553812326ca101c25288b1044a1f9c11c87f710524ebc3c3852f0a56009c00f82b127461ffc30b85a50d2622e49b688fd822a262a45cc02700324e3c1da846b051922c63c6836f0bee1fdc11f882890cf052411f4865894a1e1c203823f0292219497f87fd0ffe1d449d183e690cb149400c85a509f920a64e9880f13b51fde3c6836f0bee4d940919371013e026c11781b9085211b4238936d26d64d823f3c7870a5e14ac3a087470ffa262430b478d86de17dc9b28aa7094a048c203852f0a4a180c117937309c91c469b5897e8e1f12ac89946818f0e1e9c3fc460992ce23f22fbc45b024516e60c5912888b716a4295801f0a0d08fe04f809b26be027c04d88b88253060c897412386de027404d801f003216e411f812308b60fec340880b100629e450985f713b618242d0808f150a2a5c0388129021e1c3c528814507fa1dec43283b5104e095444b82c9069a265c11e80f48c1317dc4ed8111151d17de04f809b046e06d430485f714a2044c547468188b60fec3be809f0136007c00c8a15157e20443ad8a7b0d0216840478a87153201c4094879312b620a4433814503f61c3c4ee85f703691c3e04f809b0e1d1a0654881130222294c4ee8609813e026c11b846d0365163e9b58a2688b726f440189be824716e41b7845b02461cc455489a5133e163c21484730fcd163e9a784e727564e62091c5b908b6125439893490b72116c24a81230c121cc42c7810f0e211826037809d013603c44bc458f88b61cc409185b9092a15cc2c780711482043c4e744958bf208dc340412388b61cc42dc845b06de0fec24a8609116208fc04f809d01361fdc9a281f1094618bc0f784e5024610a42399377028a1e3445cc18b02ee063c824478d8f1a27223fbc3fb0a5e14ac3fb89c9022627442fa85a10c3e18da3fbc10f13ca04940fe81448c1307ec11b822b028a049439889c1021e279224ac36f07f61df4433882912b612543af8792892b116c2dc84950c121fdc458c5f90d011fde4e88731021e290a398c39b08de0ff4342c7750765182624a836f08b616e42fa86090d03027c04d93368c134d34433882912b60fec3be8609135e2722304c5a110ce20a44ad885f105a23fc1fd877d269a043c52281290d09163e22d85b9013e026c50385f526ee4d340dc9386892b16e422d836f10ce20a44ad885f105a23fc1fd877d0f2608ac3be87310eb21d8424a8a4308de4e3a24ac5a1269a44d42c78a4488b708fc2dc836f0efa116c0fd860910160fd450a89bf0d022a442d08a87092a2a62340c999046a04444ee46098b72116c31a81fb06de26a4502868114d6027c04d81110c1206ec4e646098222044c304468187f61df42d08a6914da12560388129092a051222dc23f0b72116c1b7449590be219c416882911fe256c342445b88b6027404d801f003212540478a38892b026c04f81b5101626fc4ee820926bd116e2fc85f50fee202c4df89dd02222a4211fc5b906de116c11f84950bf217d434047f7939a29ac08889a88d0326dc4eb8111151512561b785b908b608fc24a86330d011f9e9b589a08f1b4dac4e24711948604444e44681813a026c00f80191326023c07844958f4e1e1c98887fd091612ac25884af13ea283c4db812507f612543b887e50fc21ba41c38681146a0d4c9104681885228b450c93a926d618264e6847b147d12563be8a61146a2aac1ca82990eba4e2211fc7a70f0e12540fd86350c664c443fe87f9091612ac25884af0dee1c2c9d98609271a08fc3ba89eb02262792304c77d133e26a44d189ab13660fe414c83530ebe1e4c4a88955105a209449388cf257a131c4d884290dc21faa11fc635276604949c68775274a009c3ba80190ee20a3c3ac83fb125a18243f3823f046a11f49c2897e847f026c11f847f06f60c72304c3930eb2027c04d87db0376043c38844958f4e027c00f8019230a125430487590eba1d7c3b086810fca1f843708a71141627c44d88a49040611ec231808f14fe275452e807102b23ec2340d1850f4e1e1c04f862f0bf217d43fe8a6b135627ac4e884ab04064dec52b4609892a46143d38787013e182431785f90bea1ff43fc848b095612bc340878d135226744d189a713360d4c0ac81ff0e4e44aa3c6c78d13d604444e0478d8f1a080c0fe89cc8f1b1e344e5811114ad1e36092809f072a4dec388c3f90efa271c14c93888d03267c4e18111140d182624a91850f4e1e1c3be8681091612ac25787f70ff21824388899f140a280c4ff89df07f644d41ca8203270221d445881cb07920cb48ce47118f4e1e1c34087f70ff2182425784ab091612548c2877d07f21c443c98951105a22c43c6899d134626b414c812b07911e363d387870ff218248c291350f191fde3fb86368f1b0fe4257848b230a1df404e809b0f2625444ad882d105222c443383c9053228b44f18203028a01bc07889808e230e5452a89a713ce080c74d4681892a46143d387870efa44cc3fd87fd0dee1c2c38886090f1a0fec89a88b90d020e4c1ca892d14aa28ac4f3877506a6080c3f087251d4522e604f809d0136281450189ff13be28341ca848d04060a7c1e488b1116a20b4412885f10f205140e4806f02b203c40da8978892b46143d387870efa027404d84a526224ebc89987fb0c5e182437b870b0f1a0fec89a88b91376) (ReplayFast.packedGroup 6 0x13a231cc1230a56007c34d85088b1f1df41f7936886e31e9c3fd93270f4e14bc295868123e61fea1a4c12306920e6c1ff868486df1d3c3f24349813e32fc09185310a5e14ac292809d004e009400c836f06921a9435184fd0f1a163c5508a4d14c22a2c5408aab0c7213c41b88a210866098c8f7478d8eda1e1434e86a50f4e1f8c3c685710b2a208e3fe86810ee312bc38d437181360dc42c783188693048c1a4882d080a009c00c8ab51046129427183710ee22094148482d95422ad440a8a748ee30d2404f8cbf0ee2209609185310a562a8455a8815104629d43c387a7080a12943fd84e306ce1a5c38d4771949a2984555889714410d2604f8cbf0246009c00c83490f4e209441683750ee20a4444a88a1102a296c5238a9b10ca2872450c019004e0a4452a8a3f14e2286444bc2630866476244ac019004e0a445318a4f14ee2ab451188658856098c8ec47718ee24e42416c12306de0d24412882d004e006444a83db11420f3417586a1052120b64168865112d228604d938a912f14bc29285ff112d22561a487a70f0e0dbc29785250ff622542ff8a1a912f08fc4e989cd102a276244ac349024620941b78865112e16fc1168894912f027404d80ef112b26544c68815130d219604f809b036620b60a785be904b1014252837f09c50d261b78123104a0dfc27383490bef08bc2df4349904a027c65f852f0a4a17fc2fb83490fd520964328abc86df027c04d836f0bf606ea411caa110122ae23f3caa10c73263c55c458f813a026c17082db15610dbe3b9809f197e048c298852b0a4a027401380190b1e18e43d387e50fc615fc3c68a63149e276421a8ab50dc21b9c556836f14451e363c386a50d3a1a8c32386ef0eae0f541eb87fb0e360d7c1a1463982461e3431c8abc8f1b048c2fb86398b621a944fe89b68bef1014297852b013e298c52789d9086a2ad41bf84e3094627dc30d815922bd163e3b9858f024617dc3f287eb0f4e0d222fbc1230ee6163c202809f197e18e43d387d3149617dc3c68a5b086a2a841bf93968f1b101404d880915720dfc271831f09464cd231cc7730b1e048c3f186390693292c1a485f7948e20245294349813e32fc01380190bee202455c8a6706fe1b84373843523e20a441a48aae8bef027c65f80270032296c21a85f68c73048c20285310a5614943c384a50ff6138c1b3872506e21c6c34b86ee8b1f163c5238815147d163e43287a70fc6027c65f80270032163c52d89d314de10ac2fbcaa10dc21b9c1488a9b069228722c7c09f197e009c00c881526c629d44e682ed27261b84538836f85220d2613193a68247027c1b781230f1a1c441a488150b1e28142fb8cbf14aa18e451f8823139a1f9c21a877326d64d8a411c09f013606ca3f3ca6b147e04544e6463987361dd41d9c401076517de3c6836f0bee163c43287a70f0e0d2440a8a0514ea048c2978525004e00643f38a3f07361dd4200847b26fa11e431c85ff0afe4dfc3ab47e788520fe43be809b07261d849b587931432254c3738823115e0e9c12a831d06f6261a2c7c36f06922024388878d0246101c2c78a0f15721e1c25287a722661fec2728a61085211cc23788a11441163e1b783490e221e342fb81230fce1cc44048a15104a294c21484730b1d209e3be875f25961e4c48188fe8fcf101c25287e708ea13923f3c4070a5e14943c39339094a1e9c2d28a110ff613a43f385ff0e4a1f82412c09f197e20240138019080e139c27284a5142a2ae45298a67225a2254219825d051247621a4c78d0bee0dbc1a48aa1104a1e343988348904b28245238825269e225452d932314392096214847326d628721a4c36f0bee28241fc878d02461df404d886514de1e1c3d38aa1117224b41a4879312b2209c44b82c104aa20945239351143a1b9c18e837b1319209612a8401124d0d261fc877d0e5e1d643ae875f0ec22a6c5448a470dc20e6c20089270fc209542bf82c10eae2244320882d06922a72388c78d0bee048c1b7877d02a21c4443288b1141229bc1fc8aa1117224b441287330eb21d7c3b088fd1512291c11185a5076a27bc5498255092204ac4bec2c112ab0f2496f8890904b24b41fc81fb0efa027c3c98955131a20941168223119e274c4f78491098e10a42178cbf14b524b61a98355145e45bc50e49278eea0ed247ec8b10bee263245cc09d052a0a6c14c8a9d262e28ba458c36f0e2220544c3836f102a1c4409185f70f1a219453a88b10b4a1e9c29785250136009c00c822d0bfe18e450c837b0dce0c7c18e87e126fa19bc14748b1940a0fe43d3878703f61df4297852b14da261c1168223139a27a430b812b0ffa122c25584af14aa28b41ca81590532219e0e483c9260a21e2432d39f27611c46091878d0bee0dbc398822f04722194214847312f222c42d288670e22260a432c123044a08bc0a8878d0bee0dbc297852510ca292c99c84a50f4e275c2d287e70bfe1f92432c12304721e342fb836f10ca22c699c898d10122662432c123047208bc3c687310bee14bc29285a50bfe1fac43388651325219e50381151401219604f809b004e006437086e7051e287c9d387f78302065c0cd90488f1b17dc091836f26ca4e8455384070f0e12943c687f71052219443388b1047208943f388b907ce0e6c3aa936d0b1a23f245cc5f706de)))) (q (q (ReplayFast.packedGroup 6 0x283e1e7834490d721ac08c895f10a9283625e8358941719c414748ad919a22b2504c5670ead275e4eb86d09293252439e4a0780460a324e9c325037e274a502c5ed1407277447949339266258447948578ae6181203dc96110ad01e603d800100f1280642189ff9106086a4fec11f10b3253c42c49fb90d6257c46a490192ae2402210c39d084127e6435895f10f927de02e80db25f523be2e388ee93e7017402180db011927c647d8885919a22124f7c53313db1b0435f875693a702744e949eb897a085a4f4c04709fd279e07e811693cb1eb421048b1880a138a28cc5190a2a22c24f1c5730be1231e4a088c6908f233442349df8b0a17fa441c941110527764b08908937b027406e89bd002e034a4ebc93725de17ba4eac5c70c35274e06b80d913a3017407c49cf8ee61f8a4e6c09b00ba036c06949cb832a17ba4e4c539009619c427f49c1813a017407080d2937f00bc4d849bd8a7a027406e89bb835a02da4dbc02f014d26ce45588f89363145c4d049af8f161e1c30a49ad8a46147c34587270e3526ae0d78248935300bc03b49a782f2263407e882290e3250443849a5808e023a4d1c0630a1126864cb80a6933f0c141c2499d9272243a4ccc3a1073e00aa4cbd2cd0da122ae48988aa932b077430b498f91f624442ad85150bd91e5601d8794804b009400d853f0179263604a8037031602924c5c1d703b60f9a4c3c29b2579261601b80ab259a1b3a49cc913127125fe29c80bc8c3b013428046198c3a149c30c49798a5214b430b49778f0e12ac9a147fd8f0e1ff24b5c0470a010ece1cd83b2883f0e7420f492d80ea2126424895f106923fe82a8187234523be318860291af1a34158489591de1472414c8a111e51c4601d80a70ab61c3e42388cd11f517d631a8602883f12a420f452b8a5e149404d88d7125a08f411986030a5617d438787110312061c8414711a10e0614930470f813e026c47f45f58a56235c4968233047a489c4ed89030bea102425284e28a57235c496823d0466489c295882913b2275c35287108a571c3c46b84d509b61494496823d0a5e08cc30182270472048c04f852b12d61e1c4bb921f0bca179c54789bd13f229940ac8e7322aa4cc430b83e70b460a5444a8aba92ef027c4f7897f14b525ae38788d7244e1494496823d0a5e08cc3018227013e14ac30d897712f227bc4b58a5a92f3027c40285e713f6299c0ac915292ef235c496823d0a5614bc113861b013e27e4532896b82b24552387c8d70a4a24b411e852f0466180c11382390a561c3c22c861b24e625ac4ed89bd021e29424b5d2270bea179c546492d91ae489c4cb892d046e08ac4bd863512f2027c4b585e9131625dc4c2897f82b244f24bbc70f1332200c2d6899492d725e404f809b210e05fc8a9492d932e489c46b852f0a4a263449688050812266425284e312d6180c992897892d706bc90e8623243d20e64a78838925b2654407898c920720a44ec48ffa29a41040ce915291af048c8c748bd920625aa413c9611265048e913812303f6209c0138996904f026c04e80f48beb274c40289dc8247048c0fd809b013a03d44c685f511ae25dc10288271179235e46b88ff0bea048c04d81fb0f7614bc292809f125a16942fe81b4925b14bc29592ff094a185246bc1fb013e02740f888d7117923fe04e809b03f603d409187bb0a5e14944bc860311fd17d6091809d013607ec07a898d130e204c913412383f6026c04e85f5125a263c46b81fb024625fc317809b013a03d4996897892ff07ec04d809d03fa03d44bb412392fe14bc4c788d70a5607ec09184e9094a266e2d4861e8247489c2028122931f25fc45e48ff813e026c47f90411313064c8a94415872a056420a4983872a10524bfc1fb013a17d404d8827125b03d44c3492b87a20f340f74827813e027441345f583f6026c04e9227100e17d48c280f5133117d62fa88bc91ff05e40be908691fb25b44b545f5a44e20440df81fb0136027407a932b0be922f60fd809b013a22f246bc09f013a45540e090fa917b03d44bd48b98466139a458c0fd02bd22be31c80a69143258446b482d8b0a13f2413c4a309d20f440f7482382be1f9e967883c8f2b02942798639908e233446f45f592f6080c4bb449592da22f222dc77d0f290d262568342846304ac41340278c72009a08ac1871f61009e01381230a62149404f809b022a29d411885ad0ee617d455a880b15721e9c3f287e108b611f437783490c6606d21a4c6970691116e2d789b70ee617d43d387e50fc21e1c298852513ae08fc31987fd079a043c526892708f21f9a118c027046217e44eb845b151508c65458027013e026c24a81b5037608c423d89b7022629323f3c27f0ddd12564eb8a8b004e116e088845b136d045624a89d70fce2a2c08a8823047e08ec08889b6904718d4273837d13250456545849513ae11bc08a8a4c8fcf12544eb85f5125608fa1eec3dd02a90dc632d875686931e9c3c385310a56208a013c63906921f9c29581230c720d2441687850eda1a7429880270d46191c04e83710e3612bc151834306d2264a1a4c34908de11d431c81231326275c526837d2636043c4db4897829e022a2c7c3930b1d22561ca849702b222522c7c7610b1d22563be83fb024a219a432c5990c2d20960a782428f1b15fc3ab46858946) (q (ReplayFast.packedGroup 6 0x4cc63439324a65b0bc415d89b7145a26a2995c0690a9e03944b292fb066a262c26f815104914c5e29d86750cc64c5a993c1d101b129c62ea875681ab0394538833d01aa076c0eb898b2582137c1c653258a761bac991c7d9147614ca98dc53b0cce196c98bca3b0c0617fc3e9878ca62b129c48f531182fe2aea986ca2d01494c160cc857b0f292a6e17889b725a62a6a980c5690ba21d5a97fc57b02314bce2798ac902262d32971c83f0155349e0238d26912f038402e8896a5bf19a44f452db8af613ca96cc669258d4b2e075830f26054afe02686770a054af697d821f01b14a0625587b310010dc63338370a4c3194c48988b6a3e7147c29486eea3e34d2c1e451d981a601941f351858d721c94377516f8a922a6a8afc8710a3944d632486eea2671ae439186ee9e633cc4896c6bd0d7644ae2c085890ead05362e18160828f05340a3511d908e0292841c25f09e940f6394866b0ddd3ec63b987e49e6314dc39486690ddd2ade55b8cb09e5f012418380b481130b840444e738ad6041a693c063011532c607e818302bd2da61f38133026e00aa55fd2d101852af6438884f01852aee07e815e95731efc36a46c78d8e17c255bc9fb15252ad63458504956715449714ab180c600aa557c7bf0da12ab62d28506955716642824aa994c613d2553c14f01212a861a38ad2953b14e402580b69537014c9724a9986420e3a343c2510d0d2416482892892e7153c034832501b123164628972952f066405446798da2146c2f746658cca19e43ab4a938af613da548c9430e012a3696785c3151a057a547c5730bd92a3600988889517170c544c0fd02c12a1633e8a818fda1bf2528c4d714a129fe01780a494f7039419e92fa94f3153453bc68b0e3529d602980c294e70be44db46878cbe1a1c3234a7181ca0cf42aa80d6949b014c0624a478a9e01a406c4a25896a20924f2c0a7000203124d3c2e1011d261e3d984ab0841261600580c292eb1acc195870292db01a4469496785a20b8c1f349658a9e01a40694961805e291a4afc05d25e51e5604a879492af02644d3494f812a261240fc03b103d208e01b8822929b13b4526494b8f02261a4a4c54b2619251e04d9300927b1e0495e46838f021a0a33fc7810cfd13ce27684f289ef13b427b44f589da13d2208c3950821248e3c192ca8f231df43c847938efa1e4a2c8c7830b211fce3bf87f28fe31dfc3f84417872a105a0aec09902b9058604c816082bf02640af40c7812e031a1d3c393074d030604b80c08187025c0614921891a4afa052c095014902a604a80a881570254055491f873a279248cc5531449234e2a692d89063234c41848c591a6231244dc8d3113521a64698868910f255c443482f92ae20ba466c957124120864668820919723344654873919a21ca42ec8cd10b9214e4668852916b258445a401592c20052445c9611115206e48c881a91c72464471405b928e016a489c947124524164b389488b8b259c2e248ed92ce2592475c967123d22fe4b388be913f259c44f424d92da093243ac96d10e923a648989749193244c464481d929e2072444c95f111120664af881891cf257c49e473d929a1cf245bc94b0e79171648285c48a3b23ac28e48b591d21472459c8ed0a392226473851c879322dc1e44887916a0f22419c8b307910936443824c90632224126405b9062016a417c82f00b5206e419805a802b206c00a48219042005240ec81d0029206640c801494df067c05b852102d925fe04d897e94db1e1c98a4a6b8f0e4c42534c09f196105be04f816e82d7027c0b54171813e05c20b9c09f02e5034604e80d08503027414040d9813a03623fcc7870ff1109e1ce8426884b0e7421248018f0e20023fdc7870ff505b604f816c8177026c05d40bd813602f205ac09b01691ffe3c387fe820f0e8408343e98ed60fa2129c39f04a5299e2a692da81af027406b40d3813a034a05cc09b017102de04d80b681ab155406a4a658ae617fa411c09502fe03f441180aa94c7228441b4a5389da294c2794a618c6a277a52fc54d0a6528ee2e58a3a93bf14d44ef4a5d8c6221962a5886494b7147c29385fe94b31eec3004a57866a0f9a4a1c9131285295632e866d0ead26562a985c70c622652529c11100e9294626f805e949f03b40494a4d80760bfc327881e9497025c41b884b00ea030c09e81bf0481017e02f8a4a9483039c5204a4b80c20f9a4ddc09b01d614f44dd4a498d661c0a523c9a900ea0fdc4be4a458a6a026c0758d2694874c243674a41813614f40d68043016d20ee466883a947f0bfc8ec4093829e0b9c048c091002e024a19fc5350b0a013427e429385be0f9a145c293003a0a2a06ac09d00ce0cfc06a4a3d83c20f9a51dc5c90ead1b4e4ce86d285d30ba41f348bb8792234c45d486d92c221b251cd36f0f1d24269ac8908946b01141708292946314d4023882c944b02742e981e7144928be17c9072945b20dc41fc961107d28ae7978f3107cd28a602684fe928349f43df9280921b24344a088da944f10141244a2582da00840694a239446427c0c4904a944706140ce917694431ec43fe4a1f99b233444048cda943b4bd41ac431f863e34ca211c39d0952108a4ebc5170a2a1f144eb4a1b96e22da44048b6c9433189c2f74a15873a108a509c7c10f8a4472508c8830421) (ReplayFast.packedGroup 6 0x4d8e01d9362a9d7013c01554e990e2210c05554e78ef60ed2a72c0530181538e3ce94710f9625be476896e922b23f448a54e1815a0c8c02280f2a9bf151c2ae54dd90521572a6dc55d007e5252833c2f905e60bdc83353eb8ec24faaa6cc49512c5535e01d88af09e553563c487870e2d534e01994d180a601daa67c06b0a115336454940f907e503a40fc4ed103d04ee00d80170275532e9f9894900d203baa64c6b30a8a2222a63c053157e20f2a62c6cf0c921402a61c2f90da153064c2815ea97f010c073808aa97b0664a4b94bba5e217b2a5cc8f311424b6aa5bc5a30a0d180630085210c0d52d62568344a7a705dc9e954b382f20be405444238f5a108aa58c03b287552be045808d05464f129f0c04327c152b60d8830b017552ae00d80b6932f265c05554a989ba0e2aa53c1a314d15296023895ea9472a2c08f84370be132c62e18cb09197232c48854a190e62442a4fc4f3121a17b2a4ec70f0abd526e0178053149a030c4d48075093604941a7829912c152664228851014e00040614a598076029c41f88f31082236429084f30ac215742b9862114b226c2a4bc03703320292a4ac82909e5524e0c3949180760292363c4ed007615ec0cc80a5107a2104421888911b24bbc36384f6a7ab05040bb80fd0232215496892cf27a9523e00b80210b9a069c0b88a69017a180c2548467123d52362aa92fa916f4d5445b53e18a7e4f82a45c08f0b56141a37ac75d0f1d1bb637685230de9246e0a2862d10d2246aa44c5d302dd0aa6015899905520f9aa43c125040a0512973c7510e920abc97354858f521eac2995483844603340fb5481802e008c14843418682076c06b547f8a6a14caa3ec53d035a17faa3dc4ed0a1e207aa3cc7610f2551de3d28982a8eb1d942f487caa8e701a42a792faa8e31e743f8470b8e161ffaa37c491099551b623d83b288470594211546b8a2e51a647a855ca8cf151c2ae94250189519635c86f08f4f1e9c3fe546381d602eaa30c5c70aa214caa2fca3b0fa617f2a2ec03905fe029aa2dc7250aaa1c6aa2cc3070179200625888008ab3188c2ac54578d621eec37854558ae24d824a3c049128d514e294945192f218544a5c4b10ff52416482894aa89f0b04a21d4430ca5513607281dd048d035639380d4a897188c91a54498a5a1bbaa23c1a3288b17342ff544391d6224a529c03511e623d441f88a11072294c052538780624e1aa20c57f0b0e4d82a1fd43d0e1e507aa1ec02f2877064c0525439a83a156aa1bc1ad26f905462e68170829305440a483e6a86b2afc41a543383a209029afc6f50dde1ea49af535d8ba64d72a18c2db06120e3aa17c81d108150b62a981dd01a550ae3388502a8531af435d858b0b061d5aa13cabf11e1509642988faa84723c49688a74a8430704061541f8c4a156aa0ec83b11f54c36017930ca8371c3c0525419805e505e3679415a59a029aa09c70f014d50462e188b4a81f00dc053540da5a2229aa05c021011d50262e981f6a80f03a479753f99292141c2ce81f695231de49fc48b3952222ca9d9c00d00ed4bae19293b2942b1eb450a4269a5d609a2a02c2b3071107ae52b81eb01a5500e320875697830aec5e045cf8ba2173c9ed54018ba214ca9ffc0410c9e13da9fec59d0a0d4fee1598090a7f30a141d849cd939a12b44fb49ef8a9a27ba9fbc32b018d4e3e0b8938f02d94fd6170828e92bf153c031850912be141a9f9c06312914fc603188d2a5cb152497253ef8a7a069c05b53ed8f7e189c2f953eb87de1e429dcd3b914d14fa600b8948a7cf236c46f885b10764f8e9f18118a7cb180c2ff87730f521d5a9f1c00b00e91c4e2e385990c5e143438986148f6701a44a444ab8f6612ac3fd4a6380a600fc9c38a6325b700fc96d53e181d24f7e18780b8a7bb175c2ea93db8cc219cc3ab53d98e024f5e4a18850a7ab014c9ca53d38062014c9c38837106a21b49689394a7a3070453a4645809614e441642ab8556191412953cf8c9e4f229e6c62f0bf94f2e42380aaa7931acc36753c7827a023a174c2d505d14f160a9814b07cd4f0e41f898c94af034c52b92faa783217448853bf894e108252bc4ad14ad4ef6022805d01c64b729ddc1bf0c3d4ee60f293b78a6605c43da8420a76b20dc41f8a7ea76706fc06c53b189fa13fc32e912aa75f09dc01553ab8ce21872986c18b261a4e1a51ec1e514794ea63b7879907614e9e4c3861e957b170c0e08abd02bd4e96011828ea7471c743498720a74306fc061539f84264e76441884ea7330114045808f05b203d29cbc06d07cd4e560e085198a32030a9c9c0fd02314e4606192d301492ace04f8ab2a71f12a448f538d82822b029c5c05300e94d8e9b180a4a70f050403a53858d161aa29c0c53f062a012405e537f8d72297a9bec53f01d60c3c05d537b8c722a4a9bbc0a526e7216c42153718d1e142a9b6c2f1014d4b7e29b92de81130114044536b84e200aa512c1bf14494da60ee8553138129ee2aa8a7aa6cb029c9b1c63909e94d8635e935f8d761d5a9aec1d502d94d6601480fb05120e8c08e535194761d5c35e8532a66302742aa87230d7219ac998534f8a6e14ca9a6c5970ae14d2612f8076a68b0acc03b53358a6e4cd29a1c6b90a9a1c8c53b5339a6721d5a99dc25126731a24323533780520a3299ac6771451))) (q (ReplayFast.packedGroup 6 0x58f642d8843131958d601d83990726525c2bd9634a6f700ec9bd9496ac77188c2af56398f761b52b1bc397072600e41355635833227f64fe884094cb554c5329490ac6713b43ca56318a8e13b404b8399072e014c28780350aba208447d562f90b22202b16c6250bd925fe025897eac570e641c996298282045ab13c3950726064425e844ea6ef0e641c9803726ed507ea5c941ea79f0bcc9e756258a761f7cb1181f3279b171c9e656238b9a06a4302562183aa174c0d0816cac3f0c5c05c561d9222211ca4b52dd808a4b72b0dc32b25f118e631c8a96ac334f140475617ab2a1c3cad952e1808e4b82b0ac31b2605584e9b788c0ac23152c299560f82da149c069560d864a2932525c0531495582e24d8299024a25829f1d2c1071d4ee60288948932b16644ca498f8b322ad2389c01b277107b62a785c70c5e166429989790c2a17f438981ed14d92176312850f006a15ec0a0818f131e20ec42e93e2a72705dc9c94aab93ba209c2f6851b0d9d2a162a5859915562a1430c5405864a5012b04c5a10a09581e32484faac0b17340d18a60ac0719a4aa8560181ca54f2affc5370cd213ea5d8c14117614afe29b92beabfb011c27e482d8a6a20b2a11c5472846507aa22c53d288909a613484f4abc30aeca0e53158b3216da462c547283d1fc602e80e32919101e112840688cf119c98a471f89321e9420988c50fe11c6638f85290e314d9eaf0936727d557ee29f80bcabf31ffc4bb84a509091f2e3d087caabdf1d8caf755f78ef60ecaafac6cb0f9157ce3ae95f187f21e42af7c6cb0f4210ec3e455ed87f2116aaf5c8cf26de116aaf4c7a50825579e1fa845aabcb117465f4a39947225a2af1d36f0f2157863b083a6abbf0ff4aeec7750761576e24a8982abb30bfc8ee55d7895e1ffaaeac79d0fe5574e2a394c7a98e29faae8c7910f96573e4768952aaff1524abf55cd91f2157a1e2c3c504d5572e30295c98c9215cc27b53c3a78623caae3c7a50fe54ed60178053276a01daae2c3ff0ef209fc1da55c3824a0512ae0c64926c54b8e425802f25c556fe02b8059110d56f625184e4824f100c54a40ff824e03faaddc455118f231c42148a3910e228c19940ff824a03fc28a80c2ab730c941c655b7907201caadac7df0de14dde9bb811694df07440cf8a6f016e008428f80d2a81b031ca068358ab67064c05455b186ae0fc41ac55af85de2832ad6c1b12b2556ae0d380bcab5300e49b655a7859e56963478dd0ab471f743ab55a185760bc41ae415f8c4655ba07fc0ff024a057aacfc069005556761d482df0511566e1779554ab3345bc1959597a81a0d5aac9c0492b255656312855eab270c4405e52d7831e4b5aac8c4b5091127e64fc8cb087c30f8417549bd8aa607744de558f88020ebaac6c54b155555feabf80c4ab171664a95558981da2a9aac3c0630119561619e80df28e5560e50185ee8387015c0e180c2a86b50d403a548d867a5232ac0c4b5042d361e4068d86940f005c503557f90a2250c381557d837e55ee09e8621048d55e61d28b58a83b151c029855d283a01daabbc84b107e525a4d5c4dd135555d60d5830b016955ce08081cf02d955c60d580b48ceb19d43318756aadf5274a4b556d81b208a497d556b83ba166406c850d0c320c9433e87ed0e0955a62a29292a8931484a2455678f8a1acc4cb45598a8a4b6c4148558aacb0a6cab1c63b0d0507160e28a74aac315142af555fa61608d49c046b78d661adc930555d8d7214eca308a210a65556e4b887f2aab30a341458251075a1d5aaabc53f062e02eaaaac4bd06b952be2e1817d02bd27de01a850f09e527364fb89cd295d554e01d84f2aaa31614a83554f80a6526c12f89a8aa9b039419c83350292262c123554b8a7614b436c8604aa930be40534a6582ea2992aa3c2f9136155160a48246aa8719ac376511d8bde44744885541a97602aaa9fc0dd2a7b07744b2553b8fce0292a9cd2c107ce13641c3553789b20b5c1c75535a97602a2491c12b12454dc60369370a72f01ac9cb55338a7213f2a98c4b102e551160d39444aa5f021c2058154a8d3014c2a38075107251a2529c54700a6294c2ae552d80a64c32a95c5c70a961852458c37d1161140e0258502a873014c2a3943900e954a616d828aaa4f0b04a92d3830f25548e27885609a0b365c1bd8d0497670e945d955218282086a9c4c2b927112126029854714ea2124a7953bb8fda4eeaa8fc0692a3b153c2834ab58a9a2ad2203c40709c9546e0c69230aa331e4c4758952aa2f143c2ad53a5802e4e92a8ac5450ab90f7620383dd09c9544e31a947caa2300a4147550f885a2d2aa86c535008e140aa85c5470ab554260cb80a4aa0f14d427d550595b62b742788ae2aa072dcc5be84f11719540629e81ad017553fe3af8790a9fb14f40d880bc99c3199467054fb96ae2dac2158b6099c301342814bf9888a112c21c8d5c97eb3384a7c8bf508562fe2a7ccce1085e10d46714d038602340aa74c0fd006e53a40b054f78d161c6c1a18ced80d21422670cbf719c2110467654f5835e1212675c13119d641f4681c2fb23c533ae09882fd06024192098c1311a0633ac2158cf8826304c4676843719c504c6218844319c104b6098812d005553ce287803500e953c601d80a6a9df151c06254ed8a8e24b6029892d0189) (q (ReplayFast.packedGroup 6 0x4de1c880c90196390c2768095026e062ca17805101a614a4b2e4137872203240658e4309da02546fe818b00a250ba065c33d0aaa1ae4a6a948d0e3a0e2406b813709624b02064c0e51d3603240728e43072258ac33582db28921bb414588d1019614ec81e85292662114c50380d888a71eec1ca839300760ce448f965b014a21144648eef1e321304229565b82ea217c0c8816f1ced4cc607280cd070e0ff4ade40cb9df6032c78948d18cd61bb416d828b0eea0cf42aa86b929aa4cc4468871cac57032477781912c563b02065c5451bda143ca1f8f028193039474d80cb019213b404a818b285e01442a780d88193516c0df80c91d1b14ec3ef95b50dda14b43248e8d1ee70e641ca803b02ea06a4052883d259e05747354e8d8076180c30286210ae613dc46c88f51e26558477d40c98192516c7218dfd837e0e641ca803b0316029441e92cf02ba37f474681e71ee5516e35c868b28b5032e0728e43067a032c74d8f130076596c3ef86ed0c923bec2a28ded2cbf143cb25565dacbe1bc43ef965cacbf14ecb2ecf132cb7062c6fecefb0076029441f88f3129215146fe850f2a2e50fc3148f6cacb314ec3ef81af11dd595e47388f0ac9313641c74e4d872a0e4c28f85290de240f448f94e71abd390e39486072c922d5472186072c92595c72681972c555926394965716aa038c29d839505ce59241c486bd067210845b056578e522d543ef853b0c0e025437886ed0a5a192442b80512cae391a721d2f31c85595e3ef853b0de21af42948ddb01c64bec06984ad07220e54173838f09b2295c0f0842716c1592637880e3072a0e4c173903d07120e3c19c94e7123e2d22b20c6071c8d58ae01d80a5108a23241ca839305f63a1422a961f8c921eec37655f98e1e5652134c04104d1559e1809566a72b05dc9ca4abd82fa2af255bc03f156d2a3604c8a8ca9f31a04afc49e58a8e2792a47c53d291d2fe65fc94f8a917018ca4554e982fe53a2979c30925e54d9e018962a87df0fbc9b35509807e5422aefc75d0f254f5601893d4947f0c0451f54318e5250c2a2dc33d28b5520e2569482a07b0c2481e530589da4c12418c397106109361cb824c952700fc54955c78a7e587a203c4a3080d29be06e8a6eaaeb03acaba55ad8932571aa56c53d295951e61f79478a8ef1264a3b43418aaa0d02545c1831515290e52184f4aa6714f4ad654e788de577aa36c04b2a65140e29c8502a2671004a734a5d8eea51b2343c6bf0d0d207629486f08c0f00ec276809707320e5c3039641103a181c52e80970e5244cc3248b550a761f7c378852d2c92215a899c72914ba2186b1a86ed0fbe3c0a303ca5d0076181c5aa886105da029c422883d107e22ac96888f327e23c4c2a48eeb0656031c0df8efb1e320d642af84b5098a188474d81af10492186303881d90c229745aa87df0a7600ec27691330de63c4c29486b10a5a152440e80510a1219f47758efb06561c0449f8943107e23e4a48855f02ea1884301481d903a3baa430c6490cd63b049b68eea8c0f2974394830d05ce595474d88610c0d215e01d84ed07320e5c40c942f11aa05d442b84f6a6db00ec9b64bad97562dc44088bacac97592c2ae55b58a7656d2b2ac0ed09ba0e3a430c399072a05e44305653897e1142b26c2fb1d81592e41484f4ac830bb4b204a5d94ba3becb188decac83029cb25883c94bb297430352f38a760b9c3948045207a19ac146852900463a5ea4586ae9d0b00ec17d964d014d297652e81851ddd29767428399072a524441e92cf02ba05840df85c11e0e58d452e8f029d0b0e641ca885f1d3621860e094910fce057242fc179030a3a9a303cefb10c2181c42f818b032e3a9a42fc0bf2c6a3bec430860700c601bc362803b01420f0c1cc83c1072e0e4ca4889fd108a21044478859022e04f49cc8e8510be3a9c74b80f505f60d3499982649d0b524441f88f3108a23242a3839507264fcc74284f10ab6083c76c8f3305f6113a742d491108a223c01d839707263b64b208f328c0f58d430393f31ec1181e30381a927e63a12303c7df0a76151c979818b131a27f441f857311e6181c310855ea5e71f7c29d854700760e446ec8e650b9a588c30185730b0e15fc31093610abe23cc41f88a1014e13dc17686490de52186527806f10c239ac0d08b550a76594a5aad6351e0521860fd86c52c6a00ec1e183b907321cdc399839507264bcc5aa8f2d10c23c8a5aac53b0c6a2d54addc5cd0346180a979c03b07860ee41cc87370e660e541c98e711cee2186a84819705ea211442088c910b2113c22a8117097e05143e388ed10c12d5601d839507261eec5aa8e711cee54240cb82f52b752d5631a853b0b9a068c2ff857313fa249e0cb8eee90bf01bc01d83c307720e641e0873b072652444fe884110b2236408b813d028a022c048885f10c2011499e88ed124e4bcc278868316a61a5c5aa49278e6e1ccc1ca83ff075e249c21487cf15d611845b256538b9a1f7c2fa49fd80760e641c989fd292159462628358ac9f1f7cb11536da6da0bc4b26c845111e58dab25c8192c93014c6f6564785c20242b22c6b30e01207604b8399072e207442692e4ac871ff438e562785ea589ab20c2fb04d505360c394930fce0e641ca814ca85f0e641cb803b285e52423b8c7710e2d58fe0e984d70489) (ReplayFast.packedGroup 6 0x492299bc5cd02dd4cc62d08604a35b153c03485090d1e25b407c8f6c9e673ccc8d651d98c9e0bcc36751ad8a1e44c60348f7392923fca7b6c965296a51ca799c54f139b01a44a489cd20f53cb625184e09e4b06fc52349cd80ba036c02189cc9e4734842d08d168bff3c7c2ff87dd14753c7e30186010b0e28ea78ec191042d3c1e31384c1042d3bbe04e805d008a2662775c17f031606648984ec1850e4eba75fc28b0e620e3a756c01b266d3a9e0289345140d3a8617d91dc9d37170c0c385ee9d2706446ec4e8582ea2fe40bf8e789cef13742444e6b8a4214b43784e6581ca01a44b281d714ad39363c4878b00d21432723c1d102dd390e31192ba9bdb14ec376954b0de537660cc81972359249649291e496ab039419c81db01a129c62e18fbc93f74b6c4fd8cb093fb151495749278c46408a492c2fb2465231e26f82e5071d22663a887fc90eb0c34430c7df0dd918e631c92da90bf00ec417d4130ab920767eb86231f9d07b629d87df03da1cea40dc623239d1f1e3c4850c8e770c34ada47378a764d42399c7b3202d1b6629d86eb0a5a17f2303c7b3249917d67508e9d2789156e28f881c88ab05049c3800b022d11463949542889f0b5c46843c38b8645c20f5c55300ba038c0f543938c4a0e4a1e0c39b073a121a1dfc3a1073a05c21c9c62925610b1e06981e114ad072e48f817082bb181c72386d9058e016c176803b014e2114464815d1dde1eec1ca8393032e11520aec05b05da00ec0538399107a4b3c42288c916aa14ec2ed860707861cdc1df8733072a0e4c362845103f6249c7778455089e12fc3e3896310ea0ee473581cb02b90ee60d185f4858f00ec02d82ed014e211446486d9072a0e4c77783b90f7611540c28efb16aa0b1c2e68e6a87731b647758eef1df6016c18482ed0076029c422888f16aa14ec76082c72c6e14b432487290dd50b1e02d82ed0076029c422888f10363b04b1b86c507260e5c39d873307820ee41e1860709da02541cc883d10320b1c2788573107e23cc4648b550a7602741ca882f0f761b7c22a885f02ea156c31085fe905f016c176803b014e2114447881b1d8258dc41f88f309da02541cb8399107a206430383c307720f04399873b07261b1441782c690bf150c299482f8ae614ec2fe86212a45206e1848eea858f00ec053884111b2211444789f709ee206c44c8925058e099432946d996aa1b643ef853b035e23bc78346d996aa1f7c02d830d0a760bb40508e9b0db239ac6ec81bf1e0e532c4b246d9807613b404a83970732029c41e881900a217340d496230c061684a8e44519d36114477745f58b9a17d2228c03b1c85016e303805b1c8d058605588c7089d03262eb8a7080b7016c3248161019107b62968602819303247754161a6da19ac760405b9df603244fe8e8500b63bac29d83950076058477782f5014e211441f88c911e607b437986b90d7a3c4c21295151642143c0708dec83db0bd41ca83930f7611542288185097e3a4a0b0ce850b9a016c0d1853b10c2027431a86030db2153c299405b9d0a27f4064803b00b63c7c9158e431d59016e2ed80c90c0e0f0c1cc873707821ccc1ca839707261b1401d84ed012a07b402d8e4d05ea029c422883d107e2324967881911e6589c732885f02c2113c22a8515097e1f1c2ae89690a1e20ba726c4ed012a39dc42f942f00a22524799405b819207b41ca83930076055c02d82f5014e21144649627032e113c25f8ebe80b7181c1e183c1077e13b404a8ea7131a062c4208843285e2164441936700b648d20f6cf1d1d460644792809509da50bc028853b013a39342b981ec9d0b27f40648e852c6a00ec79682f5014e211446483950726065c22784bf1ed927f64fe8b550a761f7c0d786f30a5a17d2758c4f31d1b20a42b04e85ac6a3c8a4fecb550a761f7c3798efb0d7227f474d8f131cd605e46ec9377131a1514102949c93fb1f7c29d96230ae627f40c58e9a9c9b3a8c0c589fc90f714840e6c52d0de5016e31484c5042e073402d887a90c3218437687bb01920e541c9803b1c9a029c42288c91dd63bbcb298f189c9b3bac17a8eee9c870bd4b1388c7014d032606496409bfb1dd454a4ddda93a02926edc55303ba035a6ecc399072a00ec0bc953b02b9032639480c89baf154c06c48d187520a2a42bc51f0a521bca229c77907610e2e24081a1084d0b4e4c591d8829b15fc30241378f1604e41f340cb8902059424440c9819603241a683b907821ccc39d83950d8a04dc06580c907320e541cb803b09da0254777964d014e2c8441e881900a205341c592fb093e39320a6c339123e3b0437686491d0904de12a866b05b61bb41c48339123e2c845848b5f28862642065c0c908a604dc1c880cb05a606fc746814c85a7032422981370722215c1c4838b01a20b4c26984dd00ca3764a9c48578192114c09b83911c8613bc050833506723a6c6ed84dd071e114c04e92c100ca034c28f85290de21bbc3ed87d50cb61d5c129810329d505361c8885707120e2c26984dd1bb23ac4960814d03c2399242bc39106723a6c26e81d703a20e3c9608dd7029a3772229c66b28620b6c376846f051504de064809d1c860e4427780a1012a04dc29d87df2b6a1bb4294852d0d7a1aec324866710ae014497d80d3066a06fc1298f731bb618143ab856b29d5))))) (q (q (q (ReplayFast.packedGroup 6 0x76c11185bf0f321a741f3839b05154da6b41885ea50b151442f4f0d8c0e3c3401d9549107e23cc2b082f929ae1574aa385e30f7618842a185152a2a211445585731e4e25b403487b3255e18048d681a3257a4a148bf832529d210c41ac51ad835e1802793c6071e4e3c4605091ac9e1b181c786896d156e4fea786cf270c0e25b47fa803b27f65aac052936911e62284aa9803b09ea1da447c894300d2095492d8f0d1e225aa42a293e7069e19f438085770d6d5aae4b6883f11e6545492d56a9a4b65aa4a8a53fb80764feab54c8f311ea228441c95532d4b044403c569d87fa0f9a9fdc0a7107e23cc9b4c7b32d493c9e02e969d26d203840a793fb0a9e39342838965012216740ed8f2705d14feeb4e814f01c20174303803b2d520be4aa48845107e22ac479855d0a864bec19293fb06ad5aa6303969d01c202840448ab7063a2c92b4ec6072d3a4fcc4b6918f131a20fc479855d2d4f151493d569da7e6181c01d969d2a9220fc47995150ac225b48e6862925755a7630393f312da5a94479883f2d395a96a8a92b6ad4715149e1855cad43192440f569f8c521582b4ec98d23354b5602292d4ac1f1e642de4ab785e2478a4cac5c3156d181e4b686072d1e2652ab8c0492ae127062a789c094df583c537569b8aa6077406c56998e62090ab4bc7990d59265683b86072d2e2652459c6b311655286b4894a1196126764ce86d4ad2f25b4b475695a5b62434b48560f802e006c06e81d1033e583ab48c5c30af6060c2f6568f81ba4cf6034933d28e555c61889570acaf1e2c3c38618932b181cb2b899483af0174070854f0a12259434781db03ae0ba40a38090acaf143c4b68f8d0a9e01a4284868f01c23db216ac0e1029e02449f882d51ed92926b2b8a488e2b01a438a4995932a15144b6968e932b2654b4856938f8a06242f756918aba23cc45092db20f15a3e3d990a88e2b16640ee86330c32143438a80d8932b2654303568d93da1dc2b44c7010cfa4f9a4cac99520f54f9e2a785088d6f1ad435b53b3abee2a543ba8600a5871e142de408981c201740a780888c0f181c5e149e782f605041d289e6a38712fc8e14bc38f664912134c03525da193c17982bb11be09a441d93b2939b00d40a092db0af6063c9f348bb894a1ffa303c9cd17864b0c303896d11765a0e2a28069129249ea45dc60711765a0cb44855cad07181c3d991a50c0e1ecc7f4855d2d06217493956839176181c4b68fe9006a1ecc27688f311e223d4413807b114220e44fb84f50ae6192493d86b30a7a5a0c9c382ed00121b44a6487bb0b8218140579626ad1752e42ae568991e6228497691d6a33f1ed421248bba446181e8cf88bb0c0e51ac8c1519f8c0e467ca8a968780d225b4b3d519f8c0e23cc8cf88a12ccd59ee4a491cca33f181c45d896d11e6209ca99919d23221acc8cf5667a5b6465a8cfc2f70da21f048cf48bba336181eb3386072cf651ac034894923c11cf645d85650e7959eeb43951500d22524b3d568780d223d441c814100f20aec4a49210acf725b495b4607acce59ec42e8606acf725b4b3d95152d0b01a4b3f567d84a2191ab3dc96d2cf6599c01a88f3114213d432489f70ae623d441c807b104e23c427680690a7a01249c380092cfe1acca6485c12d060bb436887bb0c0a05d4057967d049e3db2b41c14100f20acc02480bd051605d41d18454acff252492b567bacce25b4b3f967aad0319f4284567faa661cac273925d098a3612b3ec14108aa01e41d182b3051d59ee42e924eacf305ec10d567780a2234ab35d66b0c35596e04c965aaccf599c7fa946b1fb159d603485990a19599e7fa896d2cce5454b34567380d215144a49020ace30bdcb37c7c52cdb1acc368566791e6599c45092db1fe159ae3f683250e0559a63d99020accf23cc413966705ee59a436887c11ff159a63598ff6accf54cc7f5566585ee1f1433cc1950cf1042e0858818a58725b483e8bc325860c9483f96638a8a1acca8a88f912861c04b30c67d19db153c676533d8a9e3db41578508a587273407c9472923b2474329493da58624f499e891c939b39344e6565d8d6649224d3c045134d596e2e194c8aca7237449c86d4ac9b110c1f756418c9e3c823c8d3830f2108662628629043158de1cd839f051d58d63129272ac5709e41ff8477075d589e3958b7685bb0b7416683e6995b0d541a88cacab571cac357553b825e0f9aa9cc2f71419548e0f3905ca78f0acc9e349cd80ba02744e680db008626644af49cd939a41f2a35d2ed0082193c17988d928d6290a4e6d3f313993c863598a42939b4fc44e68bc31e424bb483249cd8a9e3bbc4e6551d827207caa75c35912e706fc4b9402980520a224f5c17b13d552d69f9907a97872f0c726c54f1c994bfe0be8035028203f497f543189e217c255dc17715753cce2e194309e43422446e893921524f3c8374bc389de027479983d907960f5c3a38753296a3d5c7128f211d5e53ac6fb806913320124767867b05d6055415d864f02822f0aa75c09d00ba010c4cc54b58a1e52d403494cb929237faa5ac05d013a266402193f31c5d242610d89090be5510e49c8ab8a86305f42f6542f8a7a56aaa09c0990b8656549d7d4c911e10a4e1678292a6ef04040b9536d834e17343024f3380d23ccc4a49244906722fc419535192da) (q (ReplayFast.packedGroup 6 0xe344208839107a4b441a685c500a628b44d48ee52c823d742a386ff149a030c7898f832c153b9601d815b01da25341c685c52d8648ac3e096411ebd171601d85c49da35b0c80a45c5ad863fba1c6c34d0e4e5b0c7ae96a12455056e1c682ff0b8a056c52796b882b70e342e28a4f1dca056c7688f371ff13b4698292a082b717141c68a4f1dca3b4439382db05da00ec04a84ed1dd213741c28325253e151c79b94df201a23cc0df883f1142029427a84f302ea19243648ead116a17040ad85e102da3eea94fc32500764a7c2a48fef2b7324b4526884b107e2284052811109e54a7e982929e9dd33b44393830124563cdc80185591ffd3b96768872705b60bb401d86351dca13740d789ab070a091419281bf201a3ba2abfc39b073a11fa806c54729be50940634ee9864a04f49248549125a3fba772c30124563cdc7f54ed185b60c049e5922b1e6e5b5254cc51b0bd5181e4db883f2b710e3680685c5071a0d3401d8a4f2d82029c2a3883d1082253496888391fce3ba47728053145a01dc526960b01850e3680685c5069a00ecb61838d1d9a293c768438d8b8a4034527872700765b0c54c922b09ba55fc31a838d0c0d55fe31c894d24012a6601d96c30d8a028421487c1032e55fc05584b510822a6446c82b325da4ed47ee557f8076065c05588451082232446c845709e64bb40898a2d1fb9403616d82550b8a0d3401d96db0e4e5b0c5278f5d2dae5b8426e8305070a0c9401d96c32da21acc80680531ebe2c8c403957ea01b18e480656d7949e00ecb6187270c6a5b5c91589ab027a28b47f756a18f825a82b70c03b2d8648ac3e08f5f201a559c80956dbac82293c12a85c5069a00ecb6d96c31eb95b6eb208a4f05b64f2c2e2803b2d8648acb6bc7c100765b0cb50cf5f1fdd590616d96a12709072e00d81ca94931accb6f47ef860243a22e2c5c52d7a43b42e2803b16ee1c9cb6b8a430c9e1bfc87145c5adb6590439390ed06020bb416d8a4f21ee43a426e8385064a43d47d085450d6600ec04a84ed2a2a292447988f911ea1fbc41f88a1116a250c41c8a7f09ea13cc9b485e10aca05fc08885c500f224a4ab256db96ee1c9c876803b2db25b5cb6f96db060a2c92b6fc7c113415b7601d8faf2db251ec3249384adb71bfc88356d98dfe449ab6bc51710bd07e625681f8ad73477417f8fd91e6f00ecb5c8f36adab0c049e58fea9e6f151c18082ff05da00ecb5b832507120e1439384dd29be58c447988f911e223d4450894325a220e427a949b0d925ab479b564185b60c049e590e89da33f74b2090129d9b00ec4db894d1d9a3b4403a9206ad832534904565d8c9e51ea516c9b7145a4e2a7afc9b7108a24e4b2e86d09ebb40547ae8f5f255601d44db53cb89ba5b029b2c64926c9258646f8175279501d62a48053107a21049688839018603144b08074a82b00eca0a56d3a72e25221c6c03b136e014c41e884125a220e403a8077027a0acc1c656d18c724a7ab67c2ff1fb15b364a68fd8ad971d5c2bf85970b695b260648172ad8f175c3ab5495a92a1572b62c03b2d87151c41756c1860a0e3aab3c19d2acd5afe0df8864ad7b0bfc86b56bb85da00ecb5b8325070e5ae6159941c957f06fc55f56b780a6519a524d5150a8a2922b5ac6af0d5a190433d438d848e0e340df832529c95ace0df824292c3049424d832d12c1299641f88a114c956e60298837109626a452682b32b711e362c3878cad6301a428356af832628663df8a18ad5b1dfc3c086fcad5717340d48602ad5315ec80d569982fe0292a0bc6b3282d5a0e3878a7ea6b3006c9ac535189ea3c462a294dc8dff15144174607929a3f722cdc2b307460a2a044c089243a181c01d859b2a9221144a188ab12720be4788806901124d4435994c32d060c941ac93e70f6619f437f8807254d5a0e034969b24894d460449350a7f7068c99b4f118c0e4fec788445d893e117448f566b8aa60774319966b1bb5391e0d185cd1c8d59163cc840caaa706643df8996923b06bcb4c91ac8217042c03a424d849a2472a74d3c91276211caa453fb81124bde9f992449e1b17340b9459b8112491a09dc59b02750226786850f01123fa40448915a7e6488210cd3f324f102263038f0d0a1e00ec04a84ed043207ec04480690a9e142433e92f705f25524422883d107e24e44a188f312da59cc2af96690d6653249b486d10dfa1e7c19485dd100a18ae3f989150c554bde04482e98a1e3fd2044c03b00ba0224070814f01220acc2a78e4d0a0e2594a39859d03b60c9497c82e905f2489697b954885d33b7c17442198c0e3c34287803b01424894aa488451286086407c80690a9e1424a39896d0cfa0c94b3493698a8a591210cc60700764894aa4884512724fcc10c896d26d247349e7918aa6d325b49f9803b2a92211449c93690a2e15148ec9212a6d300ecaa4883f11e64fcc42289390abe18a49b493cf24294da64b689d3a7e64aea10cd3f32332153c02e93f30c0e00ec91295491086220c42288ab05f202844d3813d24b2131410c89d306b14896786850f1e4e1ecc80f4f27a7e64952786cf0d12da3c9c2a292249e4f181c7868f27244625b49b4894d0076157447988f91142250caa984f50ae64fec3d991eca7f71924726854f00d20bb491293e70cfa1a3c28396450b3a0c9452394732ada) (ReplayFast.packedGroup 6 0x17ec3f44075949e01d43998ff90a1e492a03ac075132e155439380e5067a376c1a087330e3a1b043fe87190f123de406a4997aa7a1ccc92f496185660e1249ac7c12cd91cce03a8733286a1ccc4b08a4f00ea143c4b68ff68e67258449a8733178601d244cc305089d1cce03a850f132e1acc527803b1132554c399499785b6293c07282ed060237bc7f58df12796153c03493e70d26113c732493592c201d44cf89351785019e0728ddb067218cc0ee9657285a019c2a9944c926b151428786b3149e01d4072803b012a13b444c87330f7e59b44cb8931126a239ca6488d90b821784b3593ff1fc1226628786b3149e01d401d86350f6637fc700932b035e22624cfc961149e3b324b0c075282a0b6cb208961133e3c2a4b0c0e5007607743198ddb2c1655141b08649048a258427a499fac8218e44cf4f2187f2549a4cfc075282a0b6c01d96411e421924aa286b301ca4a1494d8f511ea618d4b6f922b09ba0c144cf844f2a995516072942d03ba18cc6ed960b002e019cb2b833906c258dcaa25641a82a0b6c03a82ed2c1654f4785d2571e123c2c06a553d80ea0394a9e560b81ca50b40ee86330aa6376c00b802300ce595c19c8289073651360a482d309be5132a9ec54f2a7a51cc0348509064a19f492293691286539647c9514a86b5394924541785fe4792a0aca4f00ea25b4a0a94172869400698489b0933f13744cf4899adbe400238ec0e5067a376c1a094d511321c72a72cf011dfa035244cc89901a9505e01d8f210c9e505aa1ad24923ca59747fb54178dfe4772a0ac2ff01ca54f48f053af83aa21927c1c64f0d9d3a467478e9107cd1afe3df966c80eb1afc16d8f830e4e01d47808efd21cb1a2c469854d156a4e1435685970cde1e644f694169d8b0c141c346bf89de00ec3628ec51f0601d452790e5275e5054422888f108220e446c93ff0e4e234c02886bf05663fbc136811300e51afe55a878b0a9a234c34593850d5a1e643cb867b0ea61afca0bc771272d505676294f0a75f01d48ee50e58e4e19243278ed31d9e1a2c2a68ab5270a533c353859725821e5cb46501589ba06bc24140759f063b1401d8075014e211441e893925a2151c393868b131e234c2a68ab500a21e2c2cb80c5064a1c6c38c86b10d821ff41ea89ed0f2e1a9c32486ce80eb293c03a850f1f413e0e7c19249202a3e0ca0a50159f06439476289b7108a24e4925966d0f821efc9159243060a40527c1cec500ea00ec2878f83149e3eb481380a70a8e20f441f92d111e6157c3108623203640842e3854b1292166402893a10c2d3e0e03a850f21ca3b1401d8a4f014e21146f88ff91bde24e4b3687c10f7e3fac7f88ff3060a3e0a872d0e5275e4922a0aca4f1fdd4ebe76290e50d66477432794150d9d439603a850f21ca293c7fb50e59d8a00ec8728a4f00ea143c7ec50e58c9e505a762c3011d8a48ac76280750a1e0c045278fea9d8b0bb476290e5149e3e847f78ff90a8e4ebc0af8ff0a75f293c6f78df11f063fca950d2ef0be14a7e031850aa1cb3b1416d82ed00ea143c80a924326f619249228a071291405677e8f011f0649127eec1d309653e0e31a89490a9616642e380231f06077c30b4f83802e56749cb4ec585fe3b145278fd89d8b3b1403a47dd8fae1f7451d87570afe165c52d8f5f8ae23cde01085069d9b5b3c762c2ff0a1e4772529c5730f763ba24d8c6b30d991fbe3e086d48d93014ca1a415b8c463a6a03ac94d00ea056c86b437da75e54520adc6c902b60b6c03a837d05da1fbc479951521ea26a64c790f08fdf4c1487781af007620fc45080a509ea13cc0bf86490ae642d4756828b1dd217346c246c980ea1fbc1be415ba1da01d61be815b129a03b401d80752d9a0e342a389a90a8e0c047648ec529be23c447a92d11072526a03ac37d02b601d4529854705b60c0417680ed0076025427694df11e620fc45080a509ea13cc0ba86490d9215cc756828b116a17042f08feb02fe3fc47668fb280eb0b6c0ad837d06020bb4076834d245613747f789b1070e1c9c03a8ee38a924a944a4958d0d26281a03ad305060248ac176894d0076025427692491df63bfc92186b300ea24740d780a5114222d40bf84f509e617048a186490ae63b46756828b1d9b3ba46c2c46302e126c67f7832513621524924898f248926c601d95b893531374b5d872729be58c447988f911e223d4450894325a220e427a949b0d925ab4771491d906e212ca4d438d929a47721bec15b129a00ec40f80a70c9220fc479838d123a437487286ff21c620bc2b08727270a26c4409837d1b0924761c6815b29ae15cc40f864901da00ec16d891d13525b6439396dc93531bfc16d80a7107e23cc41785611362188c40987bb0f8226a426e83051dd23404393911a93531714883491da1da0e360ad803b014e210441c881f0c922534076834d071a5b0c7ee805313523b3415985c58e4e4e121c6c15b0076207c32480ed05b60e34182828b0b8a3b44b61894d069a00ec7ae87271239171616d881f0c920c1414594d70ae600ec053894d069a5b0c2e2891d0e4e3d7c3dd87bf1dd25b447a78f4b00e93ba631a91ac923b00ec516813d09ba029c41e92d129ae15cc40f8649070e0c94a728a4d037e152448e93852da1247631a891c9dcb1884a85438d8076056c076894d014e))) (q (ReplayFast.packedGroup 6 0x23cc47a88a1107213cc088938b1fe90d2e1e6834aa40f4e141af8a78924f249c80b51afa46a18a48d751e785ce1ca418696548fb70c3437687db26bd47063199314a31b21d4210891f0d7a1baa861c52d0c0940362a29120852f0a5c31e944e9ebb545487a4ee38f8617ca76bc1752b813a360e094ae83db00ec0f64829923e1bb20f6c729075a07b4324862109ea20a4a854af79d1a13d2364d011204a18a4a8544d98c52407202dc2ed00b61ca42a3803b03fa50fc57b950b09ea082c32480a5276a0eb441f825f09b1082e100820b0d912bde46a88df25a220ec57b4ec98c920bb402d8547007614ec8c289252a2a507447888f504be4b4441c8ec929353b369c585472a16030c09e86212d6533be3ef853b0de52fee01d84f511b223d446f883b11aa4b44176936302ea4654394803b0a8e542c31081ed103a2bdea6894051499265ea8a911a822b04547e7494da40a404412f93b490c31ca48f9481f859243ca2fad2d1149913667ef8ed712390eb6394886086c31f7c6f642c980b20d849de805927e20b241d6881f24560c0401d80ab108a24e49248301126a492a1d6c05927e217d401d96c3075a17d401d80a7107e23cc26c43ad875a17d61648075060243a47669190875b01d401d86ff2d8643521b0c03b075a0d842fa8bfb25d917d602c82c9075a25342fa87f1132d25361b080590bea1fc41d6803b129a029c37f883f11e65a7c90b45f58bea4fc402c45f5929a0b241d685f5132f00ec05388451272481c91589352411207e0cb922a8beb0eb402c803b0bea253405386ff107e23ccb4f93f1242d0cde19b8af68beb17d41d6ca3f0593016416493bd103e0eb401d899709ea2fee46f8847031602aa4cbc64f00b20b244cb82e701c63b3c769809102a607ac9014997903e016416483ad0076253405386ff107e23ccb4f93bd0fe2485a40fc05905924ef402c82c90fe20eb403a803b129a463437f918685933b8c182805905b209541d6842900de00ec1a68f5d014e207c420864910b2281c14583a30316269c64f8bfb027a11b423d8461022e33f46868cef01fa0fc43d0848d132e0b227aecf5d075a01d401d96c323293d7603a8ee3060a43341d6807500761bfc86a87271a113c2e3c487850d593b8e4a691dd075a00ec053883f11e62534771969f23cd3b8e1d685f580ea00ec4a690c32d86461a1d6c5f500b24ef41d648cf87360e7c14447fd8aa6079c06945f585fe01641d687f123ca01d48c196a323b90eb646785f500b20b6402282ed00761ff47668f011dfa062c982898d26c6490c420864910b2281c146828b1d5a269c127825107460eb409e96191476045c07e9143035210640b847fd80b20b6417690ed031626349b1883f0c9223cc503951511a643d22fac8cf00b20bb403a803b0ffa46549828e9f232e05d40bf91290bea236447a94de8beb173416c804509ea1924503828d1d5a0e144d3824f02e212a42fa4af786760f9a467c8cf00b22bdc17f91dd1d9b062c74f4af785fe43744c6883f11e6545457b4e9f8076392e0528e01907e23cca6f4af7a7e2438a564c1050ead265eaed8890919f01d445bc2ff2305181e1cd969c8b8b22dc160444f8282113a2cdc0a7107e23cc41e92d10a8e28b453a82052a15131e01d818b028226349b188410c9220e442c844f80f2166c22a4385860a06a47568a6880b301645e1838500b2113c4b696a31fed113e1c280751f8d0e161c28059089e25b401d80a7107e23ccb4f86ff0f664aea227c059070a00ec37f80752d0d0e369e1969e870b01641c2896d2d465a121c2c05900d239341c282db06020bb403a838d2b4a291cb4382db00ea00eca8a88f3107e228453f84f50c924644145839b089e28f40bf9128871b01a403a8325067a467435985452a2a23e44a19688870b01644b683612d4625348f24361929a01d48c1405986c20164050807501e200ec1c684c72d86253401d82ed1fb20b6c1c294df11e6228427a86490d960a2c3988b78898f3e841c6c03b071a5b0c1c68547129a01d401d94df2c6223c447a81fd25a220e474f949a83fb151c47988f111ea20fc968883914fe29d40fe938a871b0164050807501e20e32248c94922410e361c6849105b600ec053883f11e651ec32486ff00ea131c2e2969f2db91716053883f11e61c9c26cc5610c525b62263c5c521a9124601d86ff129a438c4c790e0871b0c0417696bd05b60e147258e4921d2134c26c9397129243c21b0cfef21da54b403a91948413130422b405980b23fbc02c80a100ea03c41a6803b21da25341c682db0412207c592864906ca0d8418293850c0e2d9c9158f5d0a9213048e0420985da2ddc16d832500761c9c77195b880b30c94050807501e200ec104894d0922131c16d8b0d2d860c941a6830100b22dda263d46700a225247f0449180ea0c947cf8faf0c522ddc2b0872711f23eb44a193691f520d0633e958c80b30db4a6f9467201a2d9c479805909220fc441f82c3014a4cfc0ff88cf098d0826050807501e20824592836516ed08265bb834105b60bb419296b700ea1c9c1b68b67132e08244799515143715843149126841300ec41f88a114fe13d40ff82090c922bdc564828b0802267e0978154932f5adc3fec07521891cce0c5936286830c941a0471d8fda286c405880d17250d06b5b96bc81ab) (q (ReplayFast.packedGroup 6 0x54c0a580cb10020cd419c894c930b384470783e6929b387470c83e6925b0114467491d8c4a417246fc545215123260bf915c86df1d141b7405b807620fc45080a509ea13cc0ba805a9077114caee86ec904305cc0b681a10841207e3ef96aa9003038ca3946dd8fae568a065c6dd01c60b9c0488a4f277a13bc02e8153029639342a7896528e65ac4284894914ae12b42d585a525ce07cc06587292c4a1abc3248365a6f63c12065c74707365ad41b2836d019655fc0d487e08f2b189c94d471184c2163a36ec0e300ba0b9c0488a4f277a028427787f10dba39342a7896528e65ac42848639066a04bc256832105ce25240a985ab0b521e549e283af25ce1d1c40096b506da1f8c3884795873a10843a493c48e6752740534639947e18e2388cceb246a48ac8d78cff1a451b76071805d05ce0244527809d0e52153c4b294732d6212b409783351292054c2d585a50b5207cc35787110a76173429986dd0bf91c4605081bd15ce376474981931455045608a819302f23eea36cce9903263b52364d40902e118e6681923085af15fc2b842cb85163ab46c242978b8e2192126c2d705960f9a104c1c1130a52ba0f6d2db11b64bbc42d857b13f603f4b4881bf2af60462084c4f509e6016e32485731bd9005600a805b052e042498281ed27e64a6a0f6c1ed1c0226320f6d305232d042614b805b002a093497982e70e5200ec0f680a71082236427a864910ea5b1491591950d5e4ea48ee83a502122d341bb924b0982358a0f6d2f303da0824263cea12455082617683ad0c924d8c0c5919483db0bb497982e70e5200ec0f68f0b0412192427a936311b205d40c5819711ea3aa4a85862126350826176853b230a2494b51919105f6460a084cc9f04c2339202dc109002a093402d864904120a5c41d9362852f293c00a42098076016c32484f511be211c41080a680b74bcc1738729007621d402d8a4f107602ac42288411192236427985730d5e4ea49f982090c4216cc0489105052e437488a90cd074a130467283771ac50a5e388854527e24482104c72910ea20ec02d86d9098e1eec10490d122460a5c8704209a1ba445486683a50411131e91590c921b648d414bc6290d5e33046cd93a904c235b2084d30521dd016e87482fb21ad005602d8fef052e00ec00a80a71082236427a94d7059213b41a68108852f43b402dc0152d8a005402d8015049a0a5c94290f5049a1ae401d80a71082236427a86490e52481a14ec83f11e6545214bc53b0076029c42088d9123a13d2084c769014e210441c883d012a0a5a02dc03b014e20fc4798639103d005612684c705920d3400a805b2456065c0848fee80b7005412684c705da1ca4050805b0d9221d407886490e662fea02dd3052485005612684c7002a016a12dcfeb05f63f6202dd30500b63fc498282c9069a0424086c1972459042601d84ed0f29016e176824d007614ec02d8109014a4d8c41f864911e64614a8a8ff68213065c7f5405b859200ec276834d0f2a09342a3815d0076065c02d864909ea3bcc084405b849a14ec17687290dda46143ec805b05b60a2c398863d1529016e176853b230a00ec764935112490056982824d098e0bb439480a103da00540788ff105da24b400a872903da4c1402d9196802b1ca417681ed260a13747f8930505da1ca401d84ed012a014c14e81751d9a13d42798111021a4e2ca768837064a00541c3825b05b6477a496c72905b619ac75f8450898f131c876482185da208241dc18b032e4322263c4c7260a43bc7d0853b05da20ec53f9363123b20fc32488f3230a3d7241dc19721d1131e98282ed098e3e9c410c6c91075131e98282ed0076208441d90cf0316263426393631082437c41c885904c6115241dc72910ea19249b1818b2189208698282ed0d9243ba40fc997131e445a364c4dd0e5214ec3ef8875035e1144a3286671cee57141da863d870e0d2e1e7834a83db21d476b81ec853b151c9da8a7f056620f41c392d12c19095e1458ead28923612126c2c9248e207c126803b1c960b240c5919a849b293c164824d04ae0a747e9898d107e23cc364429d849a095c1648053261a466a12bc2c91f56434c98680511292447a126c24d04ae0b2401d84ed012a0d3405394d7107a210441c88d909ea1da4b629011052f28b402994d107ee042c12c829684af0934164911310be1514892898f223d093640f82c904ae0a74126930525390936164803b09da0d343ca82c9049a1374982819725050a769829018849b05d42a3803b09da02540298ecd09ea13cc3b48111021a4e2c4968837002a18f412d829d0499095e4a682568f2b4d8c410879484af0b2401d84ed069a095c9b187951fea20860528841107220f43b4809500a64ed49c5810b04be3d6212bc2c9032e48c2084c053007613b404a88df114220ec48e938b29a2095c0848820929b0b2401d84ed012a0d347aa93630f2a02943b4883d108220e474f9011129a014c9da938b021609547acc143052d3d5616492471eaa0b247fa8547035e137417682c9007613b404a80531d9a13d42798111021a4e2c4968837064a00541c3825b05b6478a766c05311aa237c46c92d1107623d47664f55859200ec393920926c6029441e8841107e4b4441c88f329be3d647aa901125521524aa752098592491c164803b29be) (ReplayFast.packedGroup 6 0x15ec8f781f7192d20d62a38baf106a38cc714817d0b8643744838a191c7520d60e0854701fa20d4a5788711c9520d604d8547106a4b449e89282906b026c41a91af25072ee46fd51af80a605049ea94f30ae651b479d4bd78a8e56525dec547038229d45ddd2d111e256525dcc0431eb92ebe1ea83d902ae07bc64c8f0f0a7a07048d781c107362ebc57a89471d860e947784baf82ee07041e583d901d205545d788cf860e01244674baf81d20e741cd8baf015e3bc45eb8deb02822ef45dc843317752f5e1d282fd19052ebe1cd8bd7175e05046f983a51bd546be1ce839b295a06c4185847f070605dc5ec4f3f91e255820b3ce9d22260f5c1ea83cb07b23cfc0b3894d1c9246bc904d3f31e1146be0bc81c12ba637ba86ed2d1259e08220b3cf3f1dda3a7488990dd02ce38bc90481b5235e485e9f98e86a41306fc1ce83a102e6174c72d85471c3a3d8a717c1bf073a0e8470781730ba638ba0b3c1671931398e53a91ee99330f541e583d907ae25320b3c1671cda0efe1ea83d9073a0e840b59409077d059e4c6883f11e60e741d081b502ce05cc2e98c991cc6151c903c3930abd326639283930c6e32620b3c09f131a20fc479883d25a20f541ec81f702ce481c35c8551269e0f541ec81f72412395c728885d242d48264c6883d25a2151cb3b80c2a40f4824731ce5f0a8a398a86eceed22263a7479f83d507b20e741d08e6d013e2f0c2e6817502e606fc0fb90dd240e3bd49418e0b1cbe26342a2883f11e6398e6728e62a5070f541eb83cb07b225342a3898d2ba620f496880c300a233ac6f75207a40e143c8f7898d107a4b449049217a7e6378a904c5472772030a903c3d707aa0f2c1ec8015129947be9f98ddea1bb173404f90dca35f0f541eb83d9079626140c580f102aa4e346f35185873e0e6c33b82909e7f3bb474e911327c23cfc8c28def1c924f4c7368f5910ba3c128c2cf3f27c2457e2878dee9e7f4b6477a4f31873a0e840df81c11cfa3c4479f4dff81863cc46ff515d873a0e847418f111ec5339e36287530e8e0e6c12a83a505fa193c33d8ce694170e7c1cd8a0aa22b143c00a492d85b224b2889c06912923c22882c6110e31437629d937ea1b70bec77850cf92923dd2866c3a51d8543263148f1aa123037c4b24f5d873e0e845584f59834e2f0a7aac05d19d53cc60df8f118ba605ca779cc3d086e30a2660c1a917852f46675946d00ba03d25e6c3bb08252f1e18b95fa978b03f455e4bc38b9a0efa1e0c1b10fbe0c5c1e0447b861a0b6c335845108f60a2a4dcc53b26be1f6437646678cce1cda4dac2ff28ba25ce96693c890d7002400794c88fe35a0cab045658a1e0b2222ac1950fe10166180893480ab01a44a480551786032c7ca85450196263441f88f319ca408a02ac069129201545e18455028201a42a78e4d01960274b5885090cfa1594435818f0a9e5ac403485091c9a032c04e8059213d159602c856490d7558447c88fb110a250c109897326d11596312909e80b3167427785db00b255442c286210b52169c3498697179a55845e889b513722f14478875f29920fe43c9856512a618242be445580d2153c4c68845107e250c47995612d62142433e9369064a291c09c89490c420e4c034854f0a125ac472680cb013a0166344859700b1113e4358cb087d74cc430140598a6a55442c2866d0d2a16fc0aa83cb14761d5ca4285fc80ab2f0c02a805901961ecc7ca40598a8a032c4c6883f11e633943d9902280ab2f0c02a805920e90e160c7909480b315143d98cc080ab00d428785450aba23cc45084f50c9619344fb857311ea20e447888010196016427686b310ba4e1c2bb800911120e1402a87b320dd0e163d9909e80ab23d441c864911e601ec02a82ed089e06340bb83eb0dee1ecc1c2904a87d71ecc848405582821acc47c89432d5a23d441c88f300f6209c1a686d10f761e7c02a8175031a18041f583050a9e5ac42d48bc687d718bc8484055a70e01540a0807908aa4d9c1f54ed7874656421c2ce4d00d2153c284868f05b606a42e683bf070a19bc34483050f663b34a7c86dd0eae588c20d85230f713b362cb82d69d9300bc37f4ebfacb623c2754c5270c09233e16d88ce9d4319148c94e9f8d7a109a749c57328d90b5e08282d68b8b10049d943eb87d617122cac5290c5e1654a284385913228f41c24e4b91ee565270ec6252add38063129560903f14ec40f4d9b9e6257fa4a7c6b3129d361623e8d20881f103c0b947db8a6e19a439495ff0b021f6a1d6c30d0cd20eb26b6c53f27bd358e3cd875695830e9456a958f1581348e8408d038f7e26c2389c53d013a4fbc2e681a70e2533fe8af8cb0912f0fe416047f18f8a17ca0a9c775076d038e02388968197038c02e92e102a6032c77c415381c60174970815301961fc491f41538196017404e81531dea33ae023899899cb18a42af4997a3b60bfc83a4153932e054a0f5c03d031a0e9408b4153949e054c06580e300ba4b8483a415381c601749708153019648da0a9c05d01c60b9c048815303d6151406592e1232633064c6883f11e6157c3149294993f0c0417f91ee97f748a417d91da969b0e941354a3f861a59221e2c197074a0f140554a2d92664f224fdc52113e71fb430a40cb8196265e17389f281970b9c06548019e224bb2065c0e30122)))) (q (q (ReplayFast.packedGroup 6 0x1b640ba817919821a8c1898e6881af15144f08f4700d251cc67580f880e309ac041834d07aa0f2c1ce839b09d228d43ef848302ea3c6c0b389cd015220fc47988431106211445584e11d3a02cc041834d0c5213142b0855f06ba085c10d8547056606fc09e807101ae03d40488de2946b1c8c74e86d9107e23cc4f885430d72138453b49f18abe56543148f6e93c318944f095171c0a018c86749e18a8e397c03490ce93a3021403f802a81af155406b82808db3273413581670db2020a4e6c0b319311ba64f8821681af274406b46d9869a02a4ad481750db20c4c35144e187ae020c1a683d5068a25b41a143758a6e19a4375426b81063a7477884bd01660d34135831907aa0f2c270839f07361ba40228eef01ea0dd44f046e981063a7477884bd01660d3413583d50796138407c89e10dce2daa1bac6e927e909ae04180b31d3a059c1a683d5079613841cd8ef1097a2c8c67180f901ea3bbc86641678166020c0b38c9905ea3bc20b3c0b307ae0f541e583d902ce2532134c625007e507c2bd8515293d059e041834d05da1a8c0ba82f11d8609a477a803b2922210441f88d911e6059ca8a84f51e2a192435c8cef25b63c120b3c2691dea0e6c28781671bdd09a602683132309059e189866b146902ce13580b281ab0e741d080c31c1e0dd2059c16701aa02cc0418def1dea3b0c74e850f04d23c3c1e089cd1e092bd6287946a82cf020c06a834d07aa0f2c2708e9d1de212f40b346a387aa0f2c1ce839b09d211fa06ac0b301060d341cf839b00921a8c07b80d5052219ac57a40d5869a0c5406a46a381663bd4351915f01060d341ea83cb09c23bc474e84bd16cd1a8e024839b073e0c4414482910cd61a8c350842904aa02cc57a839b1746163c5ab4af581060d3407b80d581123bd2059c39f0736012c06a80b3062219c41484ac797aa02bc57940b384d602ca4fac1a5077d02ce06a8083069a02cc7618ac715ea3acc0d889f515392bd6041834d1d860f2c1eb82eb1bde020c1ec83cb02aa0d3405982bb00d203dc57a4ac79d3a020c1e583d7069a0bac1ec8155158e37bc15d818f17612b1e1ec83cb02aa020c1eb834d05d62b1c0578def15f70aec57ac14115852b1e5638083069a0f5c1e583d915ea09ac17581551d3a37bc0a08bc0958f035402582ed29fa3c1417680d512fe06940598051158e01747368e490a8e03f455e8e9c958f020c1768ac726052bd606a897f034a05d402594fd01663a6476a8e690c4a170c57a8e930bd92bd6028890725a24b3c9ca80691c89035677892d901063a741a683d50796138402585390ea21d1c25e80d526062a744f0831b0fd217eca1540d581aa020c563c34d016627d603480f681ab4b64787808325b20d3417b80d513920c6a4f0c39d073625ee5a58b5b086e2dba1bac0c3038239b206ac3d50796138404d87510e8e0e741cd930312fe04c406a8bd0851f381415d8ee082cf3b0c177834d07ae0f2c1758def05760e741cd8c9d17c602bc58540839dda444c74e8167010509ae04d8bb88167026c025899881073924059808304d62b1c4c6426b85da24b476182ff1e1d020e059828f02f202a45638547038220f496880c300020144006883f11e6210446c9499111e0f541ec815703de25ec023897b04d6020c578837515f909ae3a9874712f6011433d839b04d62bd457d89e115dd09ae3a9874712f6011433d839b04d6321c6418c7913c309844fa426b92f60204022837b06ee2efc4f089f517ae558413593f11e8d2f5e4a48f7093eb252476d426b8c9e4ffc089826a93c3083c649497b873e0e844f0897b06f627d4015497b92f626624f0c9e113312b1e14781c1016605e441e854725a2030c02895d329951c3e2a383bf02ea02a441e883f25a223cc38780c2851f39b414780b30a8e0f541ec83bf02ea263441e883f25a223cc5638c3d00a22f5c4a481f697af2f5caca8dfa987b0e741d08dfe958f151cae9870f837e2f5caca915c851f02cc147883d0e1e027c1df8175014a00b47ae470f9d165174734892d060a0bb473c819101510a3e14780b3158e2f5c4c6870f0a8e339474a4bd7873a0e847864ac787aa0f64363d3f303ed0a3e9688547051e030c0df836522ba02cc2a3921700c606fc04b839d0742027c0b98ceb0b821b1c7984365873a0e847458f111ee10a3e14793f31ee10a3e028828f158e33aa147c0b30a8e0a3c70e8f3a851f0e7c1cd8bd706ca193c61e8019013e39a416c828e987b3d7402293f31db52f5e3a987470cf601147ae8ac7813e39b250cc1932bf2029241ac8f32b2902ce50c809b177220d450c8ac7187a2f5c04d8547073e0e8464b81a51c5201440298e031be600ac0258049016637d46738dea9c534b441ce83a10186383e0df81730ba63c2264bc8351cd930f61df8e831bce30f442e8e7c987b3a0c74587510e8e0e741cd8a9d12fe0c2c1bb87e91cf21f140ca8c37184e10ac61e4bd7958e2eec7824b4d807a2d325ddc8f117ad2ebe18581b6958f286441a8f591cd9286641a854707aa0f641ce83a11c1e38bc1df8175143217340d481731c4207dc56392d11cc52b1e43e93f307960f641ce839b01e2377c0aa8141158e08442158ac49433027c2a38e29177638a471985470ea61d1c1ea875507b2030c53a80511bbe3d7467580451c46163470a867b0c9e) (q (ReplayFast.packedGroup 6 0x236484194d08b3700bc2cd4eef9272573276fc8d31d77005c1474eb38ee20d0a74ec7170ee2288274cc1750be53a5626292349d1f1acca614e8b8a521baa19bc8d30d1629e403583692d2e0cda742c2ff0d66554a739c54927ed2846508884e820301ac0808507027229a2736c7bf0f8a48d20f6c03f03d92ade17c8ab69ccb13c45934e638072029a72ec01b00420232727c023003a0232725c2f105f24832724c4a1095a091a719cdd51b2538be6c98e2f1bab202c6ea4e2f900636526eac8111ba938a625681369b1f200c4048d8e9c3f340469988071a69238e471895a9c1f442465890ba9c1748f484282f320d1380eacb80c49163127c4584dff89b609223f3c03726221f9cb4c4dfb834e0c3c02580bc8a0719242814de78982086a085c0310215376e32085089baf1fb4a954ceb811203ca673c1bd2911338e2e9809f2c21327618b94fc993321b49688208992f50a4a3f4c9380c6142434b808c990f00ec27680950b86222441e8a0a9233069448c4c839292005c4164c3d802e13f2614c6252b2a23cc4ee88272cc92fe617c95b3108a210c49c92ef155e146cb574bf5830e29fa055c02f01552f8e0d2959297af01746eb4bd190225932101c20328dd24163c0863b12092f0e6388c6d101231625e0cbf517f22f04610842d18452f0621f843318512ee6847818320852dbe4018b6e82c71aec32341338266058c7394bb1a5f612b40694b4b8a9e3992505c187014915be07594ac826b15bc09a810690430124a2c41cb834e173429e8635137603ac301963f03951d560388f388db305240ef930110c90a76038804f00ea056c77a426b809e1b1403887510e8e0e741cd84dd0db20c140d787e10901056e02682db141502ce0d59380809f02cc0278ef481ab151c526404f81663c3c06a8821009e1d541cd872915fa0054135807102b600ec5a5829d1e292d2e0388bb90149056e072875107aa056a135c07101ca00ec3a883d51d8e436c053883f11e6545479a815b8d72155419e8b4b2c85013e3aa803b00e22ec40ba80a510864bbc0d0830d073a0e6c26e84810f7609ac0508afd23ce013c0ad850f139a00520adcdfb1bce056c70448218a1e20846f74bbf949e37ca5dcc185033a39b44cc8f0497630e741cd84dd061a11fa135c30d04d52d3e2878dde86cb174c1ce83a106c92d2e19e8dda8eab2d2c70c80710e8e1d549be80eb286e06ac2c68ec307363bc4782857b074a2d3a5a5c39b15fb0c2416d866b05152bee3ef91ac93e31a2c35640d5a4123c3c4f880d4946b06acaab40d580e20f5c06a8a3501ba3db251ad15f1bde3c54a8a88f125a239248b78eec81ab28d406a8e371bbe387c7058a778a1e5454a12916e81ab00fc6f78f150a1e0e6c2a29515105e23cc47a82ed01aa20fc45088390cd60294279828b05665a9251ac03f00e20f5c1ea80690a9e0d147b692bd148e5a6c113915f00e2074464c8a35107e23cca8a8f74946b0e741cd80a7014a0bb423f8e8493e33c3c2a686b907ae0f5439194f693c30aec97c49cd813a0e7c1d0959e9333068c5e148238d7214eca304821949e01c2387c0cb01111b661ce839b09ba0c1423f44e1873a0e6c185870e816702cc787828f8a6e19a427f40b38166392414780b309c21b64787470f89ba11fa36cc0170db2151c3878eed11a6059a387c3ad1e0a057c78d46d98a8e01340238def1d862934425883f2b52525c77683ad1e0913860258c98851f012c64c804d1d8602cc0168071073a0e8486d80a7108221641478e5d1c9e0e940cb95ff0ae6047c72d80fd1c7e174c1b2c1d502e50a3e86d8ef1005a029c4208859108a223c1d28197051e099413680110c92047c2b984fb0a6e3c3a147c197074a00b4053884110b20a3c008811f0ae657fc787428f851e151c029802d014e20f496880c3037e210c97780b3078a192427095511ece3e043e186231d360d92270c02d078a19241598197074a151c02980a7107a4b4406181bf1082216402680470096005c038839b09c21d441ea83a10e5257fc2b986af023e03f473688210a4e52da270c0f306322c7a147c0471bdd09ae1ce839b0fbe06bc24340b39e1e012c64c804d002e01c405980d501ca50b478440d59dda0bc476140b3805a029c41f88f32bfe005c2c289491ec6234c7ba85450abe188c7bc40838cd257fc2d186ae80e30f5c1e583d901060d34059807101aa0274044826b1d763d1406b80f91c060a3c4cc804d1dbe0bac0aa8afa851f01a406a426b81060d3403880d5011209ac1474483a81e23ca147c0b301060d3407c89cd05f201c406a8089013a01a4a39854f0a122664192867d005a029c42288ab12860d5c9b4896d051e01347a3426b9dea035e04e8f5481ab02cc1eb83d507960f644a680d701aa263c72d40d78106059c06b40d58a8e3a74135883d25a203540298f0927e637ba135c0831d3a01c478782f9014e52cc000870f1cd9035e041834d07ae0f541a180b301ea0f2c2748b3b01063c6c2628e9c80e3020c03880d70db2059e78a832b1c91035e241883f11e601c44e684e104d6059c74e80d71982208c864855e904714542a28e8f1e4a208a06bc09d090620fc479807109c23a740598083069a27c406b8f048db3020c24188451156059c74e96511e351a8e18984808907273413581671d3a020c1a680a92b52) (ReplayFast.packedGroup 6 0x2c3c1428dcf177257dca16871f05ea3aa4300843b20f2178c9ef8aea917b202445e471f821a33842e28b0f050a1c7a5dcca2f09ce48d411c8aeb15da200c5744a95869e2b3a517c4010ede2a5238fd3df15a1114e67085c5161e0434a3e8dcf050a4f145dc921908a64ea438f869f145e300a38fcc1518020d3c63186a517d1114e90c95f70802114c6188c1518d2319c6008c65069e200c38f8c6317d21bec34d8c6088a7114c13f93e5145f28bc3359230a7cb301c5fe8c0917ee30145ee876510064cc44a895f0977333842e28b0f021a4f142008bb927c9527e3af876518e52c3e11781b28b8b0a1458785c4a86b1b2c91e4c75869e50d22e2cc75293e08ec2e2549f850a139a63ac40118ea2974aee93810fd531d608693f50946373c14284e7045e08e4afb8add09ce08bc11c823b0802563c54a80490ede02dca418ae115d6178c9588c51901e201463a4c2f98a231142788c68887730bc21d8c5c97e72fcc6218c4d18ca31cc60d8c0509e21b2c1a7926697e71e3c1fc895912a64d5447682c5053230546058c1d2bde2fca670d3f509460a149e28ce10a422c3c0b74ce1850a3384587c22f09cd2c3658a8b0f09e22c32670c2851d5233829efc23909cd238e471851099c34f149fa84a302de05ac2008a950ef21dbcafb81050bae0f7c1cd958f19c21cc4a44810d050a139c11c950515d22b84575880f252922f63c788bd2b590436142810d1d5308ec2734dbd8a3e3aa26d8cdb10bca179c6da4db19b6217a46de410d850a139c0ba93f50946373c9e295f704721cc42e293bd27be05ac0b794890036148405b810d213d4f7e0ba85c52b1e1fdc024949f016d4ef60ba93df2779527e8a29483030248baa4dc19b245552667dd8f93030a3ffa662ccc50bd23342a41c51f0a42186a511ca23245d4fd620093f4a8fb100425093f5a7ea181aa3dc74304a551ae11284a303e551962008154a8c312841568606a81f0894a07443b88762ffaa2cc80318bd5146637880318e1513e4078c6ea25f06440c2912ea89b093c1464bb98ef22a52464c195031244a23fbc7f7177206644644bb98fee2ee2142c401050a2a52a1ac2991e41225e14c889707f21d7ca9252dd8f0a0de63c486aa850b0a1439f877906fe0db41bc838308020e6cac78a0725ba055426b95a50291430e29190c2850b0a14ac7542d97fa30b421d8c4e850b0ecc3bc876f050a08e4a9786ae850b0b6c35786ad050a50141c4542b8cd61abaa0fc3f904612506a0f89412461507e3e187c125155056180923ca81f128c9fb54098ae21ee43ab4dcf8f0e129430347919012203c6e742bf87f21e4415f540589421e241578606a7ef1b240f753f58e7e2a529f7c96b02a9334e4018cd2a7cf30bc61a8809187136ee6e68dcb100a36ea364c6c902d54f966338c31087630029efc5e90bce2df29c1c8970eb64e0a9e9c6fb12794e0e9c1878ea797127c21053c58802127c54a874108414f0e9de8ae10bc62b729decaeb170a17945ca53b7806e559a152cbff180e178c5fe42a1854a0a829d9c8bf2639102ea6c911287c3102ca97808707c1035e06d80d6a75f053c03194be83fb00bc0fe48358a8e20d29c6c5c7035a29829c5c599129221940ef938a8f4f1dc43d34a01a87a064c500538ba6e24e5c9c4c1492c1d2eee2a381c101864b445dd53018086036c05c4a51827a16f23e8c2790fa10a86150802a85c71ebc3fc426d8a7e026c2a5862f0b8e4c020fac5eb0da2145477741ed8af652f20ecc18303d904ee31785c70b322524432952b00d607d2045c14f2b120b8c168808b03be076409b92c312cd022eac4814f01da595c1238a5109ae022c09d896684cf00cc039400584da0014133535187b60f3417548c58a8e3264462495f81b6257a99fd4c91e7d4cc624a9112a657128c27153158c66174c9d74e299c5227ba75dcebb12914c463248a2d945a5582980d37f0b3214cc35e9450936b193c4da52e78d12058a970d3a115094b362c393cca50b148490b52838122023403093c4a42f50049d846c18a461b02714c5d70baa29523e4c7a10f9253644c14bd184c22f424c8c299069e26423e8c3ff2bb91f361518e288e5b1f3439687d09bf7128c11581f689a3125c98e44cd84f24ea21ddc4d1077613326aec44d087635726eac5270a521ee26b0c42d088e10fc6b04d939bf6364c6ea8d96a413018c0238d27011a169434b929ea3df198439b51e7a6164e040d680f6a35f01a4a39969b01f138be031808e9bf71fb47174d8f9016363a1f9c53f1bf5080e1f98202839715bc0e55185806e5a624afc9cd12bd1c562a58714a2bf189440d515d860a54da5a5ce4d169525d62a489749ecf18c47b344e183561382889c4992bd10b5e2e482d69d9b175476640d781ae5292228c30908a1437609794829d5f01c47574f57809e3d5a866c77d271143262a5956aa10b027c9db5083ac6e5562821c52d27c93e064258f79907e56a2446c2bb005e56a44468841001a56da7bac1d101ca25927b8c0ed25c13d9e2e3947c9eb307047ac4f5d8ba606fc0b64f598a8e014ca1395169eab148430b4f45aa6a21142b9893929893cee03182e10ce22694556c9e912d6147c5564f3980c64b5264cc8f3193223c2333c033057601da32dc65b0ccd3cc615d94d28d831b049d84f118aca0222786c0351072))) (q (ReplayFast.packedGroup 6 0x8e40aa408798f2053c0434c798ede1e14086846b08020e6c26989670c0e338458640878ede1e1403f8137021a11ac236845908de10042d985ab076a01145a380871d5a51346e78607094612840b586191dd61c7c5ff874524412ffe1528bff180e302440292b08e8b0d3c3a24be58a4e14a4a044b478ede04342358b0c968b0b749e14b0d88024f141da4a3996662cc4150876314712ade17c924e93a32744558cd530bca352a4e8c5e90bce3522385c06f02a90f6e0449266854b0a9438583db1a491c2e2f485e71a250f8e38583e30bce178c5f2470b998e33442f28bee8a63392c85082f320d90f8e6628be687b7179468d42a196662c84598875b0f9509c6298802a84a709c435741cd970a2e742788b78810b323c4018c8c80ff043403f846f08da16bc6de85a9010a005c2834085821a11ac03f823b0b6611bc23685af07c614bc1298f37010a1abc5178dbd0b9a171ca3586ab280a07341558ab0810b100404282e105422744a3d83b484a70f8c03f823b021a11b422c840104a605bc31787f284a701fc317810d08de01fc2d7846d08d60f8ca86806f026e1164a3585b30b52094c1a684d305ce1abc35583830f121c2c9e28ab70c0e1d6414a8b0d16662cc459a880307b52c365a2939b16362c545869434968b2ea458c8b9b18621b2c12f913a8e8b2fbc5f486cb24a90f6e1ed8d191a1634a4278929487b71e3c9cd895118f2328465193191245094e03f946b07c60434237846d047616bc6de840104a613a402e84a101b1094e03f823b021a11ac1f18a2f01ea51ac237846d0b5e14bca8685db026e10a420085b30b524f1427483b507b6122c25284a10e8a1d643a1810704a62744357872b0dee2d1446b8b33166237ec59a4b4581ea2d145a38b3115e22ca4581941f164d2d1e9908e0b069e2c325a2cb47168a2d0c6fdc80329c51fce25187f31bf53cde2e685c9020d33860408aeda89a0ed255bc40127cd28be02194fc92e30204a7e93d291af2adc990452f8a4a14bc30243e380fe08eca32427d94765022138d2c90d4d093e9a884e880ff04dc086846d08b211bc200839b0c0244cc03f81550afe16c42d28239044a13549fd8107049e09c413e92c911ae0f8c4b88a2f0c8e3c7a127c45927f61354236846f049e235e6e786070c324dca127c46b140e137412788d7280a1aaa46bc6af11ae1caa4b7c75b18e901fe086846d08de1804899846b008a01fc166c2cd2899186eb2b937280ff0434236846f0c0244cc022846b0afe16c430d852f0b9a172c083807f12dd186e086846d08de18042d8857f0b4a373c89984590c06147c29187b90c363cdc0b8461b808a043423581070c3625be1bc90828c37149403fc04500fe4daa0e6ca07278603649ab4137821a11ac236846f10f604dc1b0853b0b5e180a09bc10d08da11ac9de814719c204dc0e64147808657ea09bc39b08020434237845908da11ac30d8dcf277a051c43d885702de128c09b861503ee1fce06584e8839b33841cd8401021a11bc22c846d08d6186c6e793bd028e21ec42b842927ea0734a168acd15d62b5c5718ad115da2b843d084970ec62014afa896f0fe550b6086846f08d6186c6e78ce10736100442b887b08b211b49de814727ea1bb41c193d3094213a20e6c39b021a11bc235861b1b9e116423693bd028e33840e653f5894604dc30a81f28f931f2457c849716b9073642b86ed08021ca427484a3094207349e98eeb278a44cc634909ea7a703d403e80d88f932be45ca8b9316ba2e5c0ac875b10061f22670c10d08de11ac1cd845908da186c6e793bd028e338214fc29f27a54f9e9e183b4a7bf04d4083856b0b694f1617093c3940e4b520a3c87b047608e411284d5028e05bc0e69372a77b186c6e7810d08de11ac43d846d08b2519411d8239044a13540b781cd0c0e4dce3c28e891efa3aa662f8c3099c321ec42b8ce10946266a670c401021a11bc23586ed0e522c3a4cdc99b0c6d31a69de93c298c3060c0bf90a498bf314462b815915c2203c5754c5796ca203c5ae4c5195f2203c5804c3195d22d8c0ac8afe9803063c82c461b821a11ac237885700da1a3c28441cd90ae520c0e6861a97ab0664a4b937302412ee60b7813490bf143c42f4b0f847613a2517c525054125c629882a08c571e7424e862a882b125c20a443dabc625a2142c43d0f950436142810d08024c1a38fcbd51816125c4b845c5a6de57b2086c731021910ee56e875f15d1034602e80d0821b33842e28b0f021a373c9e295f7080210ec5488bb9145e1c7c6188c691892319462a949f11791c7e5178bb919c21714587810d1b9e4f14afb8c0f0e3e4f9c6008c5128b2316a608cc47101e313238fd5f7021a33842e28b0f145e1c7c607c75d0ed2313238fc28509ce57dc9e28dcf27ea122c251810d19c21714587843b177251f42008a9112e228bc38f823915ae2ba445e8aec8e3f311c62d8c5d18be1da43c7895111fa51c462c86fb18ae1a6c62d8be70e3e317a600cc7718ba22f46394971981e2f546058c1f183a30546098769100a575445e89711836240449185ab18212ee61428ea88e3f57c44a8845391fa575221dcce10b8a2c3c08693f50946373c14293c508a62ee438f8ea92bee50b43b48601087630042f1921e980330dc63b88bd18e648842d586188e3f4f140868ce10b8a) (q (ReplayFast.packedGroup 6 0x85412f815527de09440e690950bd214c430e810d08da11ac042840104be0554128807f010e07349f7909520b62d1c037845908de15f46328c6718c642944018c2f1b9e4d4c168836d0e1915f60bb90492912427a298c61d021a11b423580850802097c0aa825100fe021c0e68e2b026e0e6c251857d210e2d14298461d84be01fc086846d08d602142008155010e07349f78215165a094484a85e98c9e4f1483641cd810a0434236846b08de073430e457d821a11b422c84010afa032c00d940e839b100412f808502aa0434236846b04a24fbc10a808708de17a40e68c0115d517a636587bf20c6063c571440b89a6489a1bfc18f26b5097e042810d08da11bc11d8c6904bd0a3699082f320c9097e08684dd042a0214043807f051a41e4ab8825e851b04341128085010e01fc235846d08b20a341bf90950a0213ec00d852116422b44578817102b241221bfcb251cca2cb2146ca9d06fd0856042807f026e043410a823b05190dfe05a80bb003614840b88cc4851b11b42378c69249d0856042808700fe04dc086846b08da116423784b5080204f41d1815527de2d1c128905f21424264146803f0af6063c6248121173a2164310888112160854b4881bf214e52248264251808602d2042c10d08da11ac09b807f010a0944237837f054a493a1bfc5b306fd0a3682f90a1213215ec0c78bfc84a30214200823902aa0204a97807f026e0434235846d08b211bc14685b318f216ac12884a3094a128420586190e3e1d1493c428d810a100411c815500de4fbca97808700fe04dc086846d08b211bc25a813d07460a34074837f08da116423786ab280a4d4c91e840b0e1a30bc607873f187e310c45e8c2a8817493c1f189d1069e063c8d3437f880208e40aa952f00fe04dc086846b08da100435586af280a17a2146d05f214242642bd803f031e31240908b9d10b21884440821a84bf487c17991de84a31e143b78aed0c0d0216200823902aa0204a97810d08d61164237839b010a1e143b78c790b560ed42748ead051a12941288be529150216200823902aa020403793ef2a5e021c03f8137021a11ac236845908de10a435586af280a0e0c9a985e9010a1ef41bf8db107c61b2c12f840b0eba31d4558440b9b8a17946dc437f8e722c3c1bf8dbb1b6635fc6e6876508161f2a1bfc75b06fe332c65a87910f1e573c3e5437f8eb60fe43c9895311da0dfc6a78d3d0f220a12587cdb51b9633546aa875f06fd1ce636587391b5633646ad8db9069e13c493147398eba1ce450f8cb919b628e63c7899ba662254239cc75d04be0fe463a87931a96351427887388f7b1c3460786cb18ba31cc63b8bef1012097c5f9470d97d231946338c150eb60dfe14c834f27350216235846d08b211bc21482a526a613a4251837f20b64f940bb8085291241221bfc4e909460a949a980bd29064f94042c37f010a342c68c84f1251102163ae80850f1e1e4c1fc8a1f100632aa2f4c38304724d4c0408b0f0c6e1cac2518bd70e1a03d44cd8521017902164a988ed0eba021468d8cf11a3a200c142408592a212543ae80851a1a33e469c84f128ee05dc8d9408592a623b44a884950bd2200c3de84e919f6128c20a80848bd30a14a3a879d19f50dfe6958d1519e634a46528d2d04a71d942f487a107f2200cae8408780fe04dc086846b08da116423784290802021c1bf823904a654bc9f786af070628e2593c199031646ca51cd35327ca0664050818b236627fe07c870f01e91cfe2788b9c84a71cfc043837f047204dc200813d07464fbc129803717aa15ec91e42538802043409e83a305f2094c90d857b116f00dc5ea42538736094a39fc08706fe01fc09b810d08020e6c92782f9243e094e269838304a51bd645b919a86ff100437a823b02aa0434237846d08d60dfc30e86f50476188409b84b5027a25ac01b819915d62b8ca8280a50d96210c4ff91b68c3b2ccc56885e9164d182625184a101a115f6235839b09a62dfc1da873f12ce4a0a1bfc6f5047601fc086846d06fe2b8c2b1c18b232d0dfe200810d085211bc22c846b010e1bd42b1807f026e0dfc6688ba886ff1d74200810d085211bc22c846b010e1bd42b180a100fe04dc67082f905fe1b2c0e68b85174a15f439c837f0f260fe458d457d97361874931456384762cc45928b2d16662c9c3ae84f11472200c59a8b2f0b524d4c594837f0ac62c0c2be83f90c12254c3c946f5810e0434235846d08b211bc2148b5f054a2cc45968b3305432cac40786f505412d7e086846d08de31a45af4b9d989e30b46268c112bde1bd6ae786f4973714c48f54b7f85b24f0a5afc07f1a262d7c280923896bf043422c813700fe344c92782ff05f22d7c043846d08de100400d816b16fe45946188c5f251d2dfe30e93ef09ba47aa5afcd13010e01fc09b810d08da11642378429080208942518b5f27de4a2a5afc2ff16fe2d7c5714b7f8d962ea45c28ba50eba1ce4aef83f909d20dfc58d473992b2254c48986090cae1ce42be4b5f971a2e6c5bf8b5f179a2e72689c087021a11b422c846f0852540ca8281cd19c21b2c5cd8b7f16be2f36407875b0f420a144b4896326de12545e694fe99c301fc09b924e99a31b2c9274087821a10043c280870b560554663c4d526e2181a662cb25165a2c845688b2715e213c40ac91649947) (ReplayFast.packedGroup 6 0x44f22e2c36d0462094c11d820100fe0434235846d08b210041cd8389265e16a40aa82870cd6021c30584e909461714140c07d01ea0a0439545c589d2128c72e816b0b89182e26983832505171624c84e9094630c48204499869e2d0a209c38309d1102e1c1897087130804356408784a203a4a7e80bd09d2021c31b4385a18656d21b6c23b040210043c483df09d20db41c186ac86db100411d83df09d21e1c3c482310402043423583890e4e2d0c5d08bab0df63c5a118c40104760dac1428201174502060408231021a11b4100840104760dac5744231821a11b4200823b01020a145f5810d08de11b411d840101020a1463783f9021a11bc2368201047616bc200828508b210a41b685a90bd2312c629823117b10db619894512be230cc4a98c7109324eca040c10d08da02045ef810d08de11b460e845918161e841008c1b0eb608ec21484010c16254424a836d069a13a4245841286db08ec086846d0402306c2378c1d0eb610041b6870b27350db6237846d183a0a5414d8dcf182e307c3c488030816181a040c2530b5e0804086846b08da1164237840101010cce24a931e8663527c3ad8c4e810310a40408acf15d610ec57485c515ad020611d842906da13a424584a501020d3c5f68bef17c22fc4313875b147102061c292270c4e31cc61a8bed263e0a6446188a506620ccc05f86f701ee03d439580812bf5189e3138bef10062fc2313c627186e313c63b949f1336182a313c75b100630e42e2c60b2c264c7a1c2cc6d17d651441a7922686db10a41c18c6d18de2fac2c8860b12a2125498f8c3284a70804086846b08da116423784290802094c568836d0706300a1b6c23b17ba2fdc6038c0509d21294604880326620e121b5c4a106d613a2142c4a106da13a2129c5af04020434235845908de10a420082531a6632a469b8d1b19f22ccc3af823b070613a49a984a31a7232343d2862684a70804086846b050a094c69885c50b52347a2e2c201021a11ac200845919ee1e8411d84290d0a128c2e284e88d0b322c20a88c11202248a2e2c3831661094e142823b021a11ac22c840104a633d464d85c519f64d4c1c18b208b8b043421488030f3a1712129c285021a11ac21484010f42094c65386851956200ca3a896311fa56b2342c23b26a60e0c58142538f421d94086842904a6189e20a861d91824dbc305c3f90f25094e086846b0852100430e82530c15187611d810d08d6100425285e909d232241c18af08c1708ec69a8c8f094613a41c18b348b8b182ca3a42858b5e0804086846b08b210a46508d1919e20fe43d0861d1a3a200c14285c5030651da2e2c5c5118118762d7810d08b211ac6788395040234643be84290802373c2d485e9052a34446428497082a04ac41942858b5e043422c846b19e2080468c875b050a182e2e289688bd308ec30587f302a916ceae2807e8b231d7c3ad8db6887b444c6e9438592a257b2166c75b087a1f2a154d079243e0bc48ef42a789425184154420180fe1a7c086846b08da1164237842908024cbcae282870b6216cc2d58601054e055403782cd00fa0e149a98591014202f428f85210a46185427486950916128c25087170bd249cc1008c6b1832189c63842018c3a08041a78d2f1a6a189e37d92ae840331ec6668cc9040232da30ecd3f1aa232446a6820182b208040e445e9880216cc2d8932f04aa571415283e30bd213a425089d1069e0a641618893113e0c0a2f4c5b10b661a7c2f1459188020a9c086807f265e57142d885b30b560554166807d070a11b423786010b224d4c99784e9094619ac3388619212e4a4494a926525122fe48da45e3989631642f18c6e8ac706642b14591821a01fc200932f2b8a16c42d985ab054e0554166807d070a19ac4ff43858f0a134c1b586070d2a37421bfcb27070a4162166c46d08de180414395c50f0a11ac22c839b0afa4a0c72e84a3094a134c0b5866b059a0de6775837f20f10b3630c860117fe4954634825f20f10a9e2d58785198e043212fc2f9243d04de3d892e8810b41140c1909480ff02142d8808522660434235840100fe1374269815505420b641bc860680ff021489982550ae604dc086846b08da11642378429080204f412f857d00fe0b340aa85af0b4a07ec11283a30bd20a9c5b28b011716056424b81c98256072443c8877120222fc2c8873508290a9e2f38b8d15f22cac5c38b5d17261d743658159092e1e0c09583950f421f244c18dcf11820a5446688870ca60fe431d8b13054e2e3a2f4cae315a22bac5748ae10d96203c45b90ae859b0434235808504be1dec58642a1808a0b3203fc07f026e17a41508ab7243d0a8612f82a08bd30434236846b010a44cc12f857d0bd10a86086846b16622cb42378b33010a116421482a08bd301fc83c457d809202d2150c5af054114c64078b2a84bf0214899857300fe04342358401027a08e4a9785a502aa16bc040944d04be14c483c8dcf074615f475a8607094618648e2457d806e062cb1e81208a63097c086846b04720214a97913308020554040944d0b5e16942b9813d0d0a0e8c45b8dcf05a3186483d425f821a11ac11c80852a5e44cc20081550102281c2d2846d017a085628f8506839b1efc3138d248253063c09440878a42147c25184a50c3d0216043807f021a11ac2368401010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc580407d882a23049b7807d17262e5458983f90eb61e4a03ec49703922c445c48b8b07f2203c22d405f829e017a030c6030a4a3b0202fc081040201fc3bc810d08d611b422c8401073608c4143806100fa017c04d80bd280e14842748ec1094609440b781350b69017e030840106d608ec08682310b660204100807f08d611b422c846f04e2134c1c180cb011a028c02f811d0ae609f208ec601054a047202fc0a3011a018413880cb07060434269807d08020dac11d823100fe09dc2d9808104021924235846d08b211bc09e839b056205a471e805f02ee063c3209051214a3c7c99b851f27f105a60e682bf213a05dc3008a31208e15cc0b49092857f18a469042b1a0c63484698880f1a6509f613e866b20bd09f6046806104e2032c1c1810d09a610041b5823b046216cc040820100fe1924235846d08b211bc09e839b02ee063c08e8a3104fa4c5c40f8e1084fb42648268169807e13dc3648cb326b1047613b877907360de40b48e2b21421b240828e6b04fa4d843dc40a3811a01841388383021a0d3422c823108020dac12a808108de10a4840907720a60c0c314889d1b8235f41998d50811b018413880cb070604342698459046210041b5807d047601fc13b85b301020804324846d08de04f41d1839b011a1e1c02f864102d218042c28f1f0ae6149476080fb057e028c15884f711b6216c08e42bf847e0ac60c59192847f00ec45784f682d309dc3c38379047e1b2408282b104fa07dc30786130f5e184429985b509f219ac2a0408d80c209c40658383021a134c22c823108020dac03e823b00fe09dc2d9808108da11bc04681ef281e07dc0b481051e1609f414087b90b4a430c2b1408d84ee02341588379020e15fc30042b1820a05bc2eb8f0b04fb1de41cd940300bd09c6030840106d613a4251827c84a315ac1288106811b0a1c13b816b1d824bf41bc85250c05018611d810d046216cc040807f08d611b422c846f0afa018425184a5011a00840b583790c0216942dc82d084a705fc8aa408d850e0232030c40104a60434236846b046215f411d807f050e16cc22c839b00c21b2401092d480c302349418061010e0db211dc401021a08c403f82870b660204235846d08b211bc1cd823b0b4a09c4129808d1cba503c030816b1b9e186415884d326e64a0a158c4e909424884142cad3152a2b42138c401021a08c411d807f0b660204100846b08da11bc1b5807d04e23b044e189c7138a0a141a7852a850b11b423789db1386276412a834d09a60e0c7858607052a4e0c4818ec084e311643bc846d073615ac083825109d20e0c06582710d8e05ba140cdd50c2909c62b585cd0ba6175c2c68a210cca2f0c7be425187be128c99b816f0b1a175c332423b88020434118807f050e0204100846b08da116411d809b04a202f4a03807d0a4213a42da8ec109462ee211dc401021a08c412a85b30102080411d836b0b6a1e2c13884a309a609f652380f484e30dac037846d09d2181c1a68383052a09c462d8c4717ce225c609427188da31b4236846f0c020cc4a2782bf07c6494a11dc23100fe0a1c2d9808104020e6c11d84a10b6a1e2c941423b821a08c412a85b300de0204100846b08da11bc11d425381961824274423b95a62b3c575843b15d22b84568834f0532203c15f423180fe1004997405f8736181c02f82b0810301fcae2807f01021004335932e810f05fc0c58e66810308c4040823b00fe0434235846d08b21004129932f0b52055414380870585094e086846b08b2100411d8231050a16bc237846d218636f4040807f07364cbc0aa8281050e54cc31787f308164cdc04685b900c2373c20987210e5508c61188253010208ec2d7820100fe0434235846d08b211bc200932f0b5205541388255050e021c1c490c31b7a18bc29787f30d5a3c2ca02827d1cba4f4c1a684d308790e26200810d08da11ac03f823b01024cbc2d4828702aa021c1c4443d8c0e0a542c88f2084a71004086846d08d608ec12985a900fe4cbc1438155010e020421e838986f20e249f987f2871301fc3bc810d08da11641cd816f0baa175c1c48789280510f6200823b04a60434236846b0b5201fc997828702aa021c23785af010209c41188459218618bc3f993370a5e3c2c13e81070e9e29ac2dc8cb7087a40fa2dcc17f0b7109f63bc839b1d8209f4252805e8a5f100403f865f265d1266394867a887b056463e8c7f10064202129c4010502094a209c4d30c160db64c281771c250b0e1bc86370ba652240b884a308263972129c5a904764a7c0aa423184760804200823119ae16a40aa8281253d08c603f82530d2608c2140c69300fd08c603f825306da020411d8201021a11ac23684590852100411884e90c0e0d3414a932f0b52055412a8287010e01bc21e83790c6e52242f48281058510f60378295085218bc34682c329f20a064488495087a3602138c52f047d08c603f82530c820db41188081021a128c25284d3050216a411d85af00fe1de4086846b08da1164237840107364cbc0aa8277050e021c03e827109320de40b781052d8d12666de93d284e305ac138827d06f10a0603f823b08024cbc0aa82872b0d094e10086ad021a1164118840100fe4cbc143823b02aa094c2e280a106da0804236839b0c1619ac27484a30502397424c8c3102d6) (ReplayFast.packedGroup 6 0x13c4169551002e192446982b0852b4b3c96882a71ec507766f781dd03ea0a7414880a5107a21144a181f5259e4b4414e82a71cb64b442a38a4d064a013c0fa8f631db620b42c2955105fe005c14a86490563253c86742a7809e18cc4a4898f190601447b48e571d0615243598519054b06fc54241dd83ba013c3df8f1a852b234c4d68c3c83bb07d414e8291009e029442192ef108a24e41eb83d507960f640ee8e6905fe59b4748898f1d0d077602786c50b8617c42b9829505da077214ac04f2cda1b543248501002e234c867415583ea0a7414881f50142013c14e82850ea2176c3a386c50fd2055473c87c5064206ec60341558b861d442ed8747009e1b143f480a510864bbc082839d073639b488e85f10c42512c2b985e3174a35d46c1842b04663652060c1f5014201c40788eaf1bee395414a805302b605d476780c11d020554152883d0156517486d83ad1ead0a9696892cf2729055605081b4818301c472a8df700a63abc05080f1020a0f541ec82a5037e07dc0aa8f4d287a20f496880c101860c942a48f5b156a1a2c882415580e237dc75783cb07b20e6c6608155245605041d28ac4854b0e741d081730ba63d4214ac0711caa3abc1ea83d9077e3a040f7817903822b32148c02f007237aa0fac1f51df908c674993d483eb01c470c80eb09c229144678f050ea21d1c02786c50fd23bc4027839b0f8a55e476141c9905a05a600b88d2820b04140b48eec820b07240fa81051e1e0bcc76141f5839204140fa810505da0f5c1ea83cb073e0f641cd82950d4208c41484295820a0bb41eb83d507960e7c1ec839b051208c6024894c83eb0be478741698e523d5c0fa810505da05a414281dd00e23b3c17f8e2482d308c43938f5703ea041417680a11dfa01c40ee80eb04d654040b4850f052a0bf47708ee70ab23b5214ac3d707aa0f2c1ec8f35246a156451542319dfa3d5c0fa810505da01c40ee823104d60a1614a82ff06023b1a135c0eb260508c603881f5020a09ac14a828505fa37ac1738230852b385417e8e2083bb13740ee428580e213845df41699d96388c17e816884d70bfc03a8eca83eb0414176839f073624b43938729119e056c16d8f5705120a2c016864903ea37dc6ef8df500ea01c20facefd04d607d471b8e231c76388428784f50f8240020fac5651de907763a88747073a0e6c240847f035e1f820e6c5530c6207744ea412b81be4c0a082cefd050a07343a98747052a041409588cf093201c407588cf09c2013c36287510e8e0e6c3f181f502d23d2476587c12af107d602786b303ea193c7638deb1dce24d4287893929c907d601f804f0d8a1d1c3a887e30736290c2878deb1be638243e083a51ae504ae0e68295020a013c14282a502564f2449d8939108e23e47319515169e388a095c105050a013c3598071039a04ac3a883d5073a0e6c3fd82a50c9e388c7a48039134207d43dd87c1202a3ca2152c04f00e20f5c1ea83cb07b20a9403a894c820b0a54142804f0d660734082815b1dce37ac1538e15283200bc4d086490f7e554476a42a7809e01c452292c71daa19243118a2c820b0a1402781051cc6211449c93c90c920734095875107aa1fecaa881f5809e398c41f88f32ac2211449c80390d66268403883d707aa0f2c1ec81f51ede1f044098805145613746828b7083eb013c35f8f1a820b38640e6807100962914142804f0d664b1ca3686490ae64f2449b92ef1e0a3c6c08287bf03e90a96711829d1d950a560388a4f03990a160958f1484ff32ec50f88071022204c6e3427d8656152470142718a1e5072128c175129d08ee2a286b31262239cb56893b115a4b44195897525ca0d64ad8849310d656fc3d1955a846301c40738aa6844b18ec49488eb0cad08063598f14839b04ac39581c98d8a05ae0278efc82d31d542708f2882b306ac54e412b931e3c2208ec2bb021b151c70141059e36188c4168f0481472d642158b64811b234c00b86c08103143c01a80530a8e1574a339469283a23c414c83f725a226440618891093604949a040618a1e51a202fc40100be328c030407f9b82200c6e1406180be1004030815480fb2e4c5ca8803172d018603f810d08020184ab8932e80c3043411280610102080403f8401265e01f43c585a508da1164237808d1d5211bc235845908da1374ae2808d014631a41cd907918d210a408e915302d605bc082825f0bae19d493a411d85f204745d48b6516362e14580849708220fe43af96130f25047608e8c57101e1d6c3d084170c3a2c4a08ecb6317061e8420b876529b21f3a051cb330a622cc2046cc6924a501f603f8401265e0954ae2810d044a07ec0308081040211ac236845908de10a403e8aeb15d22b5c5678adf159a2b443ad877d07f20e5409584970f2631d44a88ad32682501414d8ae480fb01f45ae8b6316ca315c2f38c6122f65224958407d80fa2be45778aff160231441fc85e7059901f60ac849703922e2c3d0807c80c3017c040820100fe0434235846d08b211bc21484010c0244cc13b828702aa169411c822509aa4fec9ef808d25fa0182046d3fb27be07ec300857f050e09fc3bc839b003e186c30382a7052a095432f87570f360234051807d050a2bac5748acf0eb63c8203ec15900f9028e5908b6316122d944b78b38811b2bc45778aff15e6)) (q (ReplayFast.packedGroup 6 0x2a0c41583a7077651bc26583bd021e32542468145188a35ec15d826f1986343c1f48da90d42369a096c81507ea2a1c214843f0882110c2158d0f188a36bc6bd84670f5a108c6a38c9527d6257441592c5069a0d4c5bd8cc31b521b9c0968bcb022636642fd84ea8587111c6d7842d088a35ec622816509520b0a1fcc4790fa109be232826e84730fe41a6834f06a6343c5bd8d8908d60ff45488da70eba19dc273848b093e128c0fd82391af632545e58395024a433433d4691891e13222fccd6f1b5a1b1c2fc86908d8f10a4348cdad0e2235ba2fccbd11b5e09841fc8441085610fc6228d7b1a1e119c6a382c111362574af988151b4a36a42fc8a168d1b0b046bd84671a8d1a164a994788cf74eb43c9467787fa11ac271465992563cb232bc5370cee1bba32ac03905f6029a315c5471932157a0bfc7bf0c4605fa313c6b90e461c5a30ed16f065615249ec461b85e241d2309c6550e5e1962308c32b247d183e14688d720f90a3646b828c8c1b1e2c96146078c463bbc55c413b8f6604ea181c2a3060517fe01d95488b8b172ca42860484a7151c399417faa8e178a088c17f0222094c7d945b98b0a3ba2129c17f2286094c0c5817f149e44a2129c18b02fe44a42dc82530b8a00dc2ff814f2a92211449c86068c17193c9ff8a530da9181e9f8806327e6269c30346098a8e4c3a303d17f279e44e22ffd3f322f9171624b817f0b8917a6a4e95a88bc75274aa445dd808a17561708e2e84a74fcc12945b982ea065c0bf818b225216e424b45c5946245020b5c57302d516e689f85b38d8a013c31a853b0fbe180c293858302c516a696886b31112003c972459185a605246ff4111822205fc8a1457f9e3e17fc2bf86dc8b071e2c2bec7890a09125e0cc817f22891046aa492d325c904460bf811103324512088c18b02fe44a401b819702ea04442c192310afa456c28784110aca42e424b914c8b07065c0bf81110b06580c8ad458382ea065c0bf818b2252044491785c7246a143c29d863514ca180c47980272a2a48bc41191608afb39e473d855914c115ae52a9550822315ac08845598a6a17242e58a5509f6162c2ac456b831605fc894817514c218d429385852a0e1974324853509fa005c19f81750a0e14243c586950bfe16fc1008e69027a0bc44464111831605fc89481110a1e39f473f91670ac718d42e3938a8ab3149c2968a3b0d12156432341638a761f7c98d8f1f0c061a2429381630ab3008c28441118ab2062c0bf912902ea0444b2c91670d8a013cb2c87df0a7618d48d686030ae6535c176887b1d12455498b82f1227104460c5817f225218d4088449785f25b0a088c55900de02840bf8037031644a42b180f302ea125c0888e751ce2453c85b85471496228404084f4822300dc0bf82f922d242f420589f7022251a224bc06f0142158c07980a7107e23cc24b8e3f216e42ec72090bd2a2a535c57a90bf0ae6296485986870bfd158e044914f22d20be4764916b0e2a459a2acc18b02fe44a401b8175069a08042ac84dd0c6a158c00a90bb0a8e014ca3494df027a23c455f82428ac718d407289ab28e60ce419a8e6f0291156628791408a63371c6e488111b2114be1e883cd03ed0e163ef83848a57146c366452581ba28d228cc1b106c1140e07e85c30af64b6c46a88db259e216c97794a289f30694185897e89ef52144e744e58a7a02f2270c03b0fbe56d437582ed26c9134e2c1950685830a641a982c088b71df4269934112a2116a269c2b92bd6133a256c4bf05de0d62252c62f0276523c4a444978a8e292a249c57b09da17b4483890b111223643589135152511fe4ee88b528ae17ba237c6d90b7911b62e9816c811718cc04544698ae6581a22cc2f9279224c449d92d1108e4b940009548887b0bcc90c412b860e04aa21dc2f3082f0aecacc44158c4228b2209d57d04cd104678892308817151c28794dc87df15b430685d887c710141f0c2a305d50f66502855e87af188c1eac5452add0efe28780531e1a2134a7743ad976207ca1d0c035155253421cfc06d0d2214221cec5dd1d1d0e261958931127624e411d88e7115a23e44ba8359101a55821b6c64929d10af6074836c856f5074a33855d28d20adc15e88f125a2030c24d812511450db69818baf15390d9617f89b68667201431541ff83fe51ba198c4e52b7a127c0b74303895a54ea168c5d10c2909ee1f0825507dd049e3b7812684df059420f412d845a0f84a97826f04f604b2166c12d00bd0b0e2348a14857f0b8c34086f085631514b1d42a781be251a14ec2e72b0d0a562b98502852306c4aab4285803605b211fc5470a8a40ea100c15b01823bd20b5c649047d056e0ad816a83eb0c3c8f941dd8d66152444a415b9dfa3bb403880751c3203043a987470d8a3bb403888cf0cf603ac270839b1d863bc432783a516a5030677680c102ab293c03893f31ea103067768efd009e07d40ad80c105fe3b0a060ceed03ea030477e815b052201c402780a7108a250c07280690a9e51cca468509064a3c54100867d0a8a1c02060ceed018205541b28f0882ab3bb406081f51dfa0a740aa81dd02fe066474141dd809e0f5c1ea83cb07b205fc734945d05fe20b4aa88845002e192449c88d327923a420aaceed03ea0a7414880a5108a20f44a181dd02aa0a54050804f050a) (q (ReplayFast.packedGroup 6 0x2e9a3c1d4410bf91de631491228edf1f6496643c5878a4d82084c7df062e32740d8802d02111d9631492148ec30bf433cc7c50c4a565447989dd104e19e23afc1c1281900460088b4c8da71f14025853928da13fc2b986490da611521f8c4f9034a03dc54e42c187e22554160475d85fa59ba3adc7c513951d5625e96788ea7006ca054751897a3a5222bc2ef074a1f0c22b4747832a05f47da47458d6e1cfe04c94108e731adc45a47359e8a02a20a9caeb02a62b52399c6231bb91cbeb1c85fc8e5b250c54086148e3f1afc49982b08e2f457c8e446758626550a081c1030ce91c5647982b123751c4675f95148e1b0edc9d4958f0b0e16fa385c57b0bd91c2608f800b25c90e26b3882f707111bc615887c30c46560a36cc90b10b2000a365c7a70c4d1b26327964a8d8f0c2ca7e4259806623cc47888f5114220e427a84f300ee096408546918af65252346c7bf0c4626fc2af42b780a6151c01982b68d0b14e402593b1258e1ec49d1467b88f20c621ccc0e101a10e5e1cb8399103119de214842517810f863bd83e08cbf1ddc50446518b86255a315c0dd02b11876ab78515297918462b9896a8bf7499404490fa8243201c4058ba882371acc30e40038242000c08d45f9a7e647822f3d41b084517265b08ae7086a2d5a1cec095073a53222cac59502f226222cac8ff225110f617e843c8a331acc1c486ce841b1e2c1064061806a0182281c3d307be138a275c3831171133e3ea8318899706945e344c9a7fe4c248ec44b7924a41fa24bc08921fd118690e832b21d90f162e48460807b00f41e244958a5a514a22fc30108bd123e18b851885830fc416041378f0e04da246c0cb1fd5111e2238d5c891712d47194401806e100223cc65f267511de3388a28852f18bc14b446780da569a1cfc54d073d0cde393833688cb01a486444639e1643920a6c5c9029911863a78594878b0bec1e2445f806e5b7a22dc0372aa51126291904284d3063c1344441806258a2211c54519c901560fd8054880b14ec8c64401860229221ffc03313cd0fd60ca8f0687d3022407b43e39fea143c92343e187fe0ed21e3c477024d0ef64cb923c877741d4a0a9228810b125c04243b18ee616321d3c75d0c765464328439587f6577a1b3c4b114d90d8e875861124350d563b0863b0ca223ac3424303a5f6089c06c42c9879e4c1a127c405049d0b16312862a84cb0044132400d801a044c13242c38c92592a141c1492c8909f696989b684f7060401f850284eb09d4141802a84df018c283423b9de610ac2218c3684730754a4441cf8c463b8a096c1cf26ed03be096818d01dd088eb0e85f0843b005c00d85970ae2149c283420d8f0a16d2101d23505ea489a0ffd46d258e15cc324899d0be1000617c827d065600049124165904e277431187bf15322aba0a2cf8b05923f8a097c23b2cd904b66ec80ef0336416a077c0ef0316063c84740ef9bb2415a066c36707c502c66d68d8907ea02c46b7812d12b24d5406680ef1a1e04bc21481451b5e11242188c451af60eccb15958f0e82330c12a82c1277e351a0a2c40108520fd452e83f92bba31146618255085e1a32097c0ef1a1e02c46b78dad1b12369440a812f08f248d2097c0ef1a1e36b40588d6f025a254c4768d891b4a20546d7875b246a117c23b8d7b188a179c3e540ef819a36b40588d6f025a2574415895311da254424a8d891b4a20541fa80ef025e36bc91a8145188a11846bd848d2639051610685e707761cb41aa86cb198657146d3412f81de10041cd8a5d188a08340ff84cb07763254247848d06aa351c6bd8cc316f60c0c23182231d5503be22384451b5e297462240cd9b5a04b44ae882b1b12369440a83f5025e330c0b280cd1a1e0d5416192c5192903360b2812f198636946c48bcb041e36b40588d6f025a2574415895b150625649aa881507ea03bc25b82391a8e36a40a28125192a080c6bd84311b5e1b9c066420388ce09bc6d78449188905161fa81451e32116a077c4cf244e123c6a3836316f5033621483f5069a12dc11c8d4716f6119c6bd8395085e3114057832304aa033422d8144819b0f1c09282c5192a01bc066821f01dd05960978cc31b4a36245e5820f1b5a02c46b7812d12ba20ac40a83f509960eec24683551af6343c22f9234825f36946c48bcb041e36b40588d6f025a2574415839b102a0fd41ff812f04f2343c0b284cb0406123c64a8d470f9a16f20b2c429088e37f46d7412f816235bc1ff8da51b122f2c1078dad025a2574415895b150620541fa812f08520ec43bd85be825f132c1dd83bd091e0d340a28d4700de0f82096cd891b4a2054af340b19b5a36946c4881527d636b46c48da507d22f2c0968761102a0fd44a9895d268e20ac1d38165188a08340ff83bb09963254245848f1a8e2dec097834d04aa0e8c111952f019a437466181ef0bf209746d48da71a1e1b9418e834701621c24559416592ba20ac6d683e9179604b440a83f5043a1a4496283bb099224846a38c9503f6122c6bd812f02c908766d683f50ec204b44a99347074e09544ae882b07d22f2c1d18815069a08740fd8b7b04f6330c2fc825d1b52369c68786e5015e0c7210ed46f09963254245848f091a08740978d471af605960b281ef019a2dea1f4c12d0ec220541fa93eb041e254c4ad895d268e) (ReplayFast.packedGroup 6 0x4ed484f49d5a4e6188c93649d1962e2cbc1a78b40939f58d48d2438b89ba0e2a4e5d39727fa0f9a4e3d147249a09ec91d478f846603e2222cb6b16c210c45d2442f96d61e3c5d24029803600a2216c42d085e111421c8b5a885f2c842178b22885b2b5c568842d15b1202e4058b6a938b10fc5ab480b9746202c5d34811974a2e8c4088b6a92f7189c4e2483b9aee35a421b8d948f8f30ec619842b184908ee11d8c21184e10c46114121975a04845b78b6c8483090499582488e4b287c6698cce8407080c84045318a62363c6e288071b191c5e3c587c68c4f189c219950e8c4f2d2421f8b5a814725ec051843108862d22243cdc31b7e202c6c544478b32187a098c4870262111c6b584331af1121e25a8d61026111365a88b2b089a10cc5ca891f16b912167608dfd0dd90a8e1c98716819b033404d86b90a9a0a8c391868b0c4e1dc4aae4427855a109c19bc2ad079a127c9978488855b121c24283fd265d0a8e066854d0d161c8c35c877129aa1c9404d853f26fe0cdc151806905590cde04d853f26fe174c19b4725869a08044cb46ad85de48a21f7c7b708410da6312881c86bf05048e242ad813614fc9bf854d0d724d0c39182ac866f026c29f937f0a9a1ae4391868b1d390ab634582a3055a1c6a151c54d0d16189c28687b107dd09f63128fd0819b09f48ee896d0e46153435c868b0ee24d0c19b80cd04fa389439240cd92da033415187230a9a1ae4345877126860cde1cf834285470d3410087230a9a1ae4345877129aa234ca67939725820cdc51f40cd84fa48ac391854d0d721a2c3b894d526864fc44b680cd01e60da415182b3057637dc1af42a385f60a8a1b4c98f24d90a8e18c871b05462c0a066c27d24560bec391854d0d721a2c3b8862729aa4d0c9f8834d0402261c066835f91a61ab43cc9396819b0b941b4835f019a20ec4e2cb1f164210ac59149bf80d251cc99380f8909b01a453d46e58dca554213ec27d0a9a1ae4391868b11a6189c3b8801f2ab920de0df829684fb4fc413e8fd904fa20dc4b690df26863b7c19291f701aa143c96888f129bd20de13e883712da40b442689ab8a1e266e20592da909b3b7c834483784fa0eb476f83bf931e47e213ed3f1077e09f44c7901684fb21341df86c5009e20dc13e872526863b7c19292631f020352392c54d0b061c944cd427da6860c9413e4837877e26ac42683bf0a1e20dc4b690f92cee4cb24d5c96d1dbe442241bd45b22290efe1df896d109a4fc44d588370a8e4d0c19289bf2b5220f49689677018926fe4c78ffa906f263c7d443bf909a25b44d593431dbe0c944df850f106e09f606a83bf04f926fe4e1957701a920de4c789bf106e43ea4e1c98f221526fe87d96770ccd26b64c791b49337266c9a1484d92da26ac4df89ad00a63b7c9a18325133a53bc287884d1072263c3339088937f4fc44c78f94935b263c81b49ab8a9a1ae439294d50d8a013c4cd8a78932f234c0358996933b263c84b499b8d16234c19d94cf132f4e5c960879913e10eb6287930481a70eb4069499190fe21f443692d1298126260c68c228be715ec2f9937a930b010c265490d952624343854983833a37724b8ca2506b125be17882528e9f1f7c2dc41078e9e041a1c5c38b1ced25a64ab8c248e430c9439049638a3e149c9c786ea91ab235446542658af60e94132811e92a742dc87c827b2431232e29d81a30b9a254c37544579196115a4b0c3b3134d17ceb0f85f292bb1dcc89587ad2d91256e3cb85ba92af14ec1db877b0fb218124aac3172b69254e3ec87d315924e3a0b5c53b0dd605ac2fe48379ef220da4a8ca0b287644a24a6c1ab26f925063e680f72b8d24de0c995b3108a210c4558883098a0d64975821691a307840f282a1147a0b74468471b9d661c6a49ac09f27ba14ca499d22b0ea2470c8d0492da90a1f92494c2ef23b92496180922c910300dc0cc888092473ecc0c3949892430b6c76249039fe206747f544fd8b0213f247fc635103d23f64c6883f11db23cc70048eb85ea48a246bc53b2c9d23561898cee919f1fd439048c38e7e40a245fc5c32d2522f638f9226916f068420d816e915f18cc7aa84fe914b19ac50348a38036544244fc6bd2801227635d967c913712d44b04897830a48ba44ac5c30fcd1ce62ba8738912703f40c0811e91230c34a54488d85624972444c83f11e60ac47fc48878326179c92048818e663fe2207c753081d21e61d28197000521de2bd90a48bd71eec4ee85ea90d7580c9114847ac0a0442419c0370bc520be31482528c2f4974308c2f1007216f63118252826f185c2de8797026d0596311855f11e6181c0b286490c2120ae89595fe90471924a21481985f220ba40ac57329b50a1651a87cd04520a123adc75b2231203e075819f1e5d1fee0cf80eb15391fce31a82488aa318d42c844f7835a14f404d8f670aa213dc47743db87b643f23f1c0dd2a011f8612c855c8fa3060457347cf81ba4c2a246c48d1f451f360d58bc68f97039c3e4d30302b20c6a315c0dd0c5658523dec19f26b913ae68484eb19f91e9e4a0928e8f4b200486f47a189ce1d445b3479b8aa61e6a3adc08925150a56295829508a914ae3e2852b0eb51e7631490aa8f3718bc2e389af0a761e4e29983c58a761dbc1e24791813242d23a8c751244e130490c478f900e)))) (q (q (ReplayFast.packedGroup 6 0x49ec90992af2242188c2a3855f11ea4ebc41c90210a1e3cc21a5c229294d092e0d6853f0fbe0c5c4aa8e6b0dda1af43018285084d03fe83d82370d8a013c013834b019a495c91090f10a8a033419591e105e256a42f48845115612b41ac922f10261f7c1a38d58807b2874a784005874a065c32a884110b220f496792d1108a223c02080fd022e047c07f84f1000a00f41259332876300e44b7436f89c215cc861434b8d8a013c0138237019a0b3c2a291e1069643ec81b91170c4617a21a5d22120f6184492642cfa4f6484c85492af0c22448214fd26921364434946861123f908de922823726fa067c9f0894d286e48ec9178ff30a1e271a13cd021255e45fc287827a846f41ec922923b222a293c7f9422f8f861c8a115c623130502ce9b09338814755a413c956f2471009e0518027013614fc98593812abe0c5405981ad045a0dbc11583b10cd647cca4287e50eda16fa115d2bf0cae1ea47d842039afa10cc6b841f983f2300c674843519e907e60fc844b0872357a0fccc33086630920b7cd51069e3332013c027025b011417089e6804f19ac051812d0fb21f7c3e981f9019a03cc0138203045e1cc42818b2f0dbe19ec0b78635045505be3ec87d30eae28ec335816f0f1a165c451422f8fbe48d4913866b068e28d416f8dfd078e1b7c33d94fb0fbe32fc48f83df119508ae35387892d9505be3ec87d30f0a1a743318a3b0eae1e342cb85710042142a013c66b014604b43ef81f9045605bc28186df0fb21f7c3e980270c6a19ec3ab878d264a165c2848a5a82df08ac33580a3025a1f7c0fc80cd068e03cc34082550d8a202c093816f019a028c34081f901e6202c3c286df0cd604b43ef92190cf6235465f94fa845719ac051812d0fbe1f4c29d81f901e6033434091f30dde1aec11587310a0626e4510828b0d3a15b2115c80b0f0a049c31a878d288e48bc65f897a82df28d45cc8ba716820fe434e8b57173e1dac14f412d814608ac189866b03f2033499a834701e610740798681025a202440582370e6211742e4922e825b03cc1b783470d021db409387e50b1a1eb43d5812d0812138c25182cf02de05cc0ba8237045e1d0c159834b085e1114952442f84f2249c28789d886972b2c5be811316a10b3e1a381bb0fee2b4c5718add059e2b6a096c785107604b47ee8293146a0d2a115d33504550b3e2788362845707e4066834701e6107433591f3289207e407980cd01461a04217880b10121cc422e823704560a2ca40816f05be0b3c2d584d50fee2b9a2d5c7171395142611785b6885f19ac8f9842f024e0a2ca40869d0a1110be33580a30eda1e148f981f9019a0d1c07987d5085e1a7433187570adb165c282442f93a2281c4ea8a2917210d2e4bb9218859706840b741f981460c2416d8afd019a1cc41c3834b1bfa028c184866b15fa1cc416d8387140e2184a24847b059650ac283842f0b3a07e2233c62308ce133688e85150e65119e017803b1ffa29c43789008885f28a428385ab04850f1e59789c516d507b628a89fd03da237a1dcc1111bb909e631192888147114421792270cea48d433583c70a761bac35d86bd0a5a550c0668347062a289451580f308ce28d413c80a30772467a217c0cd0cd60f1c29d86eb05c61aec35e852d2a86114418a8a250cea28ac21784678a061e343024443974a2e9c4018805174616b45c8442f81e610ba1e3d33508860f1a222c4611681110eaa180cd08a20d1c18a866b144a28ac0798443083b489c925841d16820cac87b444381e622ec1a38b99174a2d045d38363100620145d18b910b5a2e042788b76878f033433584512a860c541a38a250cea28ac1e380f30dd6110c3358a250cea1144aa18811088a2e442b689d504f228d2222c7850a5a16b42d38a290f2e0084a2a43c78a46550c0668451068e0c543358a250cea119c23c8a2b01e60f1c221d235244e28d413c8442883b42c495a9299075a409a1e3c0f3068e0f1c940841d10221334051922e883b28d42229218878f03cc40887850f32272c20e85b10b5a09241e3856c883b03cc40887970f0a148420e87570b2e3d7a20ec0f30a4614843dc841d107528d658b8b6b06a62d02515c04505c2522ca1546058bfa08dc30243ef87de32f404f85328887110c5d2456d8ada2e42514c5a70a0d289628f8e8a8adb15b44ea444396d6110c5ab4a218c6a20265c88ba310122e9a1b4c5db06d1287e2938e9c924702844914285833e0a122cac0a10b29197e3c5865e8743143c1d0489d831637623b7c53b0edd198e331889c942f14ec99145a9812e16a2270c53b09c111963198464851b1b1414644a58f66129250ac5452825077604b81dc8503174414048a3914615c2504c1bd01de2b9a4bbc12729f520ee3fb81bb15cd1d0e09388a28e47067488e45bb8e861d343f244a792ee129c38c456da45e12fc2b68d9512ee20146cb456d897e20ea2b4c7870f621d5c2b685690b751c6eaaf86368d9702c43658d8f1b0d1b2e6d28da31006368235cc6370f2a2dca066c0cd131e1c8c2a686b90d161b2a066c7230d72033433584510a9a1a2c4b6871b059e4e12502c233047a180a4f3c06315491e564f389db0f2a46f2143d10b236a07048b3407f80fe36fa13bc3a904ee0a1c5b449ff8b06272a4f3c2a3254d276e314915f238927663118927222e) (q (ReplayFast.packedGroup 6 0x85c0df81411f7a07048488fa884574f841fc80df1ada005c16941ed861e1f7c39d88752a6606c415683371d3d05ae0b08629010e080c9f0834d04023d0c8038273028248bc260818d043621fc03d830323f20ffc1d291670b9a069c4b44161810e080c18793e10a760d341008027019a47348da8eb91fa2151427680350a1e093c868809700a650740c2855d29b6096415986490ae6462c7569449269a26e2068c54927a1021e9228203010e05ac068922f031a05820c2c0352cbd05860b580cd0406021c01380d1245e061431484c103da48bc2e690a900760644052884311063c7410d81bf027a050481080cb00c64e6490982fb074a0584173840e830b425c9498191045503461a682010fbe0c3439d887511ae03442ad86bd0d76197c2be416b810e080c1a68201004e033482e91cd236a3ae4068922f032e151401d8eb90b9a027ca488ddd107e188447995151d9a143c7e882e725e607448c5865b06e20bec29487d302d503461a68201061a0dba043c203069a080401380cd030a021c91780d124ae07b40c8817b209507b60a6907a82f318a40e086e90845053601d85e681a313043149097252644bc2f38423005e23ec803888501960a1c78e4087840614ec1a68201004e1f7c186873b10ea03440ba8385029a1ddc9b080871c6103460668203004e0d34100818502f203442a2862903da41ea068c8750c9242a47bb93630a1e03448104179a12e4a4c8b38179045700dc2f34185869a41748e691b51d7244a42a2822b0c420d7c9178185292220fc47995150a1e3f4406592f321a2462c002c2fb00090d7e29d87df061a1cec7358782845700ec0f688971bb9080e01380cd0f2a18dc1e393e107a6080c943929b201e08ac0c7857b028231640d2922f09821f0c484422ba7c2403c1e1917102fa1c2c9e092fe84070c3c9f0822b0806102491784c11b160f745e782031b821f0c1af9016840734843988203093e1eb49bc882888134f840d2955718b2037c0c79017222e0d7c0304403aad24a24803818f0282157c62c88fb034a22146f3922e87f345fc8108f59224108ae18793e10a7e100c2038a9f0456063c1fc422ba2ee405c7ac822b222d0fe62a284ed07f221745384407a55e21748104403aad24a4c9449167025202642e18aa307f311fc479842287a7009c31b8795237a46d47e8850f1b3d0f1e0f292448733064ca5892f10be5079683d8147019a495c2a281e50076179c0c9924c83cb425c70e9288828f009c8cc40cf834e173429d81470176009407b8a6903ca033c842438f8fbe0f04139878507a60f7c3c384e91b250dbe29d87df11ae06a4ada86ed029a1ddc9b0430388a20b6c57e942b080637f2127c0df017601a4181416f849e05bc1b5c36b0942283a1aec1a7031a30ea171c2e30ff21ec429943398a7600eca78949105da05d43768e6b2b950c0e0d382d38a9e0b264b280d30272547a13cc29103620c5c0a380f684e7026c29d89550fbe06c418b8529029a196c376424b819a41fa11bc4e70ea2362a115c0df172107b6186803b0abe37744798175114221d4ae4838483a31aa435786890f2e1cdc3ab87d3144903463ef830d0e7621d42ad86bd06e2165c13740a9819a48fa051c18b1bb9009e92280a30a76009c06680a914de034446f909703a218d440a944681a3009c05180a9019a391c25588ff245e068c29d819718e218d4add8c590fa620349e58c3a8153009c06680a901a207b491784bf20f603741a68b6b05923db20f6c027014602a4068922f03da42248aa80dd035a1f420f6c0a3015250dc83d40d18a4a41ea054c027019a02a491780d1097e0bd491d94f1108a22ac1ae835905660c940f6854510be3fcc070839916d6101c04841eda2fe0614034854f06064af461d40d1a45e48ec92b80d11fe6032c91040d18a1e54544799147107e061453f40a98146009c06687df035e48ec92b854501523fcc07080d108863ba2054c03b0fbe143c1b794948147491401380a314de02a483d41d183a229bc28789c11f2902a692680cd0c460f5492b40a3a48a009c06680a303da493491780a9046e0d34b47922f144608ac8254237897e42a4957917f01ba4c2c31187c30312170c90984570bdd08ae2e186f083db49340668027014648bc054923b03da15143119147013206242e1907b0a7e4884187849283db49ec0658278815348bc0508a23045612fc17a80a9108a20fc45588f306b20c9411b803b03da1bfcab0850f124e0384a394237aad258ec944422ba45e08dc92b924d0a8a00ec11542378142288c91792652512032c3e184668147009c292907b019a028c0ed82370c46493211bc54500760ee20f6d2af0c4607b4b1d41db819a495a081c0e516960c3446340d181c21ffcaeb81db01a103fe01a850f0d210196072889106720cd418684dd071e02748ae824d05a601948f9855b04e61f540814027804e4912020c65525ea12b201ec2f50079009e11b80cd0d8a013c01380ff078e2904125922f0082488425f83f9221643847d482ef0a1e0aec1ae89b32a290fe61fc8a771fe50fe68fc900705de105a020d29324f6484c89090210082143caf043c7a1e20fe406682370d8a013c01380ff078e0cac91d840901ce10761a38b4088131514204963b2a2a143c80b440991e24b448b78ff287f308dc91043c7a526) (ReplayFast.packedGroup 6 0x8a49f882ad04c24fcc0ae92af05520cac2a3803b29e2094c422883d1156250c9688f652416068c1ac95b125ca0ad425d880d00ae0f22156c2ad29690b3e31190aa855b04b411492f704c2188c2bd861c84c303349f98260845308a400040a785f2043c05342418e56000211ac32b20fd08a69f8872a821f2114203883c8003043c96f800083474be40af920a821f000422b93f3004d039e25f82f5299a0d62071c0fd089500060008a3108ae068c000810f27e6038c88f93f30432151c07383848433188c95641a3a48e043e000810f029e011c2ea416591c60e52087c0010f960004518800101c6115c0b2810f27e6275484481a323d643642a3956e83470bfc01c825321f5059690e810f821e115c00080e31462068c10c902d20da151c14681648433068c0008a3101c6043c22b82f327e607940b2909e83cb151c81b41a3800228c4087845703ca4fcc90582f903450796518803902fe074e9f9924c8347068c54b8573108a208c4b5410f86ba0d7c0008a3124860d740f2845706ba000451887bf03a6053c277806f0a262394434821908fe08d40878241045108d611a8d84845307ec62c8bb7187608a426195c317b1086622b835d000228c43df81d3029e01bc23f8219063a300c120c19920ed086623e8475043e2f246448d010986521a0e9c32303a500069d78000807b0d8c20e400180020864000803d044f4fcc932403d800200f4048d3f3211100f600093f305d500060968001007a4fcc948403d800200f49f990a6807b000438792f708ae4fcc9f8911f27e6151c01e80910bd24842048c6210c464ab490892b7035e0bc4ad4832b108a20f445592d1012100f691884bf007a0cac95b409192e239ca000c00101224fcc84b4091a5ee000404893f305aa442a048c0bf27e64fc4169400180024bdc0a7806327e2269c9f982ad27e641bc716829b2151000622b92f705f253c442088d9108a24e43878091029e018c9f993f1134e0004167860b2425074e3f58d328123053c04885dd20cd024611381d3029e115c25f87c100c602444d3832307f234cc68094e72bca22e40fc422788ae1fac0e987c1063d074e9f9922e834706643df8a9708b6210c28d92a08123053c31a860d1332068c04880e12865024631a814f0346074c1208a270121074e2e681a32ae6100c0e982271a02538416e8322821f11ac23987311792300c0878ce888d72f4c6998c6f021e11ac6ba447f863a34ca233c32b24a1117685f827b220d115e9f992588897170c545857b0be2047c21b85c301fa32c454585f10232047c26883ed1182218ca4343e789b613541f344458a8e4e42221c6b3190d11062a3900c83af39340eb4439a52a098601d92bb242a4ac489195a9086a06642bd937b107a210413092d110b21c2221ad61b22450f263828703079218fc9a58682842b349c031821488671e24285442f8a1e292a207c55500d21a2c523850d0e3212c4a8e440995464cfa203c8ab12864b44101440585e60be48344271806a09c2201c14f0c6a068ca5393fb104a22c43a943f98646419c59743d38d6613221e5d65327fd0f1e1d18440874345bca12956082df13b40b7916e818f212c06342dd85ba279a1c7d56f24190e1683e956f249d0dc615d9554842b0dc490485a5042a27a2165c1d308320b2a115c53904550dc6afe851f008e324c280436f831a2eca1b5c7bb2b750d7e18e8d0886bb0bcc17c906a867307044f543378b4a25aa198c68b13e21a9c159864907410bae9f8927b136a04b48f6400185d6000487042eb936a0b4e88580012525039e29c80e704550afe2c084770d16153455a839f0b06168c4f882eb079627bc0468a1e80030004159832b05f2116432486a90cfa4da449f8945107e214c4f242ada12e022481b429b85e6193c28c428786564da212cc04312bd093e07c933c845727a490495fc842f47e42878fe084070be4359832b0a92116400092e512ea39ccad887010536559402b849d23e1079618e8b2e82df214c0ee41478d761af441540c1869a030433487db0f121e1435340db8ab257fc2a78c96810f49140b08087004e051c0b7838f245e139c3a8835d004e0584043816f028e18a40ed838f0ea2139c91781e516d6558447d8885228e05ec0bc875521e2036c0a08ff283cb021c910416f828e18a40b0853f010e009c0668637046e0c5c69081e5130a2f8c0d280bb18b2080c262816f1b15080e0c7927283cb080c314853f046e0c5c15f8dc3153e15140f284c51722362c21188f315460dac6a886f9249a1cfc8a341e5a2aa4994939818303c9080e314853f25264abc11b8317080e4c044c29121058a45fa0f2c5c3092505869228147019a495c0b0922f247641ec0b5c19102990586066814724ae07943ef923b084623cc41f88a1067241ea043c027069a0804101853b010e0c3c0b08f53237a09cc91784c1031a05ac2e681a7104202ec0128a6912ae480c06f852f074a0cc4611416ba37a48bc0c693e1201e050406692a522e205ac10891bd037e0704848911082d721fc43e807b25a20ffc0689203054e44420b0c08704060c3c29d834d0402009c066816102d6085c2e681a7104202ec0128a6901be054429784a9080a07dc99783e504e648bc19884c1187634042258d68842f18a49f081ed245e13040c6822b0c52108c47d88850436))) (q (ReplayFast.packedGroup 6 0x70e10081c30426012c12b828f2301095e066898f22f9084e02580fb051e496a0ebd0d3019a43520e1c1c32296263c8a341c38402070c07d919c838708040a0818f0c4a00c429c89c903ae1f1412b854700a651b42b984551212084c483890b122212e421f83a525a220e442c88850da6070ca7780730d620a646718edd0569095e86b83a51d26084e0c786d908a9075e27c8539258e51b43bb8581245e152c671858313da48ca094c9dd104e0a5207dc98f0511009e0138fec8053034ca8f402784ae009c01480fb03ae04a48a0821302ea06249be92308253075c075821302ea3cbc094421381f6450491485c30de249020ebc2a92ae903ee0cf937d01f648f44078129a3b648a417e82d281f755d400d9621247500a612b8027005203ec094919281a7153c034859d0b32034a0e2c30f0a7e06dc05d41298c4a037c09481c512ca06fc0eb41c58c4a25940a081bf0426220c47b82b122d903ee8c9802704ae00a48758bbd228100a601480fb01be48f46b680170ffa48ea07dd19301f6071402982ad00521514aca88f111ea23ec9688839110a29d4a7781bf064a1894160830f05d605d40a0826704360acc25a8729070d0bae187802508da48ea160d2312a36050410d84c1252d07161569101038a0ac488741c58282065431288fb110a086c260910e81f7464c01485452b2a23c496880fb02ea43ac02981c529de0cb416042ad805248f426582a9802e252491d40fba47a4e048ed40298052037c07d80690ffa46d207dc0df0a8a1894aca88fb110a25940df92d68053151437b82ad005203ec154959511e623c441392d10eba29d491782dd837e03562a580d4855346ac17e82a881f7432c3b091008053151487580fb065a0cbc01481750583464c77b86252b2a23cc47888f511f601ec9688839110a070c15ac053006205049b380730582086a014c5452326476c3129595060e208416d88f311f6148403d8885005103ee02980fa855b15140d290eb23265654478923b25a2252453a80211eb903ee2a294ef10a24b444a188f126d2565433e958d236900a60c792d7037e05b407d83c700510a262a685830e4e1a2c2a688d3132e008419d84a70ee21c64296953084ef263c91f41718ba60084011806d140e11b40b88289095209da117c0cd2479075e4fc92d681ab25242cc85d30042187c032c4ab02e5009e83a8fed004e03540328bfb05d626da013c02f01aa01942ed81b5055a0ad4066910d24fe151c029819d0caa4e4441e81bf25a2009c0eb93d1252645ac2a5859919ce174c9d340278e52033401792990c4608bc01385c10c66219215ac2ad247e0ad416ac98f25210ad664f945d107e23cc346898f25290ab68fe80cd23f6327c15641d7935a46e206acfed00ca00bc0eb82b5110e0b548ed91930e520c342a284dd21d6014c1758a7f02ea0b7447888f525a220e406a80c3064a06fc1c382b304ce04f412192410c66009a175c83f11e60b76158924085ab48f48ed82ff05a71c7c92042b583ae0194054802f077a43ac2de9240855b26dc41f88f323f61a348ff41d780ca08040da81d7005e221c0da41d783ae1ca4081919285531c7c8dd41d78a8a0ef48c9923d136e03947ba86b3107a25948a081bf03ad06d64b6923e810b15146ee4065a0ea01941008085036a525c41f88f30562402a0dac1b5033229fc41f88f3247a00bcab09567289506d63948302810b0b6c042923e80cb41d403288fd036a43ac0f3d497107e20d20dac1b5247e0cf41548a4703ce401a154d4971086220c3128f2525ad06d62ed81fb06fe189418281b5292e2104421885925de0aa419e8f25292e210c441865125ae3eda154c037201245ac0a080fd1d36280408b87bb1dad01960329074853f0b6c042c72708c501961008065010a095c2a291931fda48f48a08bf50d66170c3f38845247606fc4a186331509095e91f898f247502168c981991eea3fb4875802f0a8e1ccc92040658bb60194042825706fe0a7a12bc1a1060a1144394866b05b6095a042c0cd201246e426e94971eea20f488692d101aa0c94394892080cb176c04280a90a8a0a7c0328fed21d600bc0299391247606fc319859910ca25e4290903c853f3f2c53f883f0e29019626e8305013a39340328b4b0a9e0f341d488990dc61b8436b86a307161edc299417d81fa00fc2e1817d121a2a4c4ca8205262509be66e8c0d015e2cea120d671065624ec456953884531b5436886490a36278c28041d7830e2a32099c1330055000602080470002279c096c69b0d42268c28f89e881c3170c0c394bb29250106020891480af151487f4041825a015c0708041148241d2020c001020a075c070805727e20d8c11491db2482010491d96592451038602b80e104822904a5a42418bf209049f990f08483090411493f100ae4fcc03183b105e259fcad4884511560cac1ac84b5107a4b4473981bf0c4214ec14f81af0fbe2bec30182430a4e1694137429f85e256a442288ab06560d6491784bf24b1090612080e181c20224066933c8483015c9f88241249647749248461248a0104b2c922a84c3193c3f741a3874a065c08b40e78656039a02bd3af00ad053e509910280af0b5402b923900ae41d49f8805725ee018c0a793f3134e10e41eb829e80af0ab402b93f3213d015e156805727e6445a02bc12d25ee) (q (ReplayFast.packedGroup 6 0x3f2212dc53904b648c44a4958d258e0144320823a84b715142af88f3104e277412d82951fe9096e7e9875d13923f12109c8bf2251040e1008f8d02060da41ea41ff807228647e341ef8abe23cc41f8a0b1f6506de2ed89032bfe1ca4181825b0ae65502081c1df1fe502f63948ae680e71bc47cd4007812a151499f80071bb900c60138073006204ac01380730062080405e81b700aa040c3d9905d10360f520dbc20102061ecc2ed81b706f2030485387f10c4a472a0dbc20102061ecc2ed81b70c460a8a0dbc20107aa040ca8f85970f66153c726809d0a8a2474853815f8a6e0c3409984fb0ae644b42af934f0de623cc2e085ea820733b433e87b30a9e01a472680e516962d54a3983cf064a040c0af9369127e250c41f88f901ca5584310859102ea29fc167415f81ca25940df8f7522fa225485340bd8a8a176c0af86b300aa1ecc67681ef017a03bc0db9561123a48bc0179566836f23cc478883f036d07be33e8965148e03941929369128623e415891ce836f06fc53f8a8d2a4644a20afc5450bb602f43d980ef02be06dc8af855e836f23cc41f8a7f214d057e676854f1c9a027429b86892bfe051c394912b290a0dd2099c5370ce604ca083c4210f6a0fba05ec069013a176c072960116963dd45aa84df197a1fdc0dd922f15b22b5c1e8842d085610c456a815315d60eac13a8309020e1fa2018c54502be02f40db815907e200c486286252b2a23cc4ee8827258e51b432485731a063ccc860403183de1894a36857325b242f40188141051107be96c90d2836f08040af80bd038606dc2a292c70c924314312959511e62774413852b21d1070e96c90f2836f012c29c87fb04d603ac96582ed016e05d487990b50b86077c0ff87c5245d02f60af804b0a72026c2a2820100a602f40ac83f1036e152c2cc8583242e4ec429687a90f5e1ed4140861f0c4206fca139560836f46645de9146817b51b42b992c70cba192429c84770386014c025809b0bb607bc109854b0b3208ec2c181b72762485c05e85d10f5e0bb420a86148427151410986252b2a23cc91789dd08a908ee36285450dee152c2cc80d50ba6338c0df86c30f5e030c30a92d10c423cfa109d22f23160bf438f91ce83df09ac176871f063d070e029804b0a72026c2a281c304260c2c1f892d908ee4b1c175823b0a9625242cc8583242e01ac9d8852d0f521ebc3da861f125607bc99784a309010bae96c919a84772f148be42138386014c02585390136151437b85db25b211dc963946d246219b41db919b0c4a065492a854b129256342cc86950426160c90b8697036e4ec429687af01aa18540df81e90b5e030c9cb884f081a220cac04213809614e404d8a9d017a0ddc1b9837b1e164ec4a4292170f6a08ea0e1d2cb03be49520afc1c302be084c017854505d6559c50c919085d7070c0af821301e2176c0778a7f107e23cc158835d24b9084e078854505d640ac819835f2072084c33c435fa06640ac0ca85db266a06f4816814115810bae07882eb20e61b142ed87c50fd603bc0de8aea85d7014c07885450dee176c1ae82eb20bd0d763948a088647478499a9254863f077c92c41c382be070c18f902f20a6014c2a2959511e24b4406181bf177a1bdc191433b8f125632191d03f01aa41ea169c2d312910c7e2a2802f14324314029802f0d66151450c8199292e55bc9c888450c4206fc4a18a8523310b0631096be83870b040e142eb858a565482688f1214e4b449d080d48583057c06082c1107e23cc44642c1a87a466a0afc15f0402077c83d415f8402077c2a2815f24b1077e2a589490b3218cc2c1806d0582077c9c489ca85a719c416d8305140d08a698892c68387030483e415981d60562099d3611269030639480c080e701cc0e19684825733b4034809d0a72012c09580df28da02dc155813312c9070e4b6807282071ca40814073804e070c0398229056a41fc169802f0332079c92f42d3a0fe08041699335005e014c7bf854703324e4495b81bf05810b4e100925b05a61ca406084b685a7014c2a389b7107a210c96892ef018606fc169854b0c6625242cc88650b06005c2e788ae85a71ca4aff80c10ae648bc0ce81cf25750b062a58633129216644328017003e095e4bc92848453009c0e1820104520ab4892828f002e1242114c2b5207600bc0cc912703cf188c3df84cc80e7070c10080730452079c15691d1051e005cb3d41e7855a079c02985471c7242b429b8bc5209e42a40a38ce2845308040eb82b520764494a1e884110b2398499a814121c657fc3ed857310f2441a039c1c301e2095c15a807320c200bc2a381990e664752039c1e7006205040c790a91292005c85886250a8e1efc67288f300e6277441382ed045101ce02988f111ea23ec9688839110a53bc039821b064a226a12bc1c30402095c2e182b52076435401781870c4a44743df9126856b0804156c54d0b061c9c345808d0ee2265a12bd0f501f642d2109c301205d070e10081c3009614e404d821324ae3c5c9d886330a96166490b87a90f5e1ed414041c38386080412b8bbd02ae012c29c809b04263af48e6854b0b322524963946d2b1a01ac2c0869514aa485c34985d10f521ebc30f81ef23aa128c6c9425784ae43d2144cf3327824e4a12bc2010427153402587270d16160c4cb86c10ee1) (ReplayFast.packedGroup 6 0x54848e84283826248c2140c09d1c9a036c853425b810614d4726854f013a080419f85592a3e51fc358825b2aa216142cb86490ad652142e285fd02ea188453f8845107e24e44799561282e1b3a12dc7b304021b14089833f2aa21924018907f0d8a01549ba8a2c822733b4344868f0a9e0274726855928fe0cfc29a806916962d5426f82e50d8652142dc86350e1a0a0a041c20104b639342a780692a3e493c14080830b3a044c144c37314ad0a0617280838e52020a12dc20124a201548cb90790f660154140825b16950a0614080e528e60c9414482a3908a0a564a1966126d10a26a2e91de85034624a2e883f11e61e54ab0425b89be03947ba86712a3e4eac44c85a50b4206ec124409f800e027c641825b1d76493a12dc25b04020a04641911b0512437c88d86b3005e0b4c492910314262682144c6b30a8a39642a582ff28ba07e4422883f0c92250c479859912925634ab080170cfa1a2431085010dfa44ac3f682d08503320c029854704b600bc10082810512077c9d591c70ae6062c9c893d5037e03548bc42898d660b4c929845f24590a062a3825b0502483c1b2883f11e6015c8e38ce525690a068ef82758d66014c2a3802f06ca0bfc422883d04a6250c968862125c1096e6419078845314d414795ff003250a4299409f800e080404f8201249a070c83d41f992e626da0e1c33f0882070c0fc9213239a0d9441f88f319ca4aea0fcc1c3105a005c0d995510c920cfc2c285350c6a05cc0fc89b7108a24e42ac872e83f30bfc18091f483875544324833f0d6650640dec2ff23c106de2c2882d2aa218d410e822883671e2c2194173835e18d40b94165a3e6160c4dc41138cd221842c18d9a813f110404f80c1249e14d40898585105a554400d8017043a41f40b281b70c4208340de4173841a15fc52d8dda82cb17340d4962302da054425481f707ca04e436e86410a15044e060924f035e161441695510b7218d40b2409f8882027c918924f0a6a41f423b83210c7226dc41f88f30abe18842c2882d2aa2083400d821d14aa19b42ac83b713be17f43d681730366070c11685bf0d3e345c67481131791070e597897b0d3e17da0b9d60502e603c429795bd12f5027eb0181c3005e110404f807d113a377204fc09f266a06ec3fb87292bfe08cc5738589197e0edc91787c706ee07e204fc537013e4cd4394828f2bfe19a400d8589076e08cc91787e50b761d2435e94850f5a25744b18221043e53ea119c66906ea28942c181468453198433985850a6e0834a2f93da81671f4c05941e78cd257fc1ba8a250b0650a20e1d60320f106f652a85590fae17f20dbc02f077105961068a5b002e376c3ee41298eca462a03ec9db054500c63ce905c800f001c7f4803100f9040e9f4894080fb001c90d4031800e00c44b6807c81df1994841407d8a9e393404e85db040233b4a8f87b300fa273c077853900964b1ca3693b10d2a1a4c2d0948524b201fe171807e81df093c03ec7b32d1e489c03e82b124f501f6479883f292e4222018c007006201f44c790fa80fb1534077804b0a72026c2ed8201020603dc55a946d0b0616842d1898f0d824ec44e78a5f290a1ec403e92268207014c2a680cd01de012c29c809b0402040c09482ed258e51b42c181df0d8219242b98a5f0d0a0c9491394ef22aa49e4311884b03062aaa094c54d009614e404d8201260625fc11981ab243211dc96385830d824ec43368a5f290a0edc3db81308207153407785390136080455a92c70b06165c3368e288063001c077803101ee4c0c176810321fe431c3128129045243f2094c0ef0d8a070a081c00701de00c407b930305da040c094946d0ae6059445e91a9177a45620b2d1a727aa455a094c10301de14e407b930307e211dc18d4031800e00c2081d2d901df00c407780cd020600bc09490fd218e064c0f392268253151c0178a19131e4692081c98f211103be0188027020605940178951107e23cc0778129036e43fc70090c6836f00bc4a8883f11e621144a185db0b2a014c22281bf1432469c8d486b32ac218845424165a06241045de90548207009c0189071005e040c01780270252463c0c982dd2ba504ce0df8444825328648d241039432431a077c28f002e252491040578402077a018c20103be4882013c54700ad001e0188027020604ac0138031000e25b40814007804e00c408180ef0f6604a4099902114e209f42ed837902b2001c0b24133818204ca0accf9700aa3e22099c7b302524084538827d00d202740998ff519da547c99a82ab026a00ac01681b71f1903be10080270062040c07787b302060804810812904fa15140ac816500aa55bc7c441659f2e3f4c0cc803702bf179c81241598a8a04a413e854f1c9a0274a8f859702bd03be7fb812902661ecc077413380aa3f249db8f8881df3fd4094827d0bb606f4077854f1c9a14dca8f8597026613ec2d185a50b42316c5da8c3f02ca3152094d6011fe5040e1008103055a3fda081c1030252056418583f112fe05d41b485450abe23cc4ee946d0ae617b4109c5c31f6504a6081854504024b647f9812903be0da412d82750abe23cc4ee8827042509d62468fc9058a3ed212dc25b1f55084e14a821284b73f4c1628fbe8253040c96c8ff30a8a1fec1b4855f04b623cc7d18fab02523e7a135c19b031e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c444009138829f079c4d4814e83cf079c0fa42518d16153439383310b0615b43cb968d132d08764e3922e83eb053c00390ef131e07d49058201053d07d62a380350a1e033436492ac83cb151c01a850f11b2228447a8ee5085d053e0a7800703ca057c87a41e79356001a0f2c0071356053a0b9c547012e00d428784ed0d6654541be9495030a58c447988f90bbe209c4a1966d2d5a02020a7d24d000e00640a781e502e6026c927853f0e524e0457e866b08a211ec3ba81f5125905ce0b981e721be4464394830f006a143c2ae818511ea20e44a48051269234220f3c1e7231208360a0806083cf05cc02980970a1e13b43f041e582e6079418382db006a143c4a482c3140d079628781e50f4a446a0f2d1df0a1e20047898f6b056d053e0a780eb249e070e9f48d6c829f053c0b9c5470a8a446a0a7c0eb0d8a143c4a480172aea1fac5bc8159029d0066003850f003205cc4b6801482e700644b68019000e05cc4c7801882e741e4100868b0a9a1c9c0f284ed01f615b42c189970ee20b3c35889ed2a2e1e5c4798331118500660b98019000e070c1d6924f0f6613bc394816124a5070e0b98019000e41f439484ef0f6605848404173800e143c00a907f000e143c00a800702be41e20b8c30905b622944a4415f8a8a03fa0acc0350a1e52540308573027a470200cc007003205642b2907e82b3159401a850f0a8a0154a4a857b20b6580484f4019800e159483f80070aca08fc01a850f292a15ec359850f2a2a23e44a196ad11e24b444798827006a592c325864d292a13b47139035012e014c1388061010229d4a77837d07ee1b4424d8125065a1e7c39e40078032001c7f441498b3e1122094c17503621d4410d40b38ac61292003c019243602cc3228006816704a44b680b28253001c19f8007016600647268149013a080409480db24f1052636287b31c9a153c29a809d040233b4a8f85852aa2165c349922705c615ac2e29485051a0c7499e878f1c3d04a68d78ced267a1a3c07c8345095e0732003c0b30032001c3d99272816704a432280b2825302cc0e481290166006443590890402070a094cc830165044e2a688d3156a023434586710d0e4eac03585a10b46169489586ab0526392446740b3800e006490f4083a2a616548d181c12ba5006600c80831fd9006604180070032012c4168ff0803308041568201000e020c7f880b30032044c094809d0a9e3934168412982523eb47cf80370316179c7d74113836e00660948c8302263ea42a7882d002e06cc2c2821d005a006429a856b0b8a05d47fb814902be3f4a0a4c0551f8d044e41680170a6a1614aa8817302263eb47d58fa308023eba094cde11f0a02742a7812905a23e5a094cf990d8a044c0ac40b38402020c0038ff102523fd433495ff051e1ca4269858b002e00740f381b3016504a61008083000e3fc40a48f8d0a8e04a47ea898d107e23cc67290268253320c19f81710c421614aa8820d0c9204a42ac82ff04a2277a0b8c0370a8e3774129818b05fe3f120a4c2011f1a05a419f85350d6637c47ec80370ab20bfca2e81491342094c42081111f661eec310885901fa17f43018573035e047c1d28fea82d3320c810414980720bfc12989a10c420daa095cf8502b23e62041c0830256001c15a9239050205a44dd412b82e2020c1008007025648e4014c0df295a153c389802901be153ca39833500d22ec47268b4b035a137c0a487f282e3020c003820102e10746394808682e305c491c81d10503129491d41d1855226ea0b8c171009620b496c924e82e3012c0b8882d21dd05c6025882d02e2494402992c7009620b429c924d0cba08ea0b8c171009620b40e8823122890746025882d232d05c6025882d03be4932041c171010608040e880cd05aa153406687270d1615b42c189970ee21ac44f6879713e21a9c16d8649077a50620e8c2b5010505c604182b51339020e0038201010607440b842758a76153c13a41d1a47e153c03492391c9a027414081658e52547c2cb859d0cb605940e882e505110a0683a9239050248f402a9192850348fcb0082810e520b72140c0e528e60c945a583cf00d22d542a78e4d050206bc2a84281877626dc151923c84eb02742e3889f0a6618bc2cc849482e3020c003820120ea0a040b88191a51a44348dc81910316574a0c8c1bf052e4a4a0b8d0eb032241d401781710e520c348c982750fbe1cec2ad8e6b24760c0631789af078909d6947837f0bcd05c691c827524763be48ed894902760b6c1828017003e06a40b84275a47a09d491d42eb8c5e562a0c8d0eb20ea03c41758729032249f4795853b132648bc2e3854b0f25064618091930322574c0df829724750c0601791b30322179c94742eb805e0bac86591010322179c88742eb85d648a41818301236e0644ae9883725210c0e4db8845107a24e496880530a8a030c0df82972522016494a42eb805e49f494583010d661e9c4d042818402001c041828085bb05849204281a47248ec12dc33b0ac5027e4a486330b3256340368a070d2a19bc23785b48107027c00382010106096c14042d38a8a4ada168c82d2aa2161410e867323dd0a0629a8e4d0a9e02742ac80db022633b4a8f947f0d121ecc140802f0d8652143d783eb2aa216140ba86950d2617f453f86211086220c92e848b010a) (q (ReplayFast.packedGroup 6 0x4b44873805303ce09c40308a7528ce0a641fb849b2651009e0148087094a001c00c802b244e021c4c780890a1e009c041818510be0e340448ea31d4a02048634087931e00a431885c70032001c0158089006a143c01394950aba15cc4798f67107e020ca4881750c0221941b382ea81070224846908b03ce40c2015c02902a600ac00c80070106021c07b850f006a0334b5394950ae60614324848f0f424692043c50f006a0334b5384ef244e021ca4a8573030a19242479219013614ec10081ad2702552c05687d30fb21b9c1db950109ca009400e81290cee4b9c06941298696511a069c23d0a06296c50b40ad835a05ca015c0070a1e00d400c80cd01065a9c2779227010e52542b9802902a60614324848f039a139c90c809b0a76153ca8f81292702552c2e285330b9a04d401587d90dce0edc33b402ba70201a404d8ded19da034c15580ad005504a6014853b010603340a9809b0a9e0b8c00c800709de489c043951f1c9a143c01a96a7292a15cc0c28649091e0734273855d11f622141008ced0b2e1a6434487370fb21b2c31091a5028204a20e6c1ad01ba540437381738c6a18020a9c019019a020c93d8019019a020cb538029000e00d42879515292a061447990890ae6192441f94f129225424176817506c24862041c0290032001c04184a5019a00d42878f67137a15cc0139494810703340148019000e143c0418153211a46a491386290162009c87f81fd2a2d054e0418019000e00d42878153231e05cc9138629028250e20b9d0310267062c0994153816200a2099c14d244d020e01485c70a76033400c80070a1e18c4b2c9219010642340cb96330ae617f43e982eb12960a5a041c019000e020c2a2815921cd020e00c802900ab07342a980cd235e12bc1a282af2ce900a60148019000e04cc044805524ea43e40f3815324e5015628784ef00aa273c0b281e480ab0224287808303e605cc4c7805483e709a48d341338032487c0148019000e04cc4e7850f019a5a9c0f2d4b92a2d04ce0148019000e143c3d9808314c6463a041c269218d015613491a88053006490f80290032001c01a850f09de01540b2869080ab00a400c80070a1e0334b53968a805300640038029131e143c98a80550112009c0ac4055811213bc27683db092e1c4485b40298032033400380292a7e009c0ac931500520064003850f0206254a014c01920e200640148055000e49cc28784ef010603340b2943f2349020e28796a7287e463a02ac0190052001c02a801920e1015628783ad23460154066808924ea43e412f859a80ab468c01a850f24ee15143d990f900a607f4041950b01aa082c099402980320154844801900aa00a493941658a8e17ea02ac019000e143c02a9087244e188c98a96952081015600c8007005201540a9c98f24ed015698a91530a1e5454479883f230900a61d680068033080400c81530052054c00c820102ca01520e5c72902c105962a780691c9a02740b241818a8a4aea058c0cd04e9015610080070032054c0c080b124aa01542b2806911a642a2058c1cb233601a428780e5109a2d2c5aa84df0ffe18d43cc80b10e3a4ae20e5c5650a1e072c7ba905c839701a40e5905d01ca0a04a3941cba0fe0cf453d8727081d06063d9815383ea43c40fa81f30032001c0a9820d286e46620a9c007041a07d40f98019000e09448cc8307061600d428780eb035a07940e5863509e615cc30087bb053e484491883a502a606048a4429f860e4bb48f04251803207cc0fa91990a7a06b4a3141f5800e00640f984a50a7a50dc2b780eb035a3d9c318946311de15cc17687bb13ee2374450893903ea13dc87a966d21e507d601a8547085d07ce003850f002a41ec003850f002a07cc00c820104a240e40fa828d819a0a9a128c019000e0804128829f03e6006400382010dee0a34153c53b0a96171c1808ce302750a3671a828c853f00640f0c6310b8e08040f041f3800e159414f81f3131e40ea14fc201000e00642b281f304a3094471c828d85d618bc14b89490b3212c40df939710921e6452841f59c1a158a0f9c0070aca40bc0f3c6b30a8a143ca8a88f912865ab447892d11002014c13880612c62519c53a812507ee0cbc196897c83c3152c4d7856283b3493c0a7c0cd24a1006600c814f2b0a076400c814f000e08040fa87b3051a0c3c06f853f01762594a39833500d2153c5d88e4d03e606940f081e7058d07ce034854f176207cc4b2428d851a1ecc2878269239507d60a782011696137c1e8806916aa393400c81d90f66037c14f81f5256d0a7e00382010032053c0ec815f051b037ca3983350a9e01a45d88965051a1ecc14f92ad2aae06940f9c1f307a216aa14fc0df28e60cd42a780691762259414687b31c9a0a7c0f08a3d249e0c3c0f3c1e707fa1e5431b844d245d0a7e06f81c5249d0a3606f8b4b09be0f440348b551c9a493c0fac30f03cf1ca49f141d98032053cac280070032053c0ec81f503ce143c0af826923990a2642e919c83cf27f428781e724a20a9c28f8307006a037c2879515030a23d432488391d4e4bec140c3252cc5087603482c883eb1ecc0a741e7a4a220048ef41d98032053c06f80070a1e08045378067249a07d4ab884dd03ce07648bf41e789da079a0fac201000e00640a7806714de143c277821c83cf) (ReplayFast.packedGroup 6 0x25248ef871b0726341a080c0cd049d03ee2878035292a14942bd907881c315142878035292a03842bd922c81c3143c00c951511f222ac2a28035292a016c07080fb020215ec8ef919726164e0418a84bd09d50406287951511f222ac47988a10576566cb3340fb869a03e4a39832506b212f482940e18a1e0064a8a88f5107223e445588f31116151401a94950a9e016c1a6800d01f603844df832506b212fc43b40fb869a0334b4740e18a1e54544798545030a00d4a4a876909da41e42ba8e171c361d1481f400d8576199c0068078816f151c080885e80b7006406680b701c2016c08a805b006a143c06686c5136e20fc47996c301f6286c0eb40fb8a1e00d4b61805b019a03ec220885e81f7033473086c5009e158a02dc0350a1e545453b86ff11e60bb417a805b0fbe43a2070c0e1016e033413a925681c302dc00c80350a1e0334a8a86ff11e60bb417a805b0fbe09d491740b78032033405b80e101f6045687a81018a1e151ca6f827111e20d3c2fa40fb806a143c06696c3075a446a070ca77075a43ba05bc0b70d8a0eb40ec40b78f66493428780192a2a23cc41f8a7f11f223a44a18545030a00d4a4a86ff0bca15d43b482f10a8a057404a86c509da02dc069877f0efa0d4440b8f7a81a702b435b88b50e061c043d1863b24c102de3b484ed0bc21ce2056c77f0f021c12042c0191fe600540028085131e1ecc14b82eb0962152c09d89490352040401084ab27ed021600a8005004e006400384ef010a15047f8898f0f6656344a48051015a338c01f864301aa06fc05b8f971f3208ec09540b783325244222883f1f3e23b47d640ad815a3e240958bbb1f0d02b6276803b12a220f404c81290a8e286204ccfd52252596c7e940859fe203343d9894900a2021404c8f991f0a08fc06a8f9b037e509c1584099861a02643128729073102660668fd50a8a05c40ff8fc4810b1ecc0428f891f0e0b147c24085819a1ecc01d811512a220f441f92d1259e23cc04c80851f5a3f042a38208810b1ecc2a285e7010a08247e14099819a02dc7ea408381323eca039c5471f510056002802700320054aba80171ee5005600280270032001c100808301f6034c00a8f8d00ea0f8a00ac0d31eea06842768015015a37847c2823f1f323e5c0a280972a2a0df418288f30b822284ab982cb049a00fca6d964b25b615cc3248ed100e5034e277931501a5020e00280270032001c10080e102ca096c0414165835e14ec3ef830d0c6a180c3948e6a81c3009c00c800701c2263c066808281c3006400381651f32406c7e090272d52188c07041659f1a3fc42a28880810b3e747d78187010904de319821f045a03c609b8618815b00547cc801510023e5a002c0ad01e2001400c84a51fe5041e29e81a710421734187802502da4e3c0a884a90842041c3a0874d10ae12642ad41358a161a243c6895b0ead03c60b280f1026a009a0b2c0191fd6001c00c80051f8e3e347fb816b1ff1054e3d980df0a9e0872078c0191fe6001409d80ad80323fc401380ad01e204d610080fa81e300647f980ad01e2009c00c80051f8e04d40a990031f5a151c06a8949037e014481383f5273a030a0a9c007003200141358feb0af63fe41588a03039d04d606f80690ffa3fca078c0191fe202b4013820101f6001400c8feb000e00647c680f1032a3fdc0a68ff881e33e247ea819d292220fc47980b785623f5a056c0191fe202b400c8005004e001c05b80e59f663f1c1628fa0817b4ee4a7740b781be0714ac28fc71f663fdc2e180990c4a13b499f8ff4815b00647f980050032009c00387b3016e1bdc05640b781e206e407280bd016e3e3205ec0f10372039405e41299f3a3eac50a8fac81cb03947ff8fcf02f63eea072c8c90e8e3f2205bc7eb15d602dc80d90030f86409a05bd491107e23cc0438fcf029a4072043c3692ac1020e7ca8075203d001600280191fe5020617e8f82800b078400c8feb00323fcc013808101d600140cf81d5047211b400d80b7130e18cca414005803200140038ff11fea020c04380ad931e3fda043c7c503363ecc35984ed0b86596c498890728621b32041c27b1f65020600c8f8d000a0064003802700ea3fd2039cf9300ea4062002c0270032001c002806789de07447fc4005800a009c07581c2800b00647f99315003200147c68ff112463fac06680ad1fed001600c8f8d0402001c0138019010e019c0fd80731ffe3eec7d38171000a3f7a039c019124601cc0408633037648d43118ae08103080400380270032021c03380cd03f6020c7e080811f59020e00c89230106001a042c6230109021e04384ef01a7072c7fc40ad94e21bc47fc40879f1a019c00a407380323e3403980191fe2033400c80ad010e4082056c19d245d021e003801901072224a484073a62a00647f980191f66001c00c80270106039406681fb00e63e647d69003010300140b88fe480e7001c00c8027010602040438f931f1e170c0394087800e009c00c9491107e23cc04381711fce0ac47ef4087800e524441f88f3004e03940fd8019010e3ffc1589234810f001c00c80051f41020e0728083002a3e1a041c0e5002a3e4c13d8f8e810352640c381891f1d00ae2e68285103d00a621e864f0795009e7f48019800e13bc00c802b004e0594044850f24f206142ae864f11e2))) (q (ReplayFast.packedGroup 6 0x405a058c01500aa054c01340ad815a021602a8019069a002404283e9011202c408a853d0d66143c01a8545292a15cca8a88f3104e29dc069804901720bb436887bb279a43c2069c05500320d340048085011202c408a8af514ee129487040b1810a0d340448a7709de02c43ad84a5223d02c6044885d21a5021628780350a8a52542b9834d011229dc04181152a2617042e684ed0f220df2041c34d011243ca02ac0831f1a0024042834d0112020c02a8545007602c417c86b32a92178c422883d1156250c96896ad01a60cac0878e7306b2081c6f440d39f3e18a47d740b180123fd4041c0550dee00242878019069a03e4b1340678e562d0202ac009002a0d34675806700aa020c6ef825b1f29020e2ed81fb0a8a00ec04180ad05f21accaa485e31342211441e894325a225d41998e72815b00247fa408380120d340448de304b63ea2033c009002a0d34675805500ce020c98a8f948107019c0048015069a33ac02a80890a8a13b401d80ad01620cac04140b1a62a3ea2033c015001215141a6808919d60154033832b012e13b401f80b11f2e3e4c7c385c311660d047ca40b18656151427680ad0107020c00482e8815b002440c94950af64062041d5490bc6211441e89391156250c968839d015a37e410140679f0a3eac7d384431f390156287834d0dee589a006c4e71311002606680091fee0154006800904da3fca02ac05500123fca02ac00d00ce01541a687b30205019e02a800900ce1ecc7f8800d069a03dc004853f019a020c67183471292005c05c86db16820cac7d0408380120392033c055001a0024a9f9315129201447f88fa125ca212c96889dd00f621b447895611fd63ecc0cd803f01c5015601380550012019a02ac00d0012252400b80551fe200145e381750996009c185853f0012020c2a287290426124a02ac015001201e2006c009019a3fdc006805500121b14027828d1fe501e640e836909b1015603c80cd0012015470386c5009e158c8104079819a002402a8f990076406ca4b8199107a21044219021259e216497780cd0012406c98a8fc101c65a4202ac00d00aa06bc2d9405580123e3400680850012015403c922f1f52039c81140798d8a013c12d4055810a00341a6800900aa3fca006c00d00123e32006c0850a8a002403c800d1fe2249cab7400d80123fc4abb800c80f30024898405b924e07ba006c94900a24b947d0400980320d3428780cd01ba14ec03c805b00120a440d881090fbe03dc46c88ef11ea11042ae400980b601e40048019069a143c06680b10882003407b930b0aba23e447a88ab1072479409d8f3102e5003606680790162110402d800901ba006401a850f035a4e042ae949511e623d4445883923ca04ec00640b180b60374362804f019a129429d809b0a96171c29986bb113e06b43188495135e052203cc00903b602c406e405b80b6092c004c0dd00b6006401a850f0a8a29dc0c294950c9215cc0048079091e40ba03cc00901ba00641a6807923ce002400c8a7701a6435c17790e881a7143ca8a88f5107223cc44580350a8a525453b800d21ad01e6004801914ee0572004c50f006a1514a4a8573030a192406e805b0012123c07040098032037407f800902024e040ba82550d8a15140c2850f2a2a23d441c88f9128623cc03d8035292a1da42768577025605049c3936702d50026080938102ea09543628545030a143ca8a88fb110a23d441c88f9128622ac479807b006a52543b484ed0aee04ac0a0938726ce00240a2807906a6034a0a2d4eb042104ae3e780cd04ea4662080c50f2a2a04ac17687e311ea20e428780cd02020aec177807902824642095c5450a1e545447a883911e6222c01a9495019a0034080c27523c10386066827520f5037602d8019069a0374070812b028a2504024814f019a040415d827121e9051628780cd028a428a095c0dd0255057602d902e81c30374070812b029e033400c813b00b60d34287824b02024c2c9c080f7033e266c22e413b85760bbc13891068203143c4cd90e281bb04040a7810101ba033409d8525051104ee066810100b641fa080c0dd01c2006401a850f0d8a1514a8a8185292a23cc47c88f5128620e40af80ff0a4a05b48ef82bb00f205048cb40ff8032016c1a681010a1e1514a8a88f9128603fa06ec6c501ba076406e80e10032033409d815d0f9e0a220aec0cd2466033417791e48277016c12540dd81c2006401a850f019a1b142a29515030a525447988f911ea250c41c815f027603740ae816d84aa1da42768f03232e4e1c0a0857702d7002403c834f01a5057600c80e102be48b417791de81bb14fc176834d0f9e29bc06e896501763db420f8221079e0ebc313922c8277057c02d907881ff119483d40e181c203fc09d814f00b600641a680cd02ba250400b850f0af61824a6d40ff81c204ec0a780ff0a8e05aa07fc019069a03fc07b80cd00b605c4985850f0aba23e447a88ab107205b40b9c0cd0d8a441c0eb837121c505c628790612076508c46281bf209e035485440ff8a1e033407f854702c905b679891e482d7033487a416588ba4c54890415d8a1e03340a2c99b207504ee070812b8032045653b815f21dd038603480e101f70334b3f40e180d2016c00c850f0a8a545447a883901c203ec0af9079232e0c5c0a080790576) (q (ReplayFast.packedGroup 6 0xc6a033c01900aa009c0028007069a03cc033833f069a183c18e81c9010a43ca033c005000e0d3402a80f30032009c04390f3009e11dc9d586710a3e160c0338ab5131e1a2c2d185a50b42044c3ca80ad1725019e1a6834700ee019a043c019000a001c1a6805501e6183c18e90f3010a1bdc8f1907d0c2e0762042c34d068e2c7403bc32b24b5006600c9603004d006601392d9004e4cd40028007069a015407980cd068e013c14786692bfe005c4a4844100ee0214043809f01324d4434d87ff0a1616942d08089046a119c1958018811319a405480ad010640d404490de815b2e345658b8f07f60e9a054c0cd17562e845c986fb0106446a04cc0991631027e34c85a30a1502663348b152bfe033404f89591226184c04c82350762119c1958e42813f0e54a3c8ac322662c1a04cc613206e022606684410bd2020c8774087967a2c141f0869b0d4a2cdc59f83551685021615d91e080ef57fc2c48669051e00749738017036616043ab93350a6e08cc267935e80ab009c03b804b105a009c03b89c900d2234c02a8005000e009c03b87b3009e01fe1a6862b0a72153c04e92c719da547ca36865d0d2a1a4c32f9259290a16843ca807e80ef01a40028007069a021407c88d300ed021603488d300aa153c726809d004e013c0028007069a4cf46768689010a14d419f85590a660c7436187b50e821ea450294f524620edc0984085804e33b4347951f0f660154034854f1c9a013c04293ab0b3a52dc2d0808705be0a4c34d898b24b2036410c95d70942121a043c005000e0d3401380852756153c03494b70ce20154ad5408599da1a3c02a8005000e1ecc034854f069a183c18e808526a21a6c1a292592ada08646904085800a001c02a834d0c1e0c748f182bb0e56329a03bc34d2679015601392d9004e14dc23b87b3004e14dc066854f1c9a02740028007009e0d3433495ff01b64cf4676951f01f21a3c34485a3028e16842ce80090dd61bcc171869b06320f9c19182bb04fe4962013c005009e015403b8027247a0014985938124760014003834d01ee152c2cc958d0d1204da03bc005247a00140038027009e033491f8545069a0d8c83a90eb1df2014ca7783a110964b44310883f11e2490453f89b72c7605d4475816324710186002923a80ab0014003802700aa48f400291db000a02a4002800705760d3487595990d5a0aa44a04055845e00c68ed82bb0c3648fcacc90ea804f00143d9923a8033390cab740098ee614dc2a7951f269e52142b380c90bb100160048ff3131e00240028ff6801300140048019069a009c03b83e900aa00c4252806102824662018c0b700a6021c85480310a9a1a2c0428504810f143c2a3808880ab00641a6800900aa01de00c8027000a021c04c8077035a151c287855d11e24b4453a81bf00c204f413882bb056600d420584f50c9227dc2b986350486180492b91e10e624e9446940778032009c004834d000a33ac2a3850f0aba23c4138805311ea20e415c82bb081627dc01a84f5012e0d34276809f0c9602b40858831125e19fc03b40ad8a1e589a04fc50f04e20ae415d80b7081627dc01a84f50ed242b449e80768133009c04389ab249902262ae88f125a220dc53a4087804e151c0ac40778d162dd2013c00900320d3401383e900ee02242878b770e56234c3458ab500a202143bc90d0810b00d4287856115ee2dcc47a86490b4e20e49a286aa80ef01dc00c834d0012009c04480050a9618bc2e389af00e2143c4a4898f0166014486a930d207501de00c834d0012009c02ac3e90a1e1ae41a6850f131e589a013c027000a0064004834d011243c41a68089131e152c31a85c7135e397c2b14027803200241a6808921de00240028019004e01541a6854d011200d428784ed0d16234c5338ab50b0615b402880830ac23ac457b88f111ea15d42bc8649107201dc15993850d5604142d3879714fa36744f68397120a191c6b140838c46448a02ac34d011243d2013c01900120d34044800500aa020c00280090032009c4c7834d01122bd42878e5f1cc2438c98a90bf2b1a0594344818303560c44620869b013d01560048019069a022400280550107263c88d40558a1e263c982903a804f00240418018800b00140428ff2800b00140568015000a0d340048089013100564a4958d00a219f497293d7050d00160028055004e0c2c10080150162021ca7e81b10036005c05a8a6902a2106420d80df0a5e07dc4cf83e502720b5c09a40b5800a0154013830b010e06c4a9980ad0162005437b80b501ba037c0f880e101c623cc41394f9010a13bc7de821720460704327817702f226c44038bda81c7038406f80850846408a070c0df002a02147e840df80aa021c00a84a481bb001402a80872a6602b400a8085100212947f04087810a3fc40428ff30a8a021400a800500aa021c05a8fc72b2a23c496881a51292034e0108051274211b205ac0b1013302147d04087810a3fc40428015016202d404b80ad0d6615142768087142a1894aca8fbd267e23e447889490a9656342cc85c112864b44028867d01864eec37e4087810a005427680090dee02644788086816b021437b800909da3e7c0948fa68163001402a80270616005404280df295a02b405881a5123202d405d80170a3e4bec19280b92ac20a5447c40b984fa) (ReplayFast.packedGroup 6 0x378a013c027006300646f781de804f2724013402f80321ecc0188f8c803b0bdc00e4019803200bc83d80550c8a51b42b992c70cda19744e48539009600f404d802f000a001c1a6805b0d1615344698ab52c1215b42c180510b460afc08286a113de197c36085c101921eac3d88685064a0024002800700c2482c033911680c30024002800700c2020c311921500cf0bcc08e4061800a001c004806105e60aec08687252245018687091390a8e060c1ec405b939200f40178005000e002492b91e105e60aecacc90f0807b00f402ac02f00c100f60178031939219140258009000a001c362896d139a01fa017c019005e263c3d98009000a001c83f8015205d00be0028007001200bc018898f2b1a1ecc252825b0cfa3d1c08d8e508063320c017c98f005e27243d98005000e0d3400486c50e56563433e8009000a001c1a6834706c600f46a18a33146e03dc31993151aa2155c0188015247d00c6884910d2176170c459402f931e1ecc0178005000e0024018801521d500c6002923e805f00bc025853909fe1ecc0048005000e0d341a3958d03be1a54349869707360e440b38caf1a76355c15d858f1daa3b841c48e44805f1ecc013c005000e00241a686c501ee2a74981804b0a7213fc1a68347063611c4ac686930d2e28d200ecc29032a275a00cc0a1001200140038a73108a22ac17c8019069a009c0798055003a00bc33884772756147c291858308f2495c469868b156a01ac2d186a70d560414159829322560d5c3fa8720805f29cc4208839107a4b4442288ab05f200bc02d88d3002e20b4033825300fa00c490585bd2429019e017911702fe448a02dca73108220e441e92d1108a22ac17c802f0882484c2f195a10882448453a8031040e473200ec055000a001c013800914e620fc4798845128624e417c85450d6607e474795610ec6019c12a8089064e016c00e4067800a001c0048a73107e23ccab0884512723a3c41e92d122de22ac87082bb2b42204c21a4055800a001c1a6802701e60024539884325de20f4968884512720be4017801900aa019c026833f08ee14844c780870a8e094c1608a74810f397c0ef808680cf152c2c18a7310864bbc4208839107a4b4442288ab12720be40178c831292263c2cc8017003e019c03880870a8e094c53a8621037e095c4324087a23643540c98a190c4a145428b8a8f2989019e0ef8ee11cbe00c615d95a1096a00c202ac009000a001c539883f11e621144a182f90a8a1acc0fc95610c9218842a589490b32563400b867d09fe27ec37e4027804e25b4b424019800a41d4033801904aa00140038009010e48ec017808d131e0152046ca73107e23cc41e92d1108a250c49c82f9005e151435981f91d1e45bcab080890ec6432c310832700b628642cc86fd1bae4422043c009000a001c033923b04ee29cc41f88f3107a4b442a286b322de558431080872215022617c81f914e6211449c8e8f0ec6250c455936906ae0ae402d40879ca6394441e92cf108a250c54281d50ac606fc7074067800a06d4002802720e9016e1129562804f00243598545000a001c1a6802f14e60be42f189a1108a0a8c4a1832519da46bc33e801d8dfa201492c4019803200140038009080a0d3400e80f9004e016c1df91fc80b700cc02a899d057600cc5398845108222ac41c95a1131e234c02882672216094c107919280ab443484d91b90a8e28640c84027a8e6009c19289e120e9007600c8005000e0024202834d003a03cc8ed9075057629cc422883d108222ac96888392b4212d401889c3221900c6019854700a629d42098252803b0064002801d004f25b48fe401d800a41d400c8005000e0d344f08325235e25b49494019800a001c37b803120ea476c01980090d6615140028007080a29cc2f189a1108a22ac3d995a110264962004c05b003201540048645004d002602a8019004e0cfc02780190012015403380cd2042013c00c800900aa009c0028007069a03cc066808706560d1c00e8b410dca2c72043cfa900cf009c19f80cd004e171c2a580671c0e08a2033c005000e00740668027069a0d1c2e3854b01e6019c195898116822c7436d934e80cf009c2e3854b1bca08a202ac0550032019c99a802680cf00640048067000a001c0438fa71f263f7c49383b0810f006400480cd00ce1104493956f1f19019e0668ebb00cd02162af956100ef151c7d64067800a001c7d28f9120123f6c19595a9107a4b4405e90068013002402dc0191fe900260048055a5b2006401340098032013c7fa8027266a009c00480cd000a001c1a681b7049d00767c682f11fb100260138537019a153c726809d000a001c1a6828f0cd257fc676951f267a00b400e92e70b461a3c07c87b3225a16242d285a10b3a00249a786f30ad20324493831907ce14c47cd901d0302016a013c0051fd900660138067009620b401380670a7211dc0138067009614e404d801900aa0014003804f069a4b1ca36865d0cda15cc879854700a613f403b854d156a0e7c2c185a30b4a168432f808d13de52142e086850f621edc1928349068603141e684a110964cbc4ee8085153a1f240908175256658b48e94085800a001c1a680f7048602bc0d5828280ef0014003802700aa006403392c7009e0d341a3925503be563407b86930d2e2a749818a3508e2)))) (q (q (ReplayFast.packedGroup 6 0xd349f9805080d70cac739820706b101a6013801d000e001401b954927e24fcc7a08f3d021e4a4a018c34d0002464a013c01d017e028400280270062019e000806181ea3ce2018c01d00520024002803127e2018cb3f805b8316053492c403180ea00248cc4029800a001c9f9923a804f0074002802700524fc401889b5001249ea018c02723ad00a60028027000e089a013c005003a151c01393f1005200c44da945d107e23cc67289d2806300a400e8027001200ec2a3818b0eca3772014c005003a009c9f8807500c6460c4da967a804f00742a38009004e00a4a2e883f11e6339400392948053001c8fc4027800e001452791b4803b00740048047000a0964878401d805200c4004804700b6009c0338061000a018c2a3924d003a0b14aca922f228e23e45f189430a3e5a0414340278012009c033c00527e2495a013c047005254cc02d854700120cac033922f05ee12f4a9c940d115222ac0e0882711f259b42af87bb0c42009c8a34067801200c4030c00500024662013c53d004d016e018805580124882014c0050012011c01480550e1e43c202ac00504b2012e00390ea804f17340134029801200c4002804b00c64fc402880292cfe13b42a380970d6601542af933f11e6209c45091e10c9e4ffc9e786cd0bbe49ca02ac0050002189402a4029801200c40238029009600149f8805100c628bc176805b23c2193c516967e80b718a492c4029801200c4002922f00964fc4028802900b649ec00e92ae80b7151c002800100b65584aca8055939e3d8414d920a805300240188047009600149f8922f005201442a380050086157c47988fb104e221402a942f05da016c90982612575016e47c88ab11e6209c359808100b647b202ac05524f60ce48bf40558d66020402a4029808e0024018804b000a4fc40288063245e151c014967f0d660154040893b115a488402dc32b2a7100a602886290c4214f400280430b9a51140d3942f0ae6180c17687bb005247b476c812f24250166108962f022d01568f6913905ee12f4195875e80a3001400091a51d6e462c14d91cc8097001c91d4031800a00c4023c00920f50076312801c807b15ec0be403181d2010c14e402f8b8e18bc4d7857e805b139c1374027834e180a00cc0e90a7a251a00ac005000e01040768005000e024c0204007800a4fc40028a31000a4b7c018800525be00b400292df0c4a006400a8009000e0b4cab74019800a006496f802c8033001496f8009002a001c002801901ae429a00cc009002a001c1698625003200bc2af80f511e651b401389dd0ae63ccc31b8237031e31640d2917c8033001496f801900630054003924e8033001496f8019005b0054003919a8033001496f800500123cec00c80cb088200540038625143200e41c74019801200140188015000e4b7c8534015800a018c7b88000800f00640048441002a001c4e7855f11e6209c01780f524e600b493d402f842a0012016d2c70c92340c92c4007800e002492640078012495c0028f3b001200bc003800500c60b9c4d2802d0c921b1437a8199129d001e0de8006806303a4115402f801200bc3628005007a206c018403d85da00f49ba402f80320024220959511e6209c017403d81d24c0a018c00500c628b432489e912d600b428f8573134a349c283837307023c8a017c00500c6085417380e9134a00b43248d22805b018c5564007ab6620fc47986250abe145428b80068033005400280630366032c06b8ced0cfa0024b538019211249ec00280cb139e157c479883f28ba025492c863711f2250c41380710d6601643808409234a49cc8f69219064a170cad98d03148e4554176864911a10056002834d002a00c400a802f00121104963946d0c9215cc92c89db145a00b417989c9241500be00a834d000a00bc018c0f5042900be004801508824b1ca3686490ae649644ed9251005b181c3df963b05da23cc4bf89dd1d31009e002946d258e018c0968693134a169494f4019800a33b4a8f80630d361a4c19b89a4802b001406b8009002a145428b854511be27f48ce82f90c4a001a00ac00501ae002483d82f9000a002406b907b249a585c8cc4009a7e60012003c005008e56cc0c98f44800b001c00280191fd9001e00381c90029001e01e8019000e00b4017803100e5001e01e80150032001c018896d00e5001e01e8543000a001c013800905f200640258073202e3f44034893724b1012e01e8547004e00643d989491f4e3e7c00b8193007a145c28a8005000e009c00482f90e6900f600a81c900a200bc018804a805f006403c402d92da005600c8055002a151403b401580aa0014003802700120be402d8015005e01844169551005a0db2017c019000a001c004803d03bd005602d8055005e009c00c8009000a001c00a95511906192422c8fa8802b0014003800905f2006405c80151f3e585c7d3405b8032381402d8fd503be408202dc005000e002401382f90032585c0b4901a80ab016c0138055108e1ecc030c04b005d01563d9800900aa00bc0028007004e0be400c894f0c925544493405b804e02840028007069a093a02ac0192cd100be00c802f2ce601460028007004e20cc004402f800a001c013800905f200642418084804f009c017404b8032249a017c0191fe5009e01780191f1a263c013403d802a) (q (ReplayFast.packedGroup 6 0x4eac026867105b654a42b9858101de0e8c05c811f01fa01fa03ac199021d01ae03581150226014c01b809f021a01d40568411010901d60358074813f01ac03a8115022600dc04f8199292e211441e894325a245bc05180850c660472035c05d0222044ca4b81150a9220f4968916f0332531c0df805b26f61924a4b88410af6080442c8199006e18cc98a854b0b32563443289790d1214842e080f1022e04f43dd81190dd603f4394806a8223017c02d810d822a15240899315052e0444086401d8e9e0072052d497006e0294087c10f0221048627681dc823b152435982a5298d045e0cc8222822b042c023411380d2293c000408b80020554045410fac0a017a086c1bf298d042e4c7805a8213025c2e181c119fd00f654988db25de15ec01e93ed00e5019e0339198820f0d340008068820b000404a4103860e281a028c4bd00a1040616d87290cd62bf4228847b140e3ab424287310c7903fe2e981bf03d203ec0ba908481f74e7c53a40f98e7e212ca104003831e1acc3df93ed121e242c49c88590d7e1b34131800281db066c076403980723a1207ac3f3020d03ce1e0827281ab263c06a40ed807e099205ec5490b5102e62eb88b6814f45bc034409f817202f404f80a70139004643c8469002203b203ac0af00ea0172076c0390345039e0d380c506de039629e83b70eea1dec9b64051885207ec0e0817b00a2196413740e3897a07040bd8a111ce501660e080fd00b10386034823100fd0016002892881bf001449940dd800a0f0a06dc00508c10366002949a81af001426340cd800a5762065c0051235032600292a8818b001491540bd800a3d3a05cc0051e9502de002862c816b001480840b1800a4812057c005248d02b600292a2815300148df40a3800a49ba050c00524e1027e002926a813b001494e4099800a46f204ac005201d024e002900481230014943408d800a46c2044c0052025021e00292aa810b00149364083800a3c02040c00522c501fe002914280fb00148b94079800a44da03bc00522e101ce002917480e300147dc406b800a4542034c0051fdd018e0028efa80c3001490e405f800a490a02ec005246d016e002924480ab0014925404f800a4652025c00521d9011e0029248808b001477f4041800a3f3201dc005240500c600291e8805300148c3401f800a477200ec005240100560028ece801300147694007a0ee00160028031003e00140038545005200ec00a8a1903a5001e00f80150052001c04e801d0d8a013c066879b00b5001e003800921e1007e00293f3008e0964878800780960014003804504aa02fc00e80cd002a07ec02a866b05c20d1c02080a101ea4b54b2393c31c9e007c9d282cd06261d441d9812716162cec3ac8b6d06560cb47904041803a033405f8055000a001c1a382e10cd6005403080630656010418a828b140e269c0a5805f27e61c6c1c98cdf195a3502020c005003a001c170866b00aa00540fd80bf01ea01049e1805d2ac1018e0308005000e0b8400e866b00aa005402280cd0246018c29f9381062a0a2c50389a7244e052c52e862900be215c9f9948b0e360b8c2984061800a001c02a801503f602fc0308007003a19ac00282e125ba033405f8055068e00540fd80450d8a013c9c08315261628bca1788b905420a2c50389612c321d043b784250ff207c4259406380aa00540fd8007017e0184002405d91f222ac02a8015000e0074176831320e241cc1958a0c80ab0014003801d05b20c24335872910c200743358a07000a011474b4051958e3202003c00700970014018c06301f60072003c04b002a151c002800700624fcc01b8a1900a20174905405183f6273c0514031800e00542a3801d000a00c40288009008e01544c283930abe23c49688e7300cf07048a340558656151c91795af115623e4903405180960152018c007002a151c00e800500d2010c028832b00c64fcc9058625058a565489c88f911f6132c4558885245e12f40ca835b278e086a003c04b002a019c003806b00ba04ca003c06700960054003803100ba486a033c0150a8e00740028067065601ac0238043193a01cc038922e80e7007400280470086327400a806b00ce0cac02581fb0c5e1dbc1db8073246a139c3a886290846359c47c88ab2ca209741ad40738656151c038c4bd05de56bca0688a9114e22ac03d92d111f24b942af800b040a07aa035c00923c101a600293f320dd019e025801500a2019c910801d000a010c64e921903f618bc3b783b7074a489c27387510c52359a033c091000901761d895a905e2211441e88ab25a201aa028d1d70097001400e93e1000e4fcc394816124b1010600293f30f3900c6003800527e647e2013d3f32331005600480152331007600e8f270009007600e8041006200ec002870f004e4fc49f9844103161de46ee4041800a007401880410e1e009c8624041800e001403a8040806300c4002801d004e0144025805d27e6234c676867d000e019c9494031800a001c018805080cf1acc2a282f9000a01bc01b898d03161bfc4d088450bce250c28893690dfa2384194845280a3009c003800527e6012c0659264804f00740138051000a02fc050834d00cd014600293f1003a009c03485ff107a4b4442288ab0a8e00ec2f182f900a220bc03589d280a300149f8802700d2) (ReplayFast.packedGroup 6 0x2fc0858347008e036c030807f05de0142003c1ad009d0016a1b804f069a0804a1b93e1017e0014005810b011200cc0a08087000e095406283a5031a130402c807d01ca039c1ee8c22800f042c0ba81b1034e031403e83a509820162002c54927c2003c00281a7002100162a493e1000a03d400840058a7e0c3c05d8025017e09542a4834d040250dc9f087df000a0e0c2448007002301a49e8807e801f212c03d800f27c203d4062806907fe01fa007c0bf069a0804005c7290009001e3ef88d72d5629a42c3862f0a5e0ed2002c6c7003606c43ef9437061e14fc07981ed0ab60f941ef874b14d200bc0fb4003803e02bc026800100be4e0498583150136042c05f81ad000601bc0314003a70206b4027806900920c54a17807f00920c54a99810b00320314023806101c619ac170813d140e023a000c04d0052013c00581150002001401c40018002001c00780e08003002c0038039001e01c40a08001022a02042bd801105b601e40018072802302040c78073028215ec01e80030c9201e40818948801f4fcc005c00700ce037408a8549001644a4658887110e6213c0078a750081003e0038001022a176c9f082bd01520484046400b800e019c06e8001022a176c03b8cb110e221cc42780d1012a4f8415e80ad02420242003c05b0002001c08a4005800a003c2a48013000b170c359854901f2077400588731d1900060108011018a0004030800512624b4400b801d022a09040134017822a001449892d122de02d41208040800b0454b3880390159000600b80af000200140298068800b018408a92e51096000400880c50062001401680228063019402d402d911601ec03482bb25b203b402e40178022031403081152ce224c496888e7017a45bc73989750b8204140df87ed006d00460088017005a00e404c402d8022008401a80ac804300b402d4017802202fc0fd8017015e06944c280f72aad005e008803903f6045403080671ce6212c4368011007207ec03380dd157601fa008c05b27e6018400b8031022a10ec359832b0a92042c05f804101ee00440c7802100e100c608a843b020d005e00b8029806a016a011c035007500860d28aa0802f008408a805b002e01fa010c1150d6601841958549012e055c2e18021002200a40c180fd06224c0c046804509da00fc2bd816f127e14744ba885b10e24bbc08c811f19621c2c2f8812507da20140654021817e008407b40118022015a009c0131579008608a86b30a92009c0848011801e2f12003c08302ae00c4003804f00721acc026834d040207a40f18021037e174c0c7854b0b32563433e806902820042010c04312ce03a49414017809a02fc00389f5034a152401c93f30a962524ac6806d00d20fc401080170046034c33e805d08da212c08d857b03d2228403089ff27fe0c2cace801e807302bc016c065003e001c0278115009a042c05f806b018a065401c93e1068e018406d82ef097a00b201cc007009e01ac0628195022a152402a8069000e013c0358115009a14fc04d854b113e00e401089488073174c085803919c616642a581410a92042c07f8621092901ae003804f022a152402693f300d2014c5e2807f27d2132a02ac07f0b8607044c883f500a901969f98007009a4c2c18a93810136042c05f8063820203da02bc1c10e7e031a022c08d225213b439f403980ca00da008c0530a92030c07d88510c421cb2003c011000e00d601a80610c66042c01c807f008a00d40ad805709be135c2a585832da5015e02286330af600fc02b80c5030603f42e180eb03f6018c123813d0232215442c92cf12162a2c65896910be2071c21884370f8602dc48b89010b3221942c985211aca251cac74063808a18cc2bd803f00ae03140c180fd0b8604542a484ed03f6025c0df94a1196226544378871259e21cc42c851d120e077408f86b50be21d9c1d287c3016e245c466865280af060c07e80eb035613741228249037e04f4227403981d607540cf8239007212aca4140358216011c083916f10a2250c425832b0a92011401a93150b32152c319857b2b1a252433e811b00ae02bc00b886d00f627743e680c501b217c403f8893086e2a2202bc51b0b8227cc383404580ba011402689c900c60454035843b00ad01ae00a81de80c7013496c80ae809b00440034045811601a201cc19f29561ef201bc54b088d004602d801127e601a2008c011009e014c4c6883d25a24b3c9ca810b006e1524023403794ea06fc018c05b01aa01fa00ec10b019245bc79380b4802301ac00880c5003a030401c80ae803b0044062803900d604540898053006e00c4972884b107e525c03a9335003900de01c81150a92044c01b8a9b014500de089811500d6014cb01803700c24b9417892e2806f066402f4011822a1524089806b0072013441e92d114ea2934196832f10822164422888f03f6021405782fb074a00dcaff85370ae600440318045112604fc0a18866810b02bc99a801e809b065c21494970caa02ac026807581620cfc04e404da66a035a018c0a3266a00c201cc1150072100402a4039822a01ac05288451272031402a804d00720bfcb3687bb0b72017a026c11500aa01ac0898549014a20f49688a75037e031403a884110b21acc01b80530822007c026833f08b6017a026c2ed040200dc0308083019a))) (q (ReplayFast.packedGroup 3 0x45402d853d000a000c0038a41035a23bc3dd800b05ee0024062400b8006001435986d112624b440534009822a000c002805b000e3d9c2b983d32a66002400a80b2800f129402d400580b6001c2e3862f009a152c4d782010165000e0268003000a02ba003c00100bd0016000805f000e14fc12a800b000a03143ef8317005618d430185cb084e21ea002c10b008e0014030800b14820bbc20b80688017013c00380050216095405f81fb04f2031400580cf01ca0bb400780a1097a0e94006400f817e07ec13c80c502160d1c06d84e701be0634137400b817e00140fd827900160312003c007036203140d380050017) (q (ReplayFast.packedGroup 1 0xc003805b0b8e18bc06281b113be0172001c003000e016c32293f30125000e0028003022a0cac8b78851115654e40038ea100b6001c9c6805c800f) (ReplayFast.packedGroup 0 0x43d9805a8003012c000805f009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39955 : (runProg 6 (evenMask 217) (s39955,get4 s39955 0) p39955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h47 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R Z6834 u47 47),(R u1 Z3 1)⟩,⟨Z781,Z4262,(R Z7540 u104 104),Z781⟩,⟨(R u91 Z1423 91),Z5096,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,(R Z6012 u47 47),Z2378,Z2378⟩⟩,⟨⟨Z178,Z3471,(R (R (R Z6970 u21 21) u85 85) u128 128),Z178⟩,⟨Z925,(R (R Z4574 u56 56) u100 100),(R Z7696 u128 128),Z925⟩,⟨Z1548,Z5208,Z1548,Z1548⟩,⟨(R Z2616 u52 52),(R Z6262 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3719,Z7118,(R u65 Z443 65)⟩,⟨Z1115,(R Z4782 u8 8),Z1115,Z1115⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z5460 u56 56),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2829 u56 56),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z677 10),(R Z3994 u8 8),Z7395,(R u10 Z677 10)⟩,⟨Z1246,(R (R Z4872 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u108 Z2145 108),(R Z5702 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6706 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,(R Z6876 u47 47),(R u65 Z25 65)⟩,⟨Z806,(R Z4354 u56 56),(R (R (R Z7573 u21 21) u47 47) u85 85),Z806⟩,⟨(R Z1495 u85 85),Z5115,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,Z6058,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3536,Z7024,Z247⟩,⟨(R u91 Z964 91),(R Z4658 u56 56),(R (R Z7807 u104 104) u128 128),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),Z5318,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2686 116),(R (R Z6300 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3778,(R Z7165 u47 47),(R u10 Z485 10)⟩,⟨(R Z1146 u85 85),(R Z4801 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1891 101),(R Z5490 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2858,(R Z6462 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z700,Z4062,(R Z7426 u104 104),Z700⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4895 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),(R Z5771 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3112 57),(R (R Z6735 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z6920,(R u1 Z45 1)⟩,⟨Z825,(R Z4430 u100 100),(R (R (R Z7596 u21 21) u85 85) u128 128),Z825⟩,⟨Z1512,(R (R Z5153 u56 56) u100 100),Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6108,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3593,(R Z7067 u128 128),(R Z321 u8 8)⟩,⟨(R Z1011 u52 52),(R Z4733 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1622,(R Z5375 u100 100),Z1622,Z1622⟩,⟨(R u101 Z2740 101),(R (R Z6349 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u10 Z576 10),Z3823,(R (R Z7322 u21 21) u85 85),(R u10 Z576 10)⟩,⟨Z1194,(R (R Z4822 u8 8) u56 56),Z1194,Z1194⟩,⟨(R Z1957 u104 104),Z5535,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2931 121),(R Z6551 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4122,(R Z7466 u104 104),Z726⟩,⟨(R u27 Z1368 27),Z4937,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,(R Z5848 u56 56),Z2276,Z2276⟩,⟨Z3173,Z6777,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6944,(R u65 Z117 65)⟩,⟨Z898,(R Z4498 u56 56),Z7637,Z898⟩,⟨Z1532,Z5178,Z1532,Z1532⟩,⟨Z2573,Z6164,Z2573,Z2573⟩⟩,⟨⟨Z384,Z3652,(R Z7090 u47 47),Z384⟩,⟨(R u116 Z1031 116),(R Z4761 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1653,Z5431,Z1653,Z1653⟩,⟨Z2790,Z6394,Z2790,Z2790⟩⟩,⟨⟨Z643,Z3868,Z7351,Z643⟩,⟨Z1229,(R (R Z4845 u8 8) u56 56),Z1229,Z1229⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5596,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R Z6653 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z761,Z4194,(R (R (R Z7496 u21 21) u47 47) u85 85),Z761⟩,⟨(R u91 Z1390 91),Z5076,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z5956,Z2336,Z2336⟩,⟨(R Z3205 u128 128),(R Z6801 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3270,Z6846,(R u1 Z8 1)⟩,⟨Z789,Z4286,(R (R Z7545 u104 104) u128 128),Z789⟩,⟨(R u91 Z1427 91),Z5101,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R Z6026 u128 128),Z2414,Z2414⟩⟩,⟨⟨Z188,Z3486,(R Z6977 u47 47),Z188⟩,⟨Z930,Z4594,(R Z7754 u47 47),Z930⟩,⟨Z1552,(R Z5218 u56 56),Z1552,Z1552⟩,⟨(R u116 (R u99 Z2623 99) 116),(R Z6276 u47 47),(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨(R u10 Z460 10),Z3743,Z7131,(R u10 Z460 10)⟩,⟨Z1134,(R Z4787 u8 8),Z1134,Z1134⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R Z5469 u56 56) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2836,(R (R (R Z6430 u21 21) u47 47) u85 85),Z2836,Z2836⟩⟩,⟨⟨Z681,(R (R Z4010 u8 8) u100 100),Z7405,Z681⟩,⟨Z1250,(R Z4880 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2157 108),(R Z5716 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6716,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z6885,(R u65 Z31 65)⟩,⟨Z812,Z4370,(R (R Z7578 u21 21) u85 85),Z812⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨Z2455,Z6078,Z2455,Z2455⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3546,(R Z7029 u47 47),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z4670,(R Z7815 u104 104),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),Z5325,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6306,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3786,(R (R Z7294 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1157,(R Z4805 u8 8),Z1157,Z1157⟩,⟨(R u101 Z1896 101),Z5496,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2898 116),Z6494,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z707,Z4078,Z7432,Z707⟩,⟨Z1344,(R Z4901 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2256 108),(R (R Z5785 u56 56) u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3136 121),(R Z6743 u47 47),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z6926,(R u65 Z67 65)⟩,⟨Z829,Z4446,(R (R (R Z7610 u21 21) u85 85) u104 104),Z829⟩,⟨Z1516,Z5159,Z1516,Z1516⟩,⟨Z2541,(R (R Z6118 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨Z331,Z3603,Z7071,Z331⟩,⟨(R Z1015 u52 52),(R (R Z4741 u8 8) u100 100),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1628,(R Z5393 u56 56),Z1628,Z1628⟩,⟨Z2760,Z6359,Z2760,Z2760⟩⟩,⟨⟨(R u108 Z598 108),Z3835,(R (R Z7329 u21 21) u85 85),(R u108 Z598 108)⟩,⟨(R Z1198 u85 85),(R Z4826 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z5552,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),(R Z6566 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z747 u47 47),Z4138,(R Z7478 u128 128),(R Z747 u47 47)⟩,⟨(R u27 Z1377 27),(R Z4962 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z5852,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3180,Z6782,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3439,Z6949,(R u99 (R u65 Z127 65) 99)⟩,⟨Z906,(R Z4514 u100 100),Z7650,Z906⟩,⟨Z1536,Z5182,Z1536,Z1536⟩,⟨(R u116 Z2579 116),Z6238,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z391,Z3663,(R (R Z7096 u21 21) u85 85),Z391⟩,⟨(R u116 Z1035 116),(R Z4765 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1657 u128 128),(R Z5439 u56 56),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2797,(R Z6399 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z657,Z3876,Z7359,Z657⟩,⟨Z1233,(R Z4852 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2096 121),(R Z5604 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),Z6666,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z766,Z4210,(R Z7504 u104 104),Z766⟩,⟨(R u27 Z1395 27),Z5082,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z5969,Z2348,Z2348⟩,⟨Z3209,(R (R Z6806 u21 21) u85 85),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3277,(R Z6860 u104 104),(R u1 Z15 1)⟩,⟨(R Z798 u8 8),Z4302,(R Z7558 u47 47),(R Z798 u8 8)⟩,⟨(R Z1468 u21 21),Z5107,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2427,Z6040,Z2427,Z2427⟩⟩,⟨⟨(R Z192 u100 100),Z3508,(R Z6987 u47 47),(R Z192 u100 100)⟩,⟨Z934,Z4618,(R Z7760 u47 47),Z934⟩,⟨(R u27 Z1559 27),(R Z5231 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u99 Z2639 99),Z6288,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u10 Z472 10),Z3749,(R (R Z7147 u47 47) u104 104),(R u10 Z472 10)⟩,⟨Z1138,(R Z4791 u8 8),Z1138,Z1138⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z5473,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2841,(R (R Z6439 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z685,(R Z4030 u8 8),(R (R Z7412 u21 21) u85 85),Z685⟩,⟨Z1254,(R (R Z4885 u8 8) u56 56),Z1254,Z1254⟩,⟨(R (R Z2194 u35 35) u44 44),Z5737,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R Z3074 u52 52),Z6721,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3345,Z6889,(R u10 (R u1 Z37 1) 10)⟩,⟨Z816,Z4402,(R (R Z7585 u21 21) u85 85),Z816⟩,⟨Z1504,Z5132,Z1504,Z1504⟩,⟨Z2465,(R Z6084 u47 47),Z2465,Z2465⟩⟩,⟨⟨Z289,Z3572,(R Z7036 u128 128),Z289⟩,⟨Z985,(R Z4694 u56 56),(R (R Z7836 u47 47) u128 128),Z985⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z6325,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z546 91),Z3810,Z7301,(R u91 Z546 91)⟩,⟨(R Z1169 u21 21),(R Z4810 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1903 101),(R Z5503 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),Z6512,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z717,Z4098,(R Z7445 u104 104),Z717⟩,⟨Z1355,Z4905,Z1355,Z1355⟩,⟨(R u108 Z2265 108),Z5796,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z6764,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z6931 u128 128),Z88⟩,⟨(R u65 Z866 65),Z4462,(R (R Z7621 u21 21) u85 85),(R u65 Z866 65)⟩,⟨Z1522,Z5164,Z1522,Z1522⟩,⟨(R Z2562 u52 52),Z6130,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z347,Z3619,(R Z7077 u47 47),Z347⟩,⟨Z1021,(R Z4753 u8 8),Z1021,Z1021⟩,⟨Z1632,Z5401,Z1632,Z1632⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6371 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3858,(R Z7335 u104 104),(R u108 Z610 108)⟩,⟨Z1203,(R Z4831 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1998 101),(R Z5568 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R (R Z6610 u47 47) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,Z4154,Z7486,Z752⟩,⟨(R u91 Z1381 91),(R Z5051 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R Z5869 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3184,(R Z6788 u47 47),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,Z3446,(R (R Z6959 u21 21) u85 85),Z161⟩,⟨Z911,Z4530,(R Z7665 u104 104),Z911⟩,⟨Z1540,(R Z5189 u56 56),Z1540,Z1540⟩,⟨(R u116 Z2583 116),Z6245,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3689,(R (R (R Z7102 u21 21) u47 47) u85 85),(R Z401 u104 104)⟩,⟨Z1107,(R Z4769 u8 8),Z1107,Z1107⟩,⟨Z1726,Z5445,Z1726,Z1726⟩,⟨Z2803,(R (R Z6406 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z669,Z3883,(R (R Z7372 u47 47) u104 104),Z669⟩,⟨Z1238,(R Z4858 u8 8),Z1238,Z1238⟩,⟨(R Z2112 u97 97),(R Z5634 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2977 121),(R Z6678 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z772,Z4230,(R Z7514 u104 104),Z772⟩,⟨(R u27 Z1399 27),Z5087,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),(R (R Z5980 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3233,(R (R Z6812 u21 21) u85 85),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z6871,(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z4326,(R (R Z7567 u21 21) u85 85),(R Z802 u8 8)⟩,⟨Z1476,(R Z5111 u56 56),Z1476,Z1476⟩,⟨Z2431,(R (R Z6050 u21 21) u85 85),Z2431,Z2431⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3514,Z6998,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z941 27),Z4646,(R Z7768 u128 128),(R u27 Z941 27)⟩,⟨(R u27 Z1566 27),(R Z5294 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2678 116),Z6294,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u10 Z481 10),Z3763,Z7160,(R u10 Z481 10)⟩,⟨(R Z1142 u85 85),(R Z4796 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1881 37),Z5478,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2854,(R (R (R Z6445 u21 21) u85 85) u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z689 10),(R Z4046 u8 8),(R (R (R Z7418 u21 21) u47 47) u85 85),(R u10 Z689 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4890 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z5760 u100 100),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6729,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z6898,(R u1 Z41 1)⟩,⟨Z820,Z4410,(R (R Z7591 u21 21) u85 85),Z820⟩,⟨Z1508,Z5137,Z1508,Z1508⟩,⟨Z2488,Z6096,Z2488,Z2488⟩⟩,⟨⟨Z296,Z3578,Z7057,Z296⟩,⟨Z995,(R Z4718 u56 56),(R (R Z7847 u47 47) u128 128),Z995⟩,⟨Z1609,Z5361,Z1609,Z1609⟩,⟨(R u101 Z2729 101),(R Z6332 u47 47),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3816,(R Z7315 u47 47),(R u91 Z557 91)⟩,⟨Z1182,(R Z4814 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z5508,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2926 57),(R Z6538 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z721,(R Z4107 u56 56),Z7451,Z721⟩,⟨(R u27 Z1362 27),Z4922,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2272 108),Z5814,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,(R Z6771 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,Z6936,(R u1 Z100 1)⟩,⟨Z887,Z4482,(R (R (R (R Z7626 u21 21) u47 47) u85 85) u128 128),Z887⟩,⟨Z1527,(R Z5174 u56 56),Z1527,Z1527⟩,⟨(R Z2567 u52 52),Z6148,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z352,Z3635,Z7083,Z352⟩,⟨Z1027,(R Z4757 u8 8),Z1027,Z1027⟩,⟨Z1643,Z5415,Z1643,Z1643⟩,⟨Z2781,(R Z6381 u47 47),Z2781,Z2781⟩⟩,⟨⟨Z621,Z3862,Z7341,Z621⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4836 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5582 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2946,(R Z6619 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z757,Z4178,(R (R Z7490 u21 21) u85 85),Z757⟩,⟨(R u91 Z1385 91),(R Z5069 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z5894,Z2325,Z2325⟩,⟨Z3201,(R (R Z6793 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3463,(R (R Z6965 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z920,Z4546,(R Z7679 u47 47),Z920⟩,⟨Z1544,Z5193,Z1544,Z1544⟩,⟨Z2587,Z6250,Z2587,Z2587⟩⟩,⟨⟨(R Z405 u104 104),Z3694,Z7112,(R Z405 u104 104)⟩,⟨Z1111,(R Z4777 u8 8),Z1111,Z1111⟩,⟨Z1755,Z5452,Z1755,Z1755⟩,⟨Z2821,(R (R Z6412 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z673,(R Z3978 u8 8),Z7386,Z673⟩,⟨Z1242,(R (R Z4866 u8 8) u100 100),Z1242,Z1242⟩,⟨Z2134,Z5661,Z2134,Z2134⟩,⟨(R u121 Z2981 121),(R (R Z6686 u47 47) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4246,(R Z7526 u47 47),Z776⟩,⟨(R u27 Z1403 27),Z5091,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z6005,Z2371,Z2371⟩,⟨(R Z3258 u128 128),(R (R (R Z6817 u21 21) u85 85) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3265,Z6837,(R u1 Z5 1)⟩,⟨Z783,Z4266,(R (R Z7541 u47 47) u104 104),Z783⟩,⟨(R u91 Z1424 91),(R Z5098 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,Z6018,Z2379,Z2379⟩⟩,⟨⟨Z179,Z3472,Z6971,Z179⟩,⟨Z926,(R Z4578 u100 100),Z7720,Z926⟩,⟨Z1549,Z5209,Z1549,Z1549⟩,⟨(R (R Z2618 u35 35) u52 52),Z6270,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z7122,(R u65 Z447 65)⟩,⟨(R Z1116 u21 21),(R Z4784 u8 8),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1763 u97 97),Z5462,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2830 u56 56),(R (R Z6425 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z678 10),(R Z3998 u8 8),(R (R Z7398 u21 21) u85 85),(R u10 Z678 10)⟩,⟨Z1247,(R Z4873 u8 8),Z1247,Z1247⟩,⟨Z2148,(R Z5703 u56 56),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6711 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R (R Z6877 u47 47) u128 128),(R u65 Z26 65)⟩,⟨Z808,Z4358,(R (R Z7575 u21 21) u85 85),Z808⟩,⟨Z1496,Z5116,Z1496,Z1496⟩,⟨Z2449,Z6062,Z2449,Z2449⟩⟩,⟨⟨Z264,Z3539,Z7025,Z264⟩,⟨(R u91 Z967 91),(R Z4659 u56 56),(R (R Z7809 u47 47) u104 104),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z5319,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2688 116),Z6301,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z512,Z3780,(R (R Z7166 u47 47) u128 128),Z512⟩,⟨Z1147,(R Z4802 u8 8),Z1147,Z1147⟩,⟨(R u101 Z1892 101),Z5491,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2886 116),Z6469,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z701,Z4066,Z7428,Z701⟩,⟨Z1307,(R (R Z4898 u8 8) u56 56),Z1307,Z1307⟩,⟨(R u108 Z2252 108),(R Z5772 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3117 57),Z6737,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,Z6921,(R u65 Z62 65)⟩,⟨Z826,Z4434,(R (R (R Z7606 u21 21) u85 85) u104 104),Z826⟩,⟨Z1513,(R Z5154 u100 100),Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z6113,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3594,Z7068,(R Z322 u8 8)⟩,⟨(R Z1012 u52 52),(R Z4735 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1624,(R Z5381 u100 100),Z1624,Z1624⟩,⟨(R Z2748 u85 85),(R (R Z6350 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u10 Z579 10),Z3824,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u10 Z579 10)⟩,⟨(R Z1195 u85 85),(R Z4823 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,(R (R Z5547 u56 56) u100 100),Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R Z6552 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z729,Z4126,(R (R Z7467 u104 104) u128 128),Z729⟩,⟨(R u27 Z1369 27),Z4946,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2285 37),(R Z5849 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3174,(R Z6778 u128 128),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3434,(R Z6945 u128 128),(R u99 (R u65 Z118 65) 99)⟩,⟨Z901,Z4502,Z7646,Z901⟩,⟨Z1533,(R Z5179 u56 56),Z1533,Z1533⟩,⟨Z2574,(R Z6166 u128 128),Z2574,Z2574⟩⟩,⟨⟨Z385,Z3658,Z7093,Z385⟩,⟨Z1032,(R Z4762 u8 8),Z1032,Z1032⟩,⟨(R Z1654 u128 128),Z5432,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2791,Z6395,Z2791,Z2791⟩⟩,⟨⟨Z645,Z3873,(R Z7354 u104 104),Z645⟩,⟨Z1230,(R Z4846 u8 8),Z1230,Z1230⟩,⟨(R u57 Z2067 57),(R Z5598 u100 100),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),(R Z6654 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z763,Z4198,(R (R Z7498 u21 21) u85 85),Z763⟩,⟨(R u91 Z1391 91),Z5077,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z5958,Z2341,Z2341⟩,⟨(R Z3206 u128 128),Z6803,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3271,(R Z6847 u128 128),(R u1 Z9 1)⟩,⟨Z790,Z4290,(R Z7552 u47 47),Z790⟩,⟨(R u91 Z1428 91),Z5103,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,Z6030,Z2418,Z2418⟩⟩,⟨⟨(R Z189 u100 100),Z3489,Z6979,(R Z189 u100 100)⟩,⟨Z931,(R Z4606 u56 56),Z7756,Z931⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R u116 (R u99 Z2626 99) 116),Z6282,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3745,(R Z7132 u47 47),(R u10 Z463 10)⟩,⟨Z1135,(R Z4788 u8 8),Z1135,Z1135⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z5470 u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2837,(R (R (R Z6432 u21 21) u47 47) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u10 Z682 10),(R Z4014 u8 8),(R Z7406 u47 47),(R u10 Z682 10)⟩,⟨Z1251,(R Z4881 u8 8),Z1251,Z1251⟩,⟨Z2160,(R Z5734 u56 56),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6717,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3339,Z6886,(R (R u65 Z34 65) u97 97)⟩,⟨Z813,Z4374,(R (R (R Z7580 u21 21) u85 85) u104 104),Z813⟩,⟨Z1501,(R Z5128 u100 100),Z1501,Z1501⟩,⟨(R (R Z2458 u44 44) u47 47),Z6080,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩⟩,⟨⟨(R Z272 u38 38),Z3550,(R (R Z7030 u47 47) u128 128),(R Z272 u38 38)⟩,⟨(R u91 Z977 91),(R Z4678 u56 56),(R (R Z7817 u104 104) u128 128),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z5326,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6308,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,Z7295,(R u27 Z531 27)⟩,⟨Z1158,(R Z4806 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1897 101),Z5497,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6496,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z711,Z4086,Z7434,Z711⟩,⟨Z1348,(R Z4902 u8 8),Z1348,Z1348⟩,⟨(R u108 Z2259 108),(R Z5786 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3137 121),Z6745,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R Z6927 u47 47),(R u65 Z68 65)⟩,⟨(R u1 Z833 1),Z4450,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u1 Z833 1)⟩,⟨Z1517,(R Z5161 u56 56),Z1517,Z1517⟩,⟨Z2547,(R (R Z6120 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨Z332,Z3604,Z7072,Z332⟩,⟨Z1016,(R Z4744 u8 8),Z1016,Z1016⟩,⟨Z1629,Z5397,Z1629,Z1629⟩,⟨Z2771,Z6362,Z2771,Z2771⟩⟩,⟨⟨(R u108 Z600 108),Z3839,(R (R Z7330 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R Z1200 u85 85),(R Z4827 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z5557,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R u121 Z2936 121),(R Z6605 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z749 u47 47),Z4142,(R Z7480 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1378 91),(R Z5020 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z5860,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3181,Z6783,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3441,(R Z6951 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z908,Z4518,(R Z7661 u104 104),Z908⟩,⟨Z1537,(R Z5183 u56 56),Z1537,Z1537⟩,⟨(R u116 Z2580 116),(R (R Z6241 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z393,Z3666,(R (R Z7097 u21 21) u85 85),Z393⟩,⟨Z1036,(R Z4766 u8 8),Z1036,Z1036⟩,⟨(R Z1658 u128 128),Z5441,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2800,(R (R Z6401 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨Z665,Z3880,Z7360,Z665⟩,⟨Z1235,(R (R Z4855 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u121 Z2100 121),Z5606,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),Z6667,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4218,Z7506,Z768⟩,⟨(R u27 Z1396 27),(R Z5084 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),Z5974,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3210 u128 128),(R (R Z6807 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3280,(R Z6861 u104 104),(R u1 Z16 1)⟩,⟨(R Z799 u8 8),Z4306,(R Z7559 u47 47),(R Z799 u8 8)⟩,⟨(R Z1469 u21 21),Z5108,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2428,Z6044,Z2428,Z2428⟩⟩,⟨⟨(R Z193 u100 100),Z3509,(R Z6993 u104 104),(R Z193 u100 100)⟩,⟨Z935,Z4622,(R Z7761 u47 47),Z935⟩,⟨(R u27 Z1560 27),(R Z5264 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2674 116),(R Z6289 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u10 Z475 10),Z3756,(R Z7149 u104 104),(R u10 Z475 10)⟩,⟨Z1139,(R Z4792 u8 8),Z1139,Z1139⟩,⟨(R (R Z1844 u44 44) u52 52),Z5474,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2843,(R (R Z6441 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z686,(R (R Z4034 u8 8) u56 56),(R (R Z7413 u21 21) u85 85),Z686⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),(R Z5747 u56 56),(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6725,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3347,Z6890,(R u1 Z38 1)⟩,⟨Z817,(R Z4405 u56 56),(R (R Z7586 u21 21) u85 85),Z817⟩,⟨Z1505,(R Z5134 u56 56),Z1505,Z1505⟩,⟨(R u108 Z2468 108),Z6090,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z290,Z3574,Z7054,Z290⟩,⟨Z989,Z4702,(R Z7841 u128 128),Z989⟩,⟨Z1603,Z5352,Z1603,Z1603⟩,⟨(R u37 Z2703 37),Z6326,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3811,Z7308,(R u91 Z550 91)⟩,⟨(R Z1170 u21 21),(R Z4811 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5504 u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u57 Z2918 57),(R Z6513 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4102,Z7447,(R Z718 u74 74)⟩,⟨(R Z1356 u74 74),Z4908,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2268 108),Z5804,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),(R (R Z6766 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R (R Z6933 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R Z878 u85 85),Z4466,(R (R (R Z7622 u21 21) u85 85) u128 128),(R Z878 u85 85)⟩,⟨Z1523,(R Z5168 u56 56),Z1523,Z1523⟩,⟨(R Z2563 u52 52),Z6132,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z348,Z3620,Z7079,Z348⟩,⟨(R u116 Z1022 116),(R Z4754 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1634,Z5402,Z1634,Z1634⟩,⟨(R Z2778 u38 38),(R Z6372 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 Z611 108),Z3859,Z7337,(R u108 Z611 108)⟩,⟨Z1206,(R Z4832 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z5570,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2943 121),(R (R Z6612 u47 47) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z753,Z4162,(R Z7487 u128 128),Z753⟩,⟨(R u91 Z1382 91),(R Z5052 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z5870 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,Z6790,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3449,(R (R Z6960 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z913,Z4534,(R Z7673 u47 47),Z913⟩,⟨Z1541,Z5190,Z1541,Z1541⟩,⟨Z2584,Z6246,Z2584,Z2584⟩⟩,⟨⟨(R Z402 u104 104),Z3690,(R (R Z7104 u21 21) u85 85),(R Z402 u104 104)⟩,⟨Z1108,(R Z4770 u8 8),Z1108,Z1108⟩,⟨(R Z1734 u38 38),Z5448,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2804,(R (R Z6407 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z670,Z3886,(R Z7375 u104 104),Z670⟩,⟨Z1239,(R (R Z4861 u8 8) u100 100),Z1239,Z1239⟩,⟨Z2117,Z5641,Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R Z6681 u47 47),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,Z4234,Z7516,Z773⟩,⟨(R u27 Z1400 27),Z5088,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z5986,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3234 u47 47),(R (R (R Z6813 u21 21) u47 47) u85 85),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6872,(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z4334,(R (R Z7568 u21 21) u85 85),(R Z803 u8 8)⟩,⟨Z1483,Z5112,Z1483,Z1483⟩,⟨Z2432,(R (R Z6051 u21 21) u85 85),Z2432,Z2432⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3515,Z6999,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z945 27),Z4650,(R (R Z7803 u47 47) u104 104),(R u27 Z945 27)⟩,⟨(R u27 Z1570 27),Z5315,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2680 116),(R (R Z6297 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u10 Z482 10),Z3764,Z7161,(R u10 Z482 10)⟩,⟨(R Z1143 u85 85),(R Z4797 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),Z5479,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2855,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z690 10),Z4050,(R (R Z7420 u21 21) u85 85),(R u10 Z690 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4891 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R Z5768 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3105,(R Z6730 u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z6899,(R u1 Z42 1)⟩,⟨Z822,Z4414,(R (R (R Z7592 u21 21) u47 47) u85 85),Z822⟩,⟨Z1509,(R Z5144 u56 56),Z1509,Z1509⟩,⟨(R u57 Z2490 57),(R Z6098 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z297,Z3579,Z7058,Z297⟩,⟨Z1001,Z4722,(R (R Z7848 u47 47) u128 128),Z1001⟩,⟨Z1615,Z5366,Z1615,Z1615⟩,⟨(R u101 Z2732 101),Z6338,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3817,Z7317,Z560⟩,⟨Z1183,(R Z4815 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1939 101),(R Z5517 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2927 57),Z6546,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4110,(R Z7452 u128 128),(R Z722 u74 74)⟩,⟨(R u27 Z1363 27),Z4924,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5840,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3158,Z6773,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3417,Z6940,(R Z113 u35 35)⟩,⟨Z890,Z4486,(R (R Z7630 u21 21) u85 85),Z890⟩,⟨Z1528,Z5175,Z1528,Z1528⟩,⟨(R u116 Z2568 116),(R Z6150 u47 47),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z380,Z3637,Z7084,Z380⟩,⟨(R u116 Z1028 116),(R (R Z4758 u8 8) u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1644,Z5417,Z1644,Z1644⟩,⟨Z2783,(R Z6382 u47 47),Z2783,Z2783⟩⟩,⟨⟨Z622,Z3863,Z7343,Z622⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4838 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5584,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),(R Z6622 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4182,(R (R Z7491 u21 21) u85 85),Z758⟩,⟨(R u91 Z1387 91),Z5072,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R (R Z5902 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3202,Z6796,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3464,(R (R (R Z6966 u21 21) u47 47) u85 85),(R Z167 u8 8)⟩,⟨Z921,Z4550,(R Z7680 u47 47),Z921⟩,⟨Z1545,(R Z5204 u56 56),Z1545,Z1545⟩,⟨Z2592,Z6252,Z2592,Z2592⟩⟩,⟨⟨Z406,Z3696,(R Z7113 u47 47),Z406⟩,⟨Z1112,(R Z4778 u8 8),Z1112,Z1112⟩,⟨(R (R Z1759 u97 97) u100 100),Z5453,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2824,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z674,(R Z3982 u8 8),(R Z7387 u128 128),Z674⟩,⟨Z1243,(R (R Z4867 u8 8) u100 100),Z1243,Z1243⟩,⟨(R u10 Z2135 10),(R Z5671 u100 100),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2982 121),(R (R Z6687 u47 47) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,Z4250,Z7528,Z777⟩,⟨(R u27 Z1404 27),(R Z5092 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6006,Z2374,Z2374⟩,⟨(R Z3259 u128 128),(R Z6824 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,(R Z6840 u104 104),(R u1 Z6 1)⟩,⟨Z784,Z4270,(R Z7543 u104 104),Z784⟩,⟨(R u91 Z1425 91),Z5099,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z6022,Z2380,Z2380⟩⟩,⟨⟨Z181,Z3475,Z6972,Z181⟩,⟨Z927,(R Z4582 u100 100),(R Z7725 u47 47),Z927⟩,⟨Z1550,Z5213,Z1550,Z1550⟩,⟨(R (R Z2619 u35 35) u52 52),(R Z6273 u47 47),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3735,(R Z7123 u47 47),(R u65 Z450 65)⟩,⟨Z1132,(R Z4785 u8 8),Z1132,Z1132⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z5463,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R Z2831 u56 56),(R (R Z6426 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z679,(R Z4002 u8 8),Z7399,Z679⟩,⟨Z1248,(R Z4874 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2154 108),(R (R Z5713 u56 56) u100 100),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6713,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,(R Z6882 u128 128),(R u65 Z28 65)⟩,⟨Z809,Z4362,(R (R Z7576 u21 21) u85 85),Z809⟩,⟨(R Z1498 u85 85),(R Z5123 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2450,(R Z6070 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3540,(R Z7026 u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z4662,(R (R Z7810 u47 47) u104 104),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z5321,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2691 116),Z6303,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3782,Z7170,(R u27 Z518 27)⟩,⟨Z1148,(R (R Z4803 u8 8) u100 100),Z1148,Z1148⟩,⟨(R u101 Z1893 101),Z5492,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2889,(R Z6473 u47 47),Z2889,Z2889⟩⟩,⟨⟨Z705,Z4070,(R Z7429 u47 47),Z705⟩,⟨(R u10 Z1324 10),(R (R Z4899 u8 8) u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2253 108),(R Z5773 u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3118 57),Z6738,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z6922,(R u65 Z64 65)⟩,⟨Z827,Z4438,(R (R (R (R Z7607 u21 21) u47 47) u85 85) u104 104),Z827⟩,⟨Z1514,(R Z5156 u100 100),Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6114,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3596,(R (R Z7069 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4738 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1626,Z5383,Z1626,Z1626⟩,⟨Z2753,Z6357,Z2753,Z2753⟩⟩,⟨⟨(R Z590 u44 44),Z3825,(R (R Z7326 u21 21) u85 85),(R Z590 u44 44)⟩,⟨(R Z1196 u85 85),(R Z4824 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5549 u100 100),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),Z6558,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z732,Z4130,(R Z7474 u47 47),Z732⟩,⟨(R u27 Z1372 27),(R Z4948 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2299 u47 47),Z5850,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3178,Z6779,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R (R Z6946 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z904,Z4506,(R Z7647 u47 47),Z904⟩,⟨Z1534,Z5180,Z1534,Z1534⟩,⟨Z2577,Z6233,Z2577,Z2577⟩⟩,⟨⟨Z387,Z3660,(R Z7094 u128 128),Z387⟩,⟨(R u116 Z1033 116),(R Z4763 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1655 u128 128),(R Z5433 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2792,(R Z6397 u128 128),Z2792,Z2792⟩⟩,⟨⟨Z647,Z3874,Z7356,Z647⟩,⟨Z1231,(R Z4847 u8 8),Z1231,Z1231⟩,⟨(R u57 Z2070 57),Z5600,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2952 57),(R Z6655 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4202,(R (R Z7499 u21 21) u85 85),Z764⟩,⟨(R u91 Z1392 91),Z5079,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨(R Z3207 u128 128),Z6804,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3274,(R Z6857 u104 104),(R u1 Z10 1)⟩,⟨Z793,Z4294,Z7554,Z793⟩,⟨Z1446,Z5104,Z1446,Z1446⟩,⟨Z2420,Z6032,Z2420,Z2420⟩⟩,⟨⟨(R Z190 u100 100),Z3491,Z6980,(R Z190 u100 100)⟩,⟨Z932,Z4610,Z7757,Z932⟩,⟨(R u27 Z1554 27),Z5220,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2627 116),Z6285,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3746,Z7135,(R u10 Z466 10)⟩,⟨Z1136,(R (R Z4789 u8 8) u100 100),Z1136,Z1136⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z5471 u100 100),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2838,(R (R Z6437 u21 21) u85 85),Z2838,Z2838⟩⟩,⟨⟨(R u10 Z683 10),(R Z4022 u8 8),Z7409,(R u10 Z683 10)⟩,⟨Z1252,(R Z4883 u8 8),Z1252,Z1252⟩,⟨(R Z2168 u74 74),Z5735,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3052,(R (R Z6718 u21 21) u85 85),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z6887,Z35⟩,⟨Z814,Z4378,(R (R Z7582 u21 21) u85 85),Z814⟩,⟨Z1502,Z5129,Z1502,Z1502⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6081 u47 47),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩⟩,⟨⟨Z285,Z3551,Z7034,Z285⟩,⟨(R u91 Z979 91),Z4682,(R Z7834 u47 47),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),Z5333,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6317 u104 104),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,Z7296,(R u91 Z541 91)⟩,⟨Z1167,(R Z4807 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1901 101),Z5498,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),Z6509,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z712,Z4090,Z7438,Z712⟩,⟨Z1351,(R Z4903 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2261 108),(R Z5787 u100 100),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z6746,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,Z6929,(R u65 Z71 65)⟩,⟨(R Z852 u21 21),(R Z4454 u56 56),(R (R (R Z7618 u21 21) u47 47) u85 85),(R Z852 u21 21)⟩,⟨Z1518,Z5162,Z1518,Z1518⟩,⟨Z2558,Z6125,Z2558,Z2558⟩⟩,⟨⟨Z334,Z3613,(R Z7074 u104 104),Z334⟩,⟨Z1018,(R Z4751 u8 8),Z1018,Z1018⟩,⟨Z1630,(R Z5399 u56 56),Z1630,Z1630⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6369 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z608,Z3841,Z7332,Z608⟩,⟨Z1201,(R (R Z4828 u8 8) u100 100),Z1201,Z1201⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z5562 u56 56),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u121 Z2939 121),(R Z6606 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z750 u47 47),Z4146,(R Z7481 u47 47),(R Z750 u47 47)⟩,⟨(R u91 Z1379 91),(R Z5025 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z5861,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3182,(R Z6785 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3443,Z6953,(R u99 (R u65 Z130 65) 99)⟩,⟨Z909,Z4522,(R (R Z7662 u47 47) u104 104),Z909⟩,⟨Z1538,(R Z5187 u56 56),Z1538,Z1538⟩,⟨(R u116 Z2581 116),(R (R Z6242 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z396,Z3668,(R (R (R Z7099 u21 21) u85 85) u104 104),Z396⟩,⟨Z1095,(R Z4767 u8 8),Z1095,Z1095⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5443,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2801,(R (R Z6402 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z666,Z3881,(R Z7361 u128 128),Z666⟩,⟨Z1236,(R Z4856 u8 8),Z1236,Z1236⟩,⟨(R u121 Z2102 121),(R Z5610 u100 100),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),(R Z6669 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z770,Z4222,(R Z7507 u47 47),Z770⟩,⟨(R u27 Z1397 27),Z5085,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R (R Z5977 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,(R (R Z6808 u21 21) u85 85),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3283,(R (R Z6862 u104 104) u128 128),(R u1 Z18 1)⟩,⟨Z800,Z4310,(R (R Z7560 u47 47) u128 128),Z800⟩,⟨Z1470,Z5109,Z1470,Z1470⟩,⟨Z2429,Z6046,Z2429,Z2429⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3510,Z6995,(R u37 (R u1 Z201 1) 37)⟩,⟨Z936,(R Z4634 u56 56),(R (R Z7762 u47 47) u128 128),Z936⟩,⟨(R u27 Z1564 27),(R Z5276 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2675 116),(R Z6290 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3758,(R (R Z7151 u104 104) u128 128),(R u10 Z478 10)⟩,⟨Z1140,(R Z4793 u8 8),Z1140,Z1140⟩,⟨(R u37 Z1879 37),Z5475,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2850,(R (R Z6442 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z687,(R Z4038 u8 8),(R (R (R Z7415 u21 21) u85 85) u104 104),Z687⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4887 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),(R Z5748 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6726 u47 47),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z6895,(R u1 Z39 1)⟩,⟨Z818,(R Z4406 u56 56),(R (R (R Z7587 u21 21) u85 85) u128 128),Z818⟩,⟨Z1506,Z5135,Z1506,Z1506⟩,⟨(R u108 Z2474 108),Z6092,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z294,Z3575,(R (R Z7055 u21 21) u85 85),Z294⟩,⟨Z990,(R Z4710 u56 56),(R Z7842 u128 128),Z990⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R u37 Z2712 37),Z6328,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3813,Z7309,(R u91 Z554 91)⟩,⟨Z1180,(R Z4812 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1936 101),(R Z5505 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2924 57),Z6526,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4105 u56 56),(R Z7448 u47 47),(R Z719 u74 74)⟩,⟨(R Z1357 u74 74),Z4914,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5805,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z3149 121),Z6768,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z6934,(R u1 Z91 1)⟩,⟨Z883,Z4470,(R (R (R Z7624 u21 21) u47 47) u85 85),Z883⟩,⟨Z1525,Z5172,Z1525,Z1525⟩,⟨(R Z2564 u52 52),(R Z6138 u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z349,Z3632,Z7080,Z349⟩,⟨(R u116 Z1025 116),(R Z4755 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1635,Z5406,Z1635,Z1635⟩,⟨(R (R Z2779 u38 38) u56 56),Z6378,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z612 u74 74),Z3860,(R Z7338 u47 47),(R Z612 u74 74)⟩,⟨Z1212,(R Z4833 u8 8),Z1212,Z1212⟩,⟨(R u101 Z2000 101),Z5575,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),(R Z6617 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z754,Z4166,(R Z7488 u128 128),Z754⟩,⟨(R u91 Z1383 91),Z5059,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z5871 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z6791,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3460,(R (R Z6961 u21 21) u85 85),(R Z163 u8 8)⟩,⟨Z914,(R Z4538 u56 56),Z7675,Z914⟩,⟨Z1542,Z5191,Z1542,Z1542⟩,⟨Z2585,Z6247,Z2585,Z2585⟩⟩,⟨⟨(R Z403 u104 104),Z3691,(R (R Z7105 u21 21) u85 85),(R Z403 u104 104)⟩,⟨Z1109,(R Z4771 u8 8),Z1109,Z1109⟩,⟨(R Z1735 u38 38),(R Z5450 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2805,(R (R Z6410 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z671,Z3891,(R (R Z7376 u104 104) u128 128),Z671⟩,⟨Z1240,(R (R Z4863 u8 8) u100 100),Z1240,Z1240⟩,⟨Z2122,(R Z5648 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2979 121),(R Z6682 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z774,(R Z4238 u56 56),Z7520,Z774⟩,⟨(R u27 Z1401 27),Z5089,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,Z5990,Z2367,Z2367⟩,⟨Z3252,(R (R Z6815 u21 21) u85 85),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z6873 u128 128),(R u65 Z22 65)⟩,⟨Z804,Z4342,(R (R (R Z7570 u21 21) u85 85) u104 104),Z804⟩,⟨Z1489,Z5113,Z1489,Z1489⟩,⟨Z2433,(R (R Z6052 u21 21) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3527,(R Z7010 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z947 27),Z4654,(R Z7805 u104 104),(R u27 Z947 27)⟩,⟨(R u27 Z1572 27),Z5316,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2682 116),(R (R Z6298 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u10 Z483 10),Z3775,(R Z7162 u128 128),(R u10 Z483 10)⟩,⟨(R Z1144 u85 85),(R Z4799 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5480,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2856,Z6449,Z2856,Z2856⟩⟩,⟨⟨Z691,Z4054,(R (R Z7421 u21 21) u85 85),Z691⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4892 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z5769 u100 100),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z3106 57),Z6732,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3372,Z6917,(R u10 (R u1 Z43 1) 10)⟩,⟨Z823,Z4422,(R (R Z7594 u21 21) u85 85),Z823⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨(R u57 Z2497 57),(R Z6100 u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z298,Z3589,Z7065,Z298⟩,⟨Z1003,Z4726,Z1003,Z1003⟩,⟨Z1620,Z5370,Z1620,Z1620⟩,⟨(R u101 Z2734 101),Z6344,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3818,(R (R Z7320 u21 21) u85 85),Z565⟩,⟨Z1184,(R Z4820 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1940 101),Z5526,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2929 57),(R Z6549 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4114,(R (R Z7463 u47 47) u104 104),(R Z723 u74 74)⟩,⟨(R u27 Z1365 27),Z4925,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5841,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3160,(R Z6774 u47 47),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,(R Z6941 u47 47),(R u65 Z115 65)⟩,⟨Z894,Z4490,(R (R (R Z7631 u21 21) u85 85) u128 128),Z894⟩,⟨Z1530,Z5176,Z1530,Z1530⟩,⟨(R u116 Z2570 116),Z6158,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z381,Z3639,(R Z7087 u104 104),Z381⟩,⟨Z1029,(R Z4759 u8 8),Z1029,Z1029⟩,⟨Z1646,Z5420,Z1646,Z1646⟩,⟨Z2784,(R Z6383 u47 47),Z2784,Z2784⟩⟩,⟨⟨Z639,Z3864,Z7347,Z639⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4842 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5587,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z6625 u104 104) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z759,Z4186,(R (R (R Z7493 u21 21) u85 85) u104 104),Z759⟩,⟨(R u91 Z1388 91),Z5073,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z5930,Z2332,Z2332⟩,⟨Z3203,(R Z6798 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z172,Z3469,(R (R Z6968 u21 21) u85 85),Z172⟩,⟨Z923,(R Z4561 u100 100),Z7691,Z923⟩,⟨Z1546,Z5206,Z1546,Z1546⟩,⟨Z2594,Z6254,Z2594,Z2594⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3708,Z7115,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1113,(R (R Z4780 u8 8) u56 56),Z1113,Z1113⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z5454 u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R Z2827 u56 56),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z675,(R Z3986 u8 8),(R Z7389 u47 47),Z675⟩,⟨Z1244,(R Z4869 u8 8),Z1244,Z1244⟩,⟨(R Z2138 u44 44),(R Z5689 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6688 u47 47) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z778,Z4254,Z7529,Z778⟩,⟨(R u91 Z1421 91),Z5093,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,(R Z6009 u47 47),Z2376,Z2376⟩,⟨(R Z3260 u128 128),Z6829,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3268,(R Z6843 u47 47),(R u1 Z7 1)⟩,⟨Z787,Z4278,(R Z7544 u104 104),Z787⟩,⟨(R u91 Z1426 91),Z5100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,Z6024,Z2381,Z2381⟩⟩,⟨⟨Z184,Z3477,Z6976,Z184⟩,⟨Z929,(R Z4586 u100 100),(R (R Z7743 u47 47) u104 104),Z929⟩,⟨Z1551,Z5216,Z1551,Z1551⟩,⟨(R u116 Z2621 116),(R Z6274 u47 47),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3742,Z7126,(R Z455 u74 74)⟩,⟨Z1133,(R Z4786 u8 8),Z1133,Z1133⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z5466 u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2832,(R (R (R Z6429 u21 21) u47 47) u85 85),Z2832,Z2832⟩⟩,⟨⟨Z680,(R Z4006 u8 8),(R Z7403 u104 104),Z680⟩,⟨Z1249,(R Z4876 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2155 108),(R Z5714 u100 100),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6715,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z6883 u128 128),(R u65 Z29 65)⟩,⟨Z811,Z4366,(R (R (R Z7577 u21 21) u85 85) u128 128),Z811⟩,⟨(R Z1499 u85 85),Z5125,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2451,Z6077,Z2451,Z2451⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3545,(R Z7028 u47 47),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4666,(R (R (R Z7811 u47 47) u104 104) u128 128),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),(R Z5323 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6305,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u27 Z520 27),Z3784,(R Z7172 u128 128),(R u27 Z520 27)⟩,⟨Z1155,(R Z4804 u8 8),Z1155,Z1155⟩,⟨(R u101 Z1895 101),Z5493,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2892 116),(R Z6474 u47 47),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z706,Z4074,Z7431,Z706⟩,⟨Z1329,(R (R Z4900 u8 8) u56 56),Z1329,Z1329⟩,⟨(R u108 Z2255 108),(R Z5778 u100 100),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3132 121),Z6742,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R Z6924 u104 104),(R u65 Z65 65)⟩,⟨Z828,Z4442,(R (R (R Z7609 u21 21) u85 85) u104 104),Z828⟩,⟨Z1515,Z5158,Z1515,Z1515⟩,⟨(R Z2537 u97 97),(R (R Z6117 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z324 u8 8),Z3602,Z7070,(R Z324 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4739 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1627,Z5388,Z1627,Z1627⟩,⟨Z2758,Z6358,Z2758,Z2758⟩⟩,⟨⟨Z596,Z3830,(R (R (R Z7327 u21 21) u47 47) u85 85),Z596⟩,⟨(R Z1197 u85 85),(R Z4825 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5550 u100 100),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),Z6562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z735,Z4134,Z7477,Z735⟩,⟨(R u27 Z1374 27),(R Z4956 u100 100),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2304 101),Z5851,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3179,(R (R Z6780 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6948,(R u65 Z126 65)⟩,⟨Z905,Z4510,Z7649,Z905⟩,⟨Z1535,Z5181,Z1535,Z1535⟩,⟨(R u116 Z2578 116),Z6236,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z390,Z3661,(R (R Z7095 u21 21) u85 85),Z390⟩,⟨(R u116 Z1034 116),(R (R Z4764 u8 8) u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1656 u128 128),Z5437,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2794,(R Z6398 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z648,Z3875,(R Z7357 u47 47),Z648⟩,⟨Z1232,(R (R Z4849 u8 8) u100 100),Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z5601,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z6662,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4206,(R (R (R Z7500 u21 21) u85 85) u128 128),Z765⟩,⟨(R u91 Z1393 91),Z5081,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R Z3208 u128 128),(R Z6805 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3276,(R (R Z6858 u47 47) u104 104),(R u1 Z11 1)⟩,⟨Z796,(R Z4298 u56 56),Z7555,Z796⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨Z2424,Z6038,Z2424,Z2424⟩⟩,⟨⟨(R Z191 u100 100),Z3495,Z6986,(R Z191 u100 100)⟩,⟨Z933,Z4614,(R Z7758 u128 128),Z933⟩,⟨(R u27 Z1558 27),Z5221,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R u99 Z2630 99) 116),Z6286,(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3747,(R Z7136 u128 128),(R u10 Z471 10)⟩,⟨Z1137,(R Z4790 u8 8),Z1137,Z1137⟩,⟨Z1831,(R Z5472 u100 100),Z1831,Z1831⟩,⟨Z2839,(R (R Z6438 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z684 10),(R Z4026 u8 8),(R (R Z7411 u21 21) u85 85),(R u10 Z684 10)⟩,⟨Z1253,(R Z4884 u8 8),Z1253,Z1253⟩,⟨(R (R Z2193 u44 44) u47 47),Z5736,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6720,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3343,(R (R Z6888 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z815,Z4394,(R (R (R Z7583 u21 21) u47 47) u85 85),Z815⟩,⟨Z1503,Z5131,Z1503,Z1503⟩,⟨(R u108 Z2462 108),(R Z6082 u47 47),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z287,Z3564,(R Z7035 u128 128),Z287⟩,⟨(R u91 Z980 91),Z4690,(R Z7835 u47 47),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),(R Z5336 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6318 u104 104),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3792,Z7297,(R u91 Z544 91)⟩,⟨Z1168,(R (R Z4809 u8 8) u56 56),Z1168,Z1168⟩,⟨(R u101 Z1902 101),(R Z5499 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2916 57),Z6510,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z713,Z4094,(R Z7439 u47 47),Z713⟩,⟨(R Z1354 u74 74),Z4904,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2262 108),(R Z5788 u100 100),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),(R Z6747 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3386,Z6930,(R Z87 u74 74)⟩,⟨(R u65 Z859 65),Z4458,(R (R Z7620 u21 21) u85 85),(R u65 Z859 65)⟩,⟨Z1521,Z5163,Z1521,Z1521⟩,⟨Z2560,Z6126,Z2560,Z2560⟩⟩,⟨⟨Z335,Z3616,Z7076,Z335⟩,⟨(R u116 Z1019 116),(R Z4752 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1631,Z5400,Z1631,Z1631⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6370 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z609 108),Z3854,Z7333,(R u108 Z609 108)⟩,⟨Z1202,(R Z4829 u8 8),Z1202,Z1202⟩,⟨(R u101 (R u99 Z1997 99) 101),Z5566,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u121 Z2940 121),(R Z6607 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,(R Z4150 u100 100),(R (R Z7482 u47 47) u128 128),Z751⟩,⟨(R u91 Z1380 91),(R Z5038 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z5862,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3183,Z6787,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z141,Z3445,(R Z6954 u47 47),Z141⟩,⟨Z910,Z4526,(R Z7664 u104 104),Z910⟩,⟨Z1539,(R Z5188 u56 56),Z1539,Z1539⟩,⟨(R u116 Z2582 116),(R (R Z6244 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z400,Z3670,(R (R Z7101 u21 21) u85 85),Z400⟩,⟨Z1106,(R Z4768 u8 8),Z1106,Z1106⟩,⟨Z1712,(R Z5444 u100 100),Z1712,Z1712⟩,⟨Z2802,(R (R Z6405 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z668,Z3882,(R Z7371 u104 104),Z668⟩,⟨Z1237,(R Z4857 u8 8),Z1237,Z1237⟩,⟨(R u121 Z2106 121),(R Z5616 u100 100),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),(R Z6670 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,Z4226,Z7512,Z771⟩,⟨(R u27 Z1398 27),Z5086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R (R Z5978 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3213,(R (R (R Z6810 u21 21) u85 85) u104 104),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3289 u56 56),(R Z6869 u47 47),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4318,(R Z7566 u128 128),(R Z801 u8 8)⟩,⟨(R Z1472 u21 21),Z5110,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2430,(R (R Z6049 u21 21) u85 85),Z2430,Z2430⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3512,(R Z6996 u47 47),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z938 27),Z4642,(R Z7767 u128 128),(R u27 Z938 27)⟩,⟨(R u27 Z1565 27),Z5279,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2677 116),Z6293,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u10 Z480 10),Z3760,(R Z7158 u47 47),(R u10 Z480 10)⟩,⟨Z1141,(R (R Z4795 u8 8) u56 56),Z1141,Z1141⟩,⟨(R u37 Z1880 37),(R Z5477 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2853,(R (R Z6444 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z688 10),(R Z4042 u8 8),(R (R Z7417 u21 21) u85 85),(R u10 Z688 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z5749 u56 56),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6728,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3352,(R Z6896 u47 47),(R u10 (R u1 Z40 1) 10)⟩,⟨Z819,(R Z4407 u56 56),(R (R (R Z7589 u21 21) u85 85) u104 104),Z819⟩,⟨Z1507,Z5136,Z1507,Z1507⟩,⟨(R (R Z2485 u104 104) u128 128),Z6094,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z295,Z3577,Z7056,Z295⟩,⟨Z992,(R Z4714 u56 56),(R Z7846 u47 47),Z992⟩,⟨Z1608,(R Z5359 u56 56),Z1608,Z1608⟩,⟨(R u37 Z2714 37),(R Z6329 u47 47),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3814,(R Z7312 u104 104),(R u91 Z555 91)⟩,⟨Z1181,(R Z4813 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z5506,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2925 57),Z6527,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4106 u56 56),Z7450,(R Z720 u74 74)⟩,⟨(R Z1358 u74 74),(R Z4917 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5812 u56 56),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z3150 121),Z6769,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z6935,(R u1 Z99 1)⟩,⟨Z884,Z4478,(R (R (R Z7625 u21 21) u47 47) u85 85),Z884⟩,⟨Z1526,Z5173,Z1526,Z1526⟩,⟨(R Z2565 u52 52),Z6146,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z350,Z3633,(R (R Z7082 u21 21) u85 85),Z350⟩,⟨Z1026,(R Z4756 u8 8),Z1026,Z1026⟩,⟨Z1640,(R Z5412 u56 56),Z1640,Z1640⟩,⟨Z2780,Z6379,Z2780,Z2780⟩⟩,⟨⟨Z618,Z3861,Z7340,Z618⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4834 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2016,(R Z5581 u56 56),Z2016,Z2016⟩,⟨(R u121 Z2945 121),(R Z6618 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z755,(R Z4174 u56 56),(R (R Z7489 u21 21) u85 85),Z755⟩,⟨(R u91 Z1384 91),Z5060,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z5890,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,(R Z6792 u128 128),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3462,(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z164 u8 8)⟩,⟨Z918,Z4542,Z7676,Z918⟩,⟨Z1543,Z5192,Z1543,Z1543⟩,⟨Z2586,Z6249,Z2586,Z2586⟩⟩,⟨⟨(R Z404 u104 104),Z3692,(R (R (R Z7106 u21 21) u85 85) u128 128),(R Z404 u104 104)⟩,⟨Z1110,(R (R Z4774 u8 8) u100 100),Z1110,Z1110⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,(R (R Z6411 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z672 10),(R Z3974 u8 8),(R Z7383 u47 47),(R u10 Z672 10)⟩,⟨Z1241,(R (R (R Z4864 u8 8) u56 56) u100 100),Z1241,Z1241⟩,⟨(R u10 Z2126 10),(R Z5659 u56 56),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2980 121),(R Z6684 u47 47),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z775,Z4242,Z7525,Z775⟩,⟨(R u27 Z1402 27),Z5090,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R Z5998 u104 104),Z2368,Z2368⟩,⟨Z3257,(R (R Z6816 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R Z6875 u47 47),(R u65 Z24 65)⟩,⟨Z805,Z4346,(R (R Z7572 u21 21) u85 85),Z805⟩,⟨(R Z1494 u85 85),Z5114,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,Z6054,Z2434,Z2434⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3528,(R Z7022 u47 47),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z954 27),(R Z4657 u56 56),(R Z7806 u104 104),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),(R Z5317 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2684 116),(R (R Z6299 u21 21) u85 85),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u10 Z484 10),Z3776,(R Z7164 u47 47),(R u10 Z484 10)⟩,⟨(R Z1145 u85 85),(R Z4800 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1889 101),Z5485,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2857,(R Z6461 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z699,Z4058,(R (R (R Z7422 u21 21) u85 85) u128 128),Z699⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4894 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u99 Z2207 99),(R (R Z5770 u56 56) u100 100),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z3111 57),Z6733,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3373,(R (R Z6919 u21 21) u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨Z824,Z4426,(R (R Z7595 u21 21) u85 85),Z824⟩,⟨Z1511,(R Z5150 u100 100),Z1511,Z1511⟩,⟨(R u57 Z2499 57),Z6106,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z300,Z3591,Z7066,Z300⟩,⟨Z1010,Z4730,Z1010,Z1010⟩,⟨Z1621,Z5372,Z1621,Z1621⟩,⟨(R u101 Z2738 101),(R Z6345 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 Z567 10),Z3820,(R (R Z7321 u21 21) u85 85),(R u10 Z567 10)⟩,⟨Z1193,(R Z4821 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1941 101),(R Z5528 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2930 121),(R Z6550 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z724,Z4118,(R Z7465 u104 104),Z724⟩,⟨(R u27 Z1367 27),(R Z4933 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5847 u56 56),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3172,Z6776,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z6943,(R u65 Z116 65)⟩,⟨Z896,Z4494,(R (R (R Z7632 u21 21) u85 85) u128 128),Z896⟩,⟨Z1531,Z5177,Z1531,Z1531⟩,⟨(R u116 Z2571 116),Z6162,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z382,Z3641,Z7089,Z382⟩,⟨(R u116 Z1030 116),(R Z4760 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1649,Z5424,Z1649,Z1649⟩,⟨Z2788,Z6390,Z2788,Z2788⟩⟩,⟨⟨Z640,Z3866,(R Z7348 u47 47),Z640⟩,⟨Z1228,(R Z4843 u8 8),Z1228,Z1228⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5594 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R Z6627 u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z760,Z4190,(R (R Z7495 u21 21) u85 85),Z760⟩,⟨(R u91 Z1389 91),Z5074,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,Z5954,Z2335,Z2335⟩,⟨Z3204,Z6800,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z175,Z3470,(R (R Z6969 u21 21) u85 85),Z175⟩,⟨Z924,(R Z4566 u100 100),Z7695,Z924⟩,⟨Z1547,Z5207,Z1547,Z1547⟩,⟨(R (R Z2615 u35 35) u52 52),Z6256,(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3716,Z7116,(R u1 Z417 1)⟩,⟨Z1114,(R Z4781 u8 8),Z1114,Z1114⟩,⟨(R (R Z1761 u97 97) u100 100),Z5457,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R Z2828 u56 56),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u10 Z676 10),(R Z3990 u8 8),(R Z7390 u47 47),(R u10 Z676 10)⟩,⟨Z1245,(R Z4870 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2144 108),Z5695,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6704,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z780,Z4258,(R Z7530 u128 128),Z780⟩,⟨(R u91 Z1422 91),Z5095,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,(R Z6010 u47 47),Z2377,Z2377⟩,⟨(R Z3262 u128 128),Z6833,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39955 ok39955)
