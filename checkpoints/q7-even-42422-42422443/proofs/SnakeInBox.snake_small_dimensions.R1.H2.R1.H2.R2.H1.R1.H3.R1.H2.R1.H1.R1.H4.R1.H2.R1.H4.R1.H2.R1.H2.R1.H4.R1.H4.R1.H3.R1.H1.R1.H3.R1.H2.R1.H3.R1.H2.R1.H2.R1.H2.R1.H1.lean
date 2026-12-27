import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s36648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 9445723872015111913552) (lf 57349)) (node (lf 8265006124671624773784) (lf 7084324429206577840156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7084401006900703232156) (lf 9150593984532266614870) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121098313) (lf 6051198665889813790732) (lf 8121098313) (lf 8121098313))) (node (node (lf 11745353863) (lf 3244369) (lf 11745353863) (lf 11745353863)) (node (lf 1342104577880981538) (lf 6641602578033813061672) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1646665) (lf 1112492471449255948) (lf 1646665) (lf 1646665)) (node (lf 70926084202605) (lf 8781641047976964751372) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642899) (lf 1135017065582231619) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 9150620980841263448104) (lf 97318524526761) (lf 97318524526761)) (node (lf 16510541974) (lf 1112503468981616688) (lf 16510541974) (lf 16510541974)) (node (lf 16980549813) (lf 9445471640749164757018) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 9150395792063801491480) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526453) (lf 7084387492795500675124) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 8707529810309797806088) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106302) (lf 8707655926492527198244) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 89070240841860) (lf 3522841) (lf 89070240841860) (lf 89070240841860)) (node (lf 95119098552483) (lf 8265006121918684200988) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 1126030764565946594) (lf 8781343810401557757964) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1225023081257467912) (lf 3318163) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 33538393350181) (lf 8855220874082240544808) (lf 33538393350181) (lf 33538393350181)) (node (lf 12175328519692063703106) (lf 1112485874916261908) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 8657969201) (lf 7674566191972782178324) (lf 8657969201) (lf 8657969201))) (node (node (lf 88520954929289) (lf 7895909108658213191704) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 7084387488397454164012) (lf 434227) (lf 434227)) (node (lf 761947) (lf 14765416540) (lf 761947) (lf 761947)) (node (lf 140754200477940) (lf 8781587012478017601562) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506840682645) (lf 9371810764144247308312) (lf 121506840682645) (lf 121506840682645)) (node (lf 855787295844221082) (lf 9150666023434607001652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345474257) (lf 87970057289736) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590881) (lf 9445723847825856102436) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1220741) (lf 3326245) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 9150620974244193681436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228420168508112928) (lf 1112470480947937288) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 139104127639725) (lf 738667310608580620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915460010125) (lf 9150449844055423057960) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298487368) (lf 806241101060374560) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011731607728) (lf 8781442893991406600212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404369013426366930962) (lf 6346436649659320827928) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9002857885867424759972) (lf 8265096202707324796972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105181121531399715324264476) (lf 1112519963803762768) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2072701) (lf 7674638256163890004000) (lf 2072701) (lf 2072701))) (node (node (lf 2080595991) (lf 9371909843336049639448) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977645) (lf 9298167925027583557696) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069)) (node (lf 141304358969569) (lf 8707854091473201627184) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110511187370117) (lf 3244349) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670245) (lf 7084360459103108497438) (lf 3288670245) (lf 3288670245)) (node (lf 7121298999747529801888) (lf 990890333439754248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332567638062) (lf 8781496932788888633356) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136348821) (lf 3211649) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 8855401018067335692328) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731860) (lf 806241101328810020) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1859795) (lf 1153002877057957908) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 7822194189957278826520) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 9371972904725949218860) (lf 1564839) (lf 1564839)) (node (lf 6510305367) (lf 6493884492663606050824) (lf 6510305367) (lf 6510305367)) (node (lf 141304224522429) (lf 8707800039481580060704) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4362346521) (lf 9298275989428408090648) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472891) (lf 9150611991234194735176) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584145509) (lf 8117504215927661133832) (lf 7584145509) (lf 7584145509)) (node (lf 9482770504547611443392) (lf 14764703832) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 1062970465587003480) (lf 155655)) (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 8855473100950141190230) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13282196226605524254760) (lf 7674512144379207122956) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1425566) (lf 3391829) (lf 1425566) (lf 1425566)) (node (lf 1342130966965370914) (lf 7895981175048344272936) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5973286921) (lf 16577036300) (lf 5973286921) (lf 5973286921)) (node (lf 7584211025) (lf 6936669407425293664276) (lf 7584211025) (lf 7584211025))) (node (node (lf 7895918115861830975622) (lf 1144037459110920259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 9372026945722454507560) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106603545) (lf 1112518862144634928) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298276040562678857908) (lf 103364428267546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521223397525) (lf 8264979098121896673304) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526441) (lf 8265006135112823734324) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 6051225685288554807304) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 114360215797796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 8486403079600620503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819226783) (lf 9150666049822886068324) (lf 12819226783) (lf 12819226783)) (node (lf 68726792429613) (lf 6936696424625011425292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (node (lf 59927477755949) (lf 8264952085320225423400) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315529805) (lf 1112503467102568468) (lf 7315529805) (lf 7315529805)) (node (lf 132507192107217) (lf 8781370836397368541204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349897) (lf 8855139800492854706200) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466531) (lf 7896071249239915102252) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 16577822828) (lf 16846135515) (lf 16846135515)) (node (lf 140754200477880) (lf 8781713113267584204826) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914386137229) (lf 7896161310237346398232) (lf 103914386137229) (lf 103914386137229)) (node (lf 1126004372998078618) (lf 8265006138411358617658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652176) (lf 8707583853505326350344) (lf 140752589652176) (lf 140752589652176)) (node (lf 70926889394241) (lf 114361021104176) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 9298275991627431346204) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 806234502379896840) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127590573) (lf 9445471633052583362572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580074636) (lf 8412616109902717845544) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16107962577) (lf 12013797408) (lf 16107962577) (lf 16107962577)) (node (lf 2023669) (lf 9932832788) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 7379454317788934766616) (lf 120407194837147) (lf 120407194837147)) (node (lf 516153) (lf 8855401020266358947884) (lf 516153) (lf 516153)) (node (lf 139103053766869) (lf 135805524607064) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889361469) (lf 8781442900588476366880) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10805829783) (lf 9150593950447406153752) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311917) (lf 8855473088855513284672) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681061) (lf 8781442887394336833544) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 120958896275516) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 900812293645844612) (lf 3375425) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92919941079177) (lf 8855301933377975222302) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933327044768) (lf 1112519958971924488) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192090799) (lf 129751768203276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 774704902311346204) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 8412724196293774934056) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785941) (lf 936847139790258212) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 8781713109969049321492) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 8855211858086892765208) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023591) (lf 9298239971626505338924) (lf 2023591) (lf 2023591)) (node (lf 6510207007) (lf 630578720528236552) (lf 6510207007) (lf 6510207007)) (node (lf 9445872513900345131228) (lf 1062937480238137376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357631641) (lf 8264852999531353325596) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 9372026963314640552008) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121098343) (lf 990866690986934280) (lf 8121098343) (lf 8121098343)) (node (lf 3293443) (lf 129757136912476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 1153052355081388120) (lf 548899)) (node (lf 15235080355) (lf 9371720694350722990108) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 8855464099248444571744) (lf 4362592287) (lf 4362592287)) (node (lf 909419) (lf 9445399575458545303564) (lf 909419) (lf 909419))) (node (node (lf 5435924489) (lf 3195229) (lf 5435924489) (lf 5435924489)) (node (lf 3288702989) (lf 8855211866882985787432) (lf 3288702989) (lf 3288702989)) (node (lf 630851) (lf 135799081992204) (lf 630851) (lf 630851)) (node (lf 62129856716849) (lf 8117261028144852451348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945329673) (lf 1144052852273938499) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607917) (lf 7084333445201925619756) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 1112510066856788028) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 10335485978) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 7822284261949826400280) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622825) (lf 8855392017465150701620) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 7674539163777948139528) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023841345) (lf 130852890460196) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 8855401011470265925660) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 9150666050922397696102) (lf 35738221944865) (lf 35738221944865)) (node (lf 110016824881924623630434348) (lf 8117288045344570212364) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 59926403915789) (lf 8855274917277769089064) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 806241100657721370) (lf 7315496973) (lf 7315496973)) (node (lf 132507191877809) (lf 90169885884436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828746454143238280) (lf 6198817661073102192664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025198314593337380) (lf 9150449846254446313516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126020867820241050) (lf 17181892736) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599019) (lf 6936714450018637217824) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 9150539907251877609496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 9298194943326812946490) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589553824) (lf 90169080578056) (lf 140752589553824) (lf 140752589553824)) (node (lf 70926084087873) (lf 130853695766576) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 7084306415907579953182) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 846775145363636232) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135037413930598572) (lf 792710506137124876) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062952877763625100) (lf 9298059825442386935848) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 98417028825120) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 140747421515796) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 8412471985918548705304) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 8486511174787770613804) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 1071986465699643500) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 114359947362336) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 855771900802187414) (lf 8855464059666025971736) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810909) (lf 9372026958916594040896) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 8781496930589865377800) (lf 15906676901) (lf 15906676901)) (node (lf 141304224555201) (lf 990895278289256508) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1946263557) (lf 3547567) (lf 1946263557) (lf 1946263557)) (node (lf 101716168319113) (lf 9298167906335885885470) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369674953) (lf 1112470481216372748) (lf 15369674953) (lf 15369674953)) (node (lf 140203773485231) (lf 8117504218126684389388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 864785690951942188) (lf 2080579607) (lf 2080579607)) (node (lf 7583703087) (lf 9298167911833444024360) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206549) (lf 1153019921904435236) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 7674566195271317061658) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 6862972505321892069400) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 8523538463) (lf 9445363544462503018504) (lf 8523538463) (lf 8523538463)) (node (lf 9335178535360133824700) (lf 9445723845626832846880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123705863954585) (lf 7084306414808068325404) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 8855401042256591503444) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121016361) (lf 8707854069482969071624) (lf 8121016361) (lf 8121016361)) (node (lf 3547567) (lf 140753327095916) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9297969746852769595420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 9150666047623862812768) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 84671790792716) (lf 15906726115) (lf 15906726115))) (node (node (lf 3288604681) (lf 3342685) (lf 3288604681) (lf 3288604681)) (node (lf 7315234853) (lf 7084333443002902364200) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 1071955127001006092) (lf 876623) (lf 876623)) (node (lf 70926084186193) (lf 6051252713483388846100) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84628054252196339615170568) (lf 6641530511643681980440) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1080961229026328744) (lf 7084360466799689891884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769369) (lf 13959618640) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 140747824168986) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 8486367048604578218008) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124059) (lf 9150593965840568942644) (lf 4094124059) (lf 4094124059)) (node (lf 70925010313249) (lf 8781343808202534502408) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023743073) (lf 8707800041680603316260) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 9371954881531346681884) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 9372081032898448162936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104396091627) (lf 6493992581253686394892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577765) (lf 8265006128515753967656) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 936847139119169562) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 96766955749396) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 32437673631771) (lf 8486213926217247342616) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 8855337969871575646252) (lf 103916265447573) (lf 103916265447573)) (node (lf 105180088500219139439820828) (lf 1112510068198965328) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17114816731) (lf 8117306070738196004896) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414155484147122316) (lf 8486466127796380549144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 8855392024062220468288) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 8707601867903835865096) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 8707800048277673082928) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4899282953) (lf 3359035) (lf 4899282953) (lf 4899282953)) (node (lf 15503581351) (lf 8264916051025648255006) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 936847137911209992) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574767) (lf 103363488743436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 8855392010868080934952) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739747986) (lf 1112518861070893088) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023603) (lf 8781587009179482718228) (lf 2023603) (lf 2023603))) (node (node (lf 981886983818403986) (lf 9297915701458217795608) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 9371954890327439704108) (lf 2023609) (lf 2023609)) (node (lf 1008927827197329564) (lf 5460866824533992112136) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719085) (lf 130852622024736) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346527) (lf 9150620972045170425880) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899516968988) (lf 8855401035659521736776) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135255904018658) (lf 129751499767816) (lf 135255904018658) (lf 135255904018658)) (node (lf 9482770506747171700960) (lf 120960238452816) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10470137988) (lf 3293515) (lf 10470137988) (lf 10470137988)) (node (lf 792726454291169416) (lf 9150666011339979096094) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14228717700) (lf 806234502648332300) (lf 14228717700) (lf 14228717700)) (node (lf 1144046262788341934) (lf 990868890010189836) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671562903) (lf 1080962874132160564) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 9150611973642008690728) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401683) (lf 12013928496) (lf 5973401683) (lf 5973401683)) (node (lf 16712114389) (lf 6936714446720102334490) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477261) (lf 8264952076524132401176) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 8855446057362144362542) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 96768029491236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454621) (lf 8855193845887406506012) (lf 123708011454621) (lf 123708011454621)) (node (lf 103915996946589) (lf 9150611997831264501844) (lf 103915996946589) (lf 103915996946589)) (node (lf 7584129065) (lf 9445795890026731372552) (lf 7584129065) (lf 7584129065)) (node (lf 3227913) (lf 1071971067906162768) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8781713142954398154832) (lf 155653)) (node (lf 1008911880453079196) (lf 7379472334386467536924) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697964) (lf 9371954913417183887446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121098281) (lf 6493920523659648335884) (lf 8121098281) (lf 8121098281))) (node (node (lf 11678236806) (lf 3260753) (lf 11678236806) (lf 11678236806)) (node (lf 1342130966160048162) (lf 6862963506918730334248) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5973352521) (lf 9395658764) (lf 5973352521) (lf 5973352521)) (node (lf 62129856946257) (lf 9445723834631716569100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 1080981565829988419) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 9371981909726180720680) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254360342678) (lf 990890336124108848) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547861) (lf 96767358402586) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569877) (lf 9297969744653746339864) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622761) (lf 8264979113515059462196) (lf 12416622761) (lf 12416622761)) (node (lf 6510288977) (lf 8781316786604770230280) (lf 6510288977) (lf 6510288977)) (node (lf 1153061709118619838) (lf 103365099356196) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 8855301932278463594524) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 9372081019704308629600) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 9445426597056309575692) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 9150368779262130241576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 12013699092) (lf 1925339) (lf 1925339)) (node (lf 7583965233) (lf 720657310145576980) (lf 7583965233) (lf 7583965233))) (node (node (lf 88520954912905) (lf 8264843990133075312664) (lf 88520954912905) (lf 88520954912905)) (node (lf 483379) (lf 8264979109117012951084) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 16577691740) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 1153006175592841242) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638221) (lf 8855337958876459368472) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004373065261234) (lf 9298239976024551850036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890896033) (lf 7674566185375712411656) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590849) (lf 9445795905419894161444) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 9150666010240467468316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421857) (lf 806229004821676040) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104396091621) (lf 8117306059743079727116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237074) (lf 3482023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304812884133) (lf 9298023796645367906344) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 1112485875721568288) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011597390000) (lf 103364025614356) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404369013426501148690) (lf 6420223625954293252120) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9002857885867424759956) (lf 8855392013067104190508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890978005) (lf 1153035865829670992) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727732019293) (lf 792721501253402656) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10551816850933027127318) (lf 8412724187497681911832) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221977629) (lf 9371954901322555981888) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 792708307113869320) (lf 7852630117) (lf 7852630117)) (node (lf 141304358904001) (lf 8781641067768174051376) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110512261243017) (lf 3277117) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751766537) (lf 8855247890182446678046) (lf 2751766537) (lf 2751766537)) (node (lf 9445602264933595545776) (lf 1062947927477813256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361574202983892762670) (lf 114358605185036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6641530511650192507012) (lf 3277185) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 9150548923247225389096) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 846775147242684452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 8707854076080038838292) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 7895981166252251250712) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 8855473077860397006892) (lf 1564823) (lf 1564823)) (node (lf 6510272591) (lf 6936606350433440595976) (lf 6510272591) (lf 6510272591)) (node (lf 139104664527069) (lf 8781587015776552484896) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830169) (lf 9372062965723380514840) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665325) (lf 8855473093253559795784) (lf 103916399665325) (lf 103916399665325)) (node (lf 8121016421) (lf 8707800026287440527368) (lf 8121016421) (lf 8121016421)) (node (lf 9482761497348356702400) (lf 15838576728) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286727) (lf 3457297) (lf 1153042459476590680) (lf 286727)) (node (lf 303139) (lf 8855211860285916020764) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 9150666042126304673878) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 666609716570521612) (lf 1925227) (lf 1925227))) (node (node (lf 11678236806) (lf 3227993) (lf 11678236806) (lf 11678236806)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 936847138179645452) (lf 14027399305) (lf 14027399305)) (node (lf 7584210993) (lf 84672327663636) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 1080990361923141699) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 9298275998224501112872) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 12617932860) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 8117414153830718210074) (lf 991351) (lf 991351))) (node (node (lf 88521223397517) (lf 8855274908481676066840) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 8855301945472603127860) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 6493947543058389352456) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 11006574628) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1409392645) (lf 3293467) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 9150485866255372320796) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 9298240002412830916708) (lf 17114325167) (lf 17114325167)) (node (lf 110016824881924623630630988) (lf 87970325725196) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 59926672416781) (lf 8855247895680004816936) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448781) (lf 1062947928283119636) (lf 5436448781) (lf 5436448781)) (node (lf 132507192107185) (lf 9445453623052120358932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6789122479188201341064) (lf 9150287705672744402968) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 15973376110) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 9445795899922336022554) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 8265096191712208519192) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 9298023806540972556346) (lf 1548349) (lf 1548349)) (node (lf 123709823778976) (lf 8781370829800298774536) (lf 123709823778976) (lf 123709823778976)) (node (lf 70926621089889) (lf 11811881008) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 11342766243) (lf 9372062967922403770396) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 1112479277041090568) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135039063399416036) (lf 6936768482219049484300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062952877965025444) (lf 8486403086197690269736) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167571) (lf 16577200160) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 120956211920916) (lf 2056437) (lf 2056437))) (node (node (lf 120409073885339) (lf 7822176175558769311768) (lf 120409073885339) (lf 120409073885339)) (node (lf 466967) (lf 9150548925446248644652) (lf 466967) (lf 466967)) (node (lf 121510733455517) (lf 130853897093208) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366109) (lf 103364830920736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819112095) (lf 9298167903037351002136) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311901) (lf 9150620994035402981440) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789605) (lf 103363220307976) (lf 15369789605) (lf 15369789605)) (node (lf 141304224751809) (lf 129754989428796) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 900812294652502150) (lf 3408193) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318121824393) (lf 9298023791147809767454) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 1153019920025387016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192058031) (lf 130851279847436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 864776894858919964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 8486511172588747358248) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 98417297260580) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 9445795896623801139220) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 9150359763266782461976) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023575) (lf 9372026947921477763116) (lf 2023575) (lf 2023575)) (node (lf 8523620383) (lf 8117197971152999383048) (lf 8523620383) (lf 8523620383)) (node (lf 9445872513900345131196) (lf 1071944679627096096) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 106113677910173) (lf 8855148809891132719132) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 9372062992111659581512) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584145481) (lf 1062924286098604040) (lf 7584145481) (lf 7584145481)) (node (lf 3318163) (lf 130856648556636) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 8781713149551467921500) (lf 9518817198302440767492)) (node (lf 1017911383462019235) (lf 6862999529118679597084) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9150612004428334268512) (lf 8523358271) (lf 8523358271)) (node (lf 876643) (lf 5903651734897633214476) (lf 876643) (lf 876643))) (node (node (lf 3288604685) (lf 3244381) (lf 3288604685) (lf 3288604685)) (node (lf 7315267629) (lf 9150359772062875484200) (lf 7315267629) (lf 7315267629)) (node (lf 745549) (lf 1112510063635562508) (lf 745549) (lf 745549)) (node (lf 8657969261) (lf 8707556838504631844884) (lf 8657969261) (lf 8657969261))) (node (node (lf 48930482233353) (lf 5829873772398985314328) (lf 48930482233353) (lf 48930482233353)) (node (lf 132504104607913) (lf 8264925065921484406828) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 1071960077420576828) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 120956614574106) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186389) (lf 7896071238244798824472) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622809) (lf 8855401024664405458996) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 693629115311538184) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023808625) (lf 140748495257636) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 9371909845535072895004) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 9298276037806919712880) (lf 70922862567473) (lf 70922862567473)) (node (lf 110016824868412175078228012) (lf 8707583855704349605900) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59927477723149) (lf 9297996775047603634216) (lf 59927477723149) (lf 59927477723149)) (node (lf 663631) (lf 1112485875318915098) (lf 663631) (lf 663631)) (node (lf 141303419347153) (lf 7674584206371291693076) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 828750302635278472) (lf 7084261376612771282968) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337364) (lf 9298023798844391161900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 114361222496336) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 90170691190816) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 9298113859841822457880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 9298239979323086733370) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 7674584199774221926408) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148659695712) (lf 140749300564016) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 2751537159) (lf 3424565) (lf 2751537159) (lf 2751537159)) (node (lf 11745419427) (lf 7379454321087469649950) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 1112492471180820488) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135039063399366828) (lf 8117360102938608271372) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488437388) (lf 9371846801737359360040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 990890335050367008) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 936830092259754004) (lf 2056439) (lf 2056439))) (node (node (lf 837756402579759250) (lf 8486258962213521129496) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 8855446056262632734764) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 1112519965682810988) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768189) (lf 10738139168) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1318945) (lf 9150611964845915668504) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 9298276011418640646208) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 114358336749576) (lf 16443547813) (lf 16443547813)) (node (lf 141303956250849) (lf 1071960072789884988) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 3020136461) (lf 3162443) (lf 3020136461) (lf 3020136461)) (node (lf 101716705222793) (lf 9298185920734395400222) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295834757) (lf 1112473779751305228) (lf 14295834757) (lf 14295834757)) (node (lf 1144046262788374758) (lf 8707800028486463782924) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838675991) (lf 1008900880973979692) (lf 5838675991) (lf 5838675991)) (node (lf 3288703017) (lf 9371954888128416448552) (lf 3288703017) (lf 3288703017)) (node (lf 16443416725) (lf 1153057305299779620) (lf 16443416725) (lf 16443416725)) (node (lf 7852433461) (lf 720660608680460314) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 6862999526919656341528) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932333449294) (lf 5682263782215928414216) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 9445872510601273245884) (lf 8781713116566119088160) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123708011454623) (lf 7379454319987958022172) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 9150548947436481200212) (lf 106115557073053) (lf 106115557073053)) (node (lf 6912811049) (lf 8781641045777941495816) (lf 6912811049) (lf 6912811049)) (node (lf 3383707) (lf 140753461313646) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 7084387479601361141788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9298240000213807661152) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 7674539165976971395084) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436088329) (lf 3162463) (lf 5436088329) (lf 5436088329)) (node (lf 4094009357) (lf 8264925063722461151272) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 1153057303689166860) (lf 745539) (lf 745539)) (node (lf 70926084186161) (lf 6493974571253223391252) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84628054252200188107210760) (lf 6862891440528599253016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080969475564880044) (lf 8264952087519248678956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103972048137830297584074776) (lf 16577593424) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8658034777) (lf 936833390794637338) (lf 8658034777) (lf 8658034777))) (node (node (lf 121508719730843) (lf 8855301930079440338968) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 9298167918430513791028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010280529) (lf 9445426594857286320136) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023743041) (lf 8781587017975575740452) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 806221308240166920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507057873069) (lf 6936714439023520940044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 3260783) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915728511117) (lf 8412580081105698816040) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223439) (lf 1112503467505221658) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837136) (lf 7674638249566820237332) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10404224882845128286226) (lf 8855148807692109463576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 9150485875051465343020) (lf 101716973625493) (lf 101716973625493)) (node (lf 105181121531399715726983196) (lf 1062963873282097232) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114816699) (lf 8707601881097975398432) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615890572) (lf 8855401009271242670104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064438813) (lf 8855401031261475225664) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 8781388844198808289288) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002337) (lf 8781587024572645507120) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 8486276979910565527582) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 1112503466297262088) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438324327) (lf 846753701665669132) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 9150539916047970631720) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1112519960582537248) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 990873288056700948) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621714) (lf 9371702677753190219800) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 8486529189186280128556) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520860) (lf 5682227753418909384712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 140748226822176) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830175) (lf 9150666008041444212760) (lf 6509830175) (lf 6509830175)) (node (lf 106115557187765) (lf 8855446071655795523656) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365720846502) (lf 130851011411976) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770506747171700928) (lf 129756331606096) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11543879812) (lf 3342667) (lf 11543879812) (lf 11543879812)) (node (lf 828755251310133384) (lf 9298239963929923944478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15302459524) (lf 806241099718197260) (lf 15302459524) (lf 15302459524)) (node (lf 1144045712696983726) (lf 1062926485121859596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893319) (lf 900825483422752832) (lf 10268893319) (lf 10268893319)) (node (lf 7583703081) (lf 9298185926231953539112) (lf 7583703081) (lf 7583703081)) (node (lf 16510542034) (lf 11812134960) (lf 16510542034) (lf 16510542034)) (node (lf 16712114357) (lf 90170288537626) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 8412526029114077249560) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120705081) (lf 8486529190285791756334) (lf 8120705081) (lf 8120705081)) (node (lf 6510321753) (lf 7674512142180183867400) (lf 6510321753) (lf 6510321753)) (node (lf 141304358985967) (lf 7674638258362913259556) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123708011454617) (lf 9150341751067296202780) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 9150666041026793046100) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121000009) (lf 9445804897225986129928) (lf 8121000009) (lf 8121000009)) (node (lf 3260681) (lf 1153035862406791248) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 9445795929609149972560) (lf 286725)) (node (lf 1008911880453079192) (lf 7822194192156302082076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697948) (lf 8855464093750886432854) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7583899689) (lf 6936642381429482881036) (lf 7583899689) (lf 7583899689))) (node (node (lf 1294470) (lf 3293521) (lf 1294470) (lf 1294470)) (node (lf 1342130966965370924) (lf 7084324435803647606824) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 48933703852041) (lf 12013633548) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946225) (lf 9445795892225754628108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 1080987063388209219) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 9150666016837537234984) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1112510066051481648) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 7674638252865355120666) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 9371756720948718764056) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622745) (lf 8855274923874838855732) (lf 12416622745) (lf 12416622745)) (node (lf 8657838169) (lf 9445399573259522048008) (lf 8657838169) (lf 8657838169)) (node (lf 1153061708850118846) (lf 8707709969688055742500) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 872488965) (lf 3195163) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 9298023790048298139676) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 8855473108646722584676) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 6051252709085342334988) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416805) (lf 6862999535715749363752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1917146) (lf 16577101844) (lf 1917146) (lf 1917146)) (node (lf 70926083956785) (lf 8117288049742616723476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482931) (lf 8855274919476792344620) (lf 1482931) (lf 1482931)) (node (lf 745499) (lf 15838576691) (lf 745499) (lf 745499)) (node (lf 1153058410315284664) (lf 8707854079378573721626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 9150485864056349065240) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 9372026952319524274228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 720650713075810312) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889525345) (lf 103365904662576) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 9298239962830412316700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744829) (lf 1112473779482869768) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507057823917) (lf 8707601870102859120652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130303739076749) (lf 9371810772940340330536) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 846775146974248992) (lf 15034097864) (lf 15034097864)) (node (lf 958547) (lf 8117414150532183326740) (lf 958547) (lf 958547))) (node (node (lf 87421711769747) (lf 6862945483724127797272) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002839869819446395028) (lf 9150539918246993887276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218715) (lf 1153057308252569680) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 8117360113933724549152) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805829787) (lf 8486511163792654336024) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 8855464081656258527296) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 8117360100739585015816) (lf 7315693605) (lf 7315693605)) (node (lf 141304358772929) (lf 114361826410556) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 756688309476966532) (lf 3326269) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288670217) (lf 7084387480700872769566) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545760) (lf 1112518859460280328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090855) (lf 9395961868) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822122132367603810436) (lf 3309953) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 9298122875837170237480) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262711230484) (lf 12013830180) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1728691) (lf 8781641052375011262484) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 8264916047727113371672) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 9150620983040286703660) (lf 2023615) (lf 2023615)) (node (lf 8523620439) (lf 76974940848136) (lf 8523620439) (lf 8523620439)) (node (lf 139104664527037) (lf 9445669802431304302624) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6510092321) (lf 9372080980121890029592) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021045) (lf 9150620998433449492552) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040457) (lf 8781587002582412951560) (lf 6913040457) (lf 6913040457)) (node (lf 3227907) (lf 15972810840) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 1071986461069115480) (lf 286739)) (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 9298239994716249522262) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 8117234002149041668108) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214699017) (lf 3277145) (lf 2214699017) (lf 2214699017)) (node (lf 3288703013) (lf 8412490009113151242280) (lf 3288703013) (lf 3288703013)) (node (lf 13960290440) (lf 1112503466565697548) (lf 13960290440) (lf 13960290440)) (node (lf 70926084202577) (lf 7674539170375017906196) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18143619751945) (lf 1144046255204073539) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 9372062974519473537064) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348761) (lf 16577429564) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040503) (lf 8781496940485470027802) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638235) (lf 9297996766251510611992) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 9298023803242437673012) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 6936669400828223897608) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 120957285662756) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 8855392004271011168284) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9372026978707803340900) (lf 17114325151) (lf 17114325151)) (node (lf 110016824881924623630630956) (lf 7674566187574735667212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (node (lf 33538124849165) (lf 9297969753449839362088) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315628109) (lf 1071955127537877012) (lf 7315628109) (lf 7315628109)) (node (lf 141303419363537) (lf 6493992585651732906004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 720660063086346376) (lf 9297861658262689251352) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 8486367059599694495788) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 16577839214) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 9445804907121590779930) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730837) (lf 8486457120597125791768) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 9298167921729048674362) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589652128) (lf 9445453616455050592264) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926621089857) (lf 120958090969136) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1237127) (lf 3326251) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 9372080982320913285148) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 806241099449761800) (lf 106115557171377) (lf 106115557171377)) (node (lf 1080994218402152620) (lf 96766418878476) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693858444) (lf 8855337967672552390696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 936847139521822752) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 129752305074196) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 7895963151853741735960) (lf 102815008776339) (lf 102815008776339)) (node (lf 516119) (lf 9371909854331165917228) (lf 516119) (lf 516119)) (node (lf 139103053766813) (lf 140749501890648) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 8117414157129253093408) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10671579287) (lf 9371954879332323426328) (lf 10671579287) (lf 10671579287)) (node (lf 33538661785629) (lf 9150666030031676768320) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443613413) (lf 846751502642413576) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686305) (lf 130854501072956) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 900812294652502148) (lf 3440961) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716705222821) (lf 8855401012569777553438) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 1153057303420731400) (lf 680003) (lf 680003)) (node (lf 140203907735727) (lf 140746884644876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 1008892084880957468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 8855446054063609479208) (lf 3288719401) (lf 3288719401)) (node (lf 16443482325) (lf 1062947929356861476) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 6051252716781923729434) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 9297933715856727310360) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8523571287) (lf 8707493781512778776584) (lf 8523571287) (lf 8523571287)) (node (lf 9445872513900345000124) (lf 1153009474127724576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123705863954589) (lf 9371657643955939688476) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138605) (lf 8265105231896812109908) (lf 106115557138605) (lf 106115557138605)) (node (lf 7584145449) (lf 1071931485487562760) (lf 7584145449) (lf 7584145449)) (node (lf 3326211) (lf 140752253354076) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 9445804943405474496604) (lf 1106053)) (node (lf 1351717) (lf 7084360458003596869660) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 8855473106447699329120) (lf 4228341791) (lf 4228341791)) (node (lf 1007723) (lf 6493947545257412608012) (lf 1007723) (lf 1007723))) (node (node (lf 5436088333) (lf 3277149) (lf 5436088333) (lf 5436088333)) (node (lf 4094009381) (lf 9297933724652820332584) (lf 4094009381) (lf 4094009381)) (node (lf 876621) (lf 1062947927746248716) (lf 876621) (lf 876621)) (node (lf 7584194641) (lf 8781343814799604269076) (lf 7584194641) (lf 7584194641))) (node (node (lf 84626873552489231146975240) (lf 6198808653873847435288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 864788446912544936) (lf 9371729710346070769708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287332377) (lf 13959299123) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 129752707727386) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230805) (lf 8265006119719660945432) (lf 121506572230805) (lf 121506572230805)) (node (lf 9150449853405299277976) (lf 8412724202890844700724) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 8117261021547782684680) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 936838888352776228) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 8855446047466539712540) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567457) (lf 9372063014101892137072) (lf 70922862567457) (lf 70922862567457)) (node (lf 110016824881924623227781164) (lf 8781370831999322030092) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 103915728511141) (lf 7822284270745919422504) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 12013748250) (lf 7449747535) (lf 7449747535)) (node (lf 141303419347121) (lf 8117306064141126238228) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828750302635262088) (lf 7822131139562495524888) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 93091568007182266614972436) (lf 9371810775139363586092) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 135803645395024) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 7674584212968361459744) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 9371900836136794882072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 9372026955618059157562) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 738665111585325064) (lf 15772459235) (lf 15772459235)) (node (lf 116061638510497148122693696) (lf 936845485422542896) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 22541666164743) (lf 3506485) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515811) (lf 8855193846986918133790) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 12013600776) (lf 141300197728433) (lf 141300197728433)) (node (lf 1957999) (lf 8707655913298387664908) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1112510064977739808) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8117504222524730900500) (lf 2023651) (lf 2023651))) (node (node (lf 981871590655615122) (lf 8855193843688383250456) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 9150593961442522431532) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 1153051258992459884) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 120957017227296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214846489) (lf 9298185917435860516888) (lf 2214846489) (lf 2214846489)) (node (lf 95507501207548606221221916) (lf 9372062987713613070400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1099008066820260004) (lf 9127526408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956250817) (lf 8781641074365243818044) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9887797121271134789636) (lf 3195211) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 6789194545579406164104) (lf 8855473070163815612446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15369576581) (lf 806232303625043980) (lf 15369576581) (lf 15369576581)) (node (lf 1080995317913796782) (lf 8781587004781436207116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838725143) (lf 1035922479140855852) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 8486529186987256873000) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 846775148047990832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 8117288053041151606810) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477269) (lf 7084360455804573614104) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639541) (lf 8855301942174068244526) (lf 8120639541) (lf 8120639541)) (node (lf 12913153246644708950046) (lf 6051198663690790535176) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 2089087) (lf 9445795903220870905888) (lf 2089087) (lf 2089087))) (node (node (lf 106113677893785) (lf 8412471988117571960860) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 8855446078252865290324) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121098341) (lf 9445723832432693313544) (lf 8121098341) (lf 8121098341)) (node (lf 3178761) (lf 990906273405534288) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 8855274910680699322396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 9372026976508780085344) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 693631314334793740) (lf 16040943843) (lf 16040943843))) (node (node (lf 5436219401) (lf 3211615) (lf 5436219401) (lf 5436219401)) (node (lf 7315365933) (lf 8412499016312405999656) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 806232304161914900) (lf 876611) (lf 876611)) (node (lf 62129722499121) (lf 6936696429023057936404) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954929301) (lf 7084252369413516525592) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564880040) (lf 8855247897879028072492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 103972048137830297449857048) (lf 1466456) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643749955258445950812216) (lf 8117504225823265783834) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88521223348365) (lf 9150449835259330035736) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559963) (lf 9371954894725486215220) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 6493974564656153624584) (lf 53332287299617) (lf 53332287299617)) (node (lf 70927023611969) (lf 9445669804630327558180) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1155205) (lf 3260709) (lf 1155205) (lf 1155205)) (node (lf 6641602578041397330052) (lf 9150611967044938924060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288176160) (lf 1112466082901360648) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139104127639781) (lf 90169349013516) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304812916909) (lf 8486367057400671240232) (lf 130304812916909) (lf 130304812916909)) (node (lf 7583965263) (lf 1153057304628690970) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837104) (lf 792714904183635988) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404368998033204142098) (lf 9150296712871999160344) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 9371846803936382615596) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121531399715726917660) (lf 1112518864292118608) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846250171) (lf 8781388857392947822624) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 8855446067257749012544) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772442787) (lf 9445471630853560107016) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002305) (lf 990888681219489840) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 8855211861385427648542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 98415418212360) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438291503) (lf 8117414146134136815628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (node (lf 131404458762415) (lf 8265105207707556298792) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327672078421) (lf 1153019921635999776) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056403) (lf 1062930883168370708) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 8855464070661142249516) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 5903588682303826657288) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 936836689329520672) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342732825) (lf 9298239960631389061144) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187757) (lf 8486529204579442917448) (lf 106115557187757) (lf 106115557187757)) (node (lf 135255434215590) (lf 140746616209416) (lf 135255434215590) (lf 135255434215590)) (node (lf 9482770506747171569856) (lf 130855843250256) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11544002701) (lf 3178833) (lf 11544002701) (lf 11544002701)) (node (lf 828759099802173576) (lf 9372026940224896368670) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125358554284164) (lf 1112485874379390988) (lf 125358554284164) (lf 125358554284164)) (node (lf 1974385) (lf 1071933684510818316) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 1008916274136809539) (lf 14429659287) (lf 14429659287)) (node (lf 7583834161) (lf 9371972902526925963304) (lf 7583834161) (lf 7583834161)) (node (lf 135254360342678) (lf 16577331248) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980549861) (lf 7674584209669826576410) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384602653) (lf 8486313005409049673752) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825541145) (lf 9150611976940543574062) (lf 3825541145) (lf 3825541145)) (node (lf 6510321745) (lf 666607517547266056) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887615) (lf 792723700276658212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 864779649745649816) (lf 6641602571436743295004) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971869) (lf 9372026969911710318676) (lf 139100905971869) (lf 139100905971869)) (node (lf 8120999977) (lf 5682263784414951669772) (lf 8120999977) (lf 8120999977)) (node (lf 3293449) (lf 8707854109065387671632) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 9445804936808404729936) (lf 548869)) (node (lf 1008911880453062808) (lf 7895981168451274506268) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401632412) (lf 9150611998930776129622) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8120770601) (lf 81373255860236) (lf 8120770601) (lf 8120770601))) (node (node (lf 1425542) (lf 3342673) (lf 1425542) (lf 1425542)) (node (lf 1342130966965354530) (lf 7822194198753371848744) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436416009) (lf 9396215820) (lf 5436416009) (lf 5436416009)) (node (lf 8657969263) (lf 5903651739295679725588) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429642887) (lf 1117015860944044099) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 9298239969427482083368) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882133) (lf 1062947930162167856) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443416757) (lf 8117360110635189665818) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736280076) (lf 7084387477402337886232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 6510288929) (lf 5903651732698609958920) (lf 6510288929) (lf 6510288929)) (node (lf 1148555360443678910) (lf 8781496945983028166692) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 9371810766343270563868) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 9150621013826612281444) (lf 17114325179) (lf 17114325179)) (node (lf 62129722662957) (lf 6493974566855176880140) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 33538393350157) (lf 7084360464600666636328) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241787981) (lf 936847138716516372) (lf 6241787981) (lf 6241787981)) (node (lf 141303419363565) (lf 8707583860102396117012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715094446217) (lf 8486204919017992585240) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 9297996777246626889772) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 15839158380) (lf 14832853203) (lf 14832853203)) (node (lf 136905708437688) (lf 9445723842328297963546) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719763613) (lf 9371846792941266337816) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126003273486450842) (lf 9298276004821570879540) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345375905) (lf 8117288043145546956808) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889525313) (lf 8707709976285125509168) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 9372026939125384740892) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 806232303356608520) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104396091565) (lf 8781388846397831544844) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371656237060) (lf 3539315) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304812884109) (lf 7896107275837910876200) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107839688) (lf 1112492472791433248) (lf 16107839688) (lf 16107839688)) (node (lf 111830139851395718072385586) (lf 114359142055956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 7084306412609045069848) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857884217955877012) (lf 8265105209906579554348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890977949) (lf 129754385449048) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492541) (lf 8707655924293503942688) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014166282395) (lf 8855446045267516456984) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 9298185939426093072448) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676963) (lf 8707655911099364409352) (lf 15906676963) (lf 15906676963)) (node (lf 141304224751857) (lf 12617187388) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 900803497552822404) (lf 3350935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318121824421) (lf 9297996769550045495326) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 1071955126732570632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203907735787) (lf 120955675049996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309074) (lf 774702703288090648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 9371909852132142661672) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 16577232932) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 9445723839029763080212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 8412490000317058220056) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 9150666019036560490540) (lf 1368215) (lf 1368215)) (node (lf 6510272543) (lf 7674476113383164837896) (lf 6510272543) (lf 6510272543)) (node (lf 139104127525053) (lf 990879885126467616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87046201075363972919820312) (lf 7895918118056491204636) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399599773) (lf 9150666034429723279432) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040425) (lf 9445669789237164769288) (lf 6913040425) (lf 6913040425)) (node (lf 3260675) (lf 17180917848) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 1153051255569743960) (lf 548883)) (node (lf 15235063971) (lf 9297933718055750565916) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 9372026971011221946454) (lf 4362592303) (lf 4362592303)) (node (lf 893035) (lf 8781316788803793485836) (lf 893035) (lf 893035))) (node (node (lf 3288440841) (lf 3178845) (lf 3288440841) (lf 3288440841)) (node (lf 4094042157) (lf 8486276985408123666472) (lf 4094042157) (lf 4094042157)) (node (lf 647245) (lf 98415686647820) (lf 647245) (lf 647245)) (node (lf 70926084202545) (lf 693635712381304852) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 48930482233365) (lf 1144050653250650179) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833321) (lf 9372080988917983051816) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882121) (lf 103366106218556) (lf 66526426882121) (lf 66526426882121)) (node (lf 974935) (lf 114359544709146) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 9371783742546483036184) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 8855337974269622157364) (lf 12416524441) (lf 12416524441)) (node (lf 53332555800657) (lf 84671522357256) (lf 53332555800657) (lf 53332555800657)) (node (lf 70927023841377) (lf 129753378816036) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 8265105201110486532124) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9298276031209849946212) (lf 1581121) (lf 1581121)) (node (lf 110016382146554406048989228) (lf 720652912099065868) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (node (lf 59927477723173) (lf 7084387486198430908456) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755149) (lf 806232304564568090) (lf 6241755149) (lf 6241755149)) (node (lf 141303419363505) (lf 6936714443421567451156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302635278484) (lf 9371648634557661675544) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661720085) (lf 8855301941074556616748) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846119067) (lf 17181335680) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 6493992592248802672672) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 8855392002071987912728) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 9298185936127558189114) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214430625952) (lf 6936714436824497684488) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926620958785) (lf 129754184122416) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1368199) (lf 3211569) (lf 1368199) (lf 1368199)) (node (lf 11342766215) (lf 6862945487022662680606) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 1112485874110955528) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135039063399415980) (lf 7674638245168773726220) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062952877965025420) (lf 9150485872852442087464) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 1112503467907874848) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 130851816718356) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 8264898033328603856920) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730989123072213014) (lf 8412724198492798189612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 1071977669606621276) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 8781496943784004911136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12819095707) (lf 8486529178191163850776) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810925) (lf 9298239982621621616704) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8117414143935113560072) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686273) (lf 140750105870396) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 8855446048566051340318) (lf 97318121808009) (lf 97318121808009)) (node (lf 811075) (lf 806225706555179020) (lf 811075) (lf 811075)) (node (lf 131407411994799) (lf 936825694213242892) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 774706001822973982) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 9150593959243499175976) (lf 4362477615) (lf 4362477615)) (node (lf 14832803989) (lf 1071955128611618852) (lf 14832803989) (lf 14832803989)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 9371720692151699734552) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 8523538511) (lf 8781280757807751200776) (lf 8523538511) (lf 8523538511)) (node (lf 9445872513899808129212) (lf 8707854082677108604960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 106113677910169) (lf 6346436651858344083484) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 8412679184486756958292) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121016393) (lf 1152996279988191240) (lf 8121016393) (lf 8121016393)) (node (lf 3514795) (lf 130857722298476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 9445804952201567518828) (lf 1204357)) (node (lf 55528894308389) (lf 8855247889082935050268) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 9298194964217533874272) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 6936669403027247153164) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 3293533) (lf 5436219405) (lf 5436219405)) (node (lf 3020201997) (lf 9371720700947792756776) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 1112518859728715788) (lf 745551) (lf 745551)) (node (lf 7584194609) (lf 9445426601454356086804) (lf 7584194609) (lf 7584194609))) (node (node (lf 84628054252200188107210772) (lf 6346382606463792283672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827497320616) (lf 6862999537914772619308) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526426865689) (lf 13960110160) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023639) (lf 130852219371546) (lf 2023639) (lf 2023639))) (node (node (lf 103914386186381) (lf 8412580072309605793816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 8707556831907562078216) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808577) (lf 8117504231320823922724) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 99517413499013) (lf 9150593952646429409308) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862469153) (lf 9372081028500401651824) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057873125) (lf 9445453618654073847820) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 7896071247040891846696) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 16577151002) (lf 909391) (lf 909391)) (node (lf 132507057660081) (lf 8781388850795878055956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 7895918115857467949080) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 7896107278036934131756) (lf 103916265447589) (lf 103916265447589)) (node (lf 105181121531399715726983244) (lf 990906279244038224) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816747) (lf 738678305724858400) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414157133615939724) (lf 8265105198911463276568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 9298276008120105762874) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 8117306057544056471560) (lf 15369789603) (lf 15369789603)) (node (lf 116061638501487749844697152) (lf 8117504237917893689392) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 2751668233) (lf 3359031) (lf 2751668233) (lf 2751668233)) (node (lf 11745419399) (lf 7895981169550786134046) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 16577003528) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826572574823) (lf 8781442889593360089100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 8265096200508301541416) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1062947929088426016) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8707800032884510294036) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952629915) (lf 9150341748868272947224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 9298167914032467279916) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 1153052358504087662) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 129753110380576) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342749209) (lf 8855473066865280729112) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 9372081002112122585152) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449927719) (lf 120955406614536) (lf 7449927719) (lf 7449927719)) (node (lf 141303956119745) (lf 13959364688) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 94568470126724) (lf 3260747) (lf 94568470126724) (lf 94568470126724)) (node (lf 828759099802173604) (lf 9150620975343705309214) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15302557896) (lf 1112477078286237708) (lf 15302557896) (lf 15302557896)) (node (lf 1144046262788374702) (lf 9445669791436188024844) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10268893331) (lf 1080958476085649452) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 8855464068462118993960) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 11811577904) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8707583863400931000346) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 7379508360984463310872) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543145) (lf 9298023799943902789678) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932333383710) (lf 6936642379230459625480) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 8658083951) (lf 6936768495413189017636) (lf 8658083951) (lf 8658083951))) (node (node (lf 123705863938201) (lf 8486258964412544385052) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 9150593983432754987092) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584129097) (lf 8781713103371979554824) (lf 7584129097) (lf 7584129097)) (node (lf 3211529) (lf 1062963868517204048) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3490073) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 9297996768450533867548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 9298276029010826690656) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 8117261023746805940236) (lf 16846282987) (lf 16846282987))) (node (node (lf 5436219425) (lf 3277151) (lf 5436219425) (lf 5436219425)) (node (lf 7315234829) (lf 8486285992607378423848) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 806241100255068180) (lf 876635) (lf 876635)) (node (lf 8657969233) (lf 87970862596116) (lf 8657969233) (lf 8657969233))) (node (node (lf 84122774184073) (lf 7822122132363240767512) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564863656) (lf 9297969755648862617644) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1794139) (lf 2023512) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 8707800036183045177370) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638229) (lf 9298023787849274884120) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001394393243) (lf 8855464075059188760628) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010280481) (lf 6936696422425988169736) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926889590897) (lf 1062939679261392932) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 8855473069064303984668) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 806225706286743560) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307900350637) (lf 7674584201973245181964) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577741) (lf 8855301938875533361192) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965257) (lf 806234503990509600) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367919390896) (lf 8117360107336654782484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404369013426501156891) (lf 9297870665461944008728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105181121517887267174711324) (lf 1071971072536854608) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846119099) (lf 96767761055776) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214846491) (lf 9298122867041077215256) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860061) (lf 9150593972437638709312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1053968771944571042) (lf 96766150443016) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358969585) (lf 1062946276331159600) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 92919001325701) (lf 3178813) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 9371720695450234617886) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 135798813556744) (lf 141300197630113) (lf 141300197630113)) (node (lf 110620845065368920025317422) (lf 8707709956493916209164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 3178881) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8412679160297501147176) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076821) (lf 1153057305031344160) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 1071938082557329428) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 7379472332187444281368) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466519) (lf 9150611975841031946284) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471708) (lf 6051162634893771505672) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224653501) (lf 8117504229121800667168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346525) (lf 9372026936926361485336) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187741) (lf 8855464086054305038408) (lf 106115557187741) (lf 106115557187741)) (node (lf 135255904018598) (lf 936823495189987336) (lf 135255904018598) (lf 135255904018598)) (node (lf 9482770506746634698944) (lf 140751448047696) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 94568470126724) (lf 3211601) (lf 94568470126724) (lf 94568470126724)) (node (lf 828759099802157192) (lf 6420241649148895789096) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15302557828) (lf 846775145632071692) (lf 15302557828) (lf 15302557828)) (node (lf 7584211053) (lf 1152998479011446796) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546515) (lf 1080973869248479299) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 8855473075661373751336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135254360342678) (lf 936847140595564592) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980549845) (lf 8117306067439661121562) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537050976269) (lf 8855247886883911794712) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 8117233999950018412552) (lf 8657838173) (lf 8657838173)) (node (lf 1153061709118619886) (lf 8117360116132747804708) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1008894837821505688) (lf 6862963500321660567580) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905906333) (lf 8855446079352376918102) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778593321) (lf 5903624713299868942348) (lf 6778593321) (lf 6778593321)) (node (lf 3178765) (lf 8781641085360360095824) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p36648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456604482d5221e1264247808f1bb218c445688b511a622848aac843100e45528abd1230932123c8a7808f1cd218c48a9d11b22a3417c456514f85aa12642478dd90c6222b4469839910860a128a6d123229a22b445788d311aa210c427914f008e021404382d50852455c25b911b22a607348ac8431012605d417f8c85191239ac703825f05c200cc8a88064a2b3057416a84991c5606140bf8f551d3e14ac0548285072e05628abd14f008e021c16a9123229a22d44508807116622f443188af11aa213c45688d310860b9c24c91571c5610c41ec82ff059e0cb412f82830412082c71e80350479455e16a8499091e455603a80050505454e77780931c314546093836ca29f453c715808f1b41453e04980991ac9453624c848f0c62442c0498e68a2973d440498e62a29305748995117837a07147849143222e20b43188867116d451e25b8ecea28b169c8715143892e435a8a0c5a7099144fe24c8497091e3f6c787913d8c6244ee45688d310460e6409f51398246019a89bce6b02da3c5a89ac5871fad44ce03c913180fa00ec165512f9e2e1ab478c512d8af2163426486ad1fe144ae2c0853ca253125c24786ad099215e42d0853d1ea9449e14582a1055241cc7c75125917a218a891c2a9054e39a2404c8671011448646a8890a23f443400a8084a23b22cc82b853ca237126416a911987320a1288bc28f05263f2a88ac6ff0ed5444e0be853ca22302a43b9510f808e0212886c1a500f1442e24c848f1eae3d2c1548630a2130d7437185daa20f069c103510585be021a881c0a301c920a645e8828a2030ad418a50ff8c6243f687488968897112c22e836ca1f70cac1948020a1f340ac31850f78fc619b43ee50f58b0616142bd9000a1e701042778478a1e301a4033838f025d43be0e481cb06d943b601b847aa1d712c40158075205618ba874c8a11169439e1c781328ccf199c25244fd820213f23f9c713084e1fca3c1c7130f0543961c8827c81af0c9406b838506850e8619383a0a1c71ab426450e1898611ea86fc4eb0dcd1fd646987f490f721ec25043a1884a0e823fcc8c90ff141b6388906c8e531c4439450dd8712019242bc8d5115d1c9642b833287370e4c3924323864604e41cd50db86460e6a86cc1f908cd435e052813ca1ab1d9c2ad50d3827a434681687fe919b226c469887c90a72334429485991b22162867c2510bb9433638883910e4942ce85983328e471c4439150cb8d4a1a6c3479002a1931c4439250c78dba1db2862c42b0ce9430e3808344a183060c70f433386420cca85fc7130e5e1dfa467c8d7111104664678118a17b0c9c39d83a8a177191c3b750b98dfa1db2467c7ef119d0d1e19283469c2705ac7094e899d1205bc762486f8e021db23f8c7f110dd42de14f8ea6903b207408d50b58e221bec1c38722a16742bc08b50b191ae206a857c851103542b62d985dc90af21ac428c8d710a11fce39d8782869f1fcc42b834ea157096433585de903b2074466886c9d0f05ec74350a98dbe0db240fc16f02c23a923f7c7ef103d0d061928340868b0c941a250a7852e0a6472a50a59f020a7c71c50a389620a7c3078630a14303dc098509f92d6144c4b0425d841a0972409c8bd10251dce2958154867f0c9419f476f8ee61b2c3b7509d864e1cd41d3509b8e2e03f484cc4cd09f9425e38886f71361425637e877121271b6c2ea508f864e0e8281ec711211d2b6e37f8770881f103c21f834f207a21a255bc71115b52ad638a82550b76176a235cac1156e141c55a41358d961b7427a412d826a0d5c096446788d60d4c2335091958a2ae43ca8ac0a11f0e4437c8726a11b2f0c60e87ad1841422e1c7813306ce09ea844c35306c209ea843cbcd18661e4461a5085834213bc2ac508381520552840c1a520ff00f403c507d871e09f283dc19d20ed41e606c9077807201e2455c38b03de04ca224c45b08920db23f5c7eb115541d61629073807601ea838c36108c541be01c81ab00f141b61c68728a0d700f423d50678e22419a834c03d00f5419e1c88728a0cb0e241c78204914f22bc46a88a6937b0adc03d427f84a2177a13cc27906aa09fa4d8c3910e4d26ae4d589b1137a14144e4506387261ca256dc3930e4d26de4db8ae315de141456d49b7936e2b742838ad6936f142c2898ad4935726a44db8507135526a62858513135126d64f189c10a0e26d2830c6f70e41417e4698842a0bb0e04232505b8a7a41664029057917a225282ac61720aa006410985dd0ba219cc23f864b0e721bfc26786e6a0ab09541298674a0a71bf437350518fd6212a827c6170949413635b84c8907f228441f504b8d52185c326484591aa2112824c61105ae0a0a392c6f50e49411e0348067208b0e3c13b5043907223543fb50418d0a18ba81fc60f0c5d40f646c8856a07709bc03450399086234c3ff503785aa021a81ac6a9098d409e216872f204d40ce35b84c6a0631744326502f82420db2816c8d3104540ae45a88a1100d40a6401883b919220ea1a6c5c50c5d0d2e1a5834d0875409e38987bb0f05035606480d50041409638a825106d9408e213873b074908d61128235004140861c581f5025d407e80f8c310bf22c0280fc5e10bce2c1280ec5e10bca2f9a80dc0fd09f940661b883ad087108be110822f004126061b883791301) (ReplayFast.packedGroup 6 0xbfc4259123116a13248968ff10d5a2242407c8d5101d44b6891874f1fda1ab425b8feaa24f0d8c230484ba27a22d417f82e720de212c2d185a108ce44b47668f57224e3f8a896c5a10b4641bc3a38fe71eb63b44893c10f086200f403c855108f2130c245812d1335212e89e88b520de449c17f82e70992451c76684b71fde44c43568f5708ce10c48968175144202640cc8dd91e2a455c0df884aa28f131426487472102122c8a386ad22933d6c04c8ddca28f12dc7ac80991bb544f689e8e69116a024c7ab88430916023c6ec511fa23e155a89fc4ed09ce44a289ec8b505fe1d1c89e85a30b4245247ad513d85fe22d43a3913f228e44f48719149812639b28a3c747227e44f425b80931cd544fe3a38843099244fc3568e6d0916023c6ee513fa27e210a8a1c24d05c944fe24584b71cd6023c6ed513d9eb612dc8718f58a277010423f511f89da4466273912a9023232440848b585fe0b9c88c84b3223e44c445a9135808e443c018915700f201ec214819903a20b2c07c80ff045e0192455c9291156288a419c8d3106544ce7ab874f1ea944c60d29131221944be023803100d144ae89484a4a1331c5c84c51298c3e187437351238e8e1d247f4511f9fb61d3c7ec5119a246125c85888950966398c0478dd3008e443c04381bd0396071416a913d1e1e15a62b49118a22f2124414813ea217025c73450b1a296025c04f8e2a96ef090c19d836c912b12cc25b8fdc911342c44444863814a02fa421c5a3098901b601a812904e201b23fac6cd0db61dc2281c73507450bfe173850322920bfc28187f520f63b0c7e58499091e445c83d8ec30932125c247911f010a3f2400a807b051618c445988bd112a14fc26f8fc68feb140c17f8fcb0932125c2478f4b0132372c018807b00f20a2c0ae8631116622f444a87f51e1206648958fc88feb123c24c82ff1f96140c7a580991b9600c403d828b0c6222b44698843104601e40ae910f008e021c16a81bd092e158e09e800d05050bfe28182ff02ba0b9c89942ff8966140c8938499091e0bfc2b187f5037a071489f8f150c6222cc45e8895007a071425b8497091e443403c8f1303da14f4264857f225d1fd624c8497091e447c04280150fea3c547898631116641ec45e8e8b112a14fc26f8f108feb062c03c456385fe12cc2819127026e158c0de81cb227e41ec3fa884b010e0054886807903da07ac26486ad0ede04dc2819127211e218c17783991755218e5bb843310c51fd68a3910b228640b445645638a06449c04482d522b20bfc28184b30ac641ec04482d5010a01148879127085e0bdc21987f4a21712642478631112312dc7f747f590c6169c262820509021fd2431c499091e454c7f847f582161fd2427cab3075a2ab23fac499091e454c6ec8ecd004e446402d87f51085158e04482d5224e126424791531fb50bfe43191570ac644ec88584310a06218c01881bd0966449c17382d5010210a4894807b00f244d40e681490332064444888af11aa20d442782ff04be0194085812f03ce0d542bc84c905ca44de33484a49123140c01882e70932125c2478631096e34a46938fe91fde1604170853d06da0b2c448827111aa019441a810b03cd44d60188499091e3c5431888af11aa213c17f825f22b544a604082d5037a12642478fdb0c6222bc46a8835109e0bfc12f8065021644d40f3510b8a0612cc1738f51221643f48944863a27612cc281912705ce22d489b88b3117a218c44a9129086202641ec914f00f241dc01d8d79065e36c2894d129226544ee28191272276011c04382d522aa10c48ac515d871611828adc48b00d145661cc911907ae210c469885ea2a7454c3185155a276011c04382d50a06449c8859153915a234c4219118a277158c0de8503224e125c89d91368ac712cc2819127221e021400a88b500f244dc45988bd112a158c8a79129896e44a28a7c497091e02646c781992256375a894c497091e3bbc7ac819922523d547ad914d8afe14f289bc499091e18c4885911b8132376245acf510132374a2b1c0890a06443c893914f0132454c88545038966126424785031f9634346858e591f8a024c155808f1e9618c46e58047221e021c0de81cb038a072478484b70ac6059c0b78fcd02ba3b0c7e482e10066048c2d1836d21ba081a281c4b30932123c891914d0a06057445a81cb038a072425b9137227a32146448e691c3218c40b88169115a399c70388d31086446c043801b002a013c1b6812509de039289ec15d05ce023c0c2816d02fe3c4c6c78f0f1d16168c02380330246132410380650d5a0e2423148b58a0605748918499091e443c0428089003622d46428e690c6222b44698843227a38640aa81530a5e108c1d1513da236022245ac15d011e06140b68dd70ee6363a281d14d2246126424b848f0a0606f40e288b51cd244f470c48b58932123c04791591e2a363c3188047115a22d404388d311420b548aa5159811e126424785630c6237644259157808e021a425c497223615a642588a1073220ac09f4563892e123c45688b511a622844118807027a000c03a4503a2460b9c24c8497091e0214044801b009a0b548ab9159191239a470c8631115a22cc46988bd108622541678285072e056c295852d1cce140c29e85690ac6295a8abd10f22ae022288cc4992231)) (q (ReplayFast.packedGroup 6 0x1cee213873b074548f600e8242a477029406052398ec613c42ae5237a41a1b9a91ac5d111a548ce15f807ca4632044413522fa1de080a916c38904ed48ae071870701c948a68c690ef221d489e2d2855aa44b0e0c1a052238c36488630c86e6a43f1c6c8d7521d8e0e0d0290dc705068d486601b85d1057209bc23f823f04821c1c00e8065024604a41a15217a3061b9c90ac61b0949484e43a889ca4231934328875d0d81483e343871b0f65483605584d8a417007c12051998ba245c2076d1990685039e076801701cd48262e385cd08e2460c2ae863d8c7a1292903c52d0dcd47ae3b191eaa213071488452058846140a901c16721ad48068288814a3ff14645a551fd808e07a40e581c923f7231403247598eb21b9a8fcc75d0c9547de1c18707068547d615f9068a3e70b248f8c0430ba211fa8f7c4270e761e1a8f6c5b30bb547ae8c184a4a3d343bc0428089009a0b6c1b651e7810a01341b651e58c2e1aac32651e3806201ea8f0c8290941477e2e891a4a3bb1ccc25251bf8a460502817c129205d458629091be888f1cd4223845f22c2063c3b651db884645828ecc5cd0ca21bfc23f51d781c20d0a8eac6ff0ed9474e01c80eaa3a3134405951cfa0a20a0a8e6c0a502d604f28e5c36d239303fc0818020834b069403e51c7807201da8e2c4ad0e8a1a6c31a51c384160a0a8e0c7390dcd46fe2bd8538a37b1c0c2ea51bb805e087c06285c109b611fa3f6c60f04161fb443d51b990f2224a8dad1b5050546de4478538a32f465c03251b5909a21ea8b2c28b20d144463c387daa2130624841485b90b621aa869c73f01120b6c1d150cf8a4604fa80ec45f0d5e0c7280cc181005601d23f8c5cb0ba61b9a363c7f10d8d238e816852311c604f24d4c4db0a71239681685230282238e00787e691b3148c46bc0a50281235601a826f00c9234e02084ef08fd047608e812506d9232616f8088918f149c29485cb0dcd2316135827306d9230e29288a4917b07948b248a58056434a40fc28d214d1de60b3881e8e3b14644d4470b8e161c72386c70d0ef10cc62f1901c86430c84198433586420cd2438c40d2031219e0c491108a070c9c281482190e220823f6c8670fd921964338864909b219c426484190ce2102416c8671059205e433881690eb235443a483991aa20e2417c8a5105d202e461880a9153235c462485b91ae216a418c8d91061228645088e4913722f4471488d917a22323f2c8c90fc9222e46488a890f3232444547e791a61f9a43bc8d311351b1e46386c6894321dc250487590ea1282439c87909411f9e43984a080271f9c00947ed8fda004a3f4c7e900251f963f2801287371c441cd47d58faa41b227ec715219d135626a84fca15b0e4439150ab8e2a42aa830c7152159406e388906093631c444d8427f8e2a09fa3bfc7130efd26061bd898087530c9c1d443a7864e0e9a3c3c7130f0d1e0638987808e4f1c4439347218e221c823c2c7130f0902ce19580b286870c941a145dd8e2a17722ecc7150bb1176e38a85da8bbf1c542ef42138652084a45dc717203513ee38b84fa8a031c5c28046d98db2442244fc6610aee22ec45e889ea1a7059c05290d300e946ce02184ed2363174c23f51af8eee30d28c1c529230546b60e2910ea337048c8b4827304d643bc8cd81fca3570b6412e51a985b20db245fc8a1117d469e24690f2a34b123423d50eb8c1e0a7c87551a3838a468689a8772a33f1ddc330519d85be19d28cdd0ef088e0c1c1b6804d010546560919194a33300fc12051978092465a28dc5850a35465e025836ca32b039400d8064a32706948c8c03100f1447e2aa911ea31f1bf43b545698b42132224bc74f0a79091e24b8568847f091c00c823ea31b013c1708086a30f461c17f518b8dfa1dc28c4c4cf0a61461e25986971fb546160e6836ca307149c3735181a1fa18ca891c08f1b453bc6778817922453bc6716816d1de145fe142917da0a220aa412c8d5104945ee1c48460a2f30b3c12351778fee200646a880080d7011c0355175846209e28b9c0d9025945c6021847aa0470c9c8115111838a44428b7c7390f0545b63a7863096172c2c5788795161d45ae2e08242a2d3011c0198064a2cf1df41718676874b0c9c21283a4a23b126424b848f0e9e4472831c71120c545960f189a10f2a26728b1c5990a7944de89b8088a2c30c9c1d243a3864e0e8a8afc48b08f1208e41180c111a620328adc0931add13fe38b84fea2b31704304511da23a18c2462c8c50d8d455616a8284a2a70e646c85147803a090289ec01d047944d600d8084a263126424b8399225b44b40a041d594d607544cf512d801a0a1a419c8231066079a891c1631c3519c633884a49097058c0ba8e8c85ff0bfc4258fcb224644b48988fc90e8a3f3c2d384c90d5a12dc7e65131a25a448c42582e7226a44c472c51359086023c89e512da246212c7e582ff1e9644b47e487451f9e12dc7e686ad228e131a896c84b1e960b9c8968099226a372a8a7c0f921e1451e04c913d8916372a896c84b1e96024c72c5123909612cc7e2511b8a7222d6890887e915f22bc46a887e9123025c72c484b85fe212c89188b5112244b47f885a7226612dc7f786ad098e122c88d512d916a0bfc425889122461d3c7f685a7226612dc7f586ad098e122c04c8dd69123) (q (ReplayFast.packedGroup 6 0x1ea9d6c52307324e1c006936ca7570b0403f53a9871211a21ebc43307ad4b9630892e4a74f1f3c10353a5870a0cfa43ac4a710e94e8e1cc861111c94e8609d81d707a94e7e45a853ca73b0ab403a539b802a01da8a3c015228d4e663bb8c208cbf197c9cbc84d11814e562d985d8a727021c9c8c01500f50f5e3a483d6a20f114c883538f8936003c24e938707324e36415938ba0a20a1a9c4c1a3057601da9c3c39902e205029c2c383067d4e0e0d18076a7030cf411e537f833e115c205537d814e047c074489f810a021c0de82d5113d4dee01b847ca6f31d3c30690f8a6ef0e1406f8130a6eb0fd43b744a18c1e0a741cc84a110e620a48288141001a4bc29b9c2c700f94dc60be858126df14842568496a6db40b482f813f050206f4959536b915e18ba9b4c5c70b9a460c2ab5367883a0b929b2c10509fd4d8e05884d8a6474c8c03a53618dfe13d2362c75f0ca51396226826d063d138627286c509c12b261b98ac8a6bf0e6459044e3807a11fa265c4cb09c5119620f81d106ae119248cc32f12314d761c58464a6b70d8c1a98132a47b005491e5359803e090a9abd23d00c94d5631084a4a6a700dc23f5351835a039a9a7c5170dd61c2a9a6c54f0dfe1da29a5c42d0f094d260d7807e81bb03740668020a68f13fc4d553458fe24d0e021847ea6830f1c1e683bb17012c5e58b932b13fa0eb4500532b962e0ec41db8b1895974cac56785e915954346052802b0282434403a4b1793fe2c5c1e18b20a66f33a404e8c4885d74d0499b82eaa6834d04725c29f053a392a9a0c40f1ca9397e0d38406964f397c5998b1f075a2c9a72fce5f16420ee458c4e5f87660f1458b463581be397a07bc0fb01ee0082316c62d092a18d299fc1a109de010407551d3864a0cac8e9533d834e4cee3b0855ea673098457b53378556103a99aca8d0c4a2a5210fc261065e087a7c2c80700e9040608080209eef090c36683429cbf1c1c1a24e3b85660ac47bb440f881e3e9c1568f80881f0a9c1518f8485d738ec72f82a11c8909261758249081d4cce25888a4a6630d4439352b589664ad2504ca0b141218945074e3b85560a941548e3a92db25b44b4862512cd4cbe251932d8d4e192a51fc5f1147d4cae30185ed17c918162f586010c0a2c02994c4a3264f1c54389867297ef00fc0714bf397e63f5c2448dd297e7121c2418dd4935726ac38e8bed97da14342848bf697db2fcc28a8c008e3b145c38e851117d94a5601f80e701ca0c9494a53258c1a12d43f3413d82de148c09e5323a0b214e243ac521096621d2990c10301f2019a98fc06700d20934822531d806249ea281c1590a06055298dc7770aed4c660d79317857601f298ac48b098d4c4e1c7827aa1f312c487c8074a623114c18d530f831e1dca986c29f11854c2e0238066a39b04a48d444bd8a46473225dc4bb097a447281ac48b20694c2626f9160a60f41dc0d482caa60b219444c530388ae081a980c39910f6213414252ff91c64bf63ff8074a5f7049422c8206a5f3071404252f786aa04c297ac12725e70ce407152f18c1e0a1a977c04722094bb601090fb04a60db28eec73123b9106620c870ca5d7005400e8244a5d30b8c973c1cb01114b9616b8284a5c7425c81e847ca5c31f843ef86f513614b7e2d184c888771e44209c41308754b76208843aa5b703c428b8ac98176045a466c8cd159e2b2c2f18ac8919b23342fe85f117b923365f285e717c115ce25984c1119a15ca96cc6170c9d4b5e3978782a29b14848a651df8086477a96ac6ab0ce94b4e2be84c0a5a310b43c352cf80764432966c7e7115a18c293ec6170c95420e93e90828a07109428152cb89461932964c18f0a561562963c4a30ab14b1618e80872587013422452c189e6437a95fc52b02b14af60b785230a714aee25092b9a0ae14da910c6530c9a1cc491052b786a6140a95ac58309814ace16a8088a563155c957c61b0c324ab627692ab89ce1b9a954ce5b02223812953c11101814a9622f831e8fdb029429187eca5470a6425486950c1e1714317929f1083210445b4eaf852e3aba91fc5d1247d4a862f685e104354a7e105821aa53b148c43a529b91920b7c877845904da0c5294cc6170ced4a5e1388269045e4a56053836ca4d749ac18080f922d147868f081408ac7183c43d882d109a158a949c60f05264a4631790e910e54a3e30787e6a51b183c43a4191832241fa945d10f0852455a944c60f05260a0a943c60f05054a160da8078a50700c4940c19900f149fe3a285990a8149f62128158a4f70afc03d5279894a00842de8212a4ef14bc29692758b8e1734373514fa29e019a939c19920fd004e4148012937b00f44de52718dee1752935c04723522314935526f901201d2936c36d24d7049c8b45269820a1402820c60d208146de291924d0b0240b48db5267896e1f9a932c0a9004208341b681cf05b6020a8d4c0852352021a931c4d90dcd49861c28342902f205c44c525f85c20b8c1b6525d89d2488a92dc04711a946a621491a8a07700d4023903aa4b306f40425257814a493292ac19501520562929c4a502b21cf41d1525184560082927c35303a149360df924b8a4a04f2924c6110505491e026804f06d94916021852f0a5a490e3f8847ea30b073c8c252418152420c2ae8159039e140a91fc2b9047d) (ReplayFast.packedGroup 6 0xcec073550d915e1302a85c33b07294e0e1609382aa13463497483250702479aa83c2a90e9e18b2a82c22d01cd540e16b8611041646d2a80c19f067a039aa7fc74f02e214f2969c4b325a54c3e0e2930ea9fb00d40949458a9f7093413b54f98a461282431c163021a0cbc43154f78c1a4feaa7ac4331ec953ce089810d1da553c62108784a9df01340e854ed82e24eb2a75c59d0b2e3ef2a74c73d074d539e1cc943aa9cb06fc2928576a9c7058ca30c39928c153860b488d6a9bf02a40e854dd837a15daa6dc32f0431536610785bea9af183c1498630a9ab07744fc54d38c1a18c2a68c7710fb5533e1fc8242a64b148c99254a1a94213029dfc363277d5336874862ca3c314948f0517fa2fe04eaa65c1970595532619283290485265e0f281e3132d531e116838307f20cfaa62c1af0595530e04f8fae80ef06a403b54c18066047c05380e4a97f09c4134836ca97b064c0ac54bb81f20db2084c11f014e04220a6c0ff029952e63078299238552de2918171094152d60f08bbca96712cc2c584c0a963108c17254af885610743ee54ad855245b2a55c4d5004140fe149903ea1af057c86b54a58a465292a54c60f253e529e420863290cb219445b54a582ca14e2a51c0991ea102b607c80ad0ee55286992887ca93f027c6df549d8332526e295855ca933027c7264823821a495c0af80a51045525e147816307324b94a4ad17d28c115d60df85250ae943fe9b8874f21fd524e3bb8bd0a92302a40c98bf6829b10940a681d0a4ab14ac92a548f808e00d487d4e8785b6022420f831a8ef31de4743817303023bd2743c7791d0e3a42928c23b24a1482e00b920aa91b51740ac80b12445522e82c8074a913022c00d815aa90f0cf40cf948588a6102aa41c4a30c9d47a601f91e9047e4bac122826704da51dc19491e6a3d30c9419d91e906ce520602791a8a8ff07140ab547da8fa06140c08e9ca8fb3d340bf8ea4a8f705b40bf8d72a8f312d4346859b09813e1e14b829b1f0d51de16d81cb010551d625a8ddaa8e7048c8b4410385be4ba430b86ab0cee040c18d86df08be1e0aa38c2bd0ece194aa37c4b51eb151b615e93c8a493082c924546b8c96128c2ab5469896a1a2426054678966519629287e6a8c708fc9758309010d499e290861124cd514e1369452a8c314940df813ea8bf0c941938408a8bb0cac1938158a8b702140e691a8a347063c8d1545984e20192903c52f240d44e60239138a8af128c32854558e361472443c84d110d514e19b823ea8a31c141a05441880606341d451e7a1de479a081c2df0c2e5104882867706320c6c0448103085a0e24812544f8e2e04141b6544d8806051c205544b833e04740fe544986320c6c1c4827aa33f12dc8cf4f85a0a23e12a23c44d063d511608f9168a7e303e409753d7867a08fa9d1c17127454de61599378843f00bc10f424986ee09229e0d0bf27e120760eb881ca6830a3c9e0532ba6824caa868c16721a14c962549324a5b70dcc96d51b782ca46da223c453088d4e1e2919386a71f0ff49eb4e3b80224e3a565c2ab1c7518163028aca8e3b042c38e52f580664bd2a21c6b90ad1510616f92d4a87f16f4a18535d883e4d729bec03326f90c861ba8320a67b169499e5019895e406246cc16b11b14fbe1f893eea87b00f423c4635870a18d226ac71709a942b637b90aca8771844143543988a60c7a076c0ed047d50de29584a4a71718449c554358a56063c2ad54338ece509aa18c73d0c414c6e2bf931aa85f09e41ca50c5a18a19ca9c0c03f270150b601e8076a857122c87654298a5249d2a13c52b033615720e3c18d073a071c0a95425858e01eaa11c579098944e60199138a843048c46a541fa21e455c21482e4a32b00cc8ca514fa2ae453c887541d89be14e2a0dc18b20fd506641d88468197032c01054178a8a1292a0ac5210a79504e0cc852b00f2005c3b981cf24a5495e0af9256a477057c91d540980525022a08c6f90e41503e2738543225550362e09170a81719d433c842d0c3e1e0aa04c2632545501e02091a4a80b04d48ea5403899a13eaa00c047221e00dc24584c527ff07c403353fd8b46156a9fdc52124cd4fe6306867f0c5d4c563589314a6bb07bc9ae53f787d248128f0c3990c2247829b7c57d264a223c9b753f58152054a9f9c18102fe373a9f8c7850fe61084203534f8e0e037c93052dd86fe4d3a40ec0f106f2207496e5029a0524a7a3f4c83f0fd10c863768320a7df0e049f6c70106811f2e3e5838d2191361e1cc8d86a7d70a6471953e98dea1c829f3c72b21b54f962158784a7c7154423f53e1880a4f7e21183a8a7bb108c33b47ed805e1fb20a0d05f205a0a14140849f001a05029edc7610ab54f661c1870504660d129eac6fb27a94f5e0708555026a2b6a9eac3870e4d4f4e1c386fb06814f4635892de9d474f440b081671d454f4674781731de54f3e35a875f0c9d4f363588676a797108c84753c98ece193a86ac1a721a94f1e14f93c5896201d2990c16b1c391ee63dc90c8a29f10a403380692642453c093824d06d94f0e37c8ab6a783148c1cc938722fa4b929dfc36705c94ef61c7836ca7770fcc23347b588661d243da53ab835e4eaa9dcc20b20914ede22b8e5ea76b054c044839d05c94ece55b8206a763020401053ab80764eaa9d7c03b0582)))) (q (q (ReplayFast.packedGroup 6 0x22b4a328e8aabd73b1c7e28fd71e1e00bc19785250b0e2cb2443d06905160b54180912f090257ac7a88f530952221ca5c55ebabd64a0ca5c884920be20a4456862f09523b1c92b8f0eabd752e482f88ad0c5e12b42548fd894b716d431086cb0ba9198e8348031008e4bbc52d80830cc652cc032830d061e2f240f089d694b741a41458031008e4bbc16c83010bbe0194a598a5aabd30294af054b3a0fe00c49f880f906aa0d4c0e89283028a008410986e10d9a16dc27a847e8cbf12a4a59448fabda197c71e8047010e197c2478e2aab7f308483189cc891f0b6c16c865f1cc61a2424795e9008e4bbc7328e692b9a381c2ce8037021e4a841398309118a02149f880ff138e00842d582130b8e51c2950ce652b86019473685b120c6435e3c2871b2731228e41688a28cbf197caf58f888cbf0a5c247d0d71c7a435c24795e9008e021c25a82d505b61a247348e071c56399430891c309061674828888528d2124c30891c3108a22e442488290cbe011c92b919f1c3239b40428611005e06f40e68b2d118a0cbcae18e58a1af123caf5848f008e021c25582d50d1202547a992490906221a247ce63091e3e22596c20b14ea20dc10c85e7043929d682f8877050619742bb448fabd2011c24780868cc709fc2ef806506aa4fc2247c02d006e0b5453a848f092612542578f511fb63b1c7ec820b2386211c4248845107620a445c8b2d0cc24a843314b2d808e1dd404281bd21ae3c3ca2d82730eee01947ef838b07261ad43ae87da94eb3d4416a802d2b7e3b1a52dca75060a0c2c52d81d9165929d65b18a75060607645e4465f8c22197c92455ef8bf20862af4d5ed2bd20a6414f8e3cab670194ad98314abdb00dc245914eabd357a47c48e3d2bd7025479955e9808e021c2e2860d05aa57ac25495e92a7d57ae2e2867f0c1a398c258862f2bd322b482f91c2abcf17145ad55e58dba1daaaf0c02f02ea5782af1cb1b1516085c5a755e1865e02fa07ec0fd0a01221e44392b4abbf082ca1d55dd8a4a05a4aedc399271b082c3088295271a235aaecc32f0439511e15e944680ef0aec03b55d785324a7a935d157221e478c16d926aabab0dac8f3557b853a55eaae9d17d027557460e295c4ab9f00d4ac255cd852a3962ae5c687233d20f6412889d0aed204e409883caadf4f642014f0b883e0c725adcb5b151a17c45af4d5382ce3c2a6a8cd511aa60db2aa3c1c52add431e36790c680c30184aa34e9188be16941034e899d1205b40c28e90a2d708248b5526da88a49b2ae4c29719d9335e66b8cd906d9570e15e95c2aaef0af435a9576ab8f03e40e855c582b605540c683a2ab871ad4ac455c18ece54f2adfc17300ea40e492455bd8ec254f21efc15b02aa0f7c1f3831eab7756ec0b981611d1556ee77781671d3d42a636990a8ab731dacadbc6cd0c4156d61e28a0eab6703e4ad8c38b025d56be0cf833d080156b627480ab01c956ae3028be717c617c4566547ba8f636340b38d76ab5304ec09f800d093e0a1aa2ac59b28a955762c8945491ab09bc8a3823f11aa0cb4aae50c38706430a133c26d04ce0db2881c539027a136c88155a78a4614faad2c2ad1f89568e1b38355025d095e976825706d93abe14d8eae80ab08640048055017d565e14d9596ab43145c28a8b549de33f147878ef128c10e6e1cd87cb040d567e2be85891be948de91c855d0eaa48daacec1852916566e3a4914c980716143bb8c028d8b0af4362559989461572acbc2971b5d56561f280eaab270a5c79d5591814604f2ac7c7670ca156361c9812ea8f355944579478aa4f0caca93558b82e601d2ac4c455063d561e1b58359025d561619283290479560e131929eab03432439186f90ab92dde01f94c9003a01345bb551d864a5472abfc2b50336482c3b9557d82da55ee1cc92f1001a04eaabcc7c9216955de22a831a87b31d1c21a83d8aaeb03e40955573812202546d65571a8324a7aa68c6c90da61c4ca68556f831a07f2ab6c18502da3c72ab5c531094955a685a8b2f16d61e5c5b355678e82100a250c52502da1282ab2c74729a5514e15a9452a203114c88055638b121302a66d4cd100d558682b853eaabf1b743b4555d8216031aaadc60d0d0218aaaacc7130cf1555e2908536aaab130c35d5553837a04eaaa8c33906d9553e00f801901d5553619283270801552e340860d2a931d1c0bf90f8a9a71a04a6947e18e221c4c3f05547a1f640baaa2d545040d550eaa1855eaa8b03e41015543a7861f8aa43c2b5290d550630686830c6154fe30686830c5d4de60c2937885bb0b743be8678a5fb0e640b6814125f9458e3a29162aa7b14ac0cd855aa9230cf4a48514f808e453aa9dc1950a564902a4dc195293554e60488dc882130424266c4fb0d9e1334a60937d033e0d02a9bc1672a324bf2a0ac581282954d61cc8140aa67011ca7e9228a67706b499d5531811a3702a6fc0a729bd54be0d0855ea8ff063c295947eaa5b0604a95c74521f1448e0499122aa53083c0105527864a03a251dc5fd1475549612c85deaa4714ac0ad55219e06495c75c551f866e0e526cec091012a3672444c1a70abd132e08b8889099554761c0836ca70700ec9c1551b8672039aa8cc4b728c9545e088816b018154561678b38a5cb0e649725513a1fa18b2a88c0850036038c1c081fcaa1f) (ReplayFast.packedGroup 6 0xcbc05283992bbe211c4248811105244949d095e095d702a4a5e4ab5843a0ee4aef490b8732577a47ad26f116d235618e804f089121963a2955a8fdb0aec0cb807c87b30f64432862c8b3b245c9d289fc894312b43f64289830609ae3a78540828716d43104109a4ce223ca0a40ad8e020d1a030d2ef015a34b4056810925de01840a189bd1eb202547354143815a011c977827324d502b6084903b090209bc02380ad0286508468f8ca5137a09ac1448c891a521a24258802b053e4ad4531887f1a46200442b80752a7e059c0bf85c1196e34340e2957e851304241378143008e508405686d70da61b241b291f10572174490c84f52416114c3b3930f0752397a135c48b1a35050e05681092076122c4de811f9912332c04a8d1a815b02b4030c10924b6011ca1094fd28ee09bc01a903b25de01848d582d9041a4e542ec91011eed02b608480ad137a38ac08489bd008e09ac25c80ad04de00d492d92ef023e3994734859d23e248fc9a7838501be04bc1b192a0823f04244de903b008e09cc13580ad090209bc92d860d095239942ce946910fe21f44128289023e23d44858e19010606fca33852503a2003c0a1841f07320c54247c2b51cb10a26084903b137a02b4732804704d61204137803524b64bbc70384a1091e0b54977810924b640ec24080ad04d6011c4de82731cca381c25084a90b3a51a444288bf10fe211441288570d061834137803524ae467c70c8e6d11aa1154144838528b50a2611e823f04121704144862b072e559a46ac4a90d06183472c829d21fe2e4c73391b324c11286254859d28d2220443c887f10ae042c137803505160ad4aa0953f1cb21d3c2e081751cce4d4c26d934f0a3a090c2f185fd156a2bac2a889f684d702b4084804704e647f44de8e62815b0424137925b25de09ac25c88d51ea602b47ab91f1247e4f549a7838501be570c0978f5b0b620d8c2c490d6815b09ac0238109207623543448f5304e612ac240826f24b60a7c056811f11ea242c7778083256a06f40e8887f083e209442283152afa0ad47a540ad821240ec46a829f04d61a24240925b1d3e00ac7a984ab256a298c43f8f551002215c03a953f02ba56ec0bf85c1015a12847a54b9390ae2114a9f916b250d29d6911958e91ab025413544a1a8a604ba135c10904de496c02392ef04e647f47a88fd704d63f6c8f882b90ba208fc9ea934f070a037cae1812f1fbe16c41b187770b1a1c6c3c28c2084d70424023827323fa0a7c33f84b11ea201bc92d810b04de12dc1358ec7023e23d44858f0f0106074420f8315056a3f1477884a1073220ac008938a84d70a7c2588611005605cc875826b21f21704403880326a6414440884db11aa030406382b5001a3f141dc943a921704241378b9291eb042492d8127023e011c139803524c9123ead9808284d700acac54109a5de042469681091f223224084804704d6123c68d8d1f090612ac34492b510fe211443e858319ce4bbc44a80370dae1b541b4836b0e2a084c010861104160a5c92482d5010606f40e28cb701661494a8c947314ea242c18788f4891f3e44084848f19113e4601b804702121b5c36a86c906d20dac98e907f0baa084c271802101a213d494180b2891f123c08480951995123e1358d1b021109ae08486d50d92122ca1590330ba90426023827304d6011c977810925fe3e44735931d20d23fbc14584a90c1e1a542e2862f115a417c81b94b8821309ac02392ef26d612ac9ce8109006e3e4476791ad052e123c78b539da6d609ac97780951eb14dae13592ffa5de49ae8fe8fdc965b12a459651fda80257b28cdc8410c5d2cb614c88c4891f123c4614a638302406482c9308918b183c2e2869526d61302135c04704d609ce01b90fa84d709ac9358272910f41fc019806701b250f2139c26b021212dc4628e2b1cca57b473186890906221c70c81bf04e6399c253816525a621f430888e284e709ac4628109110e386471e8e2b14c6082c1398b2d2b9a39640b1839928c245f4a1d48c584d6042402388c5095602547998f530d12120c95a887f108a466a8fdc16d2399466e14b90372491231613581092bda221c25b8f511e1e06fc13581092bda3e240168f511e1e0584308829723f63f6425792fe821300cc023947728e6466c462827323fa04228fdc20b2bda09ac4698a630b82097c139929f165a20dc7e2905f29cd4736016939c94c7011c5314b9385b20b6c9364b2d808e13bc0d694c12351221e023826b110e298e8b49445024e46a2443c273008e516a331d17d11ad123e0de8083008e51dc16c902f23f60d5c8f3426b808e09ac01b8085008e51dc0e491cd23f509aeaf6826b091e4c747c7867f0c1a09ac247803120d20a2c7c48f331d623e2c25a84a90906167408784c110fe220442b88790c5e170423f84db0a3a178c331426babda123c98e88871d9a41a415d8fcb065e00bc3088fdb1eae3f8c2ce8689096a0a2c01880470cc6298c04181bd29662cb4032852504e609ac8c28f1494c7184483482bb051600c416a8301060a4924032884529664e9407e88b914c62e4c2b88660910f123c2e2867f0c1a00c40238887010606f4a59806504be09cc135918528ca3d4474f802f2545519683482bb0062011c032825f25de225414585c50cfe183433195eb09524a8c3178007005e)) (q (ReplayFast.packedGroup 6 0xf0c58f444185c2461221ec38327d9104e192838306d90d26220834908790dc61b8872508252e1e3cd8c22879f0f3c7e587451fa10f3e3a3874920110ef61de83b5079e0f3450f43bd877a284c1e98b86877b0ef41dd8a1897030f3c1de8b80969b1f143c24a5f8f2e1e6c58242f3a1ea0bca52cd0a72149295e52b8b4714b215c45ac4a57969a295c2b28a5e969b159c2b58b4c875f0ebc1e483c1170d421eafa90872bee2f42b15c35506ce04cab14c5c7242d589e13282611b5d57e60bd81731d893e9e14d8fa6abeb1dd4afc555b8f2e57d2a9fc0432ab521962568864a5a712a4a9f5123812e448a6cec0971b392fb625392d29047009c41144e5856a139238ec71d17d94ee614693b880ab068c02a50838152420aaa0c0432a8151160219444866b1bcc19a4c9d82f23272a29c45528a5589613991fc8d8b1ad43624ccd9982333269dc0131a75227e25b889ea6df129c9b756238e6e1292b10d34b27ca02223fec7eb0ff9587e26f941d102e545aa0ec4a70b1e5072b0ed18d25d2479ab0dc71b14193e9e14f82911f4d58661659068a44f1ad43ae9483244d4b0e882918d2585585e37085d4ac2b19cc862916eac2710dc7e75611898a1ae42d6504380b6410cac1560f8dc21b3427a51e98ba247a2b06d01b282244eab05d07f098a1544a1e5609802a021ab03c1ff04060e2c0985605864a0e0c87753ffa21e011c9ff56038e6a0ea2b00c123033e07f282dc18120b64062a67c18523992b2ea678240881f2b2c20755ff99560b92afed5f7210e57eeafb95faabf357f484395f72bf157f63c9879b0f1a2f4aafdc7a7187157de3d687972bed57e63c9878b179d57de3d18c36abeb1e2c3ca8bc0a9f70c24a7d55f3889e081aaf8c52b032a1562af6c66f04b24bfa1cfc52f073d48de8c19236a4ab4954a1352278eba489aaf5d387111d57862e084e2a03b0b7c80e55d98b6a1752ae7c2c7269156ee37384eb09b156ce0d49076ab2b013ca588088ab17183425686852959540e37c8726a97b00c4a1253ad8d521322995c04701154bde1cc81410b77217c1ea425584aa16ec2ee5255835a02a4aca9254962f0a34a8144cd899a140219ac37301760cd250dcb172656286c50983af1429286e1e083b514354b1696292f7177e1e6c61052f78f321ec45ea52c58f5a1eac3c98bc29ff700fc19e8244962703e407d808495373974702816b1c2d0bce962900b0afa3fea174c2f315160ba454d42f385da0bcc58952c58afe16247fa512d8c3216fa785c36725ed03fe07f814501a24742681c6991f9d32ae04384290109327e2e88043048131be0ce9190987f1be43914aa1a31a0b7c96242f195420bf41788a9895432a841778abe909b09ec785836c905b20b4426912c8027330413980131a0630fc04e8c6f192a41ec6554c6fa75a31bc8fa8c9ea75b330483d8c84a66f0c9c19593ac987f30ec83d8c3e9a07004c1398cc1064e0c9419584ab012e02446318c4d187e4cfc0208c611a06314414d81852ab631248e687ff266e310c9d6c1c50312054a99bd02d2759340e0cf958a802709cc0098cb18122315246cc3990a4a4342009c2731a4e236466084b92b1e519ca5e9373210241fc8348045266e062c145820b005e32c404e8c5118c2004c6214cb199ea340c65880138732004a99bd33719c1563e63d809d187523668fa8c848027029471d801311b1562e193832508a60af4200537383464dcaabfc32f155555f613b806480ab0c9c19282bb00a955960c59190aab70d741a894452a820ae413e5453864e0c9415e9452aa830ca419285d10485015622984008017002c02a55278ebe0b22a59c291052e3382a14c2911929017e3c387d880bb017c02e802099a705240db4caf80860b0ca224c9d864e50a40c2816d193a334c92a8cae998352cc660809f012e31d2a59ccc1013e52caa73c3c507662e12a5ec03d058a5112a59ccc12966011ca3350db89de436aa59c09d188d52261dc92f0a8ef20ec10c4cc19982018462a809b1991519e01e90faa8cb0c9c1959522a8c3082c01795d8a8bf0aec0da545d8266038aa2dc04109de549aa1dc1ad2875514e3af8402a88b0ca419285d1048909be13795cea85305740c0816719a650a4657543b8ece517a96ac5d508fd474e16f861725a9436e0d591d290e30dc41d6872510e1289651283b914352166377872b10da21a442988590666436c05a813703653306660809b189a09ce023827280ff0b1c03f54298a5651729c3d02d270d5086072838501d549be9378061012a026c6b253a182ca4e82937c06124dd4e8e38d87b688fb12b4456888f0c5e14e42e084db08f94e868169519001e4932898d02d095a0a7489893a2873f02a41cf94bca73b4dc43a782af230109ae0be826aa7171d847e2536b89620accab252ff8b72176a977c58120014a8604a8d64a4df374c0468e62a4d7163c2605265852a470a930c1ad21e64824469525b871604ca91fc061234d01de01c8076a35712348354875894e21d443f92d2a2ab0e5c82f9154a2d719fc87fc4ad21fd4496224831ea203123423c50d780c2477a81dc48d22e140de02b82189f23149ca144a63895e298a41ec1bf24ae149441e43d982ea0cbc157874707b13dde3a094269de312bc7fe4ce7872209ea652c20b29724bc416a83972911242e14a890a9727) (q (ReplayFast.packedGroup 6 0x2ede29784a4976300ec03c4baf808e01923f4c20b0fd24a7a57dc4ad24fd2a86343871b186929c6320876e94d719b417249e18e8a453246dd269093122a630b918d05be474c83080890cee409c32546f58e42406c37a864a90c3211494682d70e9b0044944470f808e4634033806919562c4c9de46158a16396a309d12b0d75092e1258020819b033485045b385ce0d5c1b3846104ea0bc22ccc20b07324bdc1ea82ed28ee21822bac7370efd1266b1a8084883307547bf82651b6d075613082631b89032624c81d5019210643a7907b007249ec837807b226626f41458f8d09f30e64a71820b22fa4bc224cc1d5019210643a7906f03223c4a20cc03924f6064478a81d5007249ec83780c920f601dc03d828b226626f42cc8f8f0b0e538c412889d1056414429281bf0732082caef8281050e0b5424c860b0c2618542ba85770e1e13e43ba8419279a404a20cc7490e9a106446d8d2511511666a718825113a20ac8288525037e0e644de83cf1f3e4024807820b0b0216641438775093215da2ccc6b91f3e082caef8281050e403416a860b0ced075603b907b1e9601dc0c88f0903aa00e403b80c9032241bc83d85991f9249ec7e5807902ba01ec14589bd095a1d147e786b91a16343430785b3205a417c9d0924d29723f3405182d5262a02245508baf109b4224a7745b38c1e22b441b862f0cfe3f3498a95831b9516664de8f8283ab00e493d80771f9626f453540c9937a01dc06481d5007249ec53841d593c216cc0648191007201dc93d89bd20f6075453985c507323bb20eac03900f658dc06485c10b3202241818afb03a9166603085990192170401c8079032241bc4de907b09c603445d7804f009a02040e8836506b60d4c4264baf810e008416c85bc95f741e4271459993c216cc06485c12c6e00e403c819100f641bc03b927b137a41ec35c8311061e41aca1584e3098641e40708a71185616646c381e503c6267a2ccc39915f63bfc77685991e012bee2e282631dee3cac21a8ac294e33f2c535c5c51f05299e5338bc103b229c2533c1e503b629aa4f0c19100ee26fe1d3873f29d212922d9c0c90b8258dc01c807b20f616cca1584e301f641e44c689bf20d62ecc26186b9061e2eb4b068ab3176e015c28c8da4937f17d42fc8bb713622aca2d9c0c90b8258dc01c807b09c641e44c681e117560c441868bb30bf22aca07dc4f309c50326b1b8039032201ec03b927b137a367c07d89bf13aa0e9c0648311061a2ecc55985b30baa1bdc3018bb68b6716cc2f68bb08193064401c8077137a49ecb1b8d9f01f626fc4ea83a701922eaa4eac6cb2125032601c89bd00ee0644b1b8d9f01f626fc03c907b03b207840f289d5074226345d69079019211e424584c3211658ac18e85b72761275601c8077032258dc6cf80fb20f6299c0ea908f20f2457c9ad49bf975e423c1d0841b13c103ee837807715f63f2407d80391b3e58dc03d906f20f6275403b8039032201ec145807902ba367c93d8fcb095a26f423c848b137e148c779889721d230ba779c4ad0a7a458c2bc96391f9d26fe6c689bf1df130be01c927b00ee3f2c03d828b1de5305e8c0853c81f700e493d80771f96367cb1b807902ba01ec145819120de26f483d90790192138c23c848b211658ac83085b7004203ec099838b072630bc35c84c31f9e3f242cc8af1182e17c460f4c2f863a132416a85791f9212b43078633115a22cc82f9057297214f42918ef895f70e6457d45b78b6e084a615cb9b075a2f025e3c6e10db614c257dcef51b3e58dc01c807b032241bc83d8f3b20f2275627989d508e2584426349d593aa07845e38311061a30ac57d8603185e0e343934f3b80f60a2c93d8479091626f477d89bf1b2e12b4307939c937f098c01489bf1e293bd60c8906f07323c4a6cfc19120de00e403b907b1e76367c77a83991e99367e83d803924f601dc0c8906f1e7629cc03d828b237e14846cf51bf895a225c8748ef38c1e18ca6cfd27b14e612b403c815d00f60a2c4de853f0a7a136c23c848b1b3e15ec7794d9f9e62183c31988b11076560c6cf4f3b80f2057403d828b24f626f48df8f3b1dee3da47b785232c8620dc447857b0a76136c23c848b1b52560e0149582ac8740b482f90cf2bbe06f44648f72a37f01e40ae807b051626f4b2196450c1e18cc456902d20be0a1c006820b237e3bb2b22cf390c1e082c3199151050d590e2568f54ac8355844594ef387323bca539cfcb07323bda4f0cbc703b229ca4dfc4ad295124fe3eb85ac83ab24fc0ea45bd84261b8436d85bd2ad526ce4f089b30a0e26fa49fc1d903c224fab1fc5ad09912aee2f685e11575096e12d8086ac7b17b457c563bac7658f457b85e315fd58f62fe85f1184958ee30185e90bea2bd2b1cc6b9099158de8378077007249ecb1b86fd0dfe138ab1bd1dd0ee158d60838500963f415c42441a983522c7ab19c82d116d58c6aeb8841207d58be4168898ac5b13ac2799220a9db40b4a76561f8c721292afbc6770ce609642ee55c7a6b6571a43dc82d10f54fb687988d3035648229c3c0a50a46009cb0f523ba70e20328e3c4cf26a9429e052816901814296087923a9fa30b8c0454b1f858e471a392d0cf22fa0a021e9d07f20d2068c16543cb87961c941e983cd17191c961e58b3307a22c621e5c3c70796) (ReplayFast.packedGroup 6 0x334254aca7f0cd60d741ad8a951862131442186d10dca0c9419581ed03e22ba40718ce389ea11e2574c35d06b631aa54ac66b06ba0d6c65c86e506be29fc55384ff09860d4436886b30e4633e41ae827d2a82353454a8ae9007a11cc4db8c8f011e317254ac35106ba29fc553827d09861b44359872306b61b7c33587810c8a190c5458a951d1234ba574c47f19c62ba467c4ce38da21b9483d908109e9318663094c899bb424458587910f461ea46104cd1813230ea553caa7190a0d6c335835d05ca455c62a808f19f1311e6238c3b013231d2623c08f0126311a65fc5c52c612abe25888c2954f19ac37186df06ba0d6c1af82e50c42021c04484a5002a01e40a48aa7221a0742553c35b0cd60d741728089010e005403c81490dbe1b942984a9f953e2b0a54cc327064a2a645578abd154e2b14561865d0772344a65cc2e522ad31ae00a82e5010d3186322958494ff29fc1ae835104ee523c13e4a7f8cd631846358a7f04ca09cc62c4c6b8cd6318467f4a7f99f219ac53f8c618026188c35f4a7f8cd629fc35f4aa58f0e1f7254fc327064a2a9c1dc8aae94ff19ac53f8d3e909f0c9c192884f064e0c941d983c5154929fe33586d90da20d741ad835105ae0b9453f8a9f0c8a2a742f18727154510de21984371989313602194c88cd709cc33e866b0d5e1ab43538cf9189a34ec780809d01323334a0d8cb920fe42040ae81a31a6e0bfc7e284ad18d5313669d8f0118b2313466084a92836310c83f908102ba068c63082ff18a231ae71d94f88cd73cec3358ae998aa023c642466b86a20d7479d82e704fa343c80f8d4d0cd62ba404c8c6b00260b9c1ad8351064a118c65f86a91a8633346748fc520f610cc653832f154d32fe1a8835b08c61b7c3688327064a1dac65f8fca98d70d441ae835b06be31ac7768cd698d71aa49b98ccc95d3004c62c86a918c519ae79d835106ba0b9c13e8d0f203e353436887230cd631ac62485c51a8e2be2335c623203e0b9c36f86d106b60d441938325013219ac3b5846315d232fe1658b2695d3188c67185c505962a32335c2e70c461b0c1a886d10e4619ac7768cdc8cd7407c33585c51dda32fa335caf90e36334457c86df06b6068c03c8015010e1e0c3358afd0bca1e542618ae89a9b09941308c489a1f0d4417386d10e461b8c36f835b1a9a17549d7876b08c6343c6318c5118d61d1c2198bd31a8f1c6c62e4d0f81320994173835106b60d7413e8d4d0da21b8c2ea93af08c61b7c3b5835f1a1e335c66e8cc50e8e10cc5614d0f85ce0d441ae827d1a9a41ec6878d469a9b19148344d4785ce0d4436887230dc60d6c372835f0baa355484093af1a8e13d42318fcb09fe10cc2354d0f86a20d7413e86d10e461b8c36f835b0dca0d7c31186c30baa00f484093af0ed213d423c84c309fe26dc3c18d0f1a9a1d1c585501f8076532279dccf91e761ac468b4f3b9e76403662a90098122321279dc0130c461b4425c86c30dc626f42ea835d06a209ec39185dd091a1792780cf0118f633fc0488c4c9e033c0404b958e9e03322c0478c589ddb068c83f4d6b9dda35ac7294e5b809601a2640ce5b190129265248f448c6f18dcaec4eff86c209da77bceff053e3bda77fc17b030242da77cd5992791387e02184789bfb1e3452547798ef237f470f8e0d02be38c272dce5b1986025c6674e138dae13d2688c0351a2137f66fe8e131bfd37f60bb81651bf929661498a589def3b8c0b98f6e9deb107c20e932a9de7092c13b4eed80de35ac7a2808d1b8936760378d9d1602448ca984da78e2a27a26b5cda70132024c6b54da79c62023c6d34e898f421e3c5b74e5b812602546804e25a7d638926aec52b0a4e02ca6a9c29114b134461348a2a9a070e1406f812e990331dc63e809f191930c61728088984f0da4a404c259ac2098c71c4be58c2e19425f1ce0d1daa025c75f4be197c205bc0b58e1097c33a0c0b38ee697bb382c9908e78882b4bb4043424f849a093c0434323882a0c8a5b0d1dd10dd2c0658091231b3a3d02580ce271aba02747164aff811e39fa54dc051026527b654b85fd16c123364f688cc949b3f2c1478e54949316042be8f408bd714ac2ab4331866217aa522cfc5030605c47464a419f4a06140b88e14947f0a6c97e4a33883e0742517c6050f3e1e2c5234a2b841a09022ffc5ff14563a240c08d52945717fc54d4a299f96340c7e249f78e221c4c3ec4605948a29243c98a4c8be717ccad586050bde181c57f49f393e628a44fb85e913f128a63018a3e93e727ec52185ed148127b64f685ef0c0e27da4f6c9f30be228a22f9d5ab0c0a30c42f98b04919b28ac4fd85f3148117de0fd813286630cc42fb8be50bea2f8a300c1bb2a4606c22ffc5ff0c0237f40b88e0c8c0305a486045ff82fe3a222fdc78b15e5179646686010bca17fc2fd8b008c0318042f785f315f1180657a8607184d17ae4f685eb184a180461345eb8bde17ac61449ed97c22f742f48bde8bef17dc2fd8c3093d358ec80f8c292c7a309a4f3c9e718ee324c0be8c8093cf279c688817919a9279e0bd8185198d15ae20d83a28acf279c2b38a2f0ae228e22b3c56b0ace28ca4f3c9e913ce15944f64da5809e02126cfc04f05b2020a6c3c04f0105036e92894508197036c065424b849e092a692c4a9294130be01384df2a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x2dee07b812e96cb183c14e916c96bf11543ed4af58aa2152c88f4ae98c2e1aaca364ac9a0d2517c83f4aa789da503a2dcd105011201340e8842d0cf219dc2dc85dc91531adc454904c95470a7cac94319810e013418c8e8704cd27c64f882fb05ee288a4f8c9f905fa27c254ec9ef00ae245a265c50901e616c42d481d30a66132a54cc42b25ad0e361c68722952b0e343eb8c3e94ff10848b749eda9aa25524a1c42929750cd619a90af15911bee0a383a0820f1bec1c383448203041c08047818aea42fc327471d89b6578236fd069298a41fa335c19f080919765f7851117f110de67c8061086d12ee0e288c8886f33e409586e30dbe0d741ad8351086e0b7c25d9105002a177433c8783228a117c80e831b04f608c48d244bb8976015221bccf900aa10dc25dcc55011a332221bc4370c46004c68b812b0992169c6958d2f0d0e12ea21bccf900aa04ac21b84c90b4e349c695867f09771b7c1ad87830da20d44393812b1a3a487c69744379962345a02ac055086e3212250c777107910de36886e5007a345c8fa80c9137a01e421b84a10aa213d2250c12b099110de37186d125a901566428cc1007a01e40ae9069051626f484080550026128469084bb1a150c4eafa95fd17ad09be2ee89e882570c4c095826f086e0a2ca2294b2862709bc095843706260a7c683431384de01bc21b82ab285109be13783130cd604ac21b828b06ba0d441498c7b0cba3382335c12b086e0a2c1ae835119da325432ec23d23c609f2189c26f086e0c4c38e828f0cd6197463f471d825631ec83a8ce08cd709bc189865d195e31e232ec3510da21acc391835b0d5204ac21b828b06ba0b948f1827d20ea33bc6788d4d05ae2a8c38d8cea8627188c0098a7f191509be095843704de188c009865d06260a3467f465d825610dc146829519e90c4e137865d26e60c4a32ec12b086e0a3463d431384de0d6c354812b086e0a2c1ae82e5010e0c4c00a807b18e90c4e13786a902560d741ad843705160b948ab8087002a01ec5748c7a84df04ac21b826f051a341a137c299086d04ae21b812b0d6e2a54137831305323252189c43702561adc137821505625722137ca9502560d4435c835b0d6e10dc145835d06be0c4c6768c9504de318c14d8fcb0e3a023466b431382561ae435b86df0da219743b4865d152a10dc1458aa7047a0c4c095866b086e0a2c19383250802153409586b70d621b7c37193548cbb2a5421b828b064e0c9432e823d0626100c14f8a98847b0ca419280430479197654a8aa7086d04ae21b86df0da20d741ad835106be27b454e86230d561ad400986d91a7e1e043918d4319d20a5c14a8c8b1f8a4c7402a81a918b209ec6668ca70256098c086895312b6255c32e879712860c2c4a34a9d886e45944f68d3b086e2a74553c29f18f12a7621b82991a752a568b284368e3b114c38e49ed93da2a5254cc29d18fd2a5654a8d3b086e0a2c13789bd053e30ea54aca95137a402254acd3b086e26f414f8c8a93db10dc145826f2a7d19ae36f86d10d6e1ae43b544378cd6004c21b8d170d6e349a38ec6df0da20c9c19284030802069c3b444a1a8ce0154a0d907b210201146858cb5194634846728e3b094119ae3118a990e3a10dc33586e30dbe1b4437289bd019241fc2ea862109c612942a584f48e3b0d6c36f866b086e2a6435c878113da0c1418786d90e3a1834030867d064a0cac6428c551a5e009454a82b51a161d1caa4937921f2328c690933f19392a5631186e30da2175467285c504c62a5457a865d15f92a6668b8623086e27b4030900d0dc61b4415b803d0baa46924f6c9ed20d2321421b8061196127b668b90690e3a188c21b80610cfa1b8c36889ed0b821754021958506263154642860d064e0c9425880250c5e22dc40493c702ba286caa68d0a93db0d4436884370d721c8c33586d900c20d74192946304f62a644f695e719e12a665af8a930bce2d924f6c43700c20d741a8832528c609ec1ad86df0cd61ae43c089ed0eee1c7254ac3510da21c8c54e8b7d0be22dea53fd07519d11c76335871d04e6319a38ec66b0e3a34fc53f8091193129fe335871d1a7e004c21b89bd281233ba38ec43700c219ac21b86b91aae0d44368872306b61b7c1af835d0d6e354436c867d0dc60ca41928c670e3a555453f85e50baa26f40218c99047a11e401282b51a2618843078747094a43e42a181851a9d29fe33584370d6e1ae438e95550dbe0d741a88327064a0c4c187827b1c3e4d342018b271a251c763358c67086e1ae41a886d10e460d6c1af835d0d6e354433e83290dca0c9453f825f061e09ec4de860f193212c40128043048a43ec2e080450c5e22c43fc84c5090211c402d84ff0e3a352a53fc66b086e1ae46ab835b06be0d741a886b71aa219f41948325065629fc1318cef137a32640128043047a0ad4689860f2a921d1c87c8cad030a327499f8d4e94ff19ac21b86b91aae0d44368872306b61b7c3c086b714fe0c445458a970f2a2a4a53fcd5706b61b7c3c0835f06ba0d446a886d1212233743a0876b0ed24c6464c84b1004a29fc15a8cef0b8a52a253fca8b0f5e2a4a21bc35b0cd60d74635835b0cd60d7465c835106b629fc55386b3152a11a436f866b0f021b6467c835d04fa31846a68c4700f650941728d2f0c8e10dc54c4ae98126) (ReplayFast.packedGroup 6 0x4fe25a8c1f126552d3e5a88b4f0bce2a2a93fc4570fc549563bd87daa02749547e0868b2025495634b867f1f85449e1ab9126a49b3da40868edc9dc70d641b284629d273a4c7e581711dc53bfe1c48e2504623bfa923c3991e0942ee1ff90baa4730da4172522786b20d94230441b8e6a106c1f083a29c8f3e1c14a8e46a4271c4438987da8e170d5c1b3827c86ff0dfc385514fabfe021a21cc377081a0ecc21c513182e244c2899c2b322652e065c0914e94d710ac5354d0f851e4b92462c1a7118933c62538cf08de71bcc6874b65895a2d928fec2bd279d47863888da6a3af01846e549e1895a27822fbc48b1ba90e2e1c585f697034ffc26243c987922e0288fc79b223d46fe0b59386a23300ac88c4b4d88422d325b8c48b16e1462e3e28a7ea0ab134c9b24859a6524152005c3b910b10006000800a9727057c5c94ca5853232928b6c1252a21458e0159536a2bf12dc8f0514d8a424dba898d05f226144ce0159548a25700aca965123895251e25bbc04f16ed447e33e95faa0b712bc82d426b895a09aa88dc48328a94466159954aa22b1c44a6850c1895a52b2431c02910c542f6251948c843f0a8410f43db88360e041ed8462a16f0f9c39d50b381e20cd2213c427217941c61aa9070a15f19b404350ab895e522c29e509f813238da849c825108a55ea848c3992b51422e84580611f66027c04b8e36a11755cc71b809b1ae1421638383468b33003410c41418732082c2cc82f705de08640a08836846f023c7d94227853252a20ebc227046e008208ac0f103ae045208cc0f306fe144408c870aa04f162c2c08ff4944b386c704816b1ce1287e51283ad078a287a2cecb331f9e0f2c50095b50b39408626884f4a03f14ac827500d8d9e5792804c52302d65072623c617188d3e4635991409c1b12ccab147ef8d3e3eca199c7ef066605e40be81751c193cee12c90610ce53be638a87110be5397672e8ef916b21e4c5aa45038a8a154c2814ef98f321eac5b74e5d96ce2dac3ca8b529c634f5481e80e890d70ffc4354d89895a50f483584db0b82544c29f4943871e250a435c55523a9215606c90208fdf51f41998dff030638c21e1d09f0a2a14645a2434b8526389a199c3332bf2362472e4333a8fa38a208bc0b707860ccc42a88510fde21ac1a581168ddf107c20e8088869f03c4208834e87a30dcc05b86ef07a242ca13ac30704e910e63d382f908713b6e90985769d231be437b84769d1f19248c54e898aaa2b6a02ec38f01ee01740984d25896a349272fc1f522b939168ee876a9c4b0e24186846090bb42b4329482f905e2172689c6f907192f765ee81671a25387e923808a9c0b156c09a4d8b87020fb423142598ce6096433b4d8982ee05f4702474d8c1e201c3ff90510e9a1f9a6a9c25500413546ab893b8903f29646a9881f1c8927f61dc89fc96e300dc23c4b15962a0bbc59a4b3396662dc26a3c75f067a0b0c9bf4943849a250a69bc2c30ca534be8ee8768918f234c84291b3118d32d6277952e98871d9c6214a75858629d2274c8d309d21fc263cc52923ba1572621d3c918f23be2309cc1918361e8c5de41679a6e059c65a8d47016a51ec69781731dde057430987671886114c15e840b1cbe489c69090b50fe6366c6cc877700e62dc2621cc431b21184e6c886131887025c6c546139b22365c6c984830d2a12ac2298d5109da184c28f85290a92150c95a887d110221dc43c8c431b363a44aa18ab70d5e355e3ee92d10405310e2c184b309b6120c3c4871b28aa50445df810b183e1e44a6e82008c2736446a884ed09ce23143098d9a918b16949ed46139b22365c34a8d930906160c2598c4518861e2438d9411118a362415a829f0c262d9a462c4ab118935466cb8d9309061a54255933d1b36166c6a8855d0e824ad443f8d5590ae428a6a8c4830956311462185270a524d142598d89118b0ac44624d4f8df24eca6a3cd4702ce32d47874d4780c2351a6a5d01b282211fa6a3c167012e3c0a65ac1671a6e363c65a8cb723f9096e2ef90ab04b534de0b38d371e21350e7c894569a6f059c0488f0f011e34bc0b981671dde05fc0ae8d368a371c6c28d4d379a6e3c0a69fc7670ec21af269bc5a327a2510c7848f171e32441c229871b0b0a1ddc83182031842072c3c24d2f82ce06047894d2b9842308c3d18bc29a431aac96c4d1da3064462689cedb02de3a3a687c0bd0665342e1a9835703da051c0e84d0788062c9c7d24b339a0e2ccc3c58b309a0f1e5c3c88b6c96e32dc459a87a316dd33fe3b38ef899eb0104277925499e3120c2c7946899df0e041c4824299db1acc2b44ceb8c1e0a6431743438e020d0a672d1dd222933861b0835304f9335e98781c50036020a668c521096e4aea65cc3a9080932c6617881111264c22617c0a5185d32be88692df034a32b600a8305010d328e25687452a26278264ec2670639326695791f884eb0e241268274992b2c046ce8e4f0136358263fca17017624a2551caa31c4931ee09a84e294971c1c8eb44e9815600fc0d6833d09d203aa51cca3914961e7451b4a398f2e1ebc51c4c79894648e492e4c758d5a15a2635ccab03a1319e273962898c330cc62cd1dd2699315659c91751599311e3548676987f129c88d84c097f3148425691c50e8a15fc5f7d2b911652df6456905f2771)) (q (ReplayFast.packedGroup 6 0x5506aa08dc104c236caaa5d1dd0ed955260239157221e00c48c882e1029206d40e495438b7a008426b80b2aa8309941318f7aaa7b09946124d21a3a6040c38a8d20aa6f583c27150c586c24184862525d808647c430b91d924b954c616f8cd6aa5b185c1619030aa4735dc0c28d7eaa3717443a5551782de363a4a1c203040e250c18d5513867a067c5fb40df81be090aa88d0ef2c0108060d384430401036e05380daaa1f06147d2550daa661b4ca865297a3e213cc02386170ba200d48ee876d25821a9c8b3820f2a5240c494b80d30485288651c8a20aa1b54cc82786d7235a14c292ec4f5099e413a69bc12329211d2e3b38d3689e313c492e44e989de31e4274462b8e96170c31554698d4e51a2955d1b3008611fca6c92aa991f324464795331ad1358663e95331ac154166b68c972a6553fe253857d2aad53e60cf80e6a9df148ca7f54dd89ce47c29acc01726b1536e30c94d8a9ab09143858412a9a3134c27d54cb80c235baa62c0611b7553063ae85a5290627dc958864ea97701846f654b78b4a570291bc5cd0b8e48daa59c42d1fa1350e6a1855ca95b02940b480c4a95301846db5311857a4c42a53c4ef26795286164864c8ea31d443ed549b8e0e13d2a46c1cb2655522e0c2959a9f8306bc8c84f7f9f8241d47bf45978b2e4dba2ccc02f03060a84197859905420cbc8dd407f834601fa382c70509c552260189425250952060308d748fcb05a4052820b07321f9441388d6a6db0e649b6547d9dea45ea8cac1232a0a465294ad50f252951ee3a78fcea7af0b0c9eb5479821a382aa3bc0610dbd51be0308db4a8d3185c8fc5467a70e3ecc21a8fa4a8c71fdc40780c2a8c33bd4712545f8c1e0a748c0545580c24644a6591e2a3031d3c01e943d08f6136c2e0918104d5444e0cb907ea1bf1d3c88950838152420c92940fb89c603ec86f542985ae4a229c8c2bf27214fe69fc885ea7eb0cbc26f93f4a81f0cbc06153f5821e030a852c02f21494f3ea60836d024e546a9c3c4312c254dbe9c38da100c24a8e09d8e2b012e3cfa1a6c2b1069932662388c98a4d70ad4ac4519b82d23bba8a8d1dd0a61445e0b78eeea19f183ca5c915106993d3621692e4915f49ac4578b649e8b15f47b84f39a286019279bc0971f490d36254869506993cc6af794608ac7183c14a93f4893b148461f421b802212748cd821a850b0b5c0029288848f1a74154874f1b1104ee9c3936f19823cc4834907f05160574a07910f22ae06f416a824720de4a0c9ff81af1dde1b7c09d860f050a3e9474d839928510a162548eef05aa06f40ae828b0972461c14285631e96004400783992ba64bc2142c5251ddd04ee8d98eef035e057466c8a731d4e2bd405284e30276172c415918320a212943058284848f503c8ab82d5221e06f483f803d048e56cca1293af032e3bbc79c8f371e893ce679c8e9f1e6612f48be94b89e733a9c25e8f69205a223c8044f379e723dbc752802f04c24a8a123cf31281e011c8ab910f20d241fc01e824724ca05240a282cb094a008411795ed0cd208a4032847f278627a2123cf31281e4a2c834907f231a33040da82470596332c392c047252e49b2123ceef281e455c16a910f037a41fc0ae90690516188c1238f451f4a4f3c140c39904161c92123d07f1dde3cc4a07915705aa443c0de815d20d20a2c14082471e950a06834828b20fe057488781bd22ae0b547779075209e147c7a68047036a221c2409117073253b4867887d10564144140820b1e6e1a8c9355117a0ea41fc0da928b221e46346608cc728aa49b27a6cf4d1e720e641059116a8ab09dc1ab81d0a88b413c293852924ea46aaa14c0a522fd4ffe941928b008e00c4887918d20ea07441ab8b132af94996887904f0292464288bd11705013cf6290857d0a793cc683f815d007a3cc4a37940f008e3cfc7ac92651eaa41bc94081af1d3e3bbc79e8f4aa4cb1a7483f815d20d20a2c254852110c221fc9328eef032e3d2c5f6874f09023622932c28b09523d3c7a595b305823a7c79993b91092415c8048f529e9f38eca5b4f3d9a1e0e64052884910524ffa23ec48108f93cc67ab8f3f007a509483a907f02ba41a4145926520de4a047778f3d1e62211c41d8f4b1e663a7c1058261005e536a79ecf3d1e9e05047545265807a509483a9069051651bc7ac8f4b1e663d5430882d724ca082c13084a70a42211c58b883b000e38ec10c8eef065e064474f540fa70e3682935c4a724d50506017832f02814ffeaa98084a7f3417c1434f31a772343c79853f5a94e51829f5c8931022030a9edc48d28793cf679e90751ee54f3e7a390751e5d4f3638a9558a7234e44882534985764d229dec29528c11ef621087bd25ad4ec629384e726c547962e886529a43479469082df23a6413c8ee906124ea0d9c1aa83610a5a4aea24bc185092d4e763a784a90c624474a86421d8c66522410e5387a70e4e729d0c6cf0a614e7604e8f3ea70f4e1c9ce89bd1e654e769c3940923ea3d5a9c3c0911c554dbe0308da0a643090411f820f0e0e1b9a98ac0a90082008297ec18927e90d16383838306894bde128906087cb15ec7ec40c7a57e0f94a9e40c3818e000c061482faa761d9ca4d4323870608cca2841878272061c4178322a5cb45bcb118782a5b300ac0b38074a577074470f52b98962) (q (ReplayFast.packedGroup 6 0x38224fec18502fe3b524fad56d2b1239c21dec3bd141e27f44ff458ba58a423460c879717790f260b88e22875f27d41d7860314750ebe52185f9147905060a08b2707922e341da8baa862757d41899087223e1e7c5ea4141885e0ebc59341038b163d1203fd1bb02823f147c4807f1ba6040c9c88fa927da3c3c04c95df1ea241ec76353ed80fe050408193911f52374ca0d94a2a5eb1f443e28f3b265d436e86d93ec82834bd403f8c570282188c009944502054bd60819391013a040c0a0807f0c46004c67e94448283050403f81031b624e4404e8f78a5331cfc1d151bb992a040a0a0c103192a05021ebcfb30e363ef20a0c1032722579403f803d20fe0574932936f20f64ba4a0d908f04f246ec6df8dcb07ae05046c751bb813a3eb47d28f031d7253b413180a5065e203441b91baa4cb026ca4f4f3d9f6616542cd8fbc800320fc408800085030a0455c4d21894e3cf242fc11d01cd040e0818f89020601fc6e98e6310be023c7d4485f820601fc731885f1fb2345c94c485f9a2e217c7e282bd1a41217e14b820b095e374c1318029030a01d4403883f253e08642e0832f280e3b1a140caf10f222bca081c07f0502359442f81030c46004c94c42818122040c311801325320a02081c07f020636c408180911c7948a63e282f0a3a7477432550918e361bd4355c5a91831040e03f81030d5602446eb46ab820601fc355889d8122217e04b8dbe8d5702443554859812a4dba355c5210afa188c00982970d56185caa5864b280e1d0482d8d78820701fc6b28103050115de6b28281813a3932081c1031ccd04ee04d936e820714842be84b30c2e1aac16f86770eea026c044936f037a071408193110aee38641458e59113a05c4848407f80c201fc09d926527fe46448f1828b058e3f147c4915705aa443c0de815d1e1e0a047ec466b808e01848c691d2827701fc0308fa91cc604ec335918d209e0184abd885e827701fc7c480611f52398c151802d1fb204ec335c0931ea104ee2578d1b1a2e011c8d6910f2452021c7878521037a0b540b788a5147e01d47638fc50ffe067c816959125e901fe030866b10b24ffc8c8807f033a04ea8e9d1d318d504ee09d92a3813e3de242cc66b10b2025c71e485980c23de2335c8590cd536767e495351e252166030926527fe46448f1807f00622162635cc6b010919ae030866b2bfe4a8a335d5fb221e06f403095e70c46004c6ce84ab0cd6025c7d68f0319fa48dc4618eb88cd700b42558623002614cc04b8047010e0b5488781c9231a018430b8f0319fa00dc2528a3f24525564aa18fa523ba1cfc19c844f0cd5367688781c9008e021c8c692e90c46004c030861719123934914902f006e1294032931f2c0a0e2424086a32c22399c91b885f90be3672b08ce190a662fb4aac954310fa477439f94ed0cd63962afec09f2bf957eeafd95ff813e0184afec0951c9957ee8d6936eabf339bc38d8e76abe7570c84b87daabdf0d5423055e7852e0a3472655e5abca3de41478f82abcb0a541468fa4ab9b573471e829b1f05573614b95cc8fdf1a8c3f755d3814a574a42cc047010a463442c913b01fe16f401051d3808e32ac1ab8b1304ee465a8d2d18d00c2474c8829061002a4692af0c5a917b553fe325874129fd577e0b481409b0b5784aef8d85189d57866468d01011e316aaefc09d012e30f26c2c09118f9217e8c692e9235a011c8878273006e0724aa181a71aba008410985b70daa4d4c8f3902f154e57ca1ebcd7f1ae6098435194ed07322ac442f86a707ae36126cec617094a46b4023910f006e0724aa18d5d004216dc9a9854923263672a20d441290957662c184a70306148426f9309187e225c41f8f3184160a54197802f1e61574eaf5900890270d1c38385cd26a5087e017832f043e204c06255b5894e1d249cf95b4ab93500c27d85270ab956d62ca869f098136761648650992b00f4a124b019b3a2c0464a8099013e359a991c4af0a4605bc9914b2185fa2c82ad5c797148d05061468140ab37027c9b755939daa230c78e558f808254b2a34c02d00563aca94cc6ab05be4a6482786172a9651a432592e50a9210b423f8015011556260b88e1aa60b566c98283d6ab0b0d1c38387630ab95176195832506be0d44a2e53ffa3264ffa848c825108a4242abec16702da3a32abdc273246e51cc1ac8276a46f00dc09181a12b5a13bc46984fb246d55ce08085009a6b32a465386e69a6734d469986e6aae30b0ca89801f1ff555260e292fca04f161c813548983463f1203fd265291200c403f9549209d552e35582df2532185c993904f23a61c9486292f720c245bc1b38355203a4aea8ecc61723b2193432886a72a9521663228858aaaf0b0c92e552da58211fa42cc273008e00dc82785c72ae22164aab52978c2e4c9c82791990ba247c4a96848d0c96133c13986ff252e13d2ab8c617209e09cc9938f3b0e7249dc298556386ce0d5402580b325d9556629885bd2aaf135c0105553aa5a47548f8553daa7a09846af554d8ef616b2a7ac0ab015214c29d0cbc7094948c68ee93a10ed91c9693b84a485c3478c8ab928b2b660b8439282ca9f03098c7c044bda46212f294ad6271f49033e7e2946729ea3d02065c20f007e2ddca9482430196033c069929493f7090c12a89e893eb27e44fa85f513f5) (ReplayFast.packedGroup 6 0x3a545c28b529d2b48643984a6f8f12194c2e885cd223e2e145b38a6f272d391e8438e35a4c6184a5c3ce611cfa0f1c38d8bcc970b391c7c38e60943328645c38bc0862f16243c4807f057a1a7c5c28e350eee16c418b4e35970a0af403f90691b5738d404a809100c236aa71ad43b1c692f8e1c690c90b9a194a5c2c453057a0c7c03f8be30f121e048d28b849d031e249eb93969c43433418f4e0f9c423a547074e2182ce3a040b58e20a16716c4ae04edba9c645f4485485d8a4a06fc76d43178f1242cc60e842f217e4f94309885d062d511604680611bc9510638d8e7ca877026ca654c43857a310aa0fc16d05360e6451f807505aa201c3ff932b20a240b40de95a89f0b082c14b8f850505501e023913da9fa1f925bfc2e705ae44f49f28bd120e22dfa330c2d70cc12dfe17382d726ce2dfa9ffd12111c14fce29085251e394fb69dc8e3ca7bb1e149f292e6a72f1e045b552978f0a4f94a4652318b0a3fe246bc09d1add1f9677a846285b34c4416d82d909ca479a000c32f052a14943f2839902d2235c4158001104d46968668ee4a27b2dfca788b748cc3184433093b8a1673074a788bbc9fa3406c5d28b09042e30b25f1c7890ece51b40d382bd08a652142ba90b5062519869cb866087832dac18f83c117a12efe01682ad2b390f061e0843d1749297e55f8a5f16111fbe3f79296970b0af422986530f02193c2e683130c361c8c85a83531fa129be3c58b688a6b306c5cb8a3517ea14d405e8be287870f0c5df4731a3e240c439891d4943b3074537857117fd285e91884a493d724a45218a2d0a2e27aa1ddc54f23e10ede1dd8a0b163a0edc59243bb942e0f341dd8b84942f28741da8a1693d724a44f58a2d2166285a856d0ad219a4692856c0350c9242b486490b522794f5e5b392c58f2e2cba2c5d2c50b164f5c3d7879d18694f5e2c592c517a21e545e652198ece48648ef535994861e54523532d8afe3ffa772c2f30b52162a74acee502de3a5298eca432b56288a5bccb7905da2bb22aec55703f21572955c719148544f689e94fca3cb0ae48f252978d0e1a847dd527da5321292931c7850efe0d4c3658722a4bb50448f85211a65a19440b38eca8e7753a439d51d9a7e6548a315c4ad0c55465e030941ea1bf12b486f50cfa19e51da24bc4ad092d3d3e2568f4e818f066c0634e478756391a77fc30d1dfd045e0ee8116988750ec621515da03645723ccc7a50f3128663d38a18a19f4c749ff50af895e522a812c4ad29dd0de614c90ce822b0de408a4a2f86ba28ba80fd48f2a650b7635782dc9a571724a6d45b38d5a19b47a680888b3b102c2ce437386c616ca08bc373022d310e0d68c4294b3188c52c4d258d0634925c9c2951725309e03f9210869f0de41a74a2f86ce309a38cc719145d13e614c84f88e67298c76346a783ee01aa328d32d02de059c7454171a03e06140b8407f8c4642bc03f86510e661a9c3ae9296993f409433c417182e23862591c6cd0db61db23d8c35906d209f2399c623215e194403f91f10e661524827473380fe47c431190af0ca21ec416191d50e66413a3d8c07f2332010c8f88b231a56188c8578651209e47648ee84cf0a621ec492e806329212c8e6958623215e194403f8617232e191c11f8c9f04aa2c8c3aa876711a64aac1ac8342964701fc31190af0ca2465c6958b2327ae555a8d2c035216a432491e839300c9465e31190af0ca201fc8f8904f23ba1524aa950af8026345a80fce591e1205bc7e44f51a6b2034ca4d4be5a6de3d425abd52924c5194632886a71a5649f2328c07f20ea2f9403f8651203e1ec402391a5044231ac5ab95328443011c0428cab006a0d5c1b58b13239208848cb508b82da05fc745465197ca469403f86170ca217242e7904f16ae460a5f2c07f20ea1ec48d2807f0c2e34ac5f282c3008e54342d7810308ce47c432590af28222e0c84553919c9a543c7d64be59a562f925abcc8919fa025c68d479196b22cac3c88b56a65b399c703816b1c31422e8458fde8aef15dc73152ef84ca39323d8c48d0f61472e2409198a3770cdc201511f871a447a8aed0b520ce08fa5dfc9652b422d02081c1030b12457211dcc19177e306a115c337045608ec8e5410382064bbc7b2515d8b1a15fc7af511fa15a0c7a5f0cbe1223d05560e28154a23f388c0b38e96a11b4f543ed4a49a9d62922843cc1d18361e445de4fd188a651027a2ca1b1f492ece01a846122ba5162352cbb30d493a0e50d8fc49a57174403f42f993de282c17c8a00977f1e2c60e4b9d88c607f25b0c03504e20e1403249fd93fa3f12591c64716c208fa58dd1272b612c2e30b932c943f2c8c58d83ad16551ec68cc807e8e771cec9ee908e8c27184c3d88c1f0f5a2f023d8c7a70f4a1e7c5df47998f621e645eb4a198f1a1e945e14a158f1a1e945ce4a13943e284c50c83b3142917ee58585fb15dd30ae5ab8b1b07722c8a5d9c2f3164d2ea67d9828f1f9d2e360e78fd0970734acaad8c1f0f222efa3acc0a9240e0562376c969163a2d9c5a486ed02311d463a887590fb52c9e1e28c2b17590f1659383c507722ea2593cb8307662e22352c6a51f8928f6a738ba3075a2eca51dcbcd0bc62f224fac9f51f890f267e78a3b07923a0a51dc18502da3c9a352c7e31f4a3f3c35285890c2527f64fe8e710306)))) (q (q (ReplayFast.packedGroup 6 0x3f143b1807f0f1242fc3f7864911a60f1c1a38ba51f2a0cbc76943c7861a1d9c03f8789217e1fbc92e858b1f6a10bc5bf43bf96d63ed41538e6e876b09e4aa08b08862f537481886191a650c3603f87890fde30441df87850aea1dfc931873906c20d4c32585570ba247b423882770be50bd610b807f017201cc918807f1f761e243f7869f0ece3f142198bbd0f96306438d8ff8842f01fc3c480b90fde085c3bb82f31821085e03f878901721fbc0398fbb265a085c1868e7505ea41a2186c07f265a1e241488b5305eb19048488ff8842f01fc3c487ef14b902e6039878900fe47d417a80b90eee0c5c85f87670ec60f6c2c68585076a0ae432488d3068e1a1c5d28c2d1f2a085c58490cd061a162a1dac3db0ece3f143b1807f0f1242fc29a87cb1cba0f1c9f78687174a0f341da9359176a111c7ae43c78ec60b9c21b9219199e0f0218bc0b90eee47d417a878900fe0f1c74a8789077e1e943cc87ab062e30e21e3c07f0d0e1a7a05cd1f505ea01cc3c4807f017242fc91887671f8a1d8c03f8789078e0ae43248f9b11a63b641a3832f172a2e5c2fa85f91732433455443c780fe47d473a82e7086e14d421783c6817301cc03f8d4123ea0bd417384370f1203c405c84ed09de4abc7e294111ff23b6432585850e36174434f8613183e3e6c1a394f1065e285217ac78905e60bd43bb83db80fe1a1c60842f580e61e2403f8e751ffe4cb41ed878105ea14d43e58e5d083651147b1441b80fe350420d8f9b08a6569229ac7891c42162a20dc2e7086e1e2416c873087b712bc03f82bd05723f145df8f9a87a3098c58443c780fe35043b38fc50ec60f047cd82ad1cba1f2c59543c18ba2537491042f58ca617343c4878105ea106c1c6823a85eb194c2e687890f020bd450c838d07810efe3c48c370f521e845e8831718690bd63c487810ca6286461185cd0f3e0e3461040f1a6d251aa05cc2e7086e0af4a369483256101ce3c483d10b620f4403f878901e242fc34680b900e61ddc1df803707b63c342a9854f148e4d4c3249397008e0bd45e881fb21ba1f9217ac2f5078e3e921dfc0b90d1a03c41e880730eee1e2403f90bf091a2fcc5f4407383a61e241df807f217e188c00988cf006e0f6c78685530a9e352c8f893530c9214d40f981fb1dc64fbc91b85db0e565104039809712d22c7405b8ec08e57282c4f58929145a31fc14b85171c15176e5218ba116ce0f340398e608a6b3a0498e8073170d0f6e3b385a887a301fc3c480f1217e02e41e8803d20d241fca12864908fe15548ea94110b16119c83d8c7a87a301fc2c4868d18221ddc3c480f1217e02e43118013119e2f8c1e883db27d230642c58ee327de2e5c29a92370eaa176c39584e7255e49d4a50472b806e4d4c90484788bb707d42aa89c717ea145c05d8ede8a6b41c49f48c19217e431c59185db182a13ec50e841f08c60e242f88aec87b701fc3c490bf215a011c89e858a87a31e243b287211832162c1fb83f5146a2d4c0399440877f0efc3249068877f00f423f854f0b51061eaf689e881e31a3405c85890a6a1ddc03f8c110f1216c403f8c1110361e240e98a6f0a66307468994f103e607e40fd8c35186e277c5238a7d01e20f445d283db176a0efc3958f37030d29be03f8f0d1821206e64a87890b62188c0098c1d1a26113c22181f314de361440d4d138f1201fc9ee8312913b22742bb45358d1a02e42c4878900fe14d468984670b62106a689c58901721a3429a878900fe344c84085a914b9344e3c4807f119e00dc52e8f0d1c8e344c0fd87e5008e43726c5c2c90ca5344e3c4807f252e0c4a29ac07f0a6a32545f1d36f012a027c72b45358f1201fc9b985351e1a391c4678a6f2c420c4a537c03700fe110c0f981fb2656011c79c48d78c964abc23f48cf919e025c46b48cfaa72395a40dcda523cd14d69b9878900fe304420d869f0eea113c221823b17c61c8c6c58d1307e6173489d85348d3f1e2460d8c1108361e2c18b8c188d1b02e43c4807f0fdd02e605c85890f1201fc34f868d0eee16c4608468d817201fc8fa8daa89c32da43c58b6687831e343c98c1e862f344c1c685cd28d504e62e6864a817304e4346877703a60c5c2c4878900fe30447c390bf27d230d484385332432154c2a78a4717fa0f040f981fb27de29f44ef8ba525b602e428b881b119e13821e0c78927d230d453783c10e363f1a843c1390eee1a3403f87890b1216a46084f878f1201fc7c38e95a9e21e0493182b91d293e1e0e98c371e1a307461a831308b207cc0fc81fb14fa4aac4ef80f107a22e9471a86530c96234c15c84a32b0938d62e8945087a31c6c1e84c1d8f12504480d9353091a11da608c789183a53c485f8e3494df1904a0b40018052000209cc69f062e16243c4807f027229bc85f86411822505c7864c118c8219243c48c110dea30642c5830d0bfa2bb2537c589062e1a7c09c82b90f1201fc52e8a6f1c8e3a540f9830d00c2367c2ef848d0be53a563c4807f06261e149f2836106a60c74030827a9c8f504437a8d4b2b322e1600a81ed010929be03f85890d3e3c3452ec789083653c4836823a88371e247234139a3ea1e2403f8a6f1d2a3e1c78687630a8a154c3908b8514163a040f993ef083629740ab8b25076e04e2786c7890b5104e609c8f0c9f0f1e2403f91f514de) (ReplayFast.packedGroup 6 0x442c05d41f59b0237ac0878da880db0444753404b87ee054a024c0bb047a091c02491932b35012605d959b047a02ec12383d32b3600f4254869d096641fc83d9565270641a425e86530b82174c11c82310bde21fc2608481287a01b403486a700d604d431484f50e4e012c0248b7903ea0efc1d386e50d4a52bc1b64653a0f6138c314901f2aca4e0c83f815d20d212f434e84b3095241ac24084c110fe448443e84e309b60a2c32991611fd60b5c6ce465390ae4e0c34e8fc716ca3f82314c6c91c2517be42b84a90d3a40fa123c23d0176091c2e1d0812b3512f62c1857d1fc1091e11e80bb048e027c1e9936e848f566c9c1809d20fe05746eb8521091a091c6e5437fa0d6138c26d8481187d08f605d959b06fe02ec25e80970a021a74166881f047a160c5a985619cda1694733423d8d3a23dc25484b31cfe390473c85a516a608f42e28b490ac24a4a280c273006e1a74166881f11ee140434e84830c1e21d2280c52109521a742598c911c82183c58b88751cfa120438744bd81760dfc04b8501012e399424184a90d3a4ad443f885709ee149425e4577a03e46b463944bd9cda399c70c84bd29ad140673284830a4213de254869d256a21fc25984f710c239aa27bcc89203d13362c18e64897b1d042d2943487b7160c2be8de886ff02ec04b857686fb0b3c5a9432197da22d469040fd8b4a069c22b8a1d1a9e4cf205dcfdb0d2e194c05d908106fa194c05d938305fe3f14346941b01f909465558ab1075a2afa116c89721d22d92080c4bd185d02ee05d837d02023f14154848d17e65452080c043075612345f98dd304ca2b3438592e30a022f640808be7159a085459c8c55045a2f7c1988b8f0b860944190907d10a2268c465851106fd0df634b80bb04f25504329837d0d1a2a4477682ca86fb02ecaa08279054a0b3454843359f2e0cbc76a40bb8d2e02ea11ed40309f61e649a9411b8a020d5c26640bb8ca602ec83f95652326068c8348fc505fe0a2c07e41199fea3d3c78d40fd9fb23d3c78740f38f32138a05dc6530bde1bb407e80bb01e64d4c08c8fd702363f7c73185a505562d4c285850d16ce4f0c4b4411b980a2d2431482ab055230349c58e768233194c37680f31fbe345c68d83db059d03ce32985ef0dda03f405d805101e6046c7318fd91fae0aac5318b4916ba14d42e1812312d204645b393d5207a08fa08dce631fae0aac5a48b430a6a1424091896881e7194c2f786ed01fa02ec145811b1fbe3f647eb83e50a6a1484275823d01e63f1211ec1231a36345c22b95131ea209a4138951082370a2c40d828b1fb23f5c1f285350a4203cca808fc481e7346c7318497112e43a4ac5901f1fb902ee23880bb01e6046c14582ab055208f473b8c8d07b63f1208dc4710ba6172c2e08fdf1a2e398c68d85a5230612c446392c90aae3b1c3a094cd25b103ce05d84f70526085402881d316922d0c54880f3103625a2079c37d0a1203cc08d833510422c7446893d525ba2d9a27bc28b09ee206e09185359cc614d47ec44f78472170414584f71cc63f647eb8a6329f23b1a27bcfc51cc63f647eb83e50a42541c87e8496817701440319097046208cc05d81018556398a07ed269221d03be28080ef01fa1354a0184f7042a040492882290526206c58e8969119e0cd2376c6ed13d528762d2876124fd27ae15282cd16ba17147c446ed8bde11c4376806313d51bb63cc84fb0dda27ae15282cd152209847c446ed854a014484b86ed016a0b345a1896916ce2d2437581188ddb425c152805127b21bb23ccc6cf2c2d17be87689eb0bde01ac2e98ab7006e1e642f945ef806e43b4971823125ee0a4c59c8b630bde2d9a50cc0b3038a361a4fdc037261527ae01b89c68ddb0b3405dcb4312d22c7405d86ec938f011c98f808690ab12c42568e708ca721542468bf30d2e2f944e390f3025a194c4d149c78b56409c5ed48558d2e452c4f58be5110e11c4023906920fe00f442a84ed0aa206bc7e28431138e019448c93c301ae27ec7c449c780c6271c0f1947d1335215602385ab204e271c0328aed05ee2ef442a83f3224d271e03189c7296a0e241f98ef508c1221e0239069007a41ac443912f00ce43c41188367208927ae139906920fe00f4271943d17ca011c4f5906f035e3f142188a1900ca285455f8261078e3e2250cd09700c64f6477f8bb9179a266c5c5851701763b4a4f5c0470b56409c4f5806515da0bdc5de83f3142b3bd472f49eb80c6271ca5a83f31dfd24662e29338919f13ec36786e10baa03f4280835702021c9c1148b670a2e25a240dcb4317e208a4a5547ab81262f923d2c22f22d11e6683092f71cb51d962008e828e67154483f472b8a4212b42bd872a8e6302645f2472b8e9e14da34fc17512311a3614582a9291250b2329d4f31af6176e08794f31bbd15d61668b52854b0a941558e3e8a6b1ccc7eb4447818a106e40b853e87b71d848d9804308ae231499e85a50a52149c8c187e30fe2083c1e6d3d5207a090a1e3d10f23c64a2c941822103a10bd62e282f48783010c8ee83bf8ee22b6c8d843b5a3c647747478adb09c50c5e1678b68861b048ca8942f5805a58c210bc2e7086e0ae48d983c0817301cc3c4807f01721fbc10b82f50eee30442c2830d217e1d9c3aa87631f8a0f1c18b83bf23c60ed21e3c30d0ece)) (q (ReplayFast.packedGroup 6 0x398c7c480370026091c87685c1005612c434d804700d2097cb18439f87ea162a123c247073e43cc763439fa2723b52123c2a500261a6c2568247073e120420f439f8026091c152839f1cc5107e40986a32032137c4038f9521d217148e2439f895a1a6c351901909b6201c9bd90e90b824712123c0130d361e24372839f0246091c7598591083e018c38d8774883f14cc009869b0f1257821cfc6e500261a6c15285330d4e0e7c7698eb304c21c6c3f5439f8e8a14cc152869b006e1e241cf8813103216440cf87890b52306c0ff8b53022a107c1cd48199f2a3c6c0b785c51945204e152869b0f1238fcafc82610fd7171430488a723891dd6130891920362c12372c6e502463b1a372c48113f51a9e3c48fc50e8e0b4c353439b8f120e6c9ba92d70b151a9e3b78b688d4706043a290192256201424f9560873f067c054839f05e616a491587691835197e94788ad29ad0fc63c483fb07e255a232dd2c516d519462c784df0a4605ac61f4443889e110c1b6411b831a080a08ac1230dc9004e08a80a3002646440d1815d232631bc83a956500fe188c44a811b1f4a14f47bf8fc31d7e3c1c29295da8ae70e64331453d9f4a3ae47d58f79084e576208dc0a300fe225408a80132322068c8c98c6f20ea559408d8ecb1f9209fe7c695df1e25046e637803120ea46440d1881300f60a2c0ae9565023614f413f8f831e123f1c9dc8b1f201109fe34884a70a4209fc71d88f9065e3bea29ecec3094e3a2c2908e3b04fd046e8c881a32aca14f408d8fcc8a7b31bc767427f8c220b5c58b91b51df600348af411b9fca574c78b41158146004c8c881a302ba464c63790752aca01fc7e281151f763dec7828ebb248e4fcc9c641158146004c8c881a31f8a31bc83a95651d8e3c3caef8f8881fb02949a040138146045407e807f023639342998623002639ac3488e6d191239942b0875d0b06120c078c0f119322f6a08dc0fd1c9a046c07e80a300fe04542598e6b0d22381c7328e67097a137c2418521187e46b4328411b8146046c09180fd00fe0454259862300261a8c7358c891cca399c25e8483094e1484678887f110a21f489087eb227245a412f827f0a7a196c27984eb244615ca32dd13b0b8218242838511135d15ce26d847129fd14f64818c090ae6196c3f341159cc603f605186230a7a004c08a80971f6616943ae80fd298227dc35341158a7a028c03f8097022a3eb475c8fab1f62148467888b510350456051807f0236225429e80971f6612ac2138fad1f563ec425e852119e221fc890811523e2351c26d939122c104567d88cf110fe20043448cfb19ee048c05a84ab00a23de48b491ad04fe3c0c0b791fb187e04547d28509033e24a229ec0a30a7a197c7d98cf91a021dd232fc0a30a7a197c1398ec71a363f7c2d2875d01fa03c48d68fc509b64abc0b38f0f23f202942e085d1043e3e223bac5a50eba03f4a6086a781e24abc8fc85d10591197e4698123246a13bca2d81a10b9a48dc07383590e22351450e83408a7b3ea429e85d9852214d22ebd3950bb2583c23f453d814601fc08d8fd704d23f64091916904fe097c89c8481235a02d402884af0af63c3c68a8d190d1605bc08a853d069e08f47c4453d900e20143f5905722c2136c2839159227504565ff89bb181228c42eb8114869f00b41518074822b07b40fc811484d301fc7ee423d84d2465a08dd40323e2046a08aca6d17760d3c40c811480bf08f402f40a3814601247d740a38092028c29e86a70eea4dbc932936f20de00f4940888709021a5432f887f104a54823bac6a7014614f40248fb3149216ac9b7926526de12a4259906920fe221c24088211f4a065c1f983ff0fbe1dd434a860f120a217478148218d2a197c43f912126e23eb229ec0a3009214f48408fac8a7b01240518fa90a423bb47d2874f20fe0574834828b097e15f4254853d20ae220c34a8bec897f120425f8d888fb3204461740a38092028c726437d822617ba051c0a310b21a9a09ec04122d9028e051889d0d4d028e35380491f660df472680fd01463eb401b8521027a1a543ec848117da21fc8908fab1d72206e0c0941c8fb31a542be85210dda3ec421388ff1a491bb667e901e827b15f425989c709021bb4023829f010e298c16a83791d59028e21b8fad2272120422b9601039607240e29473037a1f6434a830d297e2fb40518cb310fe209409e47d9a272120422b9601038a06f425484b30e1e1a545f6887d1e063ec40b7860d11c51c3e22b9601038a51cc023819f231a0b3413b808706724dfc200875327bd1bb65968f7c8dcb067c10346a780923ea2346c29f14c50df60248fb31f520df434645ef9e86370c0868ebc86fb3ea444e85ef0b4a3ea47d286a71ca2160c14e869506f91a9e2548437053e1a9c34a8cfd1f56231c80f91ad0b063ae47d88f03120a18348b146a7853e0b4c7d585830d2a2d4a352c5a510ce063c0e2930f03fe080c22e90a08d1b216472645ef9f5217bc329c6951ca612cc7d28e51084e22ba2f7cfa506431a5421383211f59109e2418faa87ef19fc9bc43218e9e061419043a7859a109c203424782463b4a11ec7e308421f6205dc6971231012605d8049047a170c885423d8176566c05d8049047a0f4c0cec09f20fe4ebc9b7819d03163f2c7f48ecd1e2a574c7f1423d8092) (q (ReplayFast.packedGroup 6 0x28435f88950cfa05c483f956520f641d48f1815d0c8a07bc13f83211f9109fe190827f1d950c862be852106fd07be7e28fd91e1e3b1c07e8fdc82e3004c05086bf03de05c411e8481112219f404b8e67012e0c840c18e0686432fb443f9121094e39949848e0682e307bc050889500261afc4489139090246b433e80971cce15f4290832123e2136c0b88c3e864319f48d69139090251cc09180370592046499583a102e2092e5f6887f224214842be8c3f1a42136c3a0847f0646039c0f5814083df07bc2ec8e62847b011c01b930b00d243b423c9199208a1734810824a83df0284a39823d0026011c0438119a2860d4ca7d40a180fe02847d28faf1f520c84009806300fe0dd40508faf0ca63ea2050c07f0026018c1ba910f24d206f402380870cda4ba48d6908f0caa1e2401b867d03a601448c381190142025c72c91ad0372011c04382d525d2423c887918d00a207bc80f8577191e324cae98c7083df0b3c0f7839f00c907be9d281ef143502862ff80a11f89046603f801300c60dd408c88911f890dd68878047010e41fc1da961903d607b480f819d8e2243da050c2cf033a06e44ff8a1111d21cb420b870d11ba202c05083752b260e642908f1f0e9e197a08cc07f230e443c9348047010e0b5497491ad211e46340098063006e04ac028812320f651cc167819d0232025c1cf901f0aee54147a78c92873f0b3c1cf8e4106f239ea08cd10f24d24ba48d6908f231a01fc0098063008e00dc08c839f203e34f469c8f4f19750e7e13b922d07220e0c0a08a1b0fea1f3410989ab01fe008208cc1191fed0e6e3a7858f048d0dd62588ef0862f18d42948cb885ff0cbc0bf80be854b0084370821284d3124c331423b8e9e2fbc860419d85263e9c52640ef88961f7205ec7cd274d01ce3bb866080c71b0c03f86c08027018c009807300c601fc00987890fde02f43c4807f252e00dc6a5921f1fad02f6134806380c63ebc05e919301dd02f605e806304760674077423b87a603be05e8063221502f67ed8063806e004c3c48063017a464c83f938320d215d40ae876f051603bc7d287471f521a6479e8c3307ae109c12340ef80c602f4834828b2326004c3c493830ede00dc2ba95650d360bfc077858904761a8c1e7423b80261e242cd40ef8d363f143a381190e3630ca05ec0bd0026018c07780370f12352c34c8fab0f12184c67e901f0e3646bc7d840ef817a00dc009878900c6352c6808fb50d261c6c309901f186a1ddc7dd40bd854a1d0405e80130d360e6c01b878900c6352c023861329fa0c4c04b87e5099a069c077823a854b02f425480130d36025c3728500817b004c34d839b006e1e240318d4b017a1d043a38fc5034e1aac11d80470c260c4c077c1f3010902f615280130d360e6c01b878900c6352c3538613017a3234afc901f186a1ddc73a40bd8f12184c02380371a960c5c0d3869b03a60aac1f8839f0a9e11fc2e080ef0c5a22cc44d872f0cb60fd40fd8a0b16862c745a489690dd602f41ba84ca8cb71e2430981a7263a196c0d383e9232a51fc0b3871b1da51cbe5b387b707ea08c417b8a5e873f0e7c5a946a78026018c1cd80370f12352c15283170af2184c2c583f50526397218bc1a70d361e2461995c9181a0c5c60d8613062630dc0f9857114f5184e389901f252d0c5e3c485790f5e1e542ad8bcf14fe30da152c063073600dc00987891a961a6c15291b30ed61cbc39a900d1f8a10cc15483170c26011ca3f94fd0fca162c59785530a9e4654abe8a228c271e2473795f918322f342a781fb0d4d0a960098fc508661e2415243179f8a0aa41cd803700261e240318d4b236615e418b876b0e5e0b3c72e431780261a6c18b423b8f12156c3098a7f04751aae3a087890af21e843d4878f0ab62f3453f8c348d471c6c355439b80260e6c3c480630d461a6401b85751e7a16a460c871b1f551a8e009878900c60e6c01b8e4f1f6e3ed43a286930e361a8c2ba8c3314861dbc1ff829f16cd1a8e0b78181030a3c1475d8d371f890e6e031803700261e241cd86a30e8215d400987890d3616242d48a5d04761c4c80f46a380260e6c04b86a30dcb120c73246a389521a6c280ce0d10fe215ca6b431785260c5a1cdc01307361d147ec439b8a02004c34d87890d464fa4149804705e616a45a9937507fe3b941cd94b3252d1a8e34d878905e6166e2d48c1a8aeb418c85a906720364d5a280c0130d36018c3c4876f1f8a1d1c21982a5a80e2f3a031c3d300c5091e254939d223a127c9cf84c080c7018c7bc82a50026091c259858905ea120459642f5808e00dc87990ed2616411c98f80690f32048450c824a854b018c72680631ef2004c123869900c61e2479e82b10b5215d2123cfa900c7091c71e82a5048e018c00982f5090212cc2c48b2c85eb1a6c01b90f321da1704023806904be0bd42cd930b008e120c98f8b5117b50bd62548e0b005e58c2152c24700c60a942808e42854b091c03180130d361e241528e790b361c6c2d4877520ce3062152c0630a02091e04b806380261a6c01b8789048e352c1528e6f1c7e57e4351877508e2018c37242a5806e004c3c48d4b0d360a9417a871b059a2d9a372c7891a9611fc3cc86a789f61c6c4ed8bfb0a12302a351c71b0b8a30a217ac4b10d363e5417a82611f29107e1308cbe848f) (ReplayFast.packedGroup 6 0x372c1cfc16f0a4612f208ccd650972046442c8c570a6607142298d9f1baa0e7c6ec829f14c635e405481c728950e7e0c681c508a6080c2d4875f0d6a47941cf41199bb635946e581850a02376426581188a0335946e581851bb6129c25c809526de071427b91df1b6113de14d91cd20720fc2266c4812301132e003914c897b184414d83991c7621ea24ec5c50ac512166c095d31bd50d3601682b111ea0d32237c2bd0ebe1ad4846840a8247010489d94211c6a03aa02cc0590245045639e811480db4934089806c88db10041c28206884f286c3208a1285eb173417a441787461cf493e43b5902e529213fc1350c41016609d83b520d20a2c4de827f012201621dac27f0122105c34184b50769105e25c827f24de4dbc22983ab0d06183404884b50caa129c6418c87090e1234732858f19e221fc42b85210c564a34311846f08da23fc47e88fb0d761f343c4890106921d0c36342a78e8a51ea02cc4b5054e00f403c815d0a4200a434184b5094e15f419085c125a622b4874928f110a086c02c84c084ff12d4253841720d20aec13f813a882f02447348091090e399467884b9091a21f42c78689094e14cc93388ff11fa1ad42d4427f937a47d4a0d8f8f1f9609fc78a43f18c224acc8e143b59cca396424288ae854f38f4834941b1dda0a2c1538efa85eb488c39241238276048c04883b5096639ac8348eed28360a2c17a8f16876b02441d3ce6b23ea3fba1cfc1c51b3e114c0c6954704064c4cae185a8824710dc048839f024626f42438695119207142be8bed10fe448442b83a7056a0ed48128e58876b2d9470b43a7a31a322494d4123897202441cf88c900fe14cc1eb90691dda41fc145815d03da07ac19183b5097215f429083a70e9e048a1ebd4091c790ed68c686af203a339c3f143a79f9e123451487451b110e7e25c807f073e26f4734439f897201fc73488c9097201fc29990691dda41ec83f8fcb0df60c8c46481eb03da057424384b900fe12cc2be85212b6a2c9c7f894c720390c8e8ee8e89212a138a186d54f1ff508f611e90de85eb3d3c7e642a79e9e3e0a151d1f10ba258b2135c17727d609aa13fc5230c22242c14a90511c7621ca11ec3992c5d07be14e8f4e833b0e7408e4123890e1a5412341198d064de208ac73f094902f60239461142a0192050c2a7055239ca009c0a1006e004c03180bd022a1d8499e85a5286a139c08c807f0619046608a801300c6028477686bf033a046208ac12304fe02840098eed0cfa045403f86e51c9a39ac1918e6717da21fc42293ec822b02f4091827f01423bb4009867d0dca04547298e031ca212cc32891ad1c2904560508eed024609fc37280130d7e045480f857705ea148c649411581423bb4091827f0dca39a471e84b3097a2cb205ec01300c60284a5380a102463bb4726827f01423bb409180bd00fe12cc00980631a8e1b9422b867d022a15e473384a7098221fc42293ed1cd502f600986bf00c6028405e80130d7e018c0508eed0e1d048e050801300c600dc09186bf0ebe07bc99e94b70b4a32d4273830c83df0e7c151801302461afc13f867d112a3ae411e84811f5a3eac0c084df03dd0e7e00981230142018c151827f0956115c33e8895227246b408a9601090215e40de84c110fa3ec47d68f030c2205bc471430d808e021c655919706d2558a091c39f05461bb205ec30d003634dc19e819f0246115c80f8087017a1b4c9f0419d88ae1d842d28047203e0674043439f80fe09fc15180471f5e021c16a83791ef1046622b81188547025c13fc27f01423bb4731427f8142004c03184571dda00dc0238fa91a360e7c35f83230ebe3e2413f81a7118a169465a95451956021c6ae820702524bb213fc2a31fae14d47ec83e5024646b40cf9601095e148478781bd02de09fc1a7439f9a363ea4009806301423bb403f91ad203e3f6c148910f1e1e1c3c25881bd11863b1a08cc1a70ec21694a1a8cb502310dfe13085c5005e470ca0c95d68647004c35f80a10ba20b0c688919684ff05bc25787ff100a40b482b910282e34a3c3ff93c682330e9c16687dd020e102a050c0a12326004c03185a5023205c435f875d286a09fc1918fa51c9a3c0c75c84ab0056507a1bad3950bbe354c23f836723a10c8e13f80a12326224413f80a10026018c2d281710d7e1d74a1a81192326025c7358e191c0e092e0b4824a84ff3ea47e280a10026018c2d281710d7e1d74a1a81192326398cabe8f0f1d8e3f74125cd0f0a4a15ca062c515018905c600980a100c604648c98047006e04ac028807f235a021c8878669037a0724252851f1aba00840b884810496407c13f83231f4a35846848ca1196612ac15988a4864702848c9807f235a443c0de8013008e021c33484a50a3e407c13f809705eb407c0288c9709ee323a13fcfc5191a34f46808ca919760a9c999424ba21e07248c692e90b4a084c2db86d526a640bc2258af5040d05c6023803705ea01a411a90ec8233169409181a1017a32d2050c0130cfa028435f889502e23ea408c823d0902092c83a853d1f59092e7d68fa51d72060c2538bed03de21fc26d84df100247c472891cd1ef904667d69139090246b483d867d148204648f884db03df15f424e4119824641eca3991ad227212045208fa5006e19f4164811926560e8412541718026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ae26f832f021e09aa04dc84119d5025604e80950972026c02c4321897201640098858818b02940b480c5017d091e90d834709da4d4a04ac095013a0c84837824686430c8404e83db20ea091a1edc095064202741ed84b900b2004c9b782470b864a0c7bc8eb91e062e4c7d243db80b200dcae782468643016425c809d00264dbca6184b9013a02541ed86bf06424eac2e190691f563e9414584832246028a1edc09d012a1b7c190c09d048f12e402c80132bfa4dba04ec06100b1025604a84b900b20184009936f013e3eb204ac09509720164030809b80264dbc04f8fb0812b12e402c806100264dbcafe8059012a018434484b50972004c2cb84a720d241fc2d5815d110e1204260887d0642499c3228904812b016403084b900264dbcafe805900c21a2404a84b90026165c253936f20d241fc145815d013e3e947d7860d0135025625c805900c2004c9b78095013a12e402c806100264dbc12393af2545027602c8037013a5094123409d8d1212d425c805900c2004c2cb84a7013a221c24084c110fe21149dc8b2d1f5d027625c809d00b1091e02c84b900c20276009949926dd025e25485a880b3016404b809d1aca016404e85c307b6016404f936f20fe062c0ae906905163bb42e1809d090a1a746eb8dcb1b1e1d3c29184bf048d197e3bb890c8cb70e644164653821a3b22316c135238e13d22bec3f5059d121604e857d00b2027c9b780971ada506c6cb8eed1f96170c6f8907b0909166617383d28afb15f483a809d0afa00f402c84b900fe376c3488c5705ce36c413c82610b32375c86d95cf235635e46e5862b065e0a8455586451501166602c809d04c215f401e84b900fe376c9dc8847013e204441d942526de372c83d85991af115f604e857d1ac9166e9df8c6a8b2b2e0c6f7457d812e01622b9c2e7103e0b341328279152115862b0811302223aa22b0cedf021a3daa27bc1611b1d027604e80588957093470f419d833a4bf2254c2bd0b121d7c35a95f30d890de6295819521050d360b68d8e847b0b6c973413b8a4a4c02048c60f047901660488dbf069a00f402c910d0275016604880591f590d362b980918122016425c84371bae0d341bc807f235626f483f859b27b50de6840936f007a4d244de91d720de4a046ed8db11af22e4c6c7434d80b202446eb8437069a0de425c807f11924414a9881bd002a013c8d3848d08f611e483084ed09ce15848948c3d18ca310462284ab26190d36048834d06f34a849b7434d8122376c02c8091069a375c21b84b918ae35946ec84ab23be36c414b91a71af213dc6e58453034e0af43b385950afa1624a088b331bb90d366ed84b91bae1a0c30691a7095212e46b2829f1af20d346d8903b0b8243ac3178167115a51fc8aa8cd6869b12a41bc834d05aa335c0b344f7874e05fc6c781c509ed0e9e1d391fa8bdf25fc4cd83ad1315166e57a86d52379024604880590b3617bc316465190c64804485462da3ea3fa22cdc5ef0b3518ae1a384ed0e09166e09d89bd1f1a41a415d8fc9283641ec834828b20fe05744de859b1d963c4c309c32f041602941cc92f1108e204441d9037017d17be840813a8b3700a40138eb481e300a40138eb68123024407844e189c21e343c98b6c8b07044477540f181e2016421b8e670276441400a918d0972123423c847b09da139c8308561191244a22b0d2e905be467433d86af25c9121e197895c87af13bc295819519ea49021d3d039121503c602c80910b360f5c09d80f10c460e9a078c4370972477c71e82630d12121c644848d1cca43cc70381110b0603c4736871b0ac2176674887208ac32b3c4d28f0b26250f5e09d8e6b0972166c1eb91a71cd2010c25c848d08f2136c341860d0952121c25c848d1cca381c95a8583022221f44408879223639b42b086a511fa546470c43d787ae39a22cdc0911ccd0fc60e283f08b2b0af43b381a71a8503c63ae86b50b4a03c22c7c3131f9d16268f793c10ebe101a2bec6b5298115de27795f08aeb108c20b44cd800a4f1204dc4cd2739016602c8dbf00b215cc04d936f283641ec75c8f03237e3eaa2b9c4b9113908f60b28523053a08f2079c03d00f246349d7853d004202cc07f80f28ac74c1c834453d842616dca9b45358dfa44ea280cf4702263efa1bec37d0bde044474d44cb804a0fda25ecce1228512ce1898fb2823312e433e86990145016602c8119007a01e40ae90690576475c14591f5094e376430784b326de165ca2f84810d2a4e72259d0690576475c83d941b1af2363cae98dd488fb00b415893c485b3071488490d32a91046621b8d650232216425c807f1bb2315c25391051192587400d81bd038a12cc2908d8f02de0a7c30781ef114a0d346e58d791b620494a8941199aca10dca3a8ddb0232363c42c8437097a114c16c8dd9099636c402182b508fa163c6ea447d853e183434183ab02de148c23e800711e223a447990f9278e067c0f681f70e8a20146bc88ef11ce415c40d881c88fb18343418523264a11f469244cb8c1a05bc253834c85b312f40b7852318ae184426591cb05b247c433e86b509b637742ca8c3e89970af4229816f0a46315c25385331b6200b414b8075100e1ffc82888e311ca1f9c8e181bd072e23a416a8d9f0106067cabb8315009a35e4acf90890826559c82d44bd894e) (ReplayFast.packedGroup 6 0x2ffa643c175233532166cd87471b19320e9408eee98ff12c496c4c718d52185c591cf3b218a4b923f9d3f70fe62c8a06fd07d01bd31be16195ae973b0cbc5cd48bba822406c27144d3a0aa134c27f88bb06ae0d8c5ce4c47988e1cf220dc4df083630ba62dc02f012b137c04a4c5589be1caa34dc67d0d36028a622c4ad1889311e3978c458e9e089a428c7470e9e2142620c6cf2abd30fe0098688986f225c87494d6986746e4aae4c2d8b8a098c14c9042983b44fca1b4c15a0b2125a608c19f25e530365f884e296771db41894b37899e47024afcb3712be144459d4c099b5a04447554bff8d2644aa5fdc6a90c2e2c7c1ff864a97eb1adca384bf1899e04e25f7ca131f9d2fb68a884a4905f14ac25284f1105d04e69b0813909e92fa6b07862c96532ca42888b3097cf1a5c3508df8973313145cc84c6927b00cc093839100c924de6428c890fe10dfe149837e926b24f449a8507126d2f8e2e282992b052f7e6a5859f0e362722223c4890d26111a135c5930dda09ac3724bdb8c3e1874a964afb89be05dc0878afa97b334bc6194afbaaba46e457d4bcf8052009c7004bbf94b6138a5dac4891bb12e6635685ac84ff583c13f4b978ac2043c6c14b958a6612bc42a88ee972712b48204b7985ce10dc62b8b791bb12e3e81592b8970f486c1a3870709c52dfe3f8917096f31adc5b6c2b905452da644280910e1d08b6116809c8e6b448420187410a75068e0d19316861b1cd43b486ff0dfa0c3225cc65509712d8e2c2871b094d2d5e26f8b56809319f4865804896bb060c5a84b57895a562c3a79640844f17140148263044d02f61f980bc847712b411d446d889e11b21dfc043077d2d4601392a68923060c9fa409d895a02721cfc4af073d07d603681f486fb01441be421b8922086a51ad0631469012617380489687128cb0a4a818da22a02596d03500fd28be1aa8a2e965714b49b14b23988e01fa454c8a900fd2c7e825807e963b4eb403f46a98d5201fa58bd0fb16ad08ae192822a95db13b468e4acda9924c82065c6d501952aa62688f5084430d7c1104a7b94f639a2540c6c90d9e1b2c279934494ff504480d93428b2316445c14245848247dc1224a7d8d1a2092190c5a70d720c8253dce5903de3862060d309111e224c9338811001e0302537c77715e5086e003821a94db1734279913a94cb12246eb4a61a8c6016a524d5a70e59291625794ce88df16242bd846f1136268cb0685a92731150647a82ad14c514ee2a084930a7529064e3940f11e928d685a941101cd28c6340877713f928b63a094d285ff00b417f4a29902252b2481c2b327891a7e0cc88f512061a7a20ec41d2bdd240e1a387010e0e52722edc9030bb62092512c113021e35d2243c10f090d288e53283b914c103de07b81329433463c50ac313142305047e74a0b8b4256f24fed62113bd27ee2448d64888f00a422347338e6650f24facd791b1e57746e540a19a1e1eda02cc0590141215602c88548ecb01643b2433580b20cd22edc0590bb527ae02c89f4938f01644fe49af80b255f24d2c05928d1033e02c80ce93470164afc498b80b2454a4a1c0591a690f9602c83e490970164425491980b22892482c0591489240e02c94f29203016480148ff80b2316a47ec059197523ee02c8d3c91f3016469c48f580b23f12479c059191523c602c8e7491df016473948e780b239ba46ec0591e35234602c8d18919f01647b148cb80b2329a45ac0591a2922be02c8d66914f0164716489d80b2386a44dc0591ced224602c8de2910f01647cc488580b23f6a441c0592009220602c8f6090ff016476b487d80b23ee243dc0591fed21d602c8fba90cf01647da486380b23eda430c0591a01217602c8e7090b301647fe485780b23fd2428c0592001211602c8ed89083016476a482580b235ea410c0591c11207602c8ca890370164750481980b23aea40bc0591da5204e02c8de4901701647ff47fd80b2401a3f5c0591e811f9e02c8f648fcb01647af47e180b23d723dbc0591d191dd602c8f1e8e870164790473d80b23bf2397c0591e391cb602c8d908e1f0164787470d80b23c12382c0591fb91bb602c8ec68dd701646e946e580b23e22363c0591cc51b0e02c8fd88d8301647eb46b580b23ea2355c0591a351a9e02c8fde8d4701647ca469d80b2378234cc0591bcd1a5602c8da28d2301646ef468980b23702341c0591ef519b602c8f9c8cc701646d9466180b23cd2309c0591f2d170e02c8eb28b2f016471f453d80b23e6a274c05919d1130602c8e4e897f016464644b98b0a1ddc60844b58d0e487a253d6211841121635c9140888f1c6c2234483a326443401d8db8888f098c2e2805b0ffa18221edc0270c250e6e41f93bc8643117c95287e112850a2682f9286813f27847e7409d89be0a2204ac32f0a4602942234059813e12e402c809d0026025403f94c326dd03ce07981b4813f0274190809e823306b4274409f8972016404e801326de027c08c809d1f55046625c8059013a004c9b7809f073612e404a807f013a04621cdc3db0972016404e801320d241fc145815d09064ebc7d28485110e12041cd8fac890b027424180590972004c66083c6890741a404e84b900b2025403f80370906011c887918d0ac60b2ca2a853d239203ca241c059219e02521edc09d1c99)) (q (ReplayFast.packedGroup 6 0x30604686c6812b0184375404980c202540248b950246114c078954702161b1c0d486ed01821a3448040c18302137c01280c081e32e5403080f1104222bc44e8919196103c603080f1035329f444840f183521bb498488930fb21c3a024c12308a603c40e2818d009103c604a86c70352018407841a9830205bc3db40f18dd61c1401284af01e21bb2091c09511ea1b1c14d8a630dd903c626f8ce6812b0b9c21b809501e2114c09181c525fa0e746cf86ab2895048e04a80f1172a26a40cf8453016a074c03088950e0a1bac09185210e1e2214306802505ce15ec45a88d1053e05c49e39323002223ac47688e9100e1ffc26e85a9056a20fc82888e511c61e24372828310e20704124821881e30b6447a80f111de23c4660889c81e323d444a80f1120207bc3a140f1873e1c3a04bcc1512050256536809708a6067c0d4809501e106a604b819f08a623c415e846e81e30af40cf84530952162487a85a925f61c8c078812382de1c3a078ca210d4d025e16c86c711ea01842578097102623fc39683a70cc60ae48f44097804a12bc4f588f5053601d43ff809729da1d0a04bc4af11ea0a6c03a880520ae12dc1cf8122812b0714024c097040500ce14d82950b2d0036361800d0d69003e05291b6801b1b04006800f006602545f285932162464483483ff0d7e01242d58a5d014502560078b01222600cc07881a9078a12b42c98095102621141548742812b003c01980f103520f14149812d0bb62c042c9828505820264412872d0cc6137c04a90a48553137c1da8c2e850b16ac4b241a9801e2c040d491131ddd06a601980f1119e220434a881b004e044426f84ad02d60302078c00f17ca56cc04ec0930d8d0166049859680671ad4007803300b252f43634059801e325458040338126003c0198c95114d00ce019881b0522298a019c00f035242c2007c8f501e200cc02c887509821fac43e8593095a1d3c30682851032027444b90e9001e478c145867f0c61003e019805910fa23d43f58593050a206404e88931022137c44788750c1a12b43448b5d001e4fea142c0f100b2130401987eb0b2623d443e87eb012206443864059806603c447a8059050a164c21882a9069e00c41f8434f91ea0d3c1e285932b1622cc82b809d01322092154c8ef11e22084ac590fd01390a164408285103622cc26f90570e55016601980f111ea01045f285930862016415483f1a32241a435f80bd0b5601245de43c581322242154c03317ca23d4154834f8132204a154c09911220aa41a7405991de23c402c834f8c1a1a1487f40338d6a03c447a8be50b2610c4019834f0d8e478c018919120ea02f42d58b8717121bb419786e4869f00cc47a8be51602026483a88251026198c04a849080672f941a783e50b561c1447a84310b2641dc01991e3017a0644536868b177a1914323806326a62f0483c80e1078a45a481189b10fb90f9607886c6869f026447a8b0110260644a4b872c812b025440a4285919e562c44040f18f561ad2006c00d01e23bb4363423b895e4af2078c6b50026023c37540a1869e201c04ad0512771003636083e5012a1b0c47a80f1001a21d4478890128361d0c8c381ee801b03c4009823b0d6a23d414284ad0e9e562c4599057001a22bc412941b09be060c524400d91ea562c459905711622044456905f05520034a0d8c551041003605087b709be2d740069048814304dc61780a0850b21fc477941b01fa1dd211dc8f520f623bc47984bf098218343428285113a442428f924509b615ec11d4285a0f6130447a958b226222b2078c01319d223d40788c3f10fa00949bc867d0d02028a078c8f50026023c448958b0d0a22b49bc905f0509025647a801307e2103c34e8541102614f44788901108a03c4a0d84ad0e9e060c04a87428d3b0f4c42e454191ea15042608683187e206443e941b0052060c256874f012a1c322a0c01307a623d44778597115e2084ac5811109be22c44088a40881f004c34e840f0a7a1504422440f80de271c4d2840f11ea12bc03a880721d22df4ac586830a8220625bec87f0a82221a1f8c8f507e241ec477859711e221742608b7d2b150fc647a8013081e33a4009869d00260fc444886630d121a14016937887e312bc0c2802500ea201c874808f10fa4de49b5867d01450f9636083e520ea1b1c00983f10d3933a6409808f10e9339e08880c087e3004c1f886ea80070b5c2579341000628fa1f8c8f5004a12bc0c291f109b60a6c03a880520ae45821f2c8f500261b041f2881310ea202c04788f1283641ec3a18845014a48ec61743e591ea1b041f283f10d8623d400989a919ce22bc3448825283603f43964ce791ea1b1ca0d870f1216211c4088c2f0dd926a683d86c687e3184c2cb8683283641ec39e80fd0b850f9647a801307ca1a7414d8a45095e201c1d3905127720fc438643e58026339a091c70f221202a40c4851f07ca26a4091469d90c6023c34e4ce78d06023c3314ccf91ce1f840468690998312dc0f74cbf9bd647d46b44cbb9efa098c6e14cb98c460f3ca3d900a996717146de4ca98b8a3922653c57f1705311e623872c9943183c9484c998c1e4b3264bc5c3044e20920a3c14726ba2c9a649c07f10f5324613282611b69323e15a82672701323634980a2991705ec88b4c25aa7a30925ffc60f053e) (q (ReplayFast.packedGroup 6 0x16ac8ab8b8d15b60e8c110925f16c2409c593417580c20a2c83480f985360a3c26040c380c21a0c1d5800d00fe024cb0c8596812b0eac0e98215012a1bac006806500c2011c03f80c3026a421456d82cb195641a41d1829303760ef2061c215001a01fc0e9827300c20eac06182d3006e011c8c680851956537c01082130daa1b6c3fa926d07463bcc91683830281030e0308562812b074c04a806500c2030c8379283232200c42a8855500f602f41d5821500ca42140e98175164e07940f181db043a0cbc4ba93f101f2493a10ec587102d076e59381db03ca288c533417587424f2c99540c380ca13bc030822b07560854032908505920a1c0ba821d0d8205e426d82730542218440c92af065e043c61380c30b820e6c40a42a18756085484282c901260a1a10ec3ab03a621fc43e821d10f505d60bc8174850f08ac1d581d310421304473821d865e121c2188b1b163105d60168903100e43a441f90510b8a12c4016821c812b025444882af0416183c0ba872d1316058c143884720a22044403847d115e41bc2ed95e9104905d68d3852b012a22441578691042a0eac0e985db025a209434f8175065e00bc45782d1278e257440393d3068e421482884d50d9e4d946524095812a0a840e983e520de2c021f2c2150756074c2ed812d104a1a7c58042a180fe1cb40b1881313165254485429382f205f442e422b852e0a84260415fa4ae06fc2c68832824f1abc16f910501124b0c02681cf193904163078b650a4658ca06dc27913dd0356311869a80e712dc34780728117024c467406580c2004c023803701b6022c1f2919109c641a488793af045208c40108065028a03540da40f389820a4c47740af808e0184214914300d1022e06d800d221e022c02380af171a08aa057c06101b6004c045910f001a01fc0798105103e0b341398037008e463465580af02be0fbc204836d024e135626a89631696145c59f44d589aa25842888b4489ab1424283896a881301840098c8087df1c4449e836c82bf057c0d98a07140a142428389172b1a2832079c04700c246442b1945501e50b065a38b410a12141c4b2906316a908ae006807f00c2004c0e89455110a2154030801304561984152c0590d0508ae030822b083e1ad2115c02d0d8d0416006807f10ce215c64986a311ce2e54016841e815f135415284fe8117011c045806106ae0d9c13b803716260192045c0db001a47c41b5836706c60d5c06d8273006e0184009847f20c2174c2d587270116128c92294d1015e1e240518105224e1f3c3e1867b048e08ac1f9822905824f3c8e484d6845701840099127006e11fc06d85ab04e6478c11581b307de4df2115c36b06ce0d8c030801308124f3c11584d782be159a123c73f27bd041601b847f04e647c42e980db00c2004c2d583570e4e022c25180af020a43dc8ab410584e60dac92284a3006e11fc8f88363008e47741e08bed0752135c010925104524df420091e3036502be03080631645022e1b5836306ae01840098047094a44a405784d9020a022c334867101461e24234858a81b71eac06d835700c2004c1b18469006e352c031824700c2018c00987850b62162c353424786ae0184009836308d201fc05185b10fb1036e3f7807f0f121eac1b5803726a609cc0308013008e036c3b09427014619ac1b5836706c60d5c8d985cb23061294334861f2252022c057944f162d036e3d5835726a6011c12380db26f9091e3d583630fde105c03f878900c2455c12386690145091e03087ab06ae004c1b1846100fe0dac13984a5286e14a42939345219e0b4c12381b10ec91fbe3c487ab06ce00dc9a98061050647c42e387ef0426472499547ef80c24efa3f5c75d26d11eae94587aa8fb34b942c547ab80c2004c88781d125060f96030801307c91e8e1678a568e87024c3f3472b8ec2509c0e847238fde01fc0b0c6a10d2621f20afc15f114e059c40d415f82c222740af882082c3059c0b087b68d3b018435a4119a4c20464166441f8d2e107a34ac777096e163441e468d87660ee44ba421d8c1e082c10e468988460222331c01b002a038a318c07f0019172661b853a899b20ac4149051100a1334978458993ba1e2c4ed44dd89ba375c2c488631a0a58922c4c0611bad15062c28df484db28bc97c9185039a16b4136912489bb375c32a800d008e32ac8ab86552c4a0b9c91c44a98526392a056c0ad143512863f68fca88df1b8436685c914e9103e3f6876e87e34e1419f8381063d0f160648ac8876b09e46128af324c642fca788aef15e21e8c55c42898d1e524a135c60d04d500463a7829d16ca326445680110511029e07280e7014e55421cec5ad1ece329c7b6434f8ef657da158c4a321050aa6290931a850b163425042838d7e028a135c681233d092613282631ef9086635b931083df4abca3641c189620a7c65041a99472289a0cec01310250616178831d1f49048e0168076812f061404b4077856217145c78074801b00343614049838a367c16c818908a606740fe400d801a1b0402491f500ee048ca0d8be5137a1fb447a826b1109048e360800d009201dc09181d31591048e360800d009201dc8fa8be51dda23d44828885095a1d3c38785230dda137c05295eb0a7d01de8fa819100ee23d483d8be50b262da2024c00d0d820124078d26f17c9) (ReplayFast.packedGroup 6 0x3b347f78ff102ce1ddc0d4407187f64cfc3a0828b0356428c45b880918fe01c476841db834e168c9fe8317111106ae145874107f6428c99f88b7101231fc7644071834e16145c18a2107f6059c038933f1d6230b46bc40af85a23f3c7e391b30b0a39145c14095891e39a41689107021601847368e3d1cca111c6b24059815e01fc0069081030a0254028805917c902560c280af00fe003484091f517ca02540d5809910e906ae057807f001a076c83f81ab06e641a4162818521021bb409683ab0c56136c110821d0ca202521b9c0af007a019488041db815e01fc939800c815f00f48fa8185075641d403c80af20d209e41b984e320d60fbc0c8941b28262e1c243813503b6132432585ad0c2e10ac2eb80890df60e7449f89e8873b09e41ce8fab1e7e3de40968eb90833043c19785ef12f617844be439d85e20bb417b82fb16e9076e1d586a90c761acc26185c9094a5044233814902962c9c0ed841907390fbe1b984e320d200f403c818507560fbc2b3863b094a152c2678135083a06d22b3c03d00f241a41b984e307de121c83a8185075647d405782790992192c2a88617036a175c7c8941113d1121e32086470aaa2fc425243ef86e6138c83784eb07de185c3548bed0c950fbe01e807906e6138c07084eb20de29b483d8185075626fc83580af20ea47d42cd801d009e177c214912d06ca0d6c1a986ef0dce488c39391dd094a192c39c86b309862c9c1f784191bba02641cecf710af60e7220cc3ef04f233742c6856687df09e47d98cdd0832164465d4211803a08448a7437387de0dcc0c8907b20d218fc2528645098e1324238803d00f2151c2e680af20ea47d40c283ab0b5a166c215801b009e022421495c706a6121a1f7c185075600f41b98191137e41a432284c70c7e1294264847100f219242e0828b02ba47d4057907504f2463479d90c520c216dc8c5916f0cea55cc3e082d507de3c0c6df8f792b0654d441b45db8bda180c5e545c3979a17c45e443ef87de324417b82fb179a2eec2838bb887df0fbc2e183b305fa2c1a2e1c2fd15610fbe55e8abf0bd22b021b9d0690c7e129401e80790c8a13242a3864923ea02bc83a8279030a0eac1b993271e7643148c5916f228206d439284371a9a213c54f4373a0ea06141d58b8720d218fc2528645098e1324238803d00f2151c32485cd23ea02bc13c8373137e06d47c881f90e42588446d83131f663774132825105fa11ac7f34373a0d218fc252803d00f219142648547030a0eaca0d81490b5a10ac0444185807a509401e91f511ea3e9483a8079015e09e494a81851f9e1acc8a08ced09920dcc30b904f231a176c34186910ef61eec99785b707de06d4a7a80210102170c7a581bf1e110fbe1b9904f11ea02bc0c28fcf0d6613248fa8ced0c2e1a443dd932f264e45047d283ef0e491a46afb8f3b0dc21b345e384e30d1f064427a46838c2e4bd22edd2290ced0dce47a80af030a3f3c35984c919da450483a803d23ea4a5413c906900f23e94215808706e60224178804f127e28cc2ef8149094a18fc4f4442b8d6633b48a080af007a41a403c907523ea176c6d2808529620b949b3801b06ca0d6c1a9935b08561a0c0da8a6d06821c9c07487db09d619045f646838322056c25192771819176e9df808118d6453c0a28253004102be01e910f22ae2cb424580ae830b1e2447a9069007a01e483a91f504f24a542ed81850d5218ec32386452c421294271906b0a9650442618fd31faa15ec2fd418591ea41d401e91f5252a09e43c480791f4a132486c8185117619ac3508a5e8cd710ac97245dba3ea3e94347865520ea4a5413c878920d21ddcb108b090c8a096c2718afd160650442f18b0c8b37166c04345c9a5a21e1c21580888b87170c52882fb14d1170e17e82f714a9159e648841904ca16446d6456389ae015c2c489de89af2c24582878b160d121e1a080e8871b17ec1c682808853453c02681d118611076a0d8530881313746f943ef98a2026466243e58bba2d0a1e3cce122f50ef64ad89530cae25521d0cac50f1e2b0a1cdc0c90fda2b22157d1dd0fba0a9639c9622854321dc46f4287a68645c414984c3050e307a149cc6118310a1e37f8d2e84570264061422181861cf43db810d065e026414a895d057e1c3210ec0c31046170a0f1c20d229d030e06186eb012a23d40f1800d1f821b1a0f1c1e30dd6025447a81d3043a0884410859700fe23bc03084c1008e021c16a860f06fd088601b827300ca464486781970c5219aa10ec09511ea4ebc36341e38186025447a95b30d8d05d6148829f10f9030e37580930d3902f63818c66813b10749b340958dd6016604a8059017a1a7404e81d3291e0f1a05ec04700c20eac341828f017a41bc94185c30e7a212c8f18399014a0b2c03f853d05ae184492c917e817b01841524059812a02f406180610d06016403086310ac5030e05e804700ca030c8c8906901a203643d240c38c62019426d8293018605d442e88ef11ce2e543a786970b2617220bac6310126030e149806509b60184431887d10ce1d3c2c9853b112e43a45b2867d191902f604a80c302ea0eac0e980bd052606ec03083ab0c620b3c0238061075632ac5d983c1082e280450783b313fd02f601a948f008e018403283ab03a6464483a81b520d202f400681350c52)))) (q (q (ReplayFast.packedGroup 6 0x9e46f480591be21d5c6d086eb20fe41a401c82cb025a35fc1f9860f021e0dfc1778946888f111c02c8dd8888f1d84ad984ad088e35e23b0c059042a0b9cb0c475780b208542cc45bb82d20e649b685ba8e7f098c1328f2e8a47098c1328f788837148c20d473d834e11b2255c4ab06d91cb625881231b611c963a7870d95662ab41d68ac28d9f09947c046a38712104c0a0469f8c1e54aa29ac275244a05020bacadb0a6a1dc2079c17501e50906a6a82408d3b1e24391806315211a6e03784af10aa2162210c7890842253c26189550d3625643cf87a70d3d1a6e210894f0986255434d895b0f121a744ab87ad0f7a251a34ec7b906a64b5a34dc7930f1a1e6c34d442188421a744ad44218f1210844ac87a10f521a7e4ab906d128d10863c493e912ae1ebc4a3842125c91a763c787950f3a1a6e4ac89570f96251a34cc0510d2204340898ee08d2330247b64683895e32c21cdd3190735195651792e90d620b7c30f861d0f06177433c442389464be40e2801b0112056c21195c48bdf1a6406180130fcd0e861d087a90f3a2c3a215c2df0855175e0878d788b23413c30b88a90d5201646388b1f0c961d9c2a491f28aeb04d48c443a5818a22a4134c0591aca36840e3c0931b7d05561cc817f00560b5c6878269147d031606292f9038a006c04481c702aa056c0c68574838f3e4406281c523464be400a85910bde071c62b80890cd6128c29686f50b2a11fc17a8c5d0d3610da0e3d1a30812071404492f9009e006c7c886b7074a372c0e382e48b2b128c0e280892346131c5f884712a9219349fb864a8b231aa430b904f18e24b2c296847f0c9604e43f99548818b03142c880c51f22175c2f784091b960e9426485791baa37743a490af112e22846ed8777241d0e9633e86b70b2a37bc6f690af0afe4ffc1d245958cfa37742bd8749215e225c45083a51b9210cc9d143a58eee1ed46df40c59f22175c96f88430d521adcb1083a5018a372a1d2cc6d189e31a462f85850e361ddc32240c59f224b7c35496210bde096c35b812b0cfa168c46d85d7042247c41d284a30a52149c93a847f002a00640428087225a0b548c191eb018a54bc6bc43a5ac3e155a062c1bd0d961d8c1d2855f0aae515c0f581e90a3e0a2c2ca80c5065e36f42c28db48b2b2c9c9ea89ab0b2903160628d9b0b0a364a062c02b240622944158827092a22fc40880c51bde467c6f6421189da139c05e9217042244b22ebc5d70d0619543488dc51b921aa496f46838bae14cc34186911b9216462c8904e8d2322a46ed46838bae195632a8f912c4217bc6ea8ddd1b7e1a0c3bb8a2f057a114c35b831f04f60e4438d8b6f052e36c2341ca7f1bba36fc343871b0eee1adc61a45d78bae1a4434e84091f2217bcb1084af2a2e376c0508db1233229fc2fb86830d351a762d190d48d23128c2eb8f912c421a4437a8dd50d37376c345921f1bb91a462eb8f912c421a0e2eb8f910d0637542c28ddc8d0737546ed8ddd0eee1c6c322919900e636c2322c4c318421f5483393e917860bdc14045ef80b235922ebd04f0d524b7c2c8cbc707cb1aa47c8918d07c9159e7c8848689b316840ed84c886cf0d9c026914e891f48cc5c2927a890f024c6d044638c3a1772223c02f083d00e6ad9803901920b2c03d442ba586021c044884d06e510763c487450d261c6c3908bd887df12bca0a439d859e451a009c06100250dce358831c862f09947d9410587320412162c0270222298210ec585170501568a2804325d24b948c6805529920b1202ac27d00aa0b7c3588c9e83fb11c4026801d0086014405a81fd26ee04c41c7824283fb02d42388043228a4ba48c6805103fa130c358821d099e088410382050a96052409a853084430074677846304fa451c1f6923c83fb02d4238801d228a29fc02192e925ca463402884c925be583c09a86290bba57dc33c861705be4d340fe831319de542413e824283fb45140fe8fb2843b11c426d801d094a010c264812b0d6244dc0de81c5043a08840ae820719de0b16644961c844302945a8880d205a492a10ec61d18e6385457681fd809a011400e801b228a29fc02188db0c3a46342ee861f09464ba40888027016a1224173826500b61fdc407821d2686136c31481fd099204ac89b836d038a33bc103815d16a2029470c41fd89b6007400d914525d24b9430f86170946463402884c30cf20204ae2934d03fa27a4677827c83fb07f40ae8b5106260294711421d88e2136449b41ff97be3eca04ac1ff075602548408070812b468c21b809483ff468c96f85a3086e0a2c0d2881f043a395463e81ff0951087614581a5103e468c96f85a3086e0a7c7d38d0903ff069c0ed961d25d2113c236833707521d5c20540958b46025487192e925ca3ecc96f8cfd25d2069cb0e844f08da02bcb018b3283b7069c2d186bd1a7e231422b8529015e355a04ac1a70b464b7c0d581cb012a14a41d486bd1a7e4eda04ad2df118a1af2038c437234601c404a8fa4835736940449367040506a625b8fb0812b0b341458094815f069c3ea820720c64f0c99e40958b4650040d38e4d1f5e12c47818cfd118e3ae446181bd03fe2c4cb0340718b46131424092df0cfa468c030944327a20c141889621010e022400d8015008a072c6a58095015e069c15a91070216076c1fd933f00e2) (ReplayFast.packedGroup 6 0x1ac48a28f4d0caa19da04ec0c5013a36c2062c2bf042a05e40628da1018617dc8cc4179818a368406186b702f241342d683a5081247943af80c51b42030c311800f1aca2de46e58d790536298a0bcc0c51b42030c0bc944302f203146d080c3013a085c15c82ad189631246de946f074a167ca6284b70eee0eec6c7882f025a09a21ddd4e311465392134c09d018a368406183a5298a36f43bb86b7144a1a1c4fe421782f209a457480c51b42030c35b809d001e588410b8d5f189636f4a3794c518861ddca408a25025a05cc34a892f0336363a10bc3ab042d09a60628da1018605e435b809d04d205e40628da101861adc04e800f074a58841dd8d5f2b2e53143bb868716d50eee0628da1018605e482686b706ff0eec8f242ad813a0ae415e8dae842f03146d080c30d6e085ca8d8c5284d336f46368216842b0ab46df4179818a09a204ec2bf0dd605e404e85671b7d02763758179013a085435983a51b960666517875f057a47f422a95c31d0e186c13d8391222105e60078d650dd606640e986eb055a36fc0bc85ad209905e6375800f018a36841d281791b7e456c3758ced02f236fc0628da1012605e46df800f00e635c2156c0c5090d05e637583a5013a1adca21962102f20ab47e78fc70eee1a1c55090b520ce3f42156c1790dd6510c1d296210d6e003c5fa901b055a35c425a8d68855b00b437586b7145e085415e944905aa1d9c5fa85b72886406c2e0946d02f2131c0628da1052e49244238849107620a494f825f08e211d4a2394332b3255cc07b8d8f035a135492b8d7c82f31baca2186b7074a03146d0809d001e532c6348dd11bf652ec5fa82bd18861c6c14b901b172e04b44b540c5818a1baa04ec6eb013a1adc1d2904d018a368415f88db02f258842d6837f010e376c1568ddd07ab1ddc343843517a20c0c5b5437f802a0b9c21b8da118ae376c1778edb1b1d0bbea1b93b1255e0bd423f4179857e0e9404e94430812291440290570d6e40cc46d82e7086e03146d08179055a00b41f782ef0e82192c2e08ddb100e414441f820b15690bbe30c861b094612bc15685f71bb6315c53183a71af2363c53680a92b75027604e82bf801e35920ccc0c51b4103f68ee9052813b36fc06284868077105c0e78688801f003c07e809d007601646e3409d81fa0164448403b85de03244de803b030a413445486b724660afc93d848f075610242b4819907e200544df809d08ca021201dc9bd01920bbc07e800f1be236e46c09319288649cc657820b007637e46cb8c871b420cbc14a8435073216ec1ea849f27f10bbe07e800f00de14cc37580c9137a0164834907f1b72360415d803b170e0c8c1978cbf176a06bc6d084851bf222ec38d8749174d06be19781d30b26043c248812d12f220544bb84c3107e3cc44bf40fd801e06bc375906905160bbc20484ad01fa26f406482bb00761d3c1bf8da11af20f64306916a87b312746dd437f835e0bbc204800f0dd641a407e82bb00761d3c06489bd095a00f403c815d283637541bf8dbb1b32316c6c1437f93ea36c2177c6eb001e0bbc3588dbe85df06bc375918d20d200f403c800f086e131c26482ef08e203f44de80c9057623248828b872c1e18a401d8dd50df607b402685ad0bba368409684491af210646d842ef81fa06bc375918d007a11fc83084c920d201e40078623137a032415d82df11922e1c191803b1baa19e4a0586fb24d207b43e287c11b4204b46bc810f13661d3c34694a9065e25ca0d7c00f086e00f48408da1018603f4a218a2f035e1ac416f88c909924f34153d40b154e418423f41afa102368406180fd137a00f403c8623035e13240eac5510a8e2efc25241afa102368406182ef01fa510c45d803d00f206bc83789bd0c564a044df800f007604b4834867d09860c44b1088db03aa11fc4d585c11b6a37bc1ec8d7c83ab15542388b27132e22f465940fd801e36fa04fd41723ba56e204ec07d0aa6050201dd1d71f49003e02c86eb001e075483d803b228a02746c08deb1b72120c6fc941b27062ec48398df10af6365c7e5815d0516137ca768749111e14ea04ec00f0076451404e92cf17624ebc0c58dd5137e1dbc04f8d951bea15046e783990e8e10cc5d681f91755027e04e90730516003c01d9145275e37545d8818b02ba41ec29084ad054e2f9ca6b88b320ae14fc04f84df020a35ca04ec599001d00ee00782e707a6003ca0d907b27064b3c5d890731baa10240ae828b0076372c290809d1ae62d5c6cc409d9bb61a14082403b9b023f2c6cb80fd1bed003e01d800f2b6606446eb8dd91b42363c6ea8dcb0b260242007c03b1bae35e46ec800f1baa36842c98dcb0d2e08b2007c03b1b4207549d78db91b6a36dc6ba84ad09be41fc0cb800f1b1d00ee6d080c305ce41bc096809d18ea0dfc5d890732776030c63a837f275e2ec40cc89bf270e363c223803b20e641bc21844479bd637bc6e691b30e8e0e647228baa8863030c63a93870bae030c63a8a7f130e267421885510aa6372c23f899f04721a32218c0c318ea13244ca812b0a26167c4c88c6d15e90dfe17386de813b41bc01e907f05de4a040d78d8f137e376c6d080c3025a0b9c6bc85f71b96043c1cc843105ae261c04e897083ab0b9c10a80590dbe0752177d0810e66368426280c283ab111c17381d5042a)) (q (ReplayFast.packedGroup 6 0x6b4156813b25d24b948d1817902564b1c8c682170022003c89d90610cf60b548e19289041206ac62b811883574634008846d2c3a09f49c08c4a82e71bac002953b137e0044007809d059e04ec15f821718ea05cc6d084670126519c6c7935f1f4905ce8c68c750b464b7c97481a12a5e04ac63c876b0d921c0442f416b8276043c37582bf000a004404e8dc718c631946c0809318ea46346d085a325d206840b5952f0ab204749f48deb09a626aa0b5c0050dd602740878d81035a3194631813b0b464b7cb0e8559015e04f40928deb20aa26aa09dc123002236fc15f84871bb60b5c15f82170c1e12c408786eb0022027400791a325be076c1678dcb1af2363c1a681a1096e23a409d4123813a3762087c2a10dd60afc10b8011013a003c08781231b424b7c149816b037a05cc6cb8df703b605547e54173857e059c015821709624f143ff902d04d2480c6cc84b705ae1d320b5d2df0b4602246d281ab093229ac0d387a282470afc10b8011013a363c0df8093118612c46e3410f857e004404e91a31b4205ac15f86eb234636840b980b5025a0a840158217000a004404e800f09624f1440390e90552370c6e48587021e048c7d9936b29a63ddc7d241238b42048a154c2a9057d0a86375809d04d6368446d82a125d24b9415f91a302ce4b7c42185a3042e0014008800f1bba17dc2c282c1059e02bc0d388890afa2882135c26b05250a8663a86ea8247282c150411b838a046a003c2ab000a048c6d893430b822e4c45688b71012001c9e241238962048a156c5a126750aa68d1848684d314946c7417b8bbe54940278086800b0afc14984870dd600148d18d8f0a4a4b7c04e8dd904d2376c30682bf05260aac34284b109b600442778d7903b600ac0b392d921a2372c87c8803077228a2003c4ad000e53da002c2bf04d21024002817b2a2e36841548011054d0aa6204817b1b42545c0ae801123b24be40e2801b009e4ed2002c09d1bb20a4c1558269081212bc37584db000a01d440290570a42458429c85f7284500161548269081212bc00280070c1a0a4c29084b710e64144a1442a984d2376a153d54925f20714aca42a1859e2592134c269052700446df428782e6248a134c2691b4209ae04982be84d300446df86eb228a37546ee809d17ce500c97492e5282209a42648579013a1c6c1498c3518161d04afa857103e629e2134c5850e36504415f821709b609a4135809d1bae37645318bf90b821714a06847b008235d2135c71b013a130c2388c131bb2375c2e28745050e36c2134d40325d24b94a0882bf042e468c42185a309de1914600809d0ae237646bc8aaf1b1d091e5e3834f2311085e008809d053e0a446e3417d851646ec40f416b8126371a048c42502a20742016c6cb2b6d008e3588214802302746ec80231bae00446ed82bf002202440b580230dd628bc173809d001e1ac416f9105279a5124044828b086e132406285ad08564b0c8c2837304be4c4c1c1802d02ee51bc531948082ef198c0c982d082d71bac517800f02ba085c61e8c3b1ade0b7c8828089009a05ac6d0817d02ee05946b18d591ab64614226833906e6439c331416b8dd6441400a801b05be022451786b12892003c61d8c3d013a071487782d11ab611640b583731ab24c4c60842178dd60b9c21b817b2a2e06046d080c518d201246c1409180221bac0488da1018a376a048c0230dd6074c10b86b1012258fa10bc0111bb5024637586b905ce10dc2c082df279a049c18c82b51b1e02446e5402d853e00b42e2902908f900460078d651baa19fc62b82e7086e008c26e8521096e12b451782170036005400e804d048e022416a82db04ae0a7c0088a631b9635e4226944b1b4205ec647872c848f085c01184dd0af619fc25b81bd0102091c6ee87450eee1c6c15482a10f65091e026867f18ae0b9c21b80230dd613743068a2f0d7258e422485a706363684145817b21fe1cb415a8dca842f008c26e857b0cfe1bac29084b7095a183404380851956227c16a877700220a7c6ee8dcb14c61ae4b1c8d790b4e0104a6f8da1004205ec1048123236a36c415a88f68047003c6b282a705be09a410b82ad0c1e0c2c18293e505aa19f414f83a5004609ac6ee4023896219f485a93e92822352cb06855f0aae17ac00a802302ba147c123808521f2100c0a081bd190a22946bb43a5854e0b7c134809d042e1aec156830b06120c14aaa85d9053e4f941d28def0eee2a5c5b78607167909ae1358b3311721d046aa43a58b464f9487988db025a13546ee854f16650ab6153821706160c1416f826927ca003c4098d6f1bf60a7ca5d85850e360ab42d18da1074a2cc459981df0aa628321d2c217054e0b7c134809d27ca0c141858dfb001e35bc14f94bb0b0a1c6c15695550bb10ab65aa93e90f210a9e10b82a71b42030c3588ddb04d237741538da10b1a1ddc13480c3042e1ac4b108087002a02746ea871b1a96129caaa90f3025a175c4f142a7810e005437582a7042e1ac413496210b46210c6a58ddd0eee17dc2c2871b18410a9e10b86b11bb509a6a2186ea842f1bac96f9443013a003c10a9621042e419c83693e90e52504453f8d4b063e0d5c00a8c6b284e0b4210bcdd51bba12d46ed421589920b9c21b8a2f28860b7c88293cd011200541534179822a0ea2062c2df0112) (q (ReplayFast.packedGroup 6 0x7345179449010258fc0308a2f025a0c643c2801f000650dc93984c925fe0a4c0168a5b0e4205340cd8c790c421b8427f82b105de2a8c26a8f5285df02340b98e69146239aa158c061025a000c34c8e6d0562023455142b192ce25a42fa896a829b50dc016872114b600ec04f8347142a0e244f4404b838a13242d685510096006c95f803b00c228bc0e281cd099216b42a8804b00364afc08a9437098e11cc03c854f28220c643c2801f0006188436a836d089a0c4c736808d1eb5012e0e284c90b5a50dc2638473003e012c0a6943f0041012e0e68319003e018451781c5099216b4a1b829306b2021c2768551098e11c4469854f0bbe50443c2804b13d2099c1c483010a6a163a13ac4e1152e015c4b7404ba82211342728405068a27a200fc3190d6e4134819804b039a071400f834d0b5a2fd4238943283df18fc3208708821314bc90a401f8096071482686b7003e16b41bf88a90d6e0c6402581c5003e5884517904d0b5a0424665806106f204b40e6903300063a7c7ad8f4b1eb23ccc0f7832f0d0e1ddc2098ba483df3a7c7ad8f531e660444131842082130184001808d009649a482681c5003e16b435b837f05ce10dc45492732c4239b464495cd1cb239ac17783d52c1103de2f085f513b1007ea21804b038a0c64826857920661adc4548a2f05ce10dc02c85df01ee11c400f81ef14da13ac13a815d19a61294911871106b222a42ef805900c2000c4f4827b23ca1d041588493093634b4691810919950ac669182b119120a6c68642b1861a322213ac3190d6e012c0e2944301ee0b9c21b88a9145e177c8198471003e07bc239904d00c2420c15892cb0c960ae43e489e9262610f407141ef80b206ec92984a317e1007ea21804b039a1adc4548319145e007c05480b1225a18a427a813508920db438f85c90ea103de0259269115228bc2ef805905ce10dca2181c50d6e01848f88b2b01ee005c00d80a9028a053c23f8087066618f417a92130e2209d44f940f780960c6493488a9145e177c02c82e7086e510c0e29033209a1adc03080f7227611fc0dd801524a60c8404340f7965647c402c84750b6e0bd42e683590e22279c13d834101ee03a40dd89f280970c64819904d0d6e22a4517806105ce021404485df0036005400e927b009600ec0a9815b086e07bc7c8860106961744238830e8697056c190c4a30c9a192c18087c913d10c3e536847f24ee0d641a080f701d107be297852b09461bd42d681f90b2a11fc93b90b901b634c2025c2bd010a013418c904d0d6e28bc1a6830f03de012c27290a9069e16b20f7c6b728ca07bca19404b86321adc042804d069a0af4826804b0c9e186c21185ac80970c6435b8085009a0d348268061057a006c517804b063e4c4c190430f8d6e02141a582bd003628bc030800306b20c3c1af827b063e012e1f0804a86bf1b4c1a7808d19950d3e2119030861f1c4436983190d6e0214026834d06960af400d808900c2000c327948308460f7c18380db061d0d3645480610332514cae1875f08aa484c133434b810a005493d8c89010a013400a8319209a1adc4548a2f00c20b9c21b836d09321134a2384e505de4c4c0cc8321aa8e16b218cc2db039e0222187c08d19bd0c3601290aa82e312c40b842fb8ba209e217bc2cd103e27ba176c4c906120c3c9c9407d80f232b403e42c785be0dca160c08906020e5215fc31f015a430c20040ad815a3f1a156c2ad0132023c71742ad9e86023472842a9a75e0b1c089811106fa01b47528e99095a00a420f42a78a0a2532150d069287a138c2619175117609ac2594293945e42a431086d50dc646a2135c26b13360bdc4aa426b85fa0bec4a3426982f2100a10bc2651c4d071e08981111bfd06de0308010835b3e9c2548a4c83573ecc0478e368313023c1be4173822651e20b5c29f069504f6464800c827749bc40d412f85764a12091c5a3025a2dc4ac38aa706be0d4409741198eee16145ac409b8b8a026c5f14097804a025a075c0eb13a2043e4e785e913a503ae32e85170a12301a06dd2e50625029e83189fc81430ae48ae87811541027614f869e812b067c22982b5067a56bca438321061900fe04c800280230234001400f811e000e15f8011021e000c62b800502763682003ccab082900161539337038a062409e961c8007315c15f81192a2e12bc04a82170dd6004404e800f000e0b3c0028dc718c6365c7e5839900064c146fb8df90d5a1cec4ff8b25036e587422e8b20800b001c08c8521057e12bc0878217000a183c89d8dd50b82372c3a786331166415c2bd8496800f046415f9517021e00140b5819f014200fc19e80eb01ce0cac092961d0246376c15f81192a2e00440038dbe8143043c0cf82bf023212bc0028011013a036c6e38c631b7202846fb92e92c3a46340208125014d036e15f80db08fa36c206dc10f033e201c82880db297236c206dc2bf042e003c008809d059a36fc17680da82d709ac6d0413b8022071a08cc0951bad043e04a8dd71af20afc10b8a631ba902560878d7902d6004400286eb02e60ab47d98c4f012a04ec6d081ad057e085c00783d72c1a046427b961b1b8505ae15f8095090d04ee002832506be0d440999350812b05cc3758011013a025400286eb0b4654bc3a082bf02d612c496f867d29ae22b482f860f02e6) (ReplayFast.packedGroup 6 0x4f9a0acc28b008602a498a8a812a520824117822922761d64903815d01b2129430580eb022638ac012815900ea4f142578f6e82b3473c4034145937a021c0428a2f0bbe012435c84c90b4e0b9c21b944301fa007c18c826d06b21c4488a89e705260c1c252814913e5050e0488a2f00921ae426485a705ce10dca2180fd003e01840a282d102864c5410986d50d9a1b6c3fa84490b920c7c4d887da828704b41118142828b021483f803d0292051493c414385a20ccc0dd95cd122d02460438085145e177c02486b90992169c46d944301fa007c18c806100061fb40488193029204b411184a5005a0a4c13f84e514b603ac18089b109aa2a8c0468e3d053239a2075c1df031a254c2fc89ce8123012451785df0d7213242d3806101d602443e48143025a088c17a414380921ae4075809109921f249358a2f0bbe4c542db89e88123012422a80850d7213242d382e7086e03f400f8319145e484c1b6836f012212940a18aeb287e4c52048c0fd0a5e02442e48405070e1f6a0a1c061003e012435c84c90b4e088c09680eb24d6115418f83ab145e177ca218789094a296c13f847f002e05641f18143122a24a42fc89248447000c0c0c1130445050e030812d00060b9c0a181810447044474f41818302077e4eb89550bce27420c0c181069221b4429818d12fa1bcc4d6418d8bc217b44a84181957626620a1c11303be266455d899a81d7012422a87ed010e021451785df0d7213242d388db288603f400f831900c2439c1808143080202442528293287e139498a944d00061d4c3e4875b0c421b842da84f509aa2a8c089814d1dee39a4075862703be266a0a6c921123e141c4954143810a03f400f8319145e01841c1829304f612940218223029e008204ac57b0a420c3202ecd2906d9012602482df01120714025c6b1004658fa024c04b02560bbc02e80951fce007ca0d8d1f009202c67f18fe11cca2ffc764409580ba3f9c02e801f1fc60bbc2d6805d06321e1400f806100063f947f087770afe1d14611840f03290176177804b06321e1400f8a2f00ba177c05886c90da61da404a88db00c2000c0c0814c812b0714044830b0e220c2436b86d50d9204ac00f85851706130c0a182d9012a17542f24143a5f2005467140b191b6017417783190f0a007c03080030286060436e80b10a5a57440a6414381fa28bc025812b06320db446d805d05de1e1400f8061000616140c0814d28364be40e28459003600540448305031a130c0a1852f0642551c3b7834d203611ea1a6cb3316fe5732190c31900c2000c00f878500960bbc02e88db030205340e292f90036161422c818d028614bc2618089060a00541c281f702a64a64a42934d08f106360e2811b040a1dbc8318b82829b16142d68f590eee053438d95be829b042c2c287771806053448485091eaa1d14256860d19a106062c280610006074c08985ad09121c6cadf87771fd63fbc57d8ecf01920234735405d85de012c00f8061000601740c081d30226161c2d68e6d01921fb44de812d0ede3f3c01d89cb131241a45c383110d190606736941b1eb501767f98061000602340308003004a012c51785df05de04ac33e80fd003e0c646988fed1fe23d6c1b6937925f2012422c8fcf0036005400e8ed102360634aa3805d0302130c83188cc85df0bbc9398e6d234606dc7ad42ef85de012c93983190f0a01842c283211cd6000c24491a30eee38ac089834b098615dc09689cc869743cc09689a68643000c8d18321011a3d62190c71b000612248d18777011a0c8426183458bb22faa190c0030aee04b474f811113990bbe8d1927300c20ac600181959cca02347a9414d8eee27340898f5681fb01340e6808480970b9c21b804b010a006c00a84c901fa05349f18772829b03f40258089010a132400e8015003628bc2ef83190f0a007c2d6847f2822050c251852f0b7e4d340a681532a9206340fc81f70c5a18a438391e7072a0c0450a414d8096021426480fd002a0c6451785df0b5a11fc00f801b0112050c297934d28220134030814b2532114caa3937708160c044f4414382b60454ae240fd803e012c042801b0286406c26483190f0a131c25294370a5e11c42d6941b01fa054caa4818d03f21dbc06d8d31248a486c1688a1881fb012c04284c9003e006c0a194370b5a506c03084a5203628bc2ef831902964a64229954701fa1b5436685cb009234bc98980db287239b4145814c81fb007c02580850036050c252831925321324a1b85ad01fa012404a86c90ba903f602580850992007c00d8143286e16b425283192532114caa3814b283614b480d804d003a005451785df00c204c402e8359287203f414580db1cda05364f9814d1fda298c768414d9dc206048054143894616d4a18815a8097007c18c81cd038a012c0a682b1286e13240a1855326860654030812d0b6a406c51792ff137a1e1400186210da6099c177830f8d320bd617a89db12aa17c44eb42f585ea254c2f4895685eb17b430189d8828750dc00f8c7902864d0a158c1c52c7d05360a681c507ae58fa0a6c04b038a073400f8061025a0534b1f94370562005452d847e85df158c17786870d263dca177c12d05de000a158d437003e0ac40168720856349cca1b801f0632021c149830106060b441ca83fb284d053603081c50096))))) (q (q (q (ReplayFast.packedGroup 6 0x304859414381ea066c8d041378d261a1c48041278182007c93787e681e3007c07840f5803e0032060c13701ea007c0a9800d0d5e0b7c9e6814305ce10dc03080030912463409380c082b7161c2bd87e4826f03d400f814300c2333a07ac2e7003e10dc0a9800d0d5e0b7c9e680f500fe050c2d58061220a23248c692c3063623540e7813705764b841c8848d0ef61f8c74787f50bba0cc20a9d273003e1b1c0308011003e050c5f2413b8d82018400181130d8e04b4143813a8287007c0e2845f119200340c785a5040503d61ab8363039a387a060c0f505be007c35582e7086e04dc22d8143063a007c03f806100060e0c9899105008a05dc0a980c11101054e00f80610006054c0acc08d17c9054e00f80610006229c2cb8821179e0434616414385be0184a244137a30a387a07ac36122ce118c16e409781361982048d41b003e0164030800320d226f43f68be5110a0a2c47a80911016311429e40918cfe183487f86c2809302140448015060a01ea00fc0fd003e28bc03082e70092510c35c8091086e025c6a48449228203d473d80c90fda26f40968edd03ea3f1c01d8f9f065e2e1c83f897512e60c8c1d9898281eb025c00f809100921ae48a081b71ed1025e04880492886025c2568fe0812f0244024944301ea3f9404b85211fc103d607a82e7012210dc024944300c2000c7f08d1f024e3e2c113874f1f8e02343f68e64812f0b9c21b809100921ae4a2180fd063228bc03080030cfe13247f08d1f0af20db404d8f8b137a139473280971f8d03d602486b922823d4c048c09101fa012435c84c70992169c16f815905ce10dc9e68127145e112418d8319058e104c07a9105008a120400f8061000604dc08981431d9a077c758414380c2000c00f804928861ae426384810992169c0489105008a0b7c1738437279a049c07e8159145e112418d8319058e104c07a81370516050c7c78fe914c606bc2508e6882870184001801f0092510c35c84c7090213242d38091220a011416f82e7086e4f3409380fd02b228bc224831b06320b1c20980f5026e044c12f802700b61fdc41c9121011a050c71e8f8d0fda4dc47c1414380c22f8c00141379eae3ccc74f8029022230b207ad105003e03240bb409180921ae426485a7098e12041738437288603f400f8a2f00c2000c0488015003a011407a815d20fe04dc0a9814302b606347ab81c39c563ccc0128c2c831b007c02494430d72131c2408091003a011407a815d20fe28bc07e82e7086e13242d3813702a6050c00a815b00c2000c046820882b703f451782e7086e0c641b6804928861ae426485a702ba41fc09b801f09ca0f0419990830a5a14bc2e492450fe20f343ed415380921ae426485a701ea057483f80610006332c0468c88826f11544f3844881eb012435c84c90b4e0b9c21b944301fa007c5178061000603d4089811102b6054c22a81370891054e00f80490d7213242d380f500c2000c089811102b6510c0a1921319aa336463b8741053e02520a1c0490d7213242d380610006044c088815b01220b9c21b80fd063228bc1b681530285056e0648e9e82a7042c02486b90992169c74f80150036064c97941438122006c03080490d7213242d382e7086e03f400f83190076050c040818d0446056c18f852d0a5e0b443f88b7682870c7418d826705a104de66a8cc719b231dc2658cda81eb28bc07e80490d720b9c21b84c90bbe050c0e180910632084c22a831b010203d43888391095503d6048801b00921ae40a1821308aa0c6c04081370992169c03080fd145e177c0e190e701ea054a09bc5c923de1ce40ad40f58326012422a8091003628bc2ef86b90992169c46d94430f1204dc5af83fd07d6056c2969361126a03d44c9899d0a0e264207ac1d9130203d20a9c09100921ae40a1821308aa0c6c04084c90b4e018407e8a2f0bbe070c873801b11b61e2409b81531226247449591ef03b20dec07a421380921ae426485a700c203f4517801f05ce10dc2ef814320d2070c873809100760634044831b085e11243eb86d30daa188425281491156249c2f4892a831b012435c84c90b4e018407e90e7002a006ca21801f01020c1c0ad81530a5e06ec2e481750319070e030831f0fae0e2c17a418d9c621f6a0a1c28b0122011451780490d7213242d384c709020b9c21b944301fa007c18c8061028602240ac818d063a097c0e1836d04ce0e4410987ed20fe0c8c0a487db094a09b639b85c8845300949e2917700b5084e0018209004a016c3fb8801278a02347ab4209800639a471e81df805230b20e1c06106b2445415a827a831b177c22a87d71c4a0bd20acc0610716439c18e41438122006c51785df00921ae426485a711b60b9c21b878901fa007c18c813700c202041808303028605140ad852d0a5e17240ac812d02660364064819306b24d14168415982b2070c1bb818c838726844998571132506360c6893b0bda24e20c6c1d901eb1044173843f10d220c40e180f51eb226ec4dc86571381056649883bd128e07647ac414587ce00ea0a1c15323de4fdc3ed921306da0e4c49489270bda2452048ca2f0bbe012435c84c90b4e0b9c21b9443003e04dc0308003010e0b54048803b028626f41e08145060644540ac8301025a088c19981bb123624a44968915123a103421c83b310b6) (ReplayFast.packedGroup 6 0x314242962105ce10dc517809f000201bc14f8071023234c47e7873d23cd012e8f38fc700e21cf2014c0231ea6027c07a801f00463bbc01480010962018400180250096149425b8f5519160fdc33f829f00ee05c47a5809d1e663d6c15a86b911ed012e00f944300961ca46a58357002a31aa025d621025e000403780610006012c7ad412f80c2000c2448f5b0cfe1c6c3bb8c35024f130c5f541019956005416d806108f211fc261802d1d0e08c484440f5804600a47ac409f9fc6027c4428029818a00a204fcfef013e2212064c0432201027e04f800100c2000c5178d271a522ed40118f57047a12148f392e51fe2116438d85850eee0d1405092df15423fa4b06816f0d063b32050c0610006130c09d409f803e3c5203dc16d0732133409f405d80c2000c00080251f09012629085250e5d00a6358812e804706dc000c049000200a48828015018a008c03d4049805222a408040298052000400f80a10192016404f80f5047a068c24281791f961dbc02e8459024e04dc1c28a1303ee07a402484c8826f03d402e84590002028424281a3137a032409b82ed11762e1c1ca413780ba03d4050800108b212140d189bd019241fc83488bb170e07b416041279f963a4c0c181691e49017607a823d05ce10dc0508059005228bcaea805c81eb027c00080f50141027e00080a100b20324014801f00c2000ca219319195e3f2c036809f1e523ba47b9901702c610d40af409f805202840008caf019226f402c812726323f2c030812d000601b4a21801f013e3bac7958f750ca23e8a04fc9bf1f9658842c28777139a263c04f8a7313ca10d41dc89a1130a1bbc82e4101805239a2050c029014239a2053c7190c0a37f452140a18002413405085a3024e1adc735944300c2000c71581132c4239b43bb8687014e2a82050ce6b00021adc0938061000604047c896211cda1ddc0508687154238f483383d08203049c0008e67003e386464482e700c210dc82686b7000616b471581bf0202381c5b681991c7a3b6c72c41279cca01647f18029800200a40938e65000200a424281370e3603140938e6b000200a424281370d2601840628a2f024e08f43c282e7086e32248f384590286168c2bc860d096e1ddc09e8e67095a1d143d988e1253a24449f4890e82873994001871b0b0a04ec3bb8e6a827756fc253805720ce4fa41404137800200a473681278c4608f41738437145e03244de8caf0346121401e907f20d222ec5c38137024e0c141808303099207dc1ca91e70d921b5431492d4824f057424281a3137a032411e82e7086e28bc00f80610006021c044804503d607b40f484c905da19f41ca91e719e6049c65e4137890a068c657876f019208f41738437145e04dc0438089009a07ac0f681e905da0e548f386d70c524d1c68f4137860a0c0c06d407d8da61b5436b853126a900b600f8136805300b40978029054a1722014c02900fa04ec09e407d803e00a470c8001005a04bc03e80290c46007c03080031cd639b47158e650cfe183425b94430b0e399c25681650202238c703888f00825294a0a8a7b09b61d0404d8b5f08fe38f437b89b124d504f600f8e18827706fc715412f945e007c16f85b880fb1e240168029003e018400196211cd612dc3bb81951c56386455082852c1a381a016c07d00021ac401686b92c4200a40308e6b00061ddc0ca8e2b13f6161438d81132b7e130c1a5407d80021ae40148e6c80971ddc5b18194805b000435886b90052007c70c8e2b1cce39ac0df8165095a183425b88e3111e278473640298002007c014802d2c160f12016c9bd0096012403e86b10d720324311801f00c2000c26182ed20d20aec1888f83137e06d4016812f164e588404b95751f260e843a38057130626341d6899e825f025c19f402da3ba15343b5802d0949012e4de804b07363e0a025c62320fe0eac26480c9003e04bc0da4029800200a4025412f8a8e154425289bd042a2efa03dc0c9003e04bc03d4137810e0c74044804d1465012e26489bd0c4603d4a21804b03aa41fa014c00100c2000c01480c9003e183c14c80f5026e3bbc5f1883720be470c16a8087008a3a2c0868c2d0902582a09bc0f5263201f40ae867d019201840019069060a021c02281278532082c01485c504c6026c5f1821b0fd2124c41b80a526da3b0a07ac01f078903c647e88f911f6024614e810480031b1c4de80910d8e03c400f8061007a44349c488f5000203d439784ad188d03d604886c701e200f4886938911ea0004030800320fe41a483d815d051603d4081c5210e9e12b43078399105a22dc44c86330e3a14fa07ac61307b62102000c01f00c2000c3ba888710b20a5471d800120f621fa078c9bd110a007c83482bb11ea2f9438784f90dc9030600f870e812f0d5c927409180b21b1a00fc0912346007c04881c502790246078801f01ea23d4060806100060164a0d9069056e49cc0c8907f170e1dbc2d78103024e21445cd8335095a025c64b810d0122272c0a388c8824f220c443885910fe1d245ce40f581ea049c882819705764e6a093c01f024e1b1a07ac01f01ea4c640064127824e12ec00f806102b2000a04bc7e70d26025a093c06f01eb030400f80f50336050c0e281530d76049c09b86c10b62161425c88cf0e3604ec51a8c1882a7007c0a181c501ea)) (q (ReplayFast.packedGroup 6 0x146c7f6407d803e3c4a025c02900e222a42429621003e08f40bc88db145e177c0308001005a059c05a86b700de000c0dc804b00fa029c831906d216a419c37a901b084e3f1c08880ea80fb00a4038807b090a00b4454801f1f9e3e8479395dd2029012e00f802d016a000403781b900f601c4014823d02f21214173843702ce28bc8268061000647748ea90c727d242e4437876d17da11fc36481ef002a479c042845903e2012c056407b80e200a424282e7086e00b405a86b723e2479403d9404805b008c03e8081005a01c4014904d00c2000400f8eef095e14cc2d686b711523d6479983a703323d2a016c09d0046020404f8f4b00fa01c40148a2f0d6e018404a82d504f600b204fc08100fa00a403886b7209a22a4030809f033216b204fc02901020b9c01184371996498474f409d810201f4011802900e21adc82688a9003e01841a98179013a3d2c15e9447089a0e0c0cc84010806154c2d6409d803e020404b808905aa025600080610006009400f802301023bbc51f849502da0a6c249865b118201c401488a91eaa3d64a2195cb1eb50206173843700fa01c401484850d6e4b7c11e8a2f209a22a403085df0102116422981fb03f207cc836827b23ce0214364801b002a0d04071809e81030b9c21b807d005201c445484852c421adc96f823d145e0184040827b0e52479c18f86c90da634c415e8b3a810301f40388a2f0052018400f823d02f212141ac80812626419c1c18095057a1004201815d033e1d0404e800100e200a4826857900c2000c290830d052e3ac204ec07100521adc96f8eca812b0b9c21b8029013a186430d80952582028204ac071003e00a411e8179090a1adc96f807d000201bc030800303723abc2ff80ab084e1d0453882bf012a3b1204ec0710052121435b92df003e12945e3809d0142285c055c07100521adc96f801f000201bc2ff81b9047a05e424280db17dd02860388029209a010407380e903da44d204ec0710052129435b903301422fc2040c35905ce10dc0148071206628bc45485df090a1adc96f801f288e020425286f5178e027c04e80a188e2474c960409f805201c435b800100de007c0dc85ff13e5027601480710d6e0c7416a9447063e121496f823d2276192406d8fcf013a01c401484850d6e4b7c454806100060004012801f202a3cb42578a3e813b12dc000801f1e320e7c7f6408180e200a435b831f05ce10dc30c861b0c7e563c0148071003e08f40bc84850d6e4b7c000806f037217fc04090b5084e3b0a040c07100521adc18f863f075d01f6014807105720b9c01184370d6e41348f891e506fe477403d91d5090a332c1518e9e80f701c4014904d0d6e0dfc2e891f1003e0ae47438179145e1b1427285ad23ce114c637862880ef1e342c4407180e21b94030848d005222a400690f3005222a438286ed00c212345f980c10002007c0b380291152003414b95dd004623d45f281a7057a280a038d0d70051012e088814c8053012c014802317c9012e04f8001053e012c01480770dda029403886c100c2000c0888001003e059c382800d0a4a027c258802518fe43444038803072e43a44088b51017e136c19680c90dca0bfc47a8453034e4cf42028a2d0d4d01de0148071247e0032038c04b0a4a0b9c01484370002027c25891051192006c00a81bd053e01ec46188f50d561bb4b0e81251821012e0608029805208f41738437145e1214038960d00ee479c08e835708b2012c133950a8097007c014823d05ce10dc0388077145e04740bc91e708b21214b06804b018a588403e801b0156021c040913b09e6034c0688d2f072a10141808309142902064ea8a5b2ad501f6014804b145e007c173843700e201dc11e811d0b7a05e48f3845906ae1214b068041018a588404f800100de01840018c1100421dbc14f82d116660f247e786a302822a7418a831f01c2020423c84c3040901de014804b018a007c03e4071809600a4062801f00fa02bc050804b0052031424296210002027c258807100ee01840018489003e00040378be11fda0274768407785ce10dc517823d23ce1214340860d0af20004258806f003e1ddc90880770a42278444f8897111e005487493fb10ca24342e090e080ef007c000806f242212c40308003004a2994765871b00ee44641a28f8d1f92130c27240a1809600a446d8485047a0b9c21b8a2f00c202848f3872906d618a409889ab1a3d02860258029018a027c22c8071014202be014804b000201bc24280b11fcd02862648485000212c42628481015e58847f6871b0b0a1ddc05040afac420004037801f00c2000c2bd9211013a3b443bb871b0275027603080030002007c34184df261204446198f1880e3012c01480c5000201bc00f80610006383c0388f171fd61a0c7674071809600a424280c5000201bc0589010809700a4062804b1fca012c01485a3018a08f41738437145e01c40d092fb1a5a479a038c04b0052168c96f8485018a027c307867d0002007c7f98ecf0e3616140b391331f9a069c0578a368097027c306802925be19f42d18485047a0b9c21b8a2f000201bc00f8179013a01c468f804a813b000425880610006009400f82b30136027487c87410e8e32d478c88d91da1027617384370002007c0b6908b196e231c77d4071803e00a411e81790b46) (q (ReplayFast.packedGroup 6 0x1294371844108a2054420387c909aa0ab2029c001000a1ab42d3942b00a60284020945d01022f6a050c0050b4e50ac09680530c2e18743568003231a1774050903d015d02de05b837c815f000405780ab016f0ab405ac08f038d02be000837d015502862d085a7025a1ab400180a113d2000449f89f101530df407540a180021e2419983ab13d203ac49f93d50f820df4036869704ca2aac55f8af713da2c2437880b706e1027e00082cd103e2a744f480eb127e041c3e480b500d9014e00084a5099e147c00286ad22ce4c9c26d85a10b4e15e4a158003098e46342408473048e03f4297809f09e6517405486e706da031406580d1059a207c05f80a1015e282417b874100a60302068c001163e549c58540c5800209e483e841317ed02fe0008003017e3eba057c00122ce4634993847328ba0db424084db0af2000c05080af071641f468180cb016a1d043dd86731aa60114060c001000635ac256853711261fe405f8e4d004a0234025805a817f023c04c8e2a816b000431182cd0796102c7d280b1811e026471440af8002188c071833902ea0b3c0d6896c81430004311810b01c60e0c19c8175059e06b402b93351521027e000824701fa500c8c684cf264e1e24001812d2c1e04e49b084f52bee177436886e90e0e1be43e2867524be0e5412f8279013e0114975828b014202ac1be806d0d2e02bc5e28b9f180a30a42888116815f28ec0ee80ad811e38aa055c0ab13ae276c2f189d0815703dc08740a1825a000c05081f5124a24a42fa892a8143028405581c702e638ba055c9251252189449640a180020624114409f800202140a78151045e101c0a08333035a28247e54005800a130c23d8477002a01040438669094a150c09a85ad25f24622002c0012856000c0029343227611fc46d801504f2463465592e5013e048c2c885a3059a207c54e80a10d9a18743909417286e135413a8ea31cfd0286afb85dd2b324fa44f4409f800232ac972808511b616b497c81f303e205e404e95f70c2e0b3440f8a9d17ba17fc26a81070801027630e93a080e31b6c30f95f6800b001436d861f094a2d0c39c82590bb9001603e942b000a16b40009411013a2a9c192832706a20d6c23492e506ba09f46268070813b00043d88da680f7000403d40058002001403e8c592856168c26392e9231a583c314847328224b94afb8423013a01ec00092e902f24634b0e8357013e0b3c19b84430809027e000835702f2090400e808503e6036c2038fb317c23f3c0d686a305f10276000800304f20b3440f809d153a09d45f0409d821607ec31a859c800b000403e942b11a6010427584f30b5a1c84974918d25ca00142988179094a0254894832b064a0ca407180df03f601c204ac00101031ec48f0400580020014994910880fb00048278617099e150c994864b17e216b40028bec80f70d4413e94c880e300049a682cd080a2852033c2370002427c7d9406180022bfc7d9405d970601743d087950f5e2f5a02ec05d0f3a1ea461c405d97a61e3c5ea404b80021cfa016c96512de15944b14029800209cc01b8047170250ac5b8835906d2019c823822501ba2dea00fc001003e3eaa011c00103ca519c2d08988803f00fc7a9400989620aac46181bd221e003a000c05d00960024011802900e222a424296210002007c01681670d6e3f9c3bb8687148d0176004802911523f92025c009005222a47f2804b005a00a40388023003e02d4000806f0a6606e410c82d5095e059c308805d0012008c025853300f63e2a004c071003e00a4011823d02f2012c2998001005a059c05a9033090241342bc86b700c2000c012806f0222137c00481b903da07e415e80852872011412f805b058a1fdc19687348013012c01684df00c2000c0888071004608f417384370a66000400f8167016a00a48198481145e1adc826802501022d44004807d0ff2016c12f80951132202480c828b063e11640fd91e70c52247a04ac04b005a137c00084af003e059c8b0407d805a012c26f8001003e059c257807c8103012c01684df000212bc00f8167102201f644991608047012c0168071005241342bc8001003e018400180231dde01f461784df1022224c11d407d80463d4a025c02d005201c482680610006012c2d1807d010204347a9408180fa01c451780291152012c82685a30bbe018401680b5025a510cb108001003e059c35b80810046249c494892f0cae3daa040c08100e200a4826804b0d6e01842d1837f145e22a42ef802d016a04b4a21800100de007c2a885530362040415e94712892406c06d830705e9020603e802900e2012c82685a3288600040308003011a3db203ec0710052413402586b700c2168c1bf88db145e22a42ef802d016a04b4a219621000201bc00f8003022201f42a885530362040415e947102f2512480d89b5136601dc18783072add01f60168061000604440388029009641342d18a2f1152177c05a812d28865884000801f02ce1adc0118927125224bc32b8f588097012c0118f5480973f84016807d014a01c4014904d0096114c00f823d02f20af435b943900c228bc819807b04f60e0c20081ed010a01142429067071e097c454962111b600040b3848100060094088805b0fee1fec407888d16a2136c4da8935005a01840018111005201c481984810ae2) (ReplayFast.packedGroup 6 0x7140bc82cd0282341c201802d011e4aa2030c001285600140138053228a236c58e800300c201f405b871b059a2d5205bc0011f6602be0478e6c80fb000c057850b0b0a00047d98265011e01f456f40af8002000c2c28fb304ca023c57c807d99523a12030c001285600140138053228a236c58e8003049201840578ae300fa2bba057c001228a4ba49728b1d015e17ec5798a8b0f2e0b4c1fa8ab8815f236c8a292e925ca01f43ca8ae680fb00048a292e925ca15941668a9680f72a3454985f5152101b61ae807a80cf0004977402d800208fc016405b808633ba029c001004e0014a15800321c62c7402d806d227613ccb068d2f016a014c589925b00ba019a029c0b5163a44ec2798d2f2c1a4634001805300ae000446d82ad0002044c03e805d015e1bbc23483890a32143457140b59e9a19ac04440af800201741c686ef275101f600081aa80a7000403e82b1015e253c670827d07124b94029407d8002000c15680af139217f44e1406d8002001446d8b1d21c6009ca158003025a02d40368a7f0e520d4c97282cd005b207c016406da856000c0028027016a04b402d88db231a01b4b0785dd032a01f4057c0010af635aa03ec9c51392178c4e1406d800201b4001405b8002001446d8b1d21c6009ca15800311a604b402d807d2686157c9f482cd103e028203ed42b0006001401388d3016a01f426290e309b611cc05740b5800202da057c12d000602d471580af1c3a208c70540b58002000c047808d1e7d02be04c800103fd028600080b70101025605a8194810300044b2896b12c6142c156407d8002016c00284c902562c7487184c5004e50ac001852b286e15642ad86690cca11cc60e8ce5010e1ec400d801d257e031c1f48243103e01f41568585169d01f60008fb3011e326a02dc00111a6001458e90e30992009c02d852b286e066c01d86670cd2119c16781ad010e005400e847f1a9609142aa90851666284202dc0012856234c096800511b6438c26480270006016c23f8015010a025c394806d93560ab202dc12b0a9601b2013c005007a1324271907f0256009c02d854b250201b657a913706d60d940e8405b800241fc00290e320d2009c9dd84e3099250442d9942b2176014e02e800122923eca013c00120fe057427184db20d6001487184c9282216cc33e90690516120402c942b00060f4c0c590811dda41ec1e089bf18f6462425291370cd207ac043805d008a3f3c18b806d004e014c08882c500b60cb43fb8b27101e15ec8538f2680a7403c791810520150016000942b0006001402c906b20d2138c83f918d09860a2c2a8815d00a60f4c0c58eed03f241ec974914503ee29fc1e0809d25ca0c4c2ee8fb31f9e02ac0368111201e3c8c8058697020901b602c8ee71d2e040c77540538002001483f84e30aa241ac261918d20d200f402c942b0b5a014c165807b078201b40708191013a01f400e923d079a33843d88e250fb6553407d407d80020644271808518d6025c1b591272a06495407d406da8560014835906909c641fc8c680530aa2007c2618003025a583c0da85dd028a002c12f80eb000209941be400ba85641ac096907f09c6154426180590006002c81e8181285641ac261812d0155002e00580eb00da044c08889e90d2e3a7449f93d504a1014e00085510986000cad993af07e604b4b0782790bba002c13582a900a5002e00080a8800b002c469807d0b5a00140ae85792856020458f904f16160a2c28f8741012a000c71580010132393204ac00100060c346b540818002002c469807d0b5a010423d918d098644ec00280d902ba15e4a1580810fa224fc04a819308a2027413e826e812b0004377804111a650ac00183c708c2489c16781ad06a22f6c25280bf0a3e25b41568d6b00ae044c715830d151a189454840818002002c469807d0b5a010423d918d2276130c00280e12856028404a8711207a1f243e0950317b60d4c25295f7048e052c05f80cb14b20b340408d06812b50ac005804108f6130c8c680a1227613cc4698005015e47743b88193013a025496040af800250ac005804108f6130c8c680a111a601f42d680052276038406c92130fb655343be92c117b60274252819301fa0524167836d010a4baca1740a1886e01ec040407d8002002c020847b0986001489d80e109e6234c0cf81f925d2451420b92e52c1a01f469782cf1429002e00080052856000c00581f925d245140f692e5010a005423d847f0986504403e8c5906263ecc040809f80c2023c8a281fd1c2102060008003059a207c13c82650ae60bf4542400b80020014a15800b0aa2151c2a9934308ee413c16684c304f20202029c6531ea5002e00085ad0d5a50ac0968003001609e49a1903d2c1e13f4057400b800a06ec5fd85ad0d5a50ac02993d50f92002c1f3823f0103000440f812d000602044b686cf12810206000800306fa01b434b8572801700040dd893f27aa16b43e487c1075650ac096800308060b3402193431596540c12a836f01d60df403682650d2e2aac55f8b0716122ac420681e1001610ea029c005036616b435680532c1e46341374053800a11fc00a8087010a05240c384a4800b0004a158003000a169c35685a100a64d0c89d847f11b604b400a8279231a021c04280d1059a207c04f8a9d0e2a19bc2ee87790666)))) (q (q (ReplayFast.packedGroup 6 0x41eca0d827f0aea129200ec0010b4e07cc37780851b4a088200ac001000e00542d085a700b6014ca158279000a05ec00189e927aa1f5c3e4807922764f0ca8180eb06ae0d541a9801d2b66064402c8fa503a20224a58805704a21c34809874f0a0100760008007002a169c02d942b04f200140bd89e927aa014c03c804122764f0ca81835301020d543e487d71862000468580970326362c164801d1a0d020633180e329be021203cc001000604b405440158002016c029942b04f200140bd8007000627a445d93d52822418cb06906d0e424fa423f80eb0d9600541be8085010e4be40f693e123b60b247a2405b800250ac13c800502f6001c261847700b650442f2405b8002130c13c817b0fa61792029c001285609e4002817b000e014c26184770bca1f4ca0840538002014ca15800304ca09e4002817b000e016c4f480791956021c17283550e52169c0564079800200140bd89e9000e0054027847f2a062a541a982e505e1016e02c80451e6602ec7ab4053a85600fa022c00100b20f4a003c0012856000c00387b100a6099404c808f0e221c5c68f8045136d014e0008cfc808b332c644908120f618a2003c0050992001ca1580590d665884022805b00a602bc001405b8d66000c05780030d66016c0478e6480b7000c04780011cd616143bb83b4808b000400284c9000e1accb108fb3008a014e0008007000a132412d812b26860844359925d008650ac02980b71552016c0eb8647009e0174377822080b7000404f405380020014264800700fa1acc92e804328563384127805308260884975864700b9011600380012856001426486b3008a09e47d996211f5600047d8858514dd011600085230005009e013894e805b14542868ad4804f0a9c4a5401d80020baa003c001098a50ac0038279000a132435e825b0006007400a803d008211cc6558085229e207c1668f0b06aa009c3ea87c7005a4f5405f402d80021f1c3df87d5059a207c13c8003082e0cfc6838141011e236c954802c804f00041e1824916b62a4c2f18a8e803b0004002807d2856001c13c84c90d7a04ac001847f213200741659069035a0114027802706a6105c172808900f2023402d82ad01421f3ca8e925b1856020428691fe8143000400182ad0142421431a80e101022a7402b8b2907622a0a050c39522e6286a046c001035a0b2c00193d50faa1f1c6838141016101e600081ad059609e40958003089601e49ea87bf0f8e341c13282e9162a1594544407980020b2c13c805b00f207a41ca80e1210901e610393771435016e00081ad059609e40018fa5252a023c1748a930c2a2a22013d50306da1bbc013805b23ba3a24917404580020b2c83481ad000a01f423f9099285609e426486bd04b6000c0428087229e094c1aa80212a06487406680ff00b6081c3e1802d00ae2d3c5448565152d0076000800500fa11fc84c942b000e09e426486bd003a0214043914f04a60d540109503019a03fc03c881f059a4c0c02d401d8002001403e9099000e132435e942b0006013c060835308a20b940448045003a0234062881f059a02fc383863517d2076c05040c5800241fc1e981970851023600093d50df202fc16686df17d10116000804f000a50ac262800700fa4264060835305ca022426486bd08a2011424088d32b660ce4166808d0f8e02fea268268811b0004166881f0672114413c8003072a042c09282ad1ad602fc0e1808d0132164caf18e388183000403e827909921af4095950306da1bbc013801d2b66207c166805b21de067c101405b8002000c0998081055a015c54985191515009e37780c4803b000469f86ff17d1001e000800509921af409580432686009c00e807d00b6540c05b833d0182001c027914706da0fb41fd80c5a95e1f74216808881832aa42688a0b016502de0008243247a078a02dc00106aa0cdc91e914e803b0004013934300860014264825b0256007403e805b00f20b3c04fca2b228e453a02dc05b1956292c91e407d80020d9a02dc36d009e369412e80ff25d9007600080272686010c00284c90d7a096c0958355229e007491e9147079a016c38382cf20fe4e3c3ee826d00c31294a6c8b36804f00049a18043000a132435e942b0e16338481e824f082609f41c4802700a64bac16782af000241fc9a1800509921af474485c90fb901567ab8f55020a3d2a029c001049e00148a74027800240f467084c90d7a0d541c48383071e453c00d92eb004e00042148a0b2922583c09a862d0f0e1bfc3ee4027800213641038c1107fe04d45524005800250ac0018005004e014c26292e9228a13248c68b1d25ca04ac02a827920ce1c2c3d8907d082609f4021934320ca0e240e2820701fe2bd40bc8061182204d48c484a50cd2021c975886b00ba027c7d9406180020e2467282cf00ba1a8c7e740558002001402984c902562c74013806100864d0c02a961d00fa45e49a782cf073a0cec1c0920b25f254a41038aed0371015600080612856000c1b5835900aa023c67e407d80c2010c0299145000a29fc9a184c902562c74974961d066e113c121923d0236547c1078085010e05e40f48aed0cd210146208bec80ab014c013942b00a901860008005163a009c40f800100a6001446d914525d24b9458e80272856000c030960d27aa418c83693e9040a) (ReplayFast.packedGroup 6 0xc2e088bb016a1dbc01284c90cfa01340138265062e3ef46518fbe809b32e41e7900e804f2b945788565161d0096000876f098607e4189900f1f661a5c65c8265160d006e0008007002a4204a0d907b20fe016426284c7287a169c0f68575226e1af200ac0290006006c7328007002a13142d380b5004e00148c688db25d2009480d88430052000c00d89fb00a6019c0264053800209e4119917520fa09f42e9895f071234bc0d680bf02fa551c044811527bd01365678ad3158e14444a481f10ae2294a013c001004a001c00a84c50b4e1af426340258002001c00a84c50b4e02d400284c7203600a4001801b0c460bec32180251cca27ec5678ad315a21e2c73640158002001c01480030036001400a80271ca2395402985c707ca413a013c001000a00a4001801b002a009400388db08e2009c17d85cd1f2239b43508e650097002c261804c804f00a4001801b002a39a2012c001000630942e882651ca9005601480030036019c0008623000e236c00284710052000c00d8015004a093c13c8ce121ca41f413e85d313560e242d185a7098634bc06d8e6c804b005400388db000a11c401480030036002c2d384c3203602d47368693009a1bf426b40158052000c00d8e64800f015c01480030036016c00a801f004e001400385d108e2236c005804b0049016e000801f004e001402b84710052000c834917511b6002c132805a80ab0004014962b025a4d6c0c88428803f00a400f402780ae130c0138001000e00a4001801b00ae00142e888db0ba611c4025802500aa01d47a3868b1ee501d600080550d2e19fc7a44055800201341328f3e809b2b6457085090a0e255455b8b0480970004145906902d638ca013c0290006006c7158005000e1744834907f275e0a2c0ae802720de064477780011e7e3d5c34b8054805b19e479d82e3094648340164027800200140039069047200a48ba93af20fe015c8c6906111b6130c2e885d308e211d4096802700e219e479d82e3008615a42a98d4b2776036c34882a0808716b41df81b5165600b601692130fb64cc4894402d8002489c23083512251009e8c68713016a1f143e08c750efa0e540da80fd19920db2003c001000a015c23880290006012c13c804300b241a483f879913aa236c7a9800b0986001c36f8039059616b4096819707e60fe41ff8531013a484c2ea86d10dee1f6c1ca877d0ce24aec0268086800f000402b800508e200a4001804b04f2010c02c88db1ea6002c2618027000e3d5a013c0590071001e00082790006012c0968f3f000e1a5c570850912a9002e4db86f7156e009c016800b15ad015e01480030036015c01e8e2a80af000401480030036001402b8279046241a471540578002001423c8703098a131c014800300ea174402b804320d21ccc9d7823900f20d946618cd919aa489c663841704ca1c9203cc4c500861ccc04084a51732131c0028075098a11e438185d1008641fc0ae906905164ebc39985cb0cfa188436e84f5032201e2040c4c7000a01d426284790e061744021907f02ba41a414593af0e66172c095867d240e01e602a8eee80eb11e40148003003638ac036c4c5000a1c0c2638637094a150c267805913aa14c400287030c6e1294267868e80af1f342a78d2e808700a4001801b1c5500a60239401091600dc01480688037023c00d40258002093c8ba909720fa135200dc01b004a016c2448001228a3ecc2c28001000a451405a901b18e23ecc03084b10b820a7c38d86930c1e026c3178f791162010c2e988791116182402b851d0a36136c23c806d0b46130c20e8fac80db241c610856f0ada0702030c0011f5d016e0008f3e804b000400d8f3f004a014e00080531f223eba029c041000a406c00080b51f661ddc2c284890e362a8409384a6808300047d8402580023ec400084b10c46009400285c10c1a010496f81db234619f47d2829f0c5e22dc404807502da3c0a020c001096200142e080410b4e132433e8fad000200949bc8fa508ae046c0d485210af63c0c0b786831d72067c47681c0808300043118fb30d7a02d400e8865115a1a0432f94f6803b00047d6401b8002023c7d540158002085a005c50915b9001e000894b15b20df43458560800b000400380052856000c0bd8015008645c49a184c3003a27a43858ce10f62093c209827d071241f4055800b00360df42d185a7026a3ecc06d934d23aa0b0c975914e80370004005942b000e00548b884c3000a05ec0219343003a27a4127907d04fa0e2467088d30082169c7d980db23ba4d34ab891d480170004005942b000e00548b884c3000a05ec0219343003a27a438580030036439c055809500830004a158007002a45c4261800502f6010c9a1801d13d21c2c873824f04fa0e243d88ce100da234c27985ad00821f6c8ee92c11a5610a4a4883be80831e1c39b8060803b4f5481e80b68037002c00a9343000e45c4261942b008600140bd85a30b4e007453f89e9049e000438587b119c2104c83e9621000612f48a7808900364bac0e281ed17ee15d4252827f0c820c4c057400b802a4d0ca15800b0082007a005d42b0006099400a9343000e41fc2a893af000a05ec0208053036a00ec0054053800200549a1804120fe010c002942b032203842cd80b7009e33842144041800e41fc2a88059000a)) (q (ReplayFast.packedGroup 6 0xcc01c818f0aa61554a748061143e009413280f680f71d7458f9621011202c42c58061013e3f3c13280b500f502c63ae8099800a16c2044c025008e037a030c58b099217ba02ac8f5007210cc14488f0809300e4022c89b007f023c2f7403d8072020405f88cf05121f9a018c031221900be377845d23cd00b601a80e88037001407d801b008a015c330802f009200e405887e5095a107a00dc03d01f6001401c801b001a42049d58057119e23d41258c82803703ec002801b21022f9200dc0050092026407d801b00ae1f843f2815b045a4ebc47a401b8092001477688f5078200b43c4801b0256028a016c09905e621442d480631835006e0028bb102ba506c02480991dda23d4078961d06ae0f048c6844b003607a40fb839321ee022200dd61d28363bb447a8bb102ba006c01d9069007a039c01f8231005a11ea00dc0610036015201fc0fd0e5e215c01f83990222251207ec099003623742bd822c809303ec00280391a7623ec0388881007a3bb4a0d9081008a012447a877510b20e6405294e12682209c48088112c3a1b0461780e981d2039a07dc00501f308ac01c40e781ce03aa067d165000a033a06fc24f01b9023604683a30281005e0238085038a568c394806b01d6130c00b80350a0601e419f80de81ef2a4c2898a8681eb030c45340f386aa0d4c0484051808e021a026c05100990096028802480074c2c001406980d2000a075cbaf000501ae035800281d304a400140e784e2000a071c121000500de01b8002806300c40014035806a000a023c0470005037e2018a14801f003c01c40d5a67a1caa064c28d1aa101de3a0807680cb0194064403b807626fa068c6d508dd03068d686a48177072c10040b78016250a058c0590161007600e8038816b0a3c01c40a9801626ba050d48f2a7d0276047803880d3011c034409981aa00e204bc789018101d600589a48027004c0544071801621fa036c00b10890186005884080b7002c41040578016206a02ac00b0f6d012e00586ec8087002c465404180162072009c0510186004c666403f84ca00e6002805a805b01442464029a09e0372013c051016d008e33e80d10145007e3c4806305e603045a94015802a08ac453400b80b608ac00586c7001e2f9200ec291114d002e837801d0d5609cc005401d8006016c83d873080370a74081401180fe033a007c013001d002e02c80bb0019001e2e48737176d001601f8027000a0044005918d20c200a4834809920fe016400381d30006044c00e80b1007201d4096819707fe027400d927105e9007600380290006044c00280110016463483088db20d2026483f803d00b200fc21b81d3275e08e4050802317320f0400f84710036132400e85ad0e261dec3e287c1216e490c59582f52b8e00b40ec80410e1a0ecc52740418c0617b453b402d8bb611aa011c0070052000c089800b002241fc834803f03a641bc63a812d1176027c04b80b50e36267200fc03f00224ebc050800520d208e42e9800b231a418446d8029013241fc02c800703a62e641e084710096006c26485ad003a1f143e090b7147a170a00ec00703a6004426485ad000a002c5cc8471275e01641e085cb0ba6463483088db20fe57dc0388679005a0b8c021401b8022001c0e9800b173241a483f803f09861ab42d988bb013e025c10e400b802241fc0ae90690516016401f800703a600a400180050b82007400f811300c2015c2c381bf00164ebc0508055137e006c1cc9093004620d40f3400b8052000c003803f003a004402c88db003e0184020867f00ae06fc0898005272a41a404c81d313aa01b406f85c908e2002c2618a552b8e0ef200ec01120fe0574834828b007a016401f8007000a170494081970142018400dc01d00821604290874f0c1a038a008c03f0022006a036c03d00da11e200fc00703a6007a01fc007005200fa071c4ad182d0046003802900210006000842881c300042cd40df8002148a06ac00101a90376000914e81b7000410840d9800203e2069c0010d3903460008160819f000407940cd80020a0a065c0010339031e0008d8a8147000405140c580022ea2060c0010e4502fe00080ce8177000417040b780022c0205ac00128cd02c600086de815f000453540ad8002450a055c001208902a60008f00814300047d2409f80023eca04dc001277d02660009174812f00049dd40638002018a04ac0010d7d024600082e4811b000423040818002119a03cc001059101d600082ca80cf0004166405b80021ad2029c00104ed0136000827c804b000413c401b8002393200ac0010981001e0008007002a41a48408eed20f641fc02c8029000600148ba88db003611c4012804d0016169c26181f703f222ec05a876f06260a840888ed0809b00040268025000e005483f815d2102506c776907b0052000c0298fa51f5a0004256874f00ae106c75c405780023c0a029c02904ca000a026c001004a001400d847111b600a400a906922ea0164001804d00160994030404d80020094002801b08e2001c00a90811dda41ec83f80590052000c2d384c303ee07e445d80b50ede0c4c2c182a0804b005402c8fe3002a001c01291410cfa41fc0ae908128363bb47e38fe101223c42013c0011f55009600080070036236c0028029002a41a48ba907f02ba0a2c8408eed00b2) (q (ReplayFast.packedGroup 6 0x26000800900fe1a6c53188c311b9002603780108007001400086310002002401c87890036003442c885d0556000c00f400d801a01c400d88ef019e298c360400d803600e4006805b0126003c02b400d8e8a006c067857f0a42416c363400980161b1c04e80090017016400d40098002011c1458039000e003403f918d25d2021403381c5006e00b487d800923cd001e00080c301ea015c3f28a630fc1000e2d48001800a001c00180270002006a003d081000a000c01c808f0d8d000e01b804721f6001c0188001000a00e4001847f09da002c03180950b4a03048c68085010e02bc0e48669094a152c2a4800901de00bc9d94009897e23ec020800911f9002e003800308fe13b42738001000a002c02390fb01461e246a5801323460214043866b039202cc6a986730d5644a2009c789008e1b0406584b526964f9404140038006001c00080050046002c238806513aa1e6427d8015012a033400987891a9500560008799000e011c8c691a3010a16dc0e480b30041004e3c486c101961dfc3bb8c35181e141c5fe4003800e00040028023006211e423d80690006139c84d9097002a005c0678012802f08c4033401396722d240098b66802b001c07180050016011c0008063012a03048c680b3046a02aa009c50f0d81001e00280128003000402c809d0029000600280070002018c2d280370d52011c005875d286a0dd4065803900b20054355804b0e1e005c0aa88f4802f0004354812b01b64cf2003c04700021aa409580070ece004c0288cab01ba006405683692b8250dca1384f10986568c0354007803a001c676801381862f92003c0010d520204003803901861b0446780bf0bde16c416b87770b0a2dcc9f28bc2800f0204295804700b2000435480510026042400384a5005232ac01d837901e618ec31c824f2b46005c02e80eb1f9e00d419f808c803b011c00cc0010d52038200ac0050d8d004e00c80508003001400083ab030a00e4009801d002a1d0c00083ab030a01fc00e80150072022c01c80010756061400e8015012600e400e802500e61982012d51b00010076009807f00020eac0c2801d2a36009200ec013007200fc000801d089e01fc00994f1034e1d9c39480a700561574acc94270a52149c32581670b9a171c05b402b80fe004c00e94f10002069c3b3844f0e52029c27384ed00564f241ee947f02ce012a015c61b0c3202dc8d18166804b00e444d88f100e6165a00ec02b0002069c009807f00720eac0c28767004a566467f864b0586406c2e08313003a17ba015c01300fe5882012c00100260eac0c2876728220c4c024401d91361ff4336826500ea0322009c07f00021d9c009801d143a4cf446285a5278614a43ef80bb0f0d007601280f900020eac0c288a700ae00ac00e951b00661982012c0f900021d9c3258013242601fc01c83ab030a229c666808f00fa011c6558085255e0352009c07f00020eac0c2876708ae11142288013023e009c06180f5003a015c01580250cc200dc46b803380fe233c01c82d70c22470c423883b0b82098494f4025808e0004068874b0b9e00d490b807d010e021406a84d104ad000607d8000803303cc3944001800a002c02c8001007a466406385c70b9a486c47a807f0032010c01280450b4a406c2f980330db202f2012d19900b200040218025008e00dc87d8479255e01e4327404386b20da40298ef8807b016402186ab0079010e00c804d001623d400085d108e217342e3921b17ca1aac019c07f007216943608033012e10cc02f804f065e010c02a404f97222e2c5d08ba3009e07ec28b807680bf025c2748055a3061c6c2ae8bcc809f2e2c5a68ba4808b011401c404d80b223d403f80390e224f5401e85d1212e406c2d2804580ae233c330868b04c255fa01ec0010c96031c02293428033132405c88f500b201fc000804913ee00f400c864b018e011605092ae803301fc01e84db001617042e885c7003214a4702815d009600e45f286e5286a087c052870e803313b44fb8019255900f64fb855728d61fac29485cd00330d44393805e800300043ae801900b202e40244019899200063ae85450aa600047e7803325be129431e80810c820064abc90c9256e286a019c09f00b20112000c545209e154c3b1875d00664b7c252863d0102190400c871121920d541a98417217a0002019c0330eaa1d742a2904f0efe154c2a787630016016447a80d923e20d1c03c803d0ad6025c1db403d807223d42198055166a2c445008b2f0cb205fc03640338a8a413c2a9875d00664b7c252863d010219040799581003100ce3ae8a990a8a413c2a9854f11ea00f402c91f10066413c04b804d006e032c23f87770c922daa026c09727d200cc01c802504ca034c52f8b0513f24fdc0f989a302ae02a201ec039045600f200cc7630eba2c7cb10807b0032154c2aa858b00c2031402780f3009a08fc06b8088809f01ec027808681130f0c7f3401980f6013c3ae8b1f0ec61d540448091010e03cc04d80188123588404c806080332a6c026823f01da482c1a18019041a024407295ad06ca2b32026c24d0099013e027804725d6451c1c1804c81134b7c00588f50162286c1a1838301e6451c043407b8eba2c7cb10864d0ec601ec96f800b11ea1b041a38089143602c684e920519ad02260d292df11ea) (ReplayFast.packedGroup 1 0x280010c62000c01c808f0019000e001800f019a002c0238085019e06f400381c500960024006400f80021b0a006c00b0d8d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36648 : (runProg 6 (evenMask 217) (s36648,get4 s36648 0) p36648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 50] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h47 h52 h71 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z7807,(R u1 Z3 1)⟩,⟨Z826,Z5091,Z826,Z826⟩,⟨Z1547,Z5820,Z1547,Z1547⟩,⟨(R u52 Z2664 52),Z6903,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u71 Z343 71),Z3691,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5314,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2861,Z7025,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z554 91),Z4583,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5409,Z1228,Z1228⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6464,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z2979 121),Z7319,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨(R u91 Z1421 91),Z5587,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2439 47),Z6761,(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3259,Z7509,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3439,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z910,Z5141,Z910,Z910⟩,⟨(R u91 Z1586 91),Z5851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2748 u85 85),Z6930,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3756,(R u8 (R Z375 u7 7) 8),(R u8 (R Z375 u7 7) 8)⟩,⟨Z1106,Z5336,Z1106,Z1106⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6188,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2877 52),Z7194,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z596,Z4913,Z596,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5443,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z6578 u35 35) u99 99),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7375,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z710,Z5011,Z710,Z710⟩,⟨(R Z1494 u85 85),Z5647,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2475,(R (R Z6784 u35 35) u99 99),Z2475,Z2475⟩,⟨Z3276,Z7556,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3496,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z932,Z5184,Z932,Z932⟩,⟨Z1632,Z5964,Z1632,Z1632⟩,⟨Z2788,(R Z6952 u108 108),Z2788,Z2788⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨Z1138,Z5370,Z1138,Z1138⟩,⟨Z2032,Z6302,Z2032,Z2032⟩,⟨(R Z2910 u116 116),Z7236,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z643 u5 5),Z4937,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1355,Z5474,Z1355,Z1355⟩,⟨Z2355,Z6624,Z2355,Z2355⟩,⟨Z3158,Z7426,Z3158,Z3158⟩⟩,⟨⟨(R u47 Z737 47),Z5035,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1511,Z5736,Z1511,Z1511⟩,⟨Z2541,Z6821,Z2541,Z2541⟩,⟨Z3296,Z7675,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z182,Z3601,Z182,Z182⟩,⟨(R u52 Z1002 52),Z5236,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1653,Z6006,Z1653,Z1653⟩,⟨Z2830,Z6990,Z2830,Z2830⟩⟩,⟨⟨Z504,Z3888,Z504,Z504⟩,⟨(R u71 Z1193 71),Z5393,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2139 u34 34),Z6354,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2942 121),(R Z7277 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z673,Z4957,Z673,Z673⟩,⟨(R u91 Z1387 91),Z5498,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2383 47),Z6719,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨Z3200,Z7465,Z3200,Z3200⟩⟩,⟨⟨(R u8 Z794 8),Z5054,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1530,Z5776,Z1530,Z1530⟩,⟨(R u52 Z2648 52),Z6857,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3315,(R (R (R Z7776 u35 35) u99 99) u108 108),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7820 u108 108),(R u1 Z9 1)⟩,⟨Z830,Z5096,Z830,Z830⟩,⟨Z1551,Z5828,Z1551,Z1551⟩,⟨(R u52 Z2673 52),Z6909,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3708,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5319,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1838 52),(R (R Z6068 u35 35) u99 99),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2865 52),Z7177,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z560,Z4671,Z560,Z560⟩,⟨Z1234,Z5414,Z1234,Z1234⟩,⟨Z2227,Z6484,Z2227,Z2227⟩,⟨Z2998,(R (R Z7344 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z698,Z4995,Z698,Z698⟩,⟨(R u91 Z1425 91),Z5601,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2443 47),Z6765,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3264,(R (R Z7531 u35 35) u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z916,Z5152,Z916,Z916⟩,⟨(R u91 Z1596 91),Z5857,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2771,Z6935,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3795,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1110,Z5345,Z1110,Z1110⟩,⟨(R u37 Z1908 37),Z6204,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2888,Z7200,Z2888,Z2888⟩⟩,⟨⟨Z608,Z4917,Z608,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5456,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6592 u35 35) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7395,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z714,Z5021,Z714,Z714⟩,⟨(R Z1499 u85 85),Z5656,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2482 u108 108) u111 111),Z6790,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3280,(R (R Z7652 u35 35) u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z5190,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z5974,Z1641,Z1641⟩,⟨Z2797,Z6958,Z2797,Z2797⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨(R Z1142 u85 85),Z5376,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z6314 u35 35) u99 99),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2930 121),(R (R (R Z7258 u35 35) u99 99) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z648,Z4942,Z648,Z648⟩,⟨(R u27 Z1363 27),Z5484,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2361,(R Z6644 u108 108),Z2361,Z2361⟩,⟨Z3174,Z7432,Z3174,Z3174⟩⟩,⟨⟨(R u71 Z755 71),Z5039,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1515,Z5743,Z1515,Z1515⟩,⟨Z2574,Z6827,Z2574,Z2574⟩,⟨Z3302,(R (R Z7699 u35 35) u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3614,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1018,Z5264,Z1018,Z1018⟩,⟨Z1657,Z6024,Z1657,Z1657⟩,⟨Z2836,(R (R Z7006 u35 35) u99 99),Z2836,Z2836⟩⟩,⟨⟨Z509,Z4131,Z509,Z509⟩,⟨(R u8 Z1204 8),Z5397,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2150,Z6370,Z2150,Z2150⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨Z677,Z4962,Z677,Z677⟩,⟨(R u91 Z1391 91),Z5504,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2391 47),(R Z6724 u108 108),(R u47 Z2391 47),(R u47 Z2391 47)⟩,⟨Z3205,(R Z7471 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z804,Z5066,Z804,Z804⟩,⟨Z1535,Z5785,Z1535,Z1535⟩,⟨(R u52 Z2652 52),(R Z6863 u108 108),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3325,(R (R Z7784 u35 35) u99 99),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R Z7832 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z872 65),Z5101,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),Z5839,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6916,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u8 Z366 8),Z3743,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u21 Z1098 21),Z5323,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1874 37),(R Z6076 u108 108),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2869,Z7182,Z2869,Z2869⟩⟩,⟨⟨Z580,Z4731,Z580,Z580⟩,⟨Z1242,Z5420,Z1242,Z1242⟩,⟨Z2233,Z6512,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7363 u35 35) u99 99) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z5003,Z702,Z702⟩,⟨(R u91 Z1429 91),Z5621,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,Z6771,Z2447,Z2447⟩,⟨Z3268,(R (R Z7537 u35 35) u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5168,Z922,Z922⟩,⟨Z1620,Z5863,Z1620,Z1620⟩,⟨Z2777,Z6940,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1114,Z5359,Z1114,Z1114⟩,⟨(R u37 Z1915 37),Z6246,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2895,(R (R Z7206 u35 35) u99 99),Z2895,Z2895⟩⟩,⟨⟨(R Z615 u108 108),Z4921,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1329,Z5461,Z1329,Z1329⟩,⟨(R Z2325 u111 111),(R (R Z6600 u35 35) u99 99),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R u121 Z3136 121),Z7400,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z718,Z5026,Z718,Z718⟩,⟨Z1503,Z5700,Z1503,Z1503⟩,⟨(R (R Z2486 u108 108) u111 111),(R (R Z6797 u35 35) u99 99),(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,⟨Z3284,(R (R Z7658 u35 35) u99 99),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨(R u91 Z971 91),Z5197,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,Z5986,Z1645,Z1645⟩,⟨(R Z2804 u102 102),(R Z6975 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z492,Z3864,Z492,Z492⟩,⟨(R Z1146 u85 85),Z5380,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2100 121),(R Z6322 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R (R Z7264 u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,Z4946,Z660,Z660⟩,⟨(R u91 Z1378 91),Z5489,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6702,Z2368,Z2368⟩,⟨Z3186,(R (R Z7453 u35 35) u99 99),Z3186,Z3186⟩⟩,⟨⟨(R Z773 u111 111),Z5043,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1519,Z5749,Z1519,Z1519⟩,⟨(R u98 Z2586 98),Z6837,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3306,(R Z7712 u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3620,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1029,Z5296,Z1029,Z1029⟩,⟨(R u98 Z1752 98),Z6036,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2847,Z7010,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),Z4327,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1211 8),Z5401,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2162,Z6398,Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z7299,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,Z4967,Z681,Z681⟩,⟨(R u27 Z1395 27),Z5508,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2401 47),Z6730,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3209,Z7478,Z3209,Z3209⟩⟩,⟨⟨Z810,Z5077,Z810,Z810⟩,⟨Z1539,Z5792,Z1539,Z1539⟩,⟨(R u52 Z2656 52),Z6871,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3339,(R (R Z7795 u35 35) u99 99),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z5125,Z904,Z904⟩,⟨(R u27 Z1571 27),Z5847,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),(R (R Z6923 u35 35) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z370 8),Z3749,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u21 Z1102 21),Z5329,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),Z6094,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2873,Z7188,Z2873,Z2873⟩⟩,⟨⟨Z589,Z4908,Z589,Z589⟩,⟨(R Z1250 u72 72),Z5432,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2242,(R (R Z6571 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3052,(R (R Z7369 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z706,Z5007,Z706,Z706⟩,⟨(R u21 Z1455 21),Z5635,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2451,Z6777,Z2451,Z2451⟩,⟨Z3272,Z7543,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z5177,Z927,Z927⟩,⟨Z1628,Z5872,Z1628,Z1628⟩,⟨Z2781,Z6947,Z2781,Z2781⟩⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1134,Z5366,Z1134,Z1134⟩,⟨Z2011,Z6262,Z2011,Z2011⟩,⟨Z2905,(R (R Z7229 u35 35) u99 99),Z2905,Z2905⟩⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨Z1345,Z5469,Z1345,Z1345⟩,⟨Z2351,Z6608,Z2351,Z2351⟩,⟨(R u121 Z3143 121),Z7405,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z722,Z5031,Z722,Z722⟩,⟨Z1507,Z5721,Z1507,Z1507⟩,⟨(R u121 Z2525 121),Z6803,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,Z7664,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3589,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z980 91),Z5215,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5998,Z1649,Z1649⟩,⟨Z2815,(R (R Z6983 u35 35) u99 99),Z2815,Z2815⟩⟩,⟨⟨Z498,Z3881,Z498,Z498⟩,⟨(R u71 Z1180 71),Z5386,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2112 u97 97),Z6340,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2938 121),Z7270,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4950,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z5493,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2377 u102 102),Z6714,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3195,(R (R Z7459 u35 35) u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u8 Z785 8),Z5048,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1526,Z5764,Z1526,Z1526⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6853 u35 35) u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3311,(R (R Z7770 u35 35) u99 99),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3668,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1038 u116 116),Z5307,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6046,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2857 u103 103),(R Z7016 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z544 91),Z4455,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1219,Z5405,Z1219,Z1219⟩,⟨(R u47 Z2171 47),(R (R Z6458 u35 35) u99 99),(R u47 Z2171 47),(R u47 Z2171 47)⟩,⟨(R u121 Z2975 121),Z7309,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z685,Z4984,Z685,Z685⟩,⟨(R u27 Z1400 27),Z5568,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,(R (R Z6755 u35 35) u99 99),Z2435,Z2435⟩,⟨Z3233,(R (R Z7503 u35 35) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z819,Z5084,Z819,Z819⟩,⟨Z1543,Z5804,Z1543,Z1543⟩,⟨(R u52 Z2660 52),Z6882,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3353,(R Z7801 u108 108),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7815,(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z5092,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1548,Z5822,Z1548,Z1548⟩,⟨(R u52 Z2665 52),Z6905,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3692,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5315,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u52 Z1835 52),(R (R Z6065 u35 35) u99 99),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2862,Z7026,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z555 91),Z4635,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5411,Z1229,Z1229⟩,⟨(R (R Z2222 u99 99) u111 111),Z6470,(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,⟨(R u121 Z2980 121),(R (R Z7334 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z690,Z4989,Z690,Z690⟩,⟨(R u91 Z1422 91),Z5591,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2440 47),Z6762,(R u47 Z2440 47),(R u47 Z2440 47)⟩,⟨(R Z3260 u111 111),(R (R Z7513 u35 35) u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z911,Z5144,Z911,Z911⟩,⟨(R u91 Z1590 91),Z5852,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,Z6931,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3757,Z406,Z406⟩,⟨Z1107,Z5337,Z1107,Z1107⟩,⟨(R u101 Z1901 101),(R (R Z6198 u35 35) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2878 52),(R Z7195 u108 108),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z602,Z4914,Z602,Z602⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5447,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6580 u35 35) u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),(R Z7382 u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z711,Z5017,Z711,Z711⟩,⟨(R Z1495 u85 85),Z5648,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2476,Z6785,Z2476,Z2476⟩,⟨Z3277,Z7565,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3517,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z933,Z5187,Z933,Z933⟩,⟨Z1635,Z5966,Z1635,Z1635⟩,⟨Z2790,Z6953,Z2790,Z2790⟩⟩,⟨⟨Z482,Z3830,Z482,Z482⟩,⟨Z1139,Z5371,Z1139,Z1139⟩,⟨Z2054,Z6304,Z2054,Z2054⟩,⟨(R Z2911 u116 116),(R (R Z7239 u35 35) u99 99),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z644 u5 5),Z4938,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1356,Z5477,Z1356,Z1356⟩,⟨Z2356,Z6626,Z2356,Z2356⟩,⟨Z3166,(R Z7427 u108 108),Z3166,Z3166⟩⟩,⟨⟨(R Z745 u7 7),Z5036,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1512,Z5737,Z1512,Z1512⟩,⟨(R u52 Z2552 52),(R Z6822 u108 108),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3299,Z7676,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z187,Z3602,Z187,Z187⟩,⟨(R u52 Z1005 52),Z5243,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1654,Z6018,Z1654,Z1654⟩,⟨Z2832,(R (R Z7001 u35 35) u99 99),Z2832,Z2832⟩⟩,⟨⟨Z506,Z3890,Z506,Z506⟩,⟨(R u71 Z1194 71),Z5394,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2140,Z6358,Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z7280,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z674,Z4958,Z674,Z674⟩,⟨(R u91 Z1388 91),Z5499,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2387 47),Z6720,(R u47 Z2387 47),(R u47 Z2387 47)⟩,⟨Z3201,Z7466,Z3201,Z3201⟩⟩,⟨⟨(R u8 Z795 8),Z5055,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1531,Z5779,Z1531,Z1531⟩,⟨(R u52 Z2649 52),Z6860,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3316,(R (R (R Z7779 u35 35) u99 99) u108 108),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3395,(R Z7822 u108 108),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5098,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1552,Z5832,Z1552,Z1552⟩,⟨Z2700,(R Z6910 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3727,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1095,Z5320,Z1095,Z1095⟩,⟨(R u98 Z1857 98),Z6070,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u52 Z2866 52),(R (R Z7179 u35 35) u99 99),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z565,Z4695,Z565,Z565⟩,⟨Z1236,Z5415,Z1236,Z1236⟩,⟨Z2229,(R (R Z6498 u35 35) u99 99),Z2229,Z2229⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7347,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z699,Z4998,Z699,Z699⟩,⟨(R u91 Z1426 91),Z5604,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2444 47),Z6767,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3265,(R (R (R Z7532 u35 35) u99 99) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z918,Z5154,Z918,Z918⟩,⟨(R u91 Z1597 91),Z5858,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2774,(R (R Z6937 u35 35) u99 99),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1111,Z5348,Z1111,Z1111⟩,⟨(R u37 Z1909 37),Z6222,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2889,Z7201,Z2889,Z2889⟩⟩,⟨⟨Z612,Z4918,Z612,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5457,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6594 u35 35) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z7396,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z715,Z5022,Z715,Z715⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨(R (R Z2483 u108 108) u111 111),Z6791,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨Z3281,(R (R (R Z7653 u35 35) u99 99) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),Z5191,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5976,Z1642,Z1642⟩,⟨(R Z2800 u102 102),Z6971,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨(R Z1143 u85 85),Z5377,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6316 u35 35) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z7259 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z654,Z4943,Z654,Z654⟩,⟨(R u27 Z1365 27),Z5485,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2362,(R Z6646 u108 108),Z2362,Z2362⟩,⟨Z3175,(R (R Z7435 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R u71 Z758 71),Z5040,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1516,Z5744,Z1516,Z1516⟩,⟨(R u98 Z2577 98),(R (R Z6830 u35 35) u99 99),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3303,(R (R Z7702 u35 35) u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3615,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1021,Z5266,Z1021,Z1021⟩,⟨Z1658,Z6026,Z1658,Z1658⟩,⟨Z2839,(R (R Z7007 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨Z510,Z4147,Z510,Z510⟩,⟨Z1206,Z5398,Z1206,Z1206⟩,⟨(R u98 Z2152 98),(R Z6374 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2949 57),Z7291,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z678,Z4963,Z678,Z678⟩,⟨(R u91 Z1392 91),Z5505,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2392 47),Z6725,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3206,(R Z7472 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z806,Z5069,Z806,Z806⟩,⟨Z1536,Z5787,Z1536,Z1536⟩,⟨(R u52 Z2653 52),(R Z6866 u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3326,(R (R Z7785 u35 35) u99 99),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,Z7840,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z878 u85 85),Z5115,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5840,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6917,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u8 Z367 8),Z3745,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1099 21),Z5324,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1875 37),Z6080,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2870 52),Z7185,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z583,Z4904,Z583,Z583⟩,⟨Z1245,Z5424,Z1245,Z1245⟩,⟨Z2235,Z6526,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7364 u35 35) u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z703,Z5004,Z703,Z703⟩,⟨(R u91 Z1430 91),Z5628,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,(R Z6772 u108 108),Z2448,Z2448⟩,⟨Z3269,(R (R Z7538 u35 35) u99 99),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5171,Z924,Z924⟩,⟨Z1621,Z5869,Z1621,Z1621⟩,⟨Z2778,Z6943,Z2778,Z2778⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨Z1115,Z5361,Z1115,Z1115⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6248,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2899,Z7207,Z2899,Z2899⟩⟩,⟨⟨(R Z616 u108 108),Z4926,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1330,Z5462,Z1330,Z1330⟩,⟨Z2329,(R Z6602 u108 108),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R (R Z7402 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z719,Z5027,Z719,Z719⟩,⟨Z1504,Z5703,Z1504,Z1504⟩,⟨(R u121 Z2516 121),Z6798,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3285,(R (R Z7659 u35 35) u99 99),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3566,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u91 Z973 91),Z5198,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z5988,Z1646,Z1646⟩,⟨(R Z2805 u102 102),Z6976,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1147,Z5381,Z1147,Z1147⟩,⟨(R u121 Z2102 121),Z6326,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R Z7265 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4947,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5490,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z6704,Z2371,Z2371⟩,⟨Z3188,(R (R (R Z7454 u35 35) u99 99) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z777,Z5044,Z777,Z777⟩,⟨Z1520,Z5750,Z1520,Z1520⟩,⟨(R u98 Z2587 98),(R (R Z6848 u35 35) u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3307,(R Z7716 u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3661,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1032,Z5301,Z1032,Z1032⟩,⟨(R u98 Z1753 98),Z6040,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2853 u103 103),Z7013,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u27 Z522 27),Z4343,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1213 8),Z5402,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u98 Z2163 98),Z6400,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2956 57),(R Z7300 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z682,Z4979,Z682,Z682⟩,⟨(R u27 Z1397 27),Z5535,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2403 47),Z6748,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3210,Z7486,Z3210,Z3210⟩⟩,⟨⟨Z813,Z5078,Z813,Z813⟩,⟨Z1540,Z5793,Z1540,Z1540⟩,⟨(R u52 Z2657 52),Z6872,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3341,(R (R Z7796 u35 35) u99 99),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z5127,Z906,Z906⟩,⟨(R u91 Z1580 91),Z5848,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),Z6924,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z371 8),Z3750,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u21 Z1103 21),Z5333,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1882 37),Z6100,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2874,Z7190,Z2874,Z2874⟩⟩,⟨⟨Z590,Z4909,Z590,Z590⟩,⟨(R Z1251 u72 72),Z5436,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2248,(R (R Z6572 u35 35) u99 99),Z2248,Z2248⟩,⟨(R u52 Z3069 52),(R Z7370 u108 108),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z707,Z5008,Z707,Z707⟩,⟨Z1470,Z5636,Z1470,Z1470⟩,⟨Z2452,Z6778,Z2452,Z2452⟩,⟨Z3273,Z7544,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z5179,Z929,Z929⟩,⟨Z1629,Z5954,Z1629,Z1629⟩,⟨Z2783,Z6948,Z2783,Z2783⟩⟩,⟨⟨Z475,Z3822,Z475,Z475⟩,⟨Z1135,Z5367,Z1135,Z1135⟩,⟨(R u8 Z2020 8),Z6264,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2906 u116 116),Z7230,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z639 u5 5),Z4933,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1347,Z5470,Z1347,Z1347⟩,⟨Z2352,Z6618,Z2352,Z2352⟩,⟨(R u121 Z3144 121),Z7408,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z723,Z5032,Z723,Z723⟩,⟨Z1508,Z5728,Z1508,Z1508⟩,⟨(R u121 Z2529 121),Z6804,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3293,Z7665,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z165,Z3591,Z165,Z165⟩,⟨(R u91 Z982 91),Z5217,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z6000,Z1650,Z1650⟩,⟨Z2817,(R Z6985 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨(R u71 Z1182 71),Z5387,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2117,Z6344,Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z7272 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4951,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),Z5494,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u102 102),Z6715,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3197,(R (R Z7460 u35 35) u99 99),Z3197,Z3197⟩⟩,⟨⟨(R u8 Z786 8),Z5051,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1527,Z5770,Z1527,Z1527⟩,⟨(R Z2642 u116 116),(R (R Z6854 u35 35) u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3312,(R (R Z7773 u35 35) u99 99),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3670,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1039 u116 116),Z5308,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6054,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2858 u103 103),(R Z7019 u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),Z4515,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5406,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z6459 u35 35) u99 99),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z2976 121),(R (R Z7311 u35 35) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,Z4985,Z686,Z686⟩,⟨(R u27 Z1401 27),Z5572,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2436 47),Z6756,(R u47 Z2436 47),(R u47 Z2436 47)⟩,⟨Z3239,Z7504,Z3239,Z3239⟩⟩,⟨⟨Z822,Z5085,Z822,Z822⟩,⟨Z1544,Z5811,Z1544,Z1544⟩,⟨(R u52 Z2661 52),Z6883,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3355,(R Z7802 u108 108),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z7816,(R u1 Z6 1)⟩,⟨(R Z828 u72 72),Z5093,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1549,Z5824,Z1549,Z1549⟩,⟨(R u52 Z2666 52),Z6906,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3694,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5316,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1836,(R (R Z6066 u35 35) u99 99),Z1836,Z1836⟩,⟨Z2863,Z7035,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z557 91),Z4659,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5412,Z1231,Z1231⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7335,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,Z4990,Z691,Z691⟩,⟨(R u91 Z1423 91),Z5594,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2441 47),Z6763,(R u47 Z2441 47),(R u47 Z2441 47)⟩,⟨(R Z3262 u111 111),Z7519,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z913,Z5146,Z913,Z913⟩,⟨(R u91 Z1591 91),Z5853,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,Z6932,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1108,Z5340,Z1108,Z1108⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z6200 u35 35) u99 99),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2879,Z7196,Z2879,Z2879⟩⟩,⟨⟨Z603,Z4915,Z603,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5450,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z6589 u35 35) u99 99),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R Z3101 u108 108),Z7385,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z712,Z5018,Z712,Z712⟩,⟨Z1496,Z5649,Z1496,Z1496⟩,⟨Z2477,(R Z6786 u108 108),Z2477,Z2477⟩,⟨Z3278,(R (R Z7634 u35 35) u99 99),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨Z934,Z5188,Z934,Z934⟩,⟨Z1636,Z5968,Z1636,Z1636⟩,⟨Z2792,Z6956,Z2792,Z2792⟩⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,⟨Z1140,Z5372,Z1140,Z1140⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6306,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2917 57),Z7242,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,Z4940,Z645,Z645⟩,⟨Z1357,Z5478,Z1357,Z1357⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,⟨Z3172,Z7428,Z3172,Z3172⟩⟩,⟨⟨(R u71 Z752 71),Z5037,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1513,Z5739,Z1513,Z1513⟩,⟨(R u52 Z2554 52),Z6823,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3300,(R (R Z7697 u35 35) u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3604,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u52 Z1008 52),Z5247,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1655,Z6020,Z1655,Z1655⟩,⟨Z2833,(R (R (R Z7002 u35 35) u99 99) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z507,Z3891,Z507,Z507⟩,⟨(R Z1196 u85 85),Z5395,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2143 u34 34),(R (R Z6366 u35 35) u99 99),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2944 121),Z7281,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z675,Z4959,Z675,Z675⟩,⟨(R u91 Z1389 91),Z5500,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2388 47),(R (R Z6722 u35 35) u99 99),(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3202,Z7467,Z3202,Z3202⟩⟩,⟨⟨(R u8 Z797 8),Z5056,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1533,Z5780,Z1533,Z1533⟩,⟨(R u52 Z2650 52),Z6861,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3321,(R (R (R Z7780 u35 35) u99 99) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R Z7830 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z5099,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z5833,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z6911,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z364 8),Z3729,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u21 Z1096 21),Z5321,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z6072,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2867,Z7180,Z2867,Z2867⟩⟩,⟨⟨Z576,Z4719,Z576,Z576⟩,⟨Z1238,Z5416,Z1238,Z1238⟩,⟨Z2230,(R (R Z6500 u35 35) u99 99),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7351,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z700,Z5000,Z700,Z700⟩,⟨(R u91 Z1427 91),Z5606,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2445 47),Z6768,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3266,(R (R Z7533 u35 35) u99 99),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,Z5161,Z920,Z920⟩,⟨(R u91 Z1598 91),Z5859,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2775,Z6938,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1112,Z5350,Z1112,Z1112⟩,⟨(R u37 Z1913 37),Z6226,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2893,Z7203,Z2893,Z2893⟩⟩,⟨⟨(R Z613 u108 108),Z4919,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R (R Z6596 u35 35) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z7397,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z716,Z5024,Z716,Z716⟩,⟨Z1501,Z5691,Z1501,Z1501⟩,⟨(R (R Z2484 u108 108) u111 111),Z6792,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3282,(R (R Z7654 u35 35) u99 99),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3525,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z967 91),Z5192,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z5982,Z1643,Z1643⟩,⟨(R Z2802 u102 102),(R (R Z6973 u35 35) u99 99),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,⟨(R Z1144 u85 85),Z5378,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),Z6318,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z7262 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z656,Z4944,Z656,Z656⟩,⟨(R u27 Z1372 27),Z5487,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2365,(R Z6650 u108 108),Z2365,Z2365⟩,⟨Z3177,Z7438,Z3177,Z3177⟩⟩,⟨⟨(R u71 Z761 71),Z5041,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1517,Z5747,Z1517,Z1517⟩,⟨(R u98 Z2584 98),(R Z6832 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3304,(R (R Z7703 u35 35) u99 99),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3616,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1026,Z5288,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6028,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2841,(R (R Z7008 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z511,Z4163,Z511,Z511⟩,⟨(R u8 Z1207 8),Z5399,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u98 Z2160 98),Z6390,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2950 57),Z7293,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2394 47),Z6728,(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3207,(R Z7473 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z807,Z5072,Z807,Z807⟩,⟨Z1537,Z5789,Z1537,Z1537⟩,⟨(R u52 Z2654 52),(R Z6867 u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3327,(R (R Z7786 u35 35) u99 99),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7842,(R u65 Z19 65)⟩,⟨Z883,Z5116,Z883,Z883⟩,⟨(R u27 Z1565 27),Z5843,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6920,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u8 Z368 8),Z3746,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1100 21),Z5325,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1876 37),Z6090,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2871 52),Z7186,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z586,Z4905,Z586,Z586⟩,⟨(R Z1248 u72 72),Z5430,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2236,(R (R Z6569 u35 35) u99 99),Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7367 u35 35) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z704,Z5005,Z704,Z704⟩,⟨Z1446,Z5632,Z1446,Z1446⟩,⟨Z2449,Z6773,Z2449,Z2449⟩,⟨Z3270,(R Z7539 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z5174,Z925,Z925⟩,⟨Z1622,Z5870,Z1622,Z1622⟩,⟨Z2779,Z6944,Z2779,Z2779⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1132,Z5364,Z1132,Z1132⟩,⟨(R u37 Z1961 37),(R (R Z6258 u35 35) u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2900,Z7209,Z2900,Z2900⟩⟩,⟨⟨(R Z617 u108 108),Z4928,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1331,Z5463,Z1331,Z1331⟩,⟨Z2348,(R Z6604 u108 108),Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z7403,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z720,Z5028,Z720,Z720⟩,⟨Z1505,Z5704,Z1505,Z1505⟩,⟨(R u121 Z2519 121),(R Z6799 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3288,(R Z7660 u108 108),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z149,Z3569,Z149,Z149⟩,⟨(R u91 Z977 91),Z5204,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,(R (R Z5994 u35 35) u99 99),Z1647,Z1647⟩,⟨Z2806,Z6979,Z2806,Z2806⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨Z1148,Z5382,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z6328,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z7266,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4948,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z5491,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z6706,Z2374,Z2374⟩,⟨Z3192,(R (R Z7455 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z782 8),Z5045,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1521,Z5751,Z1521,Z1521⟩,⟨(R Z2589 u116 116),(R (R (R Z6849 u35 35) u99 99) u108 108),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3308,Z7721,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3663,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1036,Z5303,Z1036,Z1036⟩,⟨(R u98 Z1754 98),Z6042,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2855 u103 103),Z7014,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u27 Z531 27),Z4351,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1215 8),Z5403,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2166 u108 108),Z6450,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2973 121),Z7301,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z683,Z4980,Z683,Z683⟩,⟨(R u27 Z1398 27),Z5538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2404 47),Z6750,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3211,Z7487,Z3211,Z3211⟩⟩,⟨⟨Z815,Z5082,Z815,Z815⟩,⟨Z1541,Z5798,Z1541,Z1541⟩,⟨(R u52 Z2658 52),Z6873,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3351,(R Z7797 u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5134,Z908,Z908⟩,⟨(R u91 Z1584 91),Z5849,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),(R Z6925 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z372 8),Z3752,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u21 Z1104 21),Z5334,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),Z6174,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2875,Z7191,Z2875,Z2875⟩⟩,⟨⟨Z592,Z4910,Z592,Z592⟩,⟨(R Z1252 u72 72),Z5439,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2249,(R (R (R Z6574 u35 35) u99 99) u108 108),Z2249,Z2249⟩,⟨Z3075,Z7371,Z3075,Z3075⟩⟩,⟨⟨Z708,Z5009,Z708,Z708⟩,⟨Z1476,Z5637,Z1476,Z1476⟩,⟨Z2453,Z6781,Z2453,Z2453⟩,⟨Z3274,Z7545,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3493,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z930,Z5180,Z930,Z930⟩,⟨Z1630,Z5956,Z1630,Z1630⟩,⟨Z2784,(R (R Z6950 u35 35) u99 99),Z2784,Z2784⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1136,Z5368,Z1136,Z1136⟩,⟨(R u8 Z2021 8),Z6292,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R Z2907 u116 116),(R Z7231 u108 108),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z640 u5 5),Z4934,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1350,Z5472,Z1350,Z1350⟩,⟨Z2353,Z6620,Z2353,Z2353⟩,⟨(R u121 Z3149 121),Z7409,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z724,Z5033,Z724,Z724⟩,⟨Z1509,Z5734,Z1509,Z1509⟩,⟨(R u121 Z2532 121),Z6805,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3294,(R Z7667 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨Z985,Z5218,Z985,Z985⟩,⟨Z1651,(R Z6002 u108 108),Z1651,Z1651⟩,⟨Z2824,Z6986,Z2824,Z2824⟩⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,⟨Z1183,Z5390,Z1183,Z1183⟩,⟨Z2129,Z6346,Z2129,Z2129⟩,⟨(R u121 Z2940 121),(R Z7275 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,Z4953,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5495,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),Z6716,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3198,(R Z7461 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z789,Z5052,Z789,Z789⟩,⟨Z1528,Z5774,Z1528,Z1528⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6855 u35 35) u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3313,(R (R Z7774 u35 35) u99 99),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3689,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1040 u116 116),Z5309,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6056,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2859,(R Z7020 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z548 91),Z4563,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5407,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6460 u35 35) u99 99),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z2977 121),Z7312,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z687,Z4986,Z687,Z687⟩,⟨(R u27 Z1402 27),Z5574,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2437 47),(R Z6757 u108 108),(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3246,(R Z7505 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z824 u72 72),Z5089,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1545,Z5813,Z1545,Z1545⟩,⟨(R u52 Z2662 52),Z6901,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3357,Z7805,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7817,(R u1 Z7 1)⟩,⟨(R Z829 u72 72),Z5094,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1550,Z5825,Z1550,Z1550⟩,⟨(R u52 Z2667 52),(R (R Z6908 u35 35) u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3696,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5318,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u52 Z1837 52),(R (R Z6067 u35 35) u99 99),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2864 52),Z7173,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4663,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5413,Z1232,Z1232⟩,⟨Z2226,Z6482,Z2226,Z2226⟩,⟨(R u121 Z2982 121),Z7337,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z695,Z4991,Z695,Z695⟩,⟨(R u91 Z1424 91),Z5596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2442 47),Z6764,(R u47 Z2442 47),(R u47 Z2442 47)⟩,⟨(R Z3263 u111 111),Z7520,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z914,Z5147,Z914,Z914⟩,⟨(R u91 Z1592 91),Z5854,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2766,Z6934,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1109,Z5341,Z1109,Z1109⟩,⟨(R u37 Z1907 37),Z6202,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2887,Z7199,Z2887,Z2887⟩⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5452,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6590 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7387,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z713,Z5020,Z713,Z713⟩,⟨(R Z1498 u85 85),Z5650,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2481,Z6787,Z2481,Z2481⟩,⟨Z3279,Z7640,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z5189,Z935,Z935⟩,⟨Z1640,Z5970,Z1640,Z1640⟩,⟨Z2794,Z6957,Z2794,Z2794⟩⟩,⟨⟨Z485,Z3841,Z485,Z485⟩,⟨Z1141,Z5374,Z1141,Z1141⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6308,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7257 u35 35) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4941,Z647,Z647⟩,⟨Z1358,Z5481,Z1358,Z1358⟩,⟨Z2359,(R Z6642 u108 108),Z2359,Z2359⟩,⟨Z3173,Z7431,Z3173,Z3173⟩⟩,⟨⟨Z753,Z5038,Z753,Z753⟩,⟨Z1514,Z5741,Z1514,Z1514⟩,⟨(R u98 Z2573 98),Z6826,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3301,(R (R (R Z7698 u35 35) u99 99) u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3613,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1016,Z5256,Z1016,Z1016⟩,⟨Z1656,Z6022,Z1656,Z1656⟩,⟨Z2834,(R (R Z7003 u35 35) u99 99),Z2834,Z2834⟩⟩,⟨⟨Z508,Z4063,Z508,Z508⟩,⟨Z1201,Z5396,Z1201,Z1201⟩,⟨(R u98 Z2148 98),(R (R Z6368 u35 35) u99 99),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2945 121),Z7282,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z676,Z4960,Z676,Z676⟩,⟨(R u91 Z1390 91),Z5503,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2389 47),Z6723,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3204,(R Z7468 u108 108),Z3204,Z3204⟩⟩,⟨⟨Z800,Z5065,Z800,Z800⟩,⟨Z1534,Z5783,Z1534,Z1534⟩,⟨(R u52 Z2651 52),Z6862,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3323,(R (R (R Z7781 u35 35) u99 99) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R Z7831 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z5100,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z5834,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6915,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u8 Z365 8),Z3742,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u21 Z1097 21),Z5322,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1873 37),(R Z6074 u108 108),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2868,(R Z7181 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z578,Z4727,Z578,Z578⟩,⟨Z1240,Z5417,Z1240,Z1240⟩,⟨Z2231,(R Z6506 u108 108),Z2231,Z2231⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7362 u35 35) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,Z5001,Z701,Z701⟩,⟨(R u91 Z1428 91),Z5613,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2446,(R (R Z6770 u35 35) u99 99),Z2446,Z2446⟩,⟨Z3267,(R (R Z7536 u35 35) u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,Z5165,Z921,Z921⟩,⟨Z1606,Z5860,Z1606,Z1606⟩,⟨Z2776,(R Z6939 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1113,Z5352,Z1113,Z1113⟩,⟨(R u37 Z1914 37),Z6234,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2894,Z7204,Z2894,Z2894⟩⟩,⟨⟨(R Z614 u108 108),Z4920,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1324,Z5460,Z1324,Z1324⟩,⟨(R u101 Z2322 101),(R (R Z6598 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),Z7399,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,Z5025,Z717,Z717⟩,⟨Z1502,Z5696,Z1502,Z1502⟩,⟨(R Z2485 u111 111),Z6795,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3283,(R (R Z7657 u35 35) u99 99),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3546,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z970 91),Z5196,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,Z5984,Z1644,Z1644⟩,⟨(R Z2803 u102 102),Z6974,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z491,Z3863,Z491,Z491⟩,⟨(R Z1145 u85 85),Z5379,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),Z6320,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R (R Z7263 u35 35) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z657,Z4945,Z657,Z657⟩,⟨(R u27 Z1377 27),Z5488,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6666,Z2367,Z2367⟩,⟨Z3178,Z7442,Z3178,Z3178⟩⟩,⟨⟨(R u71 Z764 71),Z5042,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1518,Z5748,Z1518,Z1518⟩,⟨Z2585,Z6833,Z2585,Z2585⟩,⟨Z3305,(R (R Z7704 u35 35) u99 99),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,⟨Z1027,Z5294,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6034,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2845,(R Z7009 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z512,Z4195,Z512,Z512⟩,⟨(R u8 Z1209 8),Z5400,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u98 Z2161 98),Z6394,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2953 57),(R (R Z7298 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,Z4965,Z680,Z680⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R u47 Z2399 47),Z6729,(R u47 Z2399 47),(R u47 Z2399 47)⟩,⟨Z3208,Z7476,Z3208,Z3208⟩⟩,⟨⟨Z809,Z5073,Z809,Z809⟩,⟨Z1538,Z5790,Z1538,Z1538⟩,⟨(R u52 Z2655 52),(R Z6868 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3337,(R (R Z7794 u35 35) u99 99),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7852,(R u65 Z21 65)⟩,⟨Z898,Z5123,Z898,Z898⟩,⟨(R u27 Z1566 27),Z5845,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),Z6921,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z369 8),Z3747,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1101 21),Z5326,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1879 37),Z6092,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2872 52),Z7187,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z588,Z4906,Z588,Z588⟩,⟨Z1249,Z5431,Z1249,Z1249⟩,⟨Z2239,(R (R Z6570 u35 35) u99 99),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7368 u35 35) u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z705,Z5006,Z705,Z705⟩,⟨Z1447,Z5634,Z1447,Z1447⟩,⟨Z2450,Z6776,Z2450,Z2450⟩,⟨Z3271,Z7540,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3488,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z926,Z5175,Z926,Z926⟩,⟨Z1626,Z5871,Z1626,Z1626⟩,⟨Z2780,Z6945,Z2780,Z2780⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨Z1133,Z5365,Z1133,Z1133⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6260 u35 35) u99 99),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2901,Z7213,Z2901,Z2901⟩⟩,⟨⟨Z618,Z4929,Z618,Z618⟩,⟨Z1344,Z5465,Z1344,Z1344⟩,⟨Z2350,Z6606,Z2350,Z2350⟩,⟨(R u121 Z3142 121),(R Z7404 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z721,Z5029,Z721,Z721⟩,⟨Z1506,Z5705,Z1506,Z1506⟩,⟨(R u121 Z2523 121),Z6800,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3290,Z7661,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3572,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z979 91),Z5214,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,(R (R Z5996 u35 35) u99 99),Z1648,Z1648⟩,⟨Z2811,Z6980,Z2811,Z2811⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u21 Z1152 21),Z5383,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),Z6338,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),Z7269,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4949,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z5492,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2376 u102 102),Z6710,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3194,(R (R Z7458 u35 35) u99 99),Z3194,Z3194⟩⟩,⟨⟨Z783,Z5047,Z783,Z783⟩,⟨Z1524,Z5752,Z1524,Z1524⟩,⟨(R u52 Z2601 52),(R (R Z6850 u35 35) u99 99),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3309,(R (R (R Z7769 u35 35) u99 99) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3666,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1037 u116 116),Z5304,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6044,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2856 u103 103),Z7015,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z541 91),Z4355,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1218 8),Z5404,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2170,(R (R Z6457 u35 35) u99 99),Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7304,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z684,Z4981,Z684,Z684⟩,⟨(R u27 Z1399 27),Z5540,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2406 47),Z6753,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u47 Z3219 47),Z7501,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z816,Z5083,Z816,Z816⟩,⟨Z1542,Z5799,Z1542,Z1542⟩,⟨(R u52 Z2659 52),Z6881,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3352,(R Z7800 u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3437,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5136,Z909,Z909⟩,⟨(R u91 Z1585 91),Z5850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),Z6926,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z373 8),Z3754,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u21 Z1105 21),Z5335,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1885 37),Z6186,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2876 52),(R (R Z7193 u35 35) u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z593,Z4912,Z593,Z593⟩,⟨(R Z1253 u72 72),Z5441,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2276,(R (R (R Z6576 u35 35) u99 99) u108 108),Z2276,Z2276⟩,⟨Z3091,Z7374,Z3091,Z3091⟩⟩,⟨⟨Z709,Z5010,Z709,Z709⟩,⟨Z1483,Z5639,Z1483,Z1483⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,⟨Z3275,(R Z7549 u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,Z5183,Z931,Z931⟩,⟨Z1631,Z5962,Z1631,Z1631⟩,⟨Z2786,Z6951,Z2786,Z2786⟩⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨Z1137,Z5369,Z1137,Z1137⟩,⟨(R u8 Z2030 8),Z6294,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2908 u116 116),Z7232,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z642 u5 5),Z4935,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1354,Z5473,Z1354,Z1354⟩,⟨Z2354,Z6622,Z2354,Z2354⟩,⟨(R u121 Z3150 121),(R (R Z7425 u35 35) u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u47 Z728 47),Z5034,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1510,Z5735,Z1510,Z1510⟩,⟨(R Z2537 u97 97),(R (R Z6820 u35 35) u99 99),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3295,(R Z7670 u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z181,Z3598,Z181,Z181⟩,⟨Z989,Z5221,Z989,Z989⟩,⟨Z1652,(R Z6004 u108 108),Z1652,Z1652⟩,⟨Z2829,Z6989,Z2829,Z2829⟩⟩,⟨⟨Z501,Z3887,Z501,Z501⟩,⟨(R u71 Z1184 71),Z5391,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2130,Z6348,Z2130,Z2130⟩,⟨(R u121 Z2941 121),(R Z7276 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z672,Z4956,Z672,Z672⟩,⟨(R u91 Z1385 91),Z5496,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u102 102),Z6717,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3199,Z7462,Z3199,Z3199⟩⟩,⟨⟨(R u8 Z791 8),Z5053,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1529,Z5775,Z1529,Z1529⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6856 u108 108),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3314,(R (R Z7775 u35 35) u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3690,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1041 u116 116),Z5313,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6058,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2860 52),(R Z7021 u108 108),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z550 91),Z4575,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1223,Z5408,Z1223,Z1223⟩,⟨(R (R Z2220 u99 99) u108 108),Z6462,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2978 121),Z7314,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z688,Z4987,Z688,Z688⟩,⟨(R u27 Z1404 27),Z5583,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2438 47),Z6758,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨(R Z3258 u111 111),Z7506,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z825 u72 72),Z5090,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1546,Z5819,Z1546,Z1546⟩,⟨(R u52 Z2663 52),Z6902,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3372,Z7806,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36648 ok36648)
