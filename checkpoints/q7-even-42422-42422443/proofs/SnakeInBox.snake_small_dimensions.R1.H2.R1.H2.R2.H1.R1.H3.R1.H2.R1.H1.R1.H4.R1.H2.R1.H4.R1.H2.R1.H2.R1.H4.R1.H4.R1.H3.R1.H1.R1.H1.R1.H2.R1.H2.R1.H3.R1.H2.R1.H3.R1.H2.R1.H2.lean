import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s31618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529252472) (lf 57349) (lf 57349)) (node (lf 483375) (lf 1117018065000661092) (lf 483375) (lf 483375)) (node (lf 1531270608053633044) (lf 882803943590625306) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980582645) (lf 882808890990297108) (lf 16980582645) (lf 16980582645))) (node (node (lf 92919001391241) (lf 878297595452440606) (lf 92919001391241) (lf 92919001391241)) (node (lf 466995) (lf 1035951069262037088) (lf 466995) (lf 466995)) (node (lf 14967070875) (lf 15839232051) (lf 14967070875) (lf 14967070875)) (node (lf 1148555360443547838) (lf 108863463653446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2080579607) (lf 1035935128356700206) (lf 2080579607) (lf 2080579607)) (node (lf 1135012671898681500) (lf 9298023796645367906344) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15369543845) (lf 7305604282303086018568) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 129755526955076) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1477224663142137864) (lf 891811141637423112) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1957999) (lf 96768030261262) (lf 1957999) (lf 1957999)) (lf 3506533))) (node (node (node (lf 1335435) (lf 878307490654584856) (lf 1335435) (lf 1335435)) (node (lf 855780697969049742) (lf 1135039060579942512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416725) (lf 12013928612) (lf 16443416725) (lf 16443416725)) (node (lf 2089207) (lf 891794098670321684) (lf 2089207) (lf 2089207))) (node (node (lf 1216014782356905990) (lf 1080950781316562974) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 2023575) (lf 8264852999531353325596) (lf 2023575) (lf 2023575)) (node (lf 1135030265628426396) (lf 1112519962998456388) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70926889525313) (lf 129755526758468) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 84122774184073) (lf 954870335466537012) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 891809492369981448) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 15839232128) (lf 3506487) (lf 3506487))) (node (node (lf 1017911383462019235) (lf 1144024265844047944) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794253) (lf 135800693047310) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 891816089842401294) (lf 140203773452463) (lf 140203773452463)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1143997877564981272) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880040) (lf 1008892088102420508) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101255881) (lf 135805659283566) (lf 15101255881) (lf 15101255881)) (node (lf 16980599019) (lf 103365905432602) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 900827139132686376) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 130849266335795) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178761) (lf 15839035520) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 878307492936286266) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630403) (lf 9371972920119112007752) (lf 1630403) (lf 1630403)) (node (lf 16711983305) (lf 1062957273326321672) (lf 16711983305) (lf 16711983305)) (node (lf 3227975) (lf 999907975236288582) (lf 3227975) (lf 3227975))) (node (node (lf 11745435815) (lf 1144030862913814612) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 1112473780288176148) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 129751902191630) (lf 958563) (lf 958563)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460663054386) (lf 900815592649981998) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1117015867253227720) (lf 130853695766579) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549869) (lf 8781532969282489057306) (lf 16980549869) (lf 16980549869))) (node (node (lf 83418980840616371656237074) (lf 1144006673658003496) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8634112179769926238370) (lf 7231763262812585050120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227925) (lf 129755661074502) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 900827140743299136) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 16577232947) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 129751499931656) (lf 15906726115) (lf 15906726115)) (node (lf 3490133) (lf 1071986468585324638) (lf 3490133) (lf 3490133))) (node (node (lf 97318121824421) (lf 1026943873429831776) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714383) (lf 135799618797588) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 103365100077076) (lf 2056371) (lf 2056371)) (lf 107215269789760)))) (node (node (node (node (lf 548883) (lf 139651064135806) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 135800021450778) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 129754989756436) (lf 16980549861) (lf 16980549861))) (node (node (lf 7379382255801213173892) (lf 878304192522305566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1564857) (lf 1135033559599251558) (lf 1564857) (lf 1564857)) (node (lf 15101239501) (lf 130854501072947) (lf 15101239501) (lf 15101239501)) (node (lf 70927023841377) (lf 130853696209006) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671562903) (lf 1116999921649516590) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 9150422825756193669166) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 8781343808202534502408) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408175) (lf 999907981544636486) (lf 3408175) (lf 3408175))) (node (node (lf 4362330137) (lf 954873085252239432) (lf 4362330137) (lf 4362330137)) (node (lf 1646791) (lf 999897532694511624) (lf 1646791) (lf 1646791)) (node (lf 69826572574823) (lf 999889286759956494) (lf 69826572574823) (lf 69826572574823)) (lf 3424615))) (node (node (node (lf 1597603) (lf 963853892469833752) (lf 1597603) (lf 1597603)) (node (lf 1071961176664227982) (lf 1135043454868357240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 135802840711236) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693423836756623476) (lf 81372451045396) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6420178585566483398790) (lf 1134993976845107230) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639465) (lf 6420223628153316507676) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 999907980940656710) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926620958785) (lf 999907979934023750) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10268876937) (lf 1026919680415924276) (lf 10268876937) (lf 10268876937)) (node (lf 8657575993) (lf 9150593972437638709312) (lf 8657575993) (lf 8657575993)) (node (lf 16175128805) (lf 1071953477465128968) (lf 16175128805) (lf 16175128805)) (node (lf 3440955) (lf 1062958376864497732) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436549) (lf 1008922874092453972) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794255) (lf 1112496869630050318) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 1071960074937548814) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3473785))) (node (node (node (lf 1105927) (lf 756690508633669660) (lf 1105927) (lf 1105927)) (node (lf 1080969475564830864) (lf 864777999537930270) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14430052505) (lf 107764153450564) (lf 14430052505) (lf 14430052505)) (node (lf 17114816731) (lf 129754184499226) (lf 17114816731) (lf 17114816731))) (node (node (lf 10403094675) (lf 1008898684836642856) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 8264979100320919928860) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 12013535312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178765) (lf 122058408591454) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1008913531397734458) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 9298239993616737894484) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081577) (lf 8191246156226359771144) (lf 16712081577) (lf 16712081577)) (node (lf 3162443) (lf 1062971571138445382) (lf 3162443) (lf 3162443))) (node (node (lf 15503515811) (lf 1026938372113596502) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 96766955773972) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 999877191192526862) (lf 811091) (lf 811091)) (lf 107212853870620))) (node (node (node (lf 7305658333200028598407) (lf 1035935127148740636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 1026922979286351930) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867253129368) (lf 12013928576) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1139548161054703804) (lf 1062958374045925402) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99516071190675) (lf 837765197531136046) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399665309) (lf 8412724189696705167388) (lf 103916399665309) (lf 103916399665309)) (node (lf 1603345245797105732) (lf 8781289765007005958152) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162395) (lf 15839133776) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 963877535526600768) (lf 52228882915343) (lf 52228882915343)) (node (lf 98531217821735768159698950) (lf 806229004821676040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764565946594) (lf 846758103335731214) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3473751)) (node (node (lf 11879653543) (lf 1080987068958376032) (lf 11879653543) (lf 11879653543)) (node (lf 1513271053890756686) (lf 129752304607252) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9224480056518695862450) (lf 999889287162609684) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116561319952468)))) (node (node (node (node (lf 1204357) (lf 756688309610414104) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1117019164512288870) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916693) (lf 129754385825818) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 882786896194338836) (lf 16443547829) (lf 16443547829))) (node (node (lf 7379454317793767399556) (lf 954849991749959710) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564851) (lf 1144050654458658936) (lf 1564851) (lf 1564851)) (node (lf 15101173917) (lf 1112497972765573188) (lf 15101173917) (lf 15101173917)) (node (lf 70927023808577) (lf 12617810000) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7895918115861830975622) (lf 1144021519413788718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 61029808136231) (lf 891802895300214792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 122058407919696) (lf 3391797) (lf 3391797))) (node (node (lf 6509797401) (lf 1026930679290298440) (lf 6509797401) (lf 6509797401)) (node (lf 13490495625) (lf 1071955126732570632) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332567834702) (lf 882802293517877262) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1026927927625547800) (lf 1409359877) (lf 1409359877)) (node (lf 106114751783057) (lf 1144052853146370172) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038151) (lf 11006509107) (lf 14967038151) (lf 14967038151)) (node (lf 2040053) (lf 129752305238036) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574514024582) (lf 783718703467708456) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543129) (lf 9297915703657241051164) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 1071965570347876403) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 122056797306960) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1080962875944468532) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 9298239982621621616704) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175128777) (lf 103363220471816) (lf 16175128777) (lf 16175128777)) (node (lf 3547567) (lf 129755526070340) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1035944471856726100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 999897533097164814) (lf 1925315) (lf 1925315)) (node (lf 70926084202577) (lf 1062957273728974862) (lf 70926084202577) (lf 70926084202577)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 864776899690758172) (lf 1543626759) (lf 1543626759)) (node (lf 417827) (lf 1116979578671136798) (lf 417827) (lf 417827)) (node (lf 15101239449) (lf 135802975027270) (lf 15101239449) (lf 15101239449)) (node (lf 2072701) (lf 103364428431386) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 1035920282600914984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 1112519964743286878) (lf 8657838175) (lf 8657838175)) (node (lf 3293453) (lf 891820490170613828) (lf 3293453) (lf 3293453))) (node (node (lf 237589) (lf 1080971125435793466) (lf 237589) (lf 237589)) (node (lf 11953940565910645915652) (lf 9298240000213807661152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664420122792) (lf 999873890375827464) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178833) (lf 129755660681286) (lf 3178833) (lf 3178833))) (node (node (lf 8486285992611741450374) (lf 1080981571400237142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 135802303709204) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 738675011216424980) (lf 2056437) (lf 2056437)) (lf 107213659177000))) (node (node (node (lf 9740205143286557491204) (lf 1116999920441557020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859460773) (lf 900825488254632000) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 135802840907844) (lf 6376087579) (lf 6376087579)) (node (lf 70927023595583) (lf 129752707498010) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 117110136348821) (lf 900827139535339566) (lf 117110136348821) (lf 117110136348821)) (node (lf 139101174472885) (lf 9150666010240467468316) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 846758102933078024) (lf 15369789605) (lf 15369789605)) (node (lf 3211553) (lf 1071978768916922462) (lf 3211553) (lf 3211553))) (node (node (lf 122608365592731) (lf 1026927930309902400) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466154191170060422) (lf 96766150467592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 1062930885449515022) (lf 139104396091621) (lf 139104396091621)) (lf 3162463)) (node (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107603027) (lf 1071938082557026324) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 103365905383444) (lf 8121131093) (lf 8121131093)) (lf 123158389719136)))) (node (node (node (node (lf 1204359) (lf 810731505138958360) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 1144040762276560998) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 1112519960179884058) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 882786899415564308) (lf 1040503) (lf 1040503))) (node (node (lf 17985404932) (lf 1008893187278503966) (lf 17985404932) (lf 17985404932)) (node (lf 1564823) (lf 9150395792063801491480) (lf 1564823) (lf 1564823)) (node (lf 1008926177527169180) (lf 1112511166905303108) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70926889590897) (lf 12617810048) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1677893641) (lf 878307492533633076) (lf 1677893641) (lf 1677893641)) (node (lf 17114341567) (lf 8855301948771138011194) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 1071946880395362312) (lf 16040911075) (lf 16040911075)) (node (lf 3359031) (lf 129757271785566) (lf 3359031) (lf 3359031))) (node (node (lf 1297089473536032792) (lf 1117002668079775816) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 876635) (lf 806225706689396750) (lf 876635) (lf 876635)) (node (lf 140203907735783) (lf 129754184400910) (lf 140203907735783) (lf 140203907735783)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1116976279800709144) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607913) (lf 756690508969213980) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 15839035443) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 90170288898074) (lf 8389615675) (lf 8389615675))) (node (node (lf 96766755192968) (lf 837761898996252712) (lf 96766755192968) (lf 96766755192968)) (node (lf 8120639513) (lf 9150368772665060474908) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 135802974634054) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 129757271588958) (lf 3482023) (lf 3482023))) (node (node (lf 10404369013426501156891) (lf 1135014320561684532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115490054320) (lf 9372081002112122585152) (lf 106115490054320) (lf 106115490054320)) (node (lf 15503794345) (lf 103363220865032) (lf 15503794345) (lf 15503794345)) (node (lf 3260741) (lf 8781650085962545086532) (lf 3260741) (lf 3260741))) (node (node (lf 3154452519) (lf 1117009265149542484) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478226382986) (lf 1071955127135223822) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16175194289) (lf 1062958373240619022) (lf 16175194289) (lf 16175194289)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 954870333855924252) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 837761899331797032) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 122057602613299) (lf 16711950537) (lf 16711950537)) (node (lf 208915800236148) (lf 103364428824602) (lf 208915800236148) (lf 208915800236148))) (node (node (lf 46732801155093) (lf 1116985075893731368) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 8855392004271011168284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 130850474541107) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 1071964475265761348) (lf 3244303) (lf 3244303))) (node (node (lf 12684861589) (lf 1135014320964337722) (lf 12684861589) (lf 12684861589)) (node (lf 8412634141899923931268) (lf 9298276037806919712880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664285675688) (lf 1062971566977695752) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3342673) (lf 122054381387856) (lf 3342673) (lf 3342673))) (node (node (lf 162730472685576) (lf 1135024766928781398) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040714439) (lf 891811142442729492) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 8191048004439824875540) (lf 2023651) (lf 2023651)) (lf 107214464483380))) (node (node (node (lf 84122371432583) (lf 1144021518205829148) (lf 84122371432583) (lf 84122371432583)) (node (lf 9002857885867424759972) (lf 1144024266179592264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056411) (lf 12617932880) (lf 2056411) (lf 2056411)) (node (lf 140204578824383) (lf 1071986464021921818) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7822230218758660702340) (lf 1008913530592428078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1135012671898730676) (lf 9372080982320913285148) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15906676933) (lf 1062930885046861832) (lf 15906676933) (lf 15906676933)) (node (lf 3457321) (lf 130853695914094) (lf 3457321) (lf 3457321))) (node (node (lf 999886538786652302) (lf 1080971125838446656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 103366106611720) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 846761401870663694) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3375461)) (node (node (lf 12416589993) (lf 1035953271707844708) (lf 12416589993) (lf 12416589993)) (node (lf 8043744303020015894674) (lf 98417297801242) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 999895884232376340) (lf 8389566517) (lf 8389566517)) (lf 126456924602470))))) (node (node (node (node (node (lf 155653) (lf 138548129915004) (lf 155653) (lf 155653)) (node (lf 876603) (lf 1135032459752079460) (lf 876603) (lf 876603)) (node (lf 1531287650685304852) (lf 1112496870435356698) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114405) (lf 891816090245054484) (lf 16712114405) (lf 16712114405))) (node (node (lf 110511187435657) (lf 810734803673841694) (lf 110511187435657) (lf 110511187435657)) (node (lf 417831) (lf 1135030261064368224) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 15839232179) (lf 14698569883) (lf 14698569883)) (node (lf 1148553160883421374) (lf 11812503632) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5838675991) (lf 1080959577409585198) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 693629114774667272) (lf 134706081079493) (lf 134706081079493)) (node (lf 3309867) (lf 1071964476071067716) (lf 3309867) (lf 3309867))) (node (node (lf 2080612377) (lf 1144019867797536832) (lf 2080612377) (lf 2080612377)) (node (lf 13490512069) (lf 1112497968739041288) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 103365100027918) (lf 62129856929895) (lf 62129856929895)) (lf 3539301))) (node (node (node (lf 1597579) (lf 900803497686532120) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410598) (lf 1144046256076603504) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 12617809971) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 999880487445594132) (lf 2023655) (lf 2023655))) (node (node (lf 1216014783430647814) (lf 1080971123556745246) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9076653869361316282518) (lf 8855148809891132719132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 107764153057348) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 1071964474460454980) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10268893333) (lf 963869285632622644) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 96766150705160) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 130854501220462) (lf 3522871) (lf 3522871))) (node (node (lf 99517145063587) (lf 1144024269602144328) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925325) (lf 98418103009294) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 103363623125006) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 1080961229026295952) (lf 1116978479159509020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711950551) (lf 12617908275) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 891809493577941018) (lf 16980599003) (lf 16980599003))) (node (node (lf 1812111379) (lf 954855489308098600) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 9150395794262824747036) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 130853897093200) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211529) (lf 107764757430340) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 900827140340645946) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1728707) (lf 9371981927318366765128) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 8781532959386884407304) (lf 16711983273) (lf 16711983273)) (node (lf 3342663) (lf 129755660288070) (lf 3342663) (lf 3342663))) (node (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 5436465223) (lf 90169886007316) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 78073916162062) (lf 958547) (lf 958547)) (lf 83572548526104))) (node (node (node (lf 13355835527) (lf 1026906486276390940) (lf 13355835527) (lf 13355835527)) (node (lf 11363716797751741530132) (lf 1116988374764159022) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008923978503880856) (lf 130853897633902) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139104664527037) (lf 882790197950447642) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980840614172431630340) (lf 1144021519011135528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115557187765) (lf 8855401011470265925660) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 7305550239107557474312) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1071965574777389126) (lf 3277077) (lf 3277077))) (node (node (lf 2080563215) (lf 954868683447631936) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821735768226848834) (lf 806222407751811080) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 5682263785514463297550) (lf 16846266603) (lf 16846266603)) (node (lf 3359063) (lf 129757271294046) (lf 3359063) (lf 3359063))) (node (node (lf 92919941079177) (lf 1035951068926492768) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 999880487445356564) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 882795696850763796) (lf 1859795) (lf 1859795)) (lf 109960827592776)))) (node (node (node (node (lf 9518817198302440767492) (lf 702645114081869848) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228243471) (lf 1080990363735162982) (lf 4228243471) (lf 4228243471)) (node (lf 14295916741) (lf 999883785980239898) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 1071960075340202004) (lf 16980549845) (lf 16980549845))) (node (node (lf 7379454313395251101828) (lf 864777999202385950) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515687) (lf 1117024658647875696) (lf 1515687) (lf 1515687)) (node (lf 16980386005) (lf 12617932928) (lf 16980386005) (lf 16980386005)) (node (lf 70927023841345) (lf 11812503680) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10671546515) (lf 1135002772938129454) (lf 10671546515) (lf 10671546515)) (node (lf 4228341807) (lf 8855301942174068244526) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 96768030212104) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440943) (lf 129755661172806) (lf 3440943) (lf 3440943))) (node (node (lf 6509813785) (lf 963880284506996808) (lf 6509813785) (lf 6509813785)) (node (lf 13490512009) (lf 129754385678344) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 129753379094542) (lf 62129856897071) (lf 62129856897071)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 1008889888743620632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783081) (lf 1135043458626453624) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248573974) (lf 108862657577011) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 1062971567783002132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7600770206283894702214) (lf 1135014319085289502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 1112511167039520838) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926084087873) (lf 129755660976198) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12416393365) (lf 1026927929504596020) (lf 12416393365) (lf 12416393365)) (node (lf 106115691421873) (lf 9298167925027583557696) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711999717) (lf 96766151098376) (lf 16711999717) (lf 16711999717)) (node (lf 3473723) (lf 8781541999571487998020) (lf 3473723) (lf 3473723))) (node (node (lf 810740302977712260) (lf 1008922877850550356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925327) (lf 891811142040076302) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 103363623518222) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3506553))) (node (node (node (lf 1006706695) (lf 878294296783290396) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 900806796556959774) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 135802840809540) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 96767359057946) (lf 17114816699) (lf 17114816699))) (node (node (lf 14161191059) (lf 1008913530189774888) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 16576938064) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 15839232176) (lf 3195149) (lf 3195149))) (node (node (lf 1946378261) (lf 1026927929907249210) (lf 1946378261) (lf 1946378261)) (node (lf 11953940565910847266882) (lf 9372081013107238862932) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16174882985) (lf 1062958372837965832) (lf 16174882985) (lf 16174882985)) (node (lf 3195211) (lf 8781650087062056714310) (lf 3195211) (lf 3195211))) (node (node (lf 11745419399) (lf 1026938375871692886) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 98418103058452) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1071986463216615438) (lf 811059) (lf 811059)) (lf 86871083409438))) (node (node (node (lf 1122313) (lf 1080949681804935196) (lf 1122313) (lf 1122313)) (node (lf 134702859493557) (lf 1080966174814896186) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867118911640) (lf 11812208759) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089087) (lf 8781541976481743814682) (lf 2089087) (lf 2089087))) (node (node (lf 99516339658901) (lf 864786795295408174) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 195720855199812) (lf 5682263782215928414216) (lf 195720855199812) (lf 195720855199812)) (node (lf 3195163) (lf 130853695766608) (lf 3195163) (lf 3195163))) (node (node (lf 87421577519247) (lf 1008911878976176192) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466157489772093634) (lf 90169080700936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057873125) (lf 7231790287708884205582) (lf 132507057873125) (lf 132507057873125)) (lf 3490135)) (node (node (lf 101716705222821) (lf 1117015862219309152) (lf 101716705222821) (lf 101716705222821)) (node (lf 1513271053890756680) (lf 129754385776660) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007157) (lf 129753379143700) (lf 2007157) (lf 2007157)) (lf 117657408987222)))) (node (node (node (node (lf 1335429) (lf 878294296514854936) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 1135033559263707238) (lf 97318524477583) (lf 97318524477583)) (node (lf 1745093) (lf 135805524983834) (lf 1745093) (lf 1745093)) (node (lf 16443416757) (lf 8191237155624174780436) (lf 16443416757) (lf 16443416757))) (node (node (lf 1171595) (lf 954870333990141982) (lf 1171595) (lf 1171595)) (node (lf 1466535) (lf 6641530511643681980440) (lf 1466535) (lf 1466535)) (node (lf 16980385949) (lf 107764152664132) (lf 16980385949) (lf 16980385949)) (node (lf 70927023743073) (lf 122058408493150) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1253401) (lf 837768496066019380) (lf 1253401) (lf 1253401)) (node (lf 12953575611) (lf 9150666020136072118318) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 90169080938504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473717) (lf 15839232080) (lf 3473717) (lf 3473717))) (node (node (lf 6510092313) (lf 1035937878545055816) (lf 6510092313) (lf 6510092313)) (node (lf 13490495625) (lf 1112519958971924488) (lf 13490495625) (lf 13490495625)) (node (lf 110620845065368920025317422) (lf 891809492772634638) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 1035911486507892760) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607919) (lf 1144052856904466556) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 12013830224) (lf 14967038103) (lf 14967038103)) (node (lf 2039993) (lf 1071938083765469204) (lf 2039993) (lf 2039993))) (node (node (lf 97316511015049) (lf 878297596123529256) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120705081) (lf 9371702679952213475356) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424395685918) (lf 1071965574978715718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3318163) (lf 15839035472) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 1080971125033140276) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115624304824) (lf 9372026958916594040896) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175128745) (lf 999902480496836616) (lf 16175128745) (lf 16175128745)) (node (lf 3178821) (lf 1071964470836330564) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 1035944475614822484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1925339) (lf 1112511163281424398) (lf 1925339) (lf 1925339)) (node (lf 202318730371182) (lf 8781532962685419290638) (lf 202318730371182) (lf 202318730371182)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 2617368583) (lf 2617368583)) (node (lf 417811) (lf 1134993977180651550) (lf 417811) (lf 417811)) (node (lf 16711852233) (lf 11811815475) (lf 16711852233) (lf 16711852233)) (node (lf 1711438235534573684) (lf 999902481704796186) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1220629) (lf 1035935127954047016) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 8265042150715703230492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838161) (lf 135804585246814) (lf 8657838161) (lf 8657838161)) (node (lf 3326221) (lf 107763951337540) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 1116994971498381370) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377215173) (lf 9372026976508780085344) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080990369708572840) (lf 129751499538440) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3211601) (lf 1071965571556163654) (lf 3211601) (lf 3211601))) (node (node (lf 1384489) (lf 1117010364661170262) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 882803943187972116) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 846761402273316884) (lf 2007267) (lf 2007267)) (lf 95667176431662))) (node (node (node (lf 9740205152082650513412) (lf 1134992877333479452) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460757) (lf 1144019868133081152) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765696389844703002650) (lf 108864268189747) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 115457138711704186634747966) (lf 1071941381092147226) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6641530511650192507012) (lf 954870335063883822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139101174472861) (lf 9298239962830412316700) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 7231790284410349322248) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277089) (lf 122057602891870) (lf 3277089) (lf 3277089))) (node (node (lf 122606218043535) (lf 1035933476740448320) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489704943750) (lf 98418102960136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823949) (lf 8781316789903305113614) (lf 132507057823949) (lf 132507057823949)) (lf 3211615)) (node (node (lf 12416524453) (lf 1144037459983581280) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 98416223846420) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 882802293920530452) (lf 8121131061) (lf 8121131061)) (lf 125353990381668)))) (node (node (node (node (lf 1335431) (lf 878300893584719896) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1117024658312331376) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295802005) (lf 84670985691162) (lf 14295802005) (lf 14295802005)) (node (lf 974951) (lf 891794095449096212) (lf 974951) (lf 974951))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 2023615) (lf 9371846792941266337816) (lf 2023615) (lf 2023615)) (node (lf 1135030266031145116) (lf 129755526881348) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70926889590881) (lf 891820489365307460) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3825410069) (lf 900818890849321012) (lf 3825410069) (lf 3825410069)) (node (lf 12819325103) (lf 9150449853951027707962) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 90169081331720) (lf 15504007367) (lf 15504007367)) (node (lf 3408183) (lf 1071978769722228830) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1117002671837872200) (lf 1335331) (lf 1335331)) (node (lf 1486246157188972610) (lf 806229005224329230) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192058031) (lf 1071953477867782158) (lf 132507192058031) (lf 132507192058031)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 1116999920173121560) (lf 10000343173) (lf 10000343173)) (node (lf 132503030800529) (lf 783712106733486108) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101255893) (lf 15839158436) (lf 15101255893) (lf 15101255893)) (node (lf 8523833403) (lf 999889287565262874) (lf 8523833403) (lf 8523833403))) (node (node (lf 11812348046) (lf 864783496760524840) (lf 11812348046) (lf 11812348046)) (node (lf 12953526453) (lf 9297942725255005323292) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 122052099571763) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 1071978768111616094) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930962) (lf 1144013270727770164) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 565315) (lf 9371900862525073948744) (lf 565315) (lf 565315)) (node (lf 16712081637) (lf 7305793433487435923464) (lf 16712081637) (lf 16712081637)) (node (lf 3342661) (lf 1071986466840494148) (lf 3342661) (lf 3342661))) (node (node (lf 6912548903) (lf 1117009268907638868) (lf 6912548903) (lf 6912548903)) (node (lf 1679557) (lf 98415821193230) (lf 1679557) (lf 1679557)) (node (lf 16175177905) (lf 8781541969884674048014) (lf 16175177905) (lf 16175177905)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 963856091493089308) (lf 11208302727) (lf 11208302727)) (node (lf 1466515) (lf 900812294115098664) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 122057804611678) (lf 15101141145) (lf 15101141145)) (node (lf 16980599021) (lf 882790194729222170) (lf 16980599021) (lf 16980599021))) (node (node (lf 46732801187861) (lf 1116999921246863400) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 9150539909450900865052) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 130850474614894) (lf 15369789603) (lf 15369789603)) (node (lf 3260687) (lf 107763951730756) (lf 3260687) (lf 3260687))) (node (node (lf 103364630364308) (lf 1144016569262653498) (lf 103364630364308) (lf 103364630364308)) (node (lf 8412670170696942895236) (lf 9372063014101892137072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 8781650052977196253192) (lf 1925227) (lf 1925227)) (node (lf 3375445) (lf 130857722298448) (lf 3375445) (lf 3375445))) (node (node (lf 1333096278779019272) (lf 1144031962425442390) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13893165199) (lf 1112497969544347668) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 1062934184387100692) (lf 2023603) (lf 2023603)) (lf 102264246198330))) (node (node (node (lf 92919001325703) (lf 756691608145297438) (lf 92919001325703) (lf 92919001325703)) (node (lf 9002857885867424759956) (lf 1008923973939626070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794203) (lf 16577429584) (lf 1794203) (lf 1794203)) (node (lf 140203773386943) (lf 129752707891226) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7822230220957683957892) (lf 1026916381881040942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298023808194401697948) (lf 9371846796239801221150) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676901) (lf 738675010411118600) (lf 15906676901) (lf 15906676901)) (node (lf 3506473) (lf 891820490975920196) (lf 3506473) (lf 3506473))) (node (node (lf 999903581552459926) (lf 1116998270033264704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 135802303610888) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135039063399416012) (lf 7231817309306648477710) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391845)) (node (node (lf 11879653513) (lf 1080989264223535204) (lf 11879653513) (lf 11879653513)) (node (lf 1744981) (lf 96767358427162) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 129754184450068) (lf 7852564565) (lf 7852564565)) (lf 131951060148336))))) (node (node (node (node (node (lf 155655) (lf 138551552508028) (lf 155655) (lf 155655)) (node (lf 3959808035) (lf 1135032463510175844) (lf 3959808035) (lf 3959808035)) (node (lf 12544308434414017740820) (lf 891811142845382682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114389) (lf 103364025778196) (lf 16712114389) (lf 16712114389))) (node (node (lf 110512261177481) (lf 878300893987373086) (lf 110512261177481) (lf 110512261177481)) (node (lf 93696104730989123072213014) (lf 1144037460319125600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 15839232119) (lf 16846119067) (lf 16846119067)) (node (lf 70927023841401) (lf 122057603186782) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 5838725143) (lf 1080971124630487086) (lf 5838725143) (lf 5838725143)) (node (lf 4362592315) (lf 9150666016837537234984) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 8191047997842755108872) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326251) (lf 107764757037124) (lf 3326251) (lf 3326251))) (node (node (lf 4362330141) (lf 1144021520621748288) (lf 4362330141) (lf 4362330141)) (node (lf 13490512069) (lf 98415418146824) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 882795696448110606) (lf 69826572574827) (lf 69826572574827)) (lf 3359079))) (node (node (node (lf 1335443) (lf 900827138058944536) (lf 1335443) (lf 1335443)) (node (lf 1071953480082833550) (lf 1144046255204073539) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104422856248672326) (lf 12617932964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023639) (lf 129752304844820) (lf 2023639) (lf 2023639))) (node (node (lf 1216014783430770703) (lf 1116979578335592478) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 135802840416324) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089889) (lf 107763146424388) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10268893321) (lf 1008905281906409524) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 9298113881832055013440) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 999895883427069960) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 891820483728162884) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436579) (lf 963886877818667092) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679499) (lf 103363622887438) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 999902480899489806) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 711654512359882780) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880016) (lf 1134992877669023772) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101255833) (lf 12617932976) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 96767358664730) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812127763) (lf 954870334661230632) (lf 1812127763) (lf 1812127763)) (node (lf 12953526425) (lf 9371756723147742019612) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 130849870561360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227913) (lf 108864269058118) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 954870335869190202) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1859779) (lf 9372026963314640552008) (lf 1859779) (lf 1859779)) (node (lf 15369576617) (lf 882780302345797640) (lf 15369576617) (lf 15369576617)) (node (lf 3375433) (lf 1071965570347958342) (lf 3375433) (lf 3375433))) (node (node (lf 15503532199) (lf 1008923973604081750) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 98417297752084) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 1062971567380348942) (lf 958515) (lf 958515)) (lf 107212585435160))) (node (node (node (lf 13355901063) (lf 1026927927893983260) (lf 13355901063) (lf 13355901063)) (node (lf 11363716797751741530132) (lf 837768496401563700) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867253227672) (lf 135805659381870) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549821) (lf 891797393983979546) (lf 16980549821) (lf 16980549821))) (node (node (lf 83418980840616371454885892) (lf 810743599766863918) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187741) (lf 9298122869240100470812) (lf 106115557187741) (lf 106115557187741)) (node (lf 1603345245797105732) (lf 639585919246123016) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3375385) (lf 108863463358534) (lf 3375385) (lf 3375385))) (node (node (lf 6375596055) (lf 954870336271843392) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 666607515064238088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 738671712278839310) (lf 16040943843) (lf 16040943843)) (node (lf 3408215) (lf 1071978765695696990) (lf 3408215) (lf 3408215))) (node (node (lf 11342766245) (lf 1035951072684589152) (lf 11342766245) (lf 11342766245)) (node (lf 1513262256791076936) (lf 999897533499818004) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 891802896105521172) (lf 1859763) (lf 1859763)) (lf 109964250185800)))) (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 1080990367493259366) (lf 7449468943) (lf 7449468943)) (node (lf 14295916693) (lf 999897533902471194) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 103364026171412) (lf 16980549813) (lf 16980549813))) (node (node (lf 7379454317793297612932) (lf 878307491057238046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 1144046256412147824) (lf 1515671) (lf 1515671)) (node (lf 15101239453) (lf 16577429632) (lf 15101239453) (lf 15101239453)) (node (lf 70927023808625) (lf 107764757332036) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 4228341791) (lf 9150449847353957941294) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 103365099978760) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 1071965575582695494) (lf 3457327) (lf 3457327))) (node (node (lf 6510092319) (lf 1008916277022687304) (lf 6510092319) (lf 6510092319)) (node (lf 13490512009) (lf 135805524836360) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 90169483984910) (lf 69826572574767) (lf 69826572574767)) (lf 3539303))) (node (node (node (lf 1089541) (lf 1008913529116033048) (lf 1089541) (lf 1089541)) (node (lf 97318524493969) (lf 1144050654123114616) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967038163) (lf 108863664980038) (lf 14967038163) (lf 14967038163)) (node (lf 1693419988264583224) (lf 8781650059574266019860) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7600842263877932630150) (lf 1144001176099864606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 8264898035527627112476) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 129755661099078) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162371) (lf 1071965573972082758) (lf 3162371) (lf 3162371))) (node (node (lf 12416393353) (lf 1035926879670681652) (lf 12416393353) (lf 12416393353)) (node (lf 106115557171377) (lf 9371954901322555981888) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 882808890184990728) (lf 15504023721) (lf 15504023721)) (node (lf 3522875) (lf 891820486949388356) (lf 3522875) (lf 3522875))) (node (node (lf 1026919682362613922) (lf 1026937272601968724) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695883) (lf 1112497969141694478) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 7305793436785970806798) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539321))) (node (node (node (lf 2617319431) (lf 810733704162213916) (lf 2617319431) (lf 2617319431)) (node (lf 434227) (lf 963857191340261406) (lf 434227) (lf 434227)) (node (lf 15101239497) (lf 108863462883379) (lf 15101239497) (lf 15101239497)) (node (lf 16846250171) (lf 882808891392950298) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403111059) (lf 1026913083346157608) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 129757271711838) (lf 70925010329681) (lf 70925010329681)) (node (lf 3244301) (lf 130854501613678) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 1035930178205564986) (lf 237595) (lf 237595)) (node (lf 11953868501719538221060) (lf 9150621006130030886998) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711753897) (lf 8781541966586139164680) (lf 16711753897) (lf 16711753897)) (node (lf 3260747) (lf 999907977518104646) (lf 3260747) (lf 3260747))) (node (node (lf 15503581351) (lf 1035945571368353878) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 103364025540628) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 129751902584846) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 107212988088350))) (node (node (node (lf 40134926082057) (lf 1080971123422527516) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716973625493) (lf 1116994971833925690) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 16577331328) (lf 1794139) (lf 1794139)) (node (lf 70927023726687) (lf 891797397205205018) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99516071190661) (lf 878307492130979886) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021021) (lf 9371954881531346681884) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676963) (lf 738671711876186120) (lf 15906676963) (lf 15906676963)) (node (lf 3277083) (lf 11812208720) (lf 3277083) (lf 3277083))) (node (node (lf 105014032031887) (lf 1008913531800387648) (lf 105014032031887) (lf 105014032031887)) (node (lf 7896134315035445444742) (lf 98417297653768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 7305577264003856629774) (lf 139104396091627) (lf 139104396091627)) (lf 3539287)) (node (node (lf 97318121808009) (lf 1117015865977405536) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728595) (lf 129752305164308) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1071946881200668692) (lf 8389599349) (lf 8389599349)) (lf 117660831580246)))) (node (node (node (node (lf 1597573) (lf 783709907374686232) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 1135033563021803622) (lf 131403519221927) (lf 131403519221927)) (node (lf 2007253) (lf 1071941381091909658) (lf 2007253) (lf 2007253)) (node (lf 9298276040562678857908) (lf 1062957274131628052) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 963857191004717086) (lf 1269899) (lf 1269899)) (node (lf 1466519) (lf 9150287705672744402968) (lf 1466519) (lf 1466519)) (node (lf 16980287645) (lf 135802840023108) (lf 16980287645) (lf 16980287645)) (node (lf 70927023743041) (lf 15839232164) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1677910037) (lf 878304193998700596) (lf 1677910037) (lf 1677910037)) (node (lf 12953575599) (lf 9298239972726016966702) (lf 12953575599) (lf 12953575599)) (node (lf 13208400238163494748198) (lf 999889286357303304) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506485) (lf 130854501072976) (lf 3506485) (lf 3506485))) (node (node (lf 1297089471254331416) (lf 1080973871060746312) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1646729) (lf 74775381041160) (lf 1646729) (lf 1646729)) (node (lf 110621361578709332567638062) (lf 96766553358350) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3441009))) (node (node (node (lf 172037) (lf 1080947482781679640) (lf 172037) (lf 172037)) (node (lf 132503030849681) (lf 702645114417414168) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430036119) (lf 16577232976) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 103365100126234) (lf 2056315) (lf 2056315))) (node (node (lf 96766755192968) (lf 810740301231980584) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825541145) (lf 8264925057125391384604) (lf 3825541145) (lf 3825541145)) (node (lf 105785658223678075989245982) (lf 1112519963132674118) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326211) (lf 130852890460240) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845128286226) (lf 1116999922052169780) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115624304816) (lf 9298276011418640646208) (lf 106115624304816) (lf 106115624304816)) (node (lf 16711999689) (lf 129754989658120) (lf 16711999689) (lf 16711999689)) (node (lf 3195205) (lf 107760730112068) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682362613892) (lf 1080980468130512980) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794187) (lf 129754385727502) (lf 1794187) (lf 1794187)) (node (lf 16175194349) (lf 882783600880680974) (lf 16175194349) (lf 16175194349)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 900805696709787676) (lf 4764852231) (lf 4764852231)) (node (lf 1482931) (lf 1144001176435408926) (lf 1482931) (lf 1482931)) (node (lf 14295834777) (lf 12013928528) (lf 14295834777) (lf 14295834777)) (node (lf 208915800236154) (lf 129754989805594) (lf 208915800236154) (lf 208915800236154))) (node (node (lf 29139004497941) (lf 1080956278874701864) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 9371846795140289593372) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 130857722298419) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 999906881227702340) (lf 3162383) (lf 3162383))) (node (node (lf 10537361557) (lf 1116999922454822970) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172896167502018) (lf 9298276029010826690656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117019166727536808) (lf 1071931485487497224) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3244369) (lf 129757271015504) (lf 3244369) (lf 3244369))) (node (node (lf 1333096278779019272) (lf 1117010368419266646) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7449731087) (lf 1112496870032703508) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251)) (lf 107214061830190))) (node (node (node (lf 9740205152083657170950) (lf 1135014318951071772) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134702322458773) (lf 1008916277358231624) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827035) (lf 108864269082694) (lf 1827035) (lf 1827035)) (node (lf 115457101795695841518534718) (lf 84670985928730) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7822122132367603810436) (lf 963865987097739310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139100905971869) (lf 9372026939125384740892) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681061) (lf 7305577260705321746440) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375401) (lf 130857722839150) (lf 3375401) (lf 3375401))) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 1646665) (lf 135801498304520) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 738675010813771790) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163)) (node (node (lf 11342749833) (lf 1144037463741677664) (lf 11342749833) (lf 11342749833)) (node (lf 14430150867) (lf 135799619190804) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 891809493175287828) (lf 8389566565) (lf 8389566565)) (lf 125357412974692)))) (node (node (node (node (lf 1597575) (lf 837753102903230488) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1117024662070427760) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 98416626499610) (lf 16443416773) (lf 16443416773)) (node (lf 974935) (lf 1062958373643272212) (lf 974935) (lf 974935))) (node (node (lf 25840603750407) (lf 1026927928028200990) (lf 25840603750407) (lf 25840603750407)) (node (lf 1368215) (lf 9298275989428408090648) (lf 1368215) (lf 1368215)) (node (lf 1135030266031079580) (lf 135805525327940) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70926889590849) (lf 107763146031172) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3825410057) (lf 900827139937992756) (lf 3825410057) (lf 3825410057)) (node (lf 12819325087) (lf 9298023806540972556346) (lf 12819325087) (lf 12819325087)) (node (lf 15504007335) (lf 103365905285128) (lf 15504007335) (lf 15504007335)) (node (lf 3424567) (lf 122058408198238) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1135017066589290568) (lf 11208532131) (lf 11208532131)) (node (lf 1695949) (lf 90169483354126) (lf 1695949) (lf 1695949)) (node (lf 140203907735727) (lf 96766553751566) (lf 140203907735727) (lf 140203907735727)) (lf 3539315))) (node (node (node (lf 11074084997) (lf 1134990678310223896) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607889) (lf 837755302262030364) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711868629) (lf 15839035511) (lf 16711868629) (lf 16711868629)) (node (lf 8255266875) (lf 129753379192858) (lf 8255266875) (lf 8255266875))) (node (node (lf 96766755192968) (lf 878307491728326696) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416622761) (lf 9371729701549977747484) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 135804584968272) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 122056797585502) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 1144021519816441908) (lf 120407194820755) (lf 120407194820755)) (node (lf 581699) (lf 9371909869724328706120) (lf 581699) (lf 581699)) (node (lf 16175112393) (lf 882780299124572168) (lf 16175112393) (lf 16175112393)) (node (lf 3162439) (lf 129755526463556) (lf 3162439) (lf 3162439))) (node (node (lf 6912598055) (lf 1135023663659057236) (lf 6912598055) (lf 6912598055)) (node (lf 15906480325) (lf 693635709898276884) (lf 15906480325) (lf 15906480325)) (node (lf 132507124990128) (lf 891790800135438350) (lf 132507124990128) (lf 132507124990128)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 954855489643642920) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 15839158448) (lf 16711950489) (lf 16711950489)) (node (lf 139105067180221) (lf 8191237158922709663770) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83417800140907063963435012) (lf 1134999474403246120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 9298113862040845713436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 135805658988654) (lf 15772475619) (lf 15772475619)) (node (lf 3293455) (lf 108863462965318) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 9372081028500401651824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 999873892657643528) (lf 909419) (lf 909419)) (node (lf 3391829) (lf 15838740560) (lf 3391829) (lf 3391829))) (node (node (lf 1333096278779019272) (lf 1144031966183538774) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16040845519) (lf 81369229582356) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 8781343814799604269076) (lf 2056419) (lf 2056419)) (lf 107214867136570))) (node (node (node (lf 84122371432581) (lf 878294296917508126) (lf 84122371432581) (lf 84122371432581)) (node (lf 9002839869819446395028) (lf 1135024763506229334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 122058408616030) (lf 14967070931) (lf 14967070931)) (node (lf 1148555360443678942) (lf 12617908388) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7822230220957885309060) (lf 1026927929101942830) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1135012671898730652) (lf 9372026940224896368670) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 792718205939564552) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 107764756643908) (lf 3522857) (lf 3522857))) (node (node (lf 999903581552459918) (lf 1116999922857476160) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120437257) (lf 882803942382665736) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598604) (lf 693632413309550606) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424613)) (node (node (lf 12416524425) (lf 1080989267981631588) (lf 12416524425) (lf 12416524425)) (node (lf 64327135043605) (lf 98418103107610) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 1071953478270435348) (lf 7852564533) (lf 7852564533)) (lf 131954482741360))))) (node (node (node (node (node (lf 286727) (lf 139647641542782) (lf 286727) (lf 286727)) (node (lf 1342130966965370914) (lf 1144039659006836836) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1531287650685190164) (lf 84667764465690) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114357) (lf 999902481302142996) (lf 16712114357) (lf 16712114357))) (node (node (lf 6198790635083801870468) (lf 837756401438113822) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515699) (lf 1117019161089736806) (lf 1515699) (lf 1515699)) (node (lf 16980386011) (lf 16577822908) (lf 16980386011) (lf 16980386011)) (node (lf 70927023841393) (lf 15839133860) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10268893331) (lf 1116988374428614702) (lf 10268893331) (lf 10268893331)) (node (lf 4362592303) (lf 9298239969427482083368) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 1062934183581794312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359023) (lf 108864268271686) (lf 3359023) (lf 3359023))) (node (node (lf 6509813789) (lf 954873081494143048) (lf 6509813789) (lf 6509813789)) (node (lf 110514274869385) (lf 135798813491208) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929839) (lf 90169483591694) (lf 62129856929839) (lf 62129856929839)) (lf 3408231))) (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410574) (lf 1144046259834699888) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104422856248672278) (lf 107764153352260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 1071938082557263892) (lf 2039929) (lf 2039929))) (node (node (lf 96217938927759) (lf 1116999920575774750) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543157) (lf 9371657643955939688476) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 135802974240838) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089857) (lf 108862657658950) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 101715094446217) (lf 1008913530995081268) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 129754184351752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 8191246189211708604484) (lf 3391803) (lf 3391803))) (node (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695939) (lf 882803942785318926) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 129754989707278) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251))) (node (node (node (lf 882795696851320965) (lf 878288799225069596) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8855301943827497287824) (lf 837756401773658142) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868617) (lf 16577429680) (lf 16711868617) (lf 16711868617)) (node (lf 17114816747) (lf 999895884635029530) (lf 17114816747) (lf 17114816747))) (node (node (lf 5570256915) (lf 963862688562855976) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 7822257242551085383708) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 135805658841168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326217) (lf 12617908304) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1008908580441292858) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9372081006510169096264) (lf 1613893) (lf 1613893)) (node (lf 16712081609) (lf 891787498379329544) (lf 16712081609) (lf 16712081609)) (node (lf 3490121) (lf 108860241739846) (lf 3490121) (lf 3490121))) (node (node (lf 11745419427) (lf 1008923977362178134) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 135800693096468) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 8781650056275731136526) (lf 1007715) (lf 1007715)) (lf 85771571781660))) (node (node (node (lf 13356032135) (lf 1035913685531148316) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 1008908580776837178) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117010369560772760) (lf 11812208691) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980484285) (lf 8191246166121964421146) (lf 16980484285) (lf 16980484285))) (node (node (lf 83418980840616371656237060) (lf 878300895061114926) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 139101174472891) (lf 9371909845535072895004) (lf 139101174472891) (lf 139101174472891)) (node (lf 195720855199842) (lf 1062927586511929352) (lf 195720855199842) (lf 195720855199842)) (node (lf 3490073) (lf 122057602613328) (lf 3490073) (lf 3490073))) (node (node (lf 6375596047) (lf 963875882702389312) (lf 6375596047) (lf 6375596047)) (node (lf 98531217785703672605851654) (lf 806225706286743560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 792714907807285262) (lf 16846282987) (lf 16846282987)) (node (lf 3424599) (lf 130857722445934) (lf 3424599) (lf 3424599))) (node (node (lf 97318121824393) (lf 1080987065200279648) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513271052884099144) (lf 1112511163684077588) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1728691) (lf 90169886244884) (lf 1728691) (lf 1728691)) (lf 116557897359444)))) (node (node (node (node (lf 1138821) (lf 711652313336627224) (lf 1138821) (lf 1138821)) (node (lf 61027123585039) (lf 1117019160754192486) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916741) (lf 1112511164086730778) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 7305793440084505690132) (lf 16443547861) (lf 16443547861))) (node (node (lf 7379454317793767399558) (lf 900806796221415454) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2023609) (lf 1135043455203901560) (lf 2023609) (lf 2023609)) (node (lf 16980385997) (lf 891820490371940420) (lf 16980385997) (lf 16980385997)) (node (lf 70927023808609) (lf 108864268959814) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 14429708439) (lf 1144009972192886830) (lf 14429708439) (lf 14429708439)) (node (lf 8523341883) (lf 9298023799943902789678) (lf 8523341883) (lf 8523341883)) (node (lf 61029808365639) (lf 882795696045457416) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375413) (lf 108864268664902) (lf 3375413) (lf 3375413))) (node (node (lf 4362313753) (lf 1008916280780783688) (lf 4362313753) (lf 4362313753)) (node (lf 1646789) (lf 1071931485487259656) (lf 1646789) (lf 1646789)) (node (lf 69826438291503) (lf 103365905334286) (lf 69826438291503) (lf 69826438291503)) (lf 3285391))) (node (node (node (lf 73733) (lf 1026904287253135384) (lf 73733) (lf 73733)) (node (lf 132503030849705) (lf 1144050657881211000) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134471) (lf 135802974928966) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756623416) (lf 1071986463619268628) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7600842271574581174410) (lf 1144021518340046878) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362543145) (lf 8855193845887406506012) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 135805525344326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 108862658052166) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 1035935128759353396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 869299194305118384) (lf 9150666030031676768320) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712081639) (lf 891816089439748104) (lf 16712081639) (lf 16712081639)) (node (lf 3350935) (lf 999906875724660804) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 1026937276360065108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794243) (lf 98415820800014) (lf 1794243) (lf 1794243)) (node (lf 1974385) (lf 882783597659455502) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 878300893853155356) (lf 4764803079) (lf 4764803079)) (node (lf 483379) (lf 1008893187614048286) (lf 483379) (lf 483379)) (node (lf 16711950549) (lf 108863665078342) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 891816090647707674) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14161240211) (lf 1026927928699289640) (lf 14161240211) (lf 14161240211)) (node (lf 9150449853405299277976) (lf 9297996768450533867548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 1071978764487606323) (lf 6510338129) (lf 6510338129)) (node (lf 3260685) (lf 12617908352) (lf 3260685) (lf 3260685))) (node (node (lf 1946378261) (lf 1080966174479351866) (lf 1946378261) (lf 1946378261)) (node (lf 11953940559313576148996) (lf 9150666047623862812768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664420122824) (lf 891787501600555016) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342667) (lf 1071986466974711878) (lf 3342667) (lf 3342667))) (node (node (lf 15503515783) (lf 1080981567642140758) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 103366106710036) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 1071934785230585870) (lf 2023669) (lf 2023669)) (lf 92368641548328))) (node (node (node (lf 9740061028098481635332) (lf 1116978478823964700) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915996881045) (lf 1135009370343440442) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087635) (lf 107764757454916) (lf 6376087635) (lf 6376087635)) (node (lf 70927023726655) (lf 999883785980477466) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 117110136316053) (lf 900815592314437678) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557138589) (lf 9298194926834138529820) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789637) (lf 792714907404632072) (lf 15369789637) (lf 15369789637)) (node (lf 3178785) (lf 129757271687262) (lf 3178785) (lf 3178785))) (node (node (lf 122606218076303) (lf 1026926277485690944) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486430125394151096454) (lf 135800692998152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639781) (lf 666610815545278478) (lf 139104127639781) (lf 139104127639781)) (lf 3359067)) (node (node (lf 11879653541) (lf 1135030260728823904) (lf 11879653541) (lf 11879653541)) (node (lf 5839167571) (lf 135805524934676) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 90169886638100) (lf 8121131109) (lf 8121131109)) (lf 123154967126112)))) (node (node (node (node (lf 1138823) (lf 878297595049787416) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 1144040758518464614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1745045) (lf 1071955127940530202) (lf 1745045) (lf 1745045)) (node (lf 991351) (lf 8781532965983954173972) (lf 991351) (lf 991351))) (node (node (lf 237573) (lf 963877533244899358) (lf 237573) (lf 237573)) (node (lf 1564839) (lf 9371648634557661675544) (lf 1564839) (lf 1564839)) (node (lf 1135030266031145164) (lf 999906881429028932) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70927023611969) (lf 130854501515374) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1677910025) (lf 864790093830291508) (lf 1677910025) (lf 1677910025)) (node (lf 12953575583) (lf 9371846808334429126708) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012120989734) (lf 129753379045384) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522869) (lf 12617515088) (lf 3522869) (lf 3522869))) (node (node (lf 1297089473536049180) (lf 1080973874818842696) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 745551) (lf 98415418540040) (lf 745551) (lf 745551)) (node (lf 110621361578709332299202606) (lf 999895883829723150) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3457393))) (node (node (node (lf 565253) (lf 1080971123154092056) (lf 565253) (lf 565253)) (node (lf 106114751733905) (lf 711654512695427100) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631495) (lf 122057804513374) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 882795697253416986) (lf 8523849851) (lf 8523849851))) (node (node (lf 9731948680) (lf 878300894658461736) (lf 9731948680) (lf 9731948680)) (node (lf 8120639529) (lf 8486285986010308657180) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 108863664685126) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 11006902352) (lf 3416479) (lf 3416479))) (node (node (lf 10404368998033204142098) (lf 1135006071473012788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115624272048) (lf 9372062987713613070400) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711999657) (lf 1071960074534895624) (lf 16711999657) (lf 16711999657)) (node (lf 3227973) (lf 1062971571004227652) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 1925259) (lf 135805524885518) (lf 1925259) (lf 1925259)) (node (lf 132507192107185) (lf 891790796914212878) (lf 132507192107185) (lf 132507192107185)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 954848892238331932) (lf 9597689991) (lf 9597689991)) (node (lf 1532083) (lf 783718703803252776) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 16577331280) (lf 16711852185) (lf 16711852185)) (node (lf 208915598884980) (lf 1071960075742855194) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 46731190542357) (lf 1080971124227833896) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 8265096193911231774748) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 130857722372206) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 129755526856772) (lf 3211535) (lf 3211535))) (node (node (lf 12684861595) (lf 1135009370007896122) (lf 12684861595) (lf 12684861595)) (node (lf 7822338331541218279556) (lf 9372063005305799114848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664419893416) (lf 74775381278728) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3293521) (lf 1071978764487606352) (lf 3293521) (lf 3293521))) (node (node (lf 162731479343142) (lf 1135024763170685014) (lf 162731479343142) (lf 162731479343142)) (node (lf 14966972615) (lf 891794094777851924) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 693635711844433940) (lf 2007219) (lf 2007219)) (lf 98965711314996))) (node (node (node (lf 9740205152083657170948) (lf 1144000076588236828) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6936804533563976614036) (lf 1135017066924834888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794259) (lf 135802975125574) (lf 1794259) (lf 1794259)) (node (lf 140204578824415) (lf 1062971568185655322) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7822230220957885309074) (lf 1008901983371526190) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864795044787683484) (lf 9298275991627431346204) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16443613413) (lf 666607517010395144) (lf 16443613413) (lf 16443613413)) (node (lf 3408169) (lf 15839133824) (lf 3408169) (lf 3408169))) (node (node (lf 855771350710796430) (lf 1080969473014235200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453701) (lf 103363220234248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399416036) (lf 792718206342217742) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795)) (node (node (lf 101716705222793) (lf 1035953267949748324) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295916691) (lf 90170288660506) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 96766956011540) (lf 8389566549) (lf 8389566549)) (lf 126453502009446)))) (node (node (node (node (lf 1204363) (lf 864774700667502616) (lf 1204363) (lf 1204363)) (node (lf 131404458745999) (lf 1135039056821846128) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295802005) (lf 11812503603) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 8781541973183208931348) (lf 2040055) (lf 2040055))) (node (node (lf 1215997190170861574) (lf 1035914785042776094) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023591) (lf 7895918118056491204636) (lf 2023591) (lf 2023591)) (node (lf 1135026967093543068) (lf 1071964470836232243) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70926889525345) (lf 999906880422395972) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10330428896601853558792) (lf 954862086377865268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325179) (lf 9371846811632964010042) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 882802293115224072) (lf 16040911047) (lf 16040911047)) (node (lf 3473719) (lf 130857722937454) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 1135017070347386952) (lf 15235063971) (lf 15235063971)) (node (lf 1679555) (lf 98417297702926) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 882808890587643918) (lf 140203773485287) (lf 140203773485287)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1135014318682636312) (lf 13221568645) (lf 13221568645)) (node (lf 864788446912512144) (lf 954848892573876252) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150809) (lf 130852890460211) (lf 14430150809) (lf 14430150809)) (node (lf 17114833147) (lf 1071946881603321882) (lf 17114833147) (lf 17114833147))) (node (node (lf 11812348040) (lf 900812293779554344) (lf 11812348040) (lf 11812348040)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 15839158352) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3383707) (lf 130857722740846) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 864793392365174842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 9371954905720602493000) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 8191237149027105013768) (lf 16175112361) (lf 16175112361)) (node (lf 3211591) (lf 1071964472044535876) (lf 3211591) (lf 3211591))) (node (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 1941709) (lf 806229005626982420) (lf 1941709) (lf 1941709)) (node (lf 1007733) (lf 999877188910710798) (lf 1007733) (lf 1007733)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 1008892087766876188) (lf 10134610055) (lf 10134610055)) (node (lf 1387139475112869908) (lf 1026913083681701928) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711753881) (lf 16577822896) (lf 16711753881) (lf 16711753881)) (node (lf 16980598973) (lf 1062957274534281242) (lf 16980598973) (lf 16980598973))) (node (node (lf 83418980732527781374738436) (lf 1135014319756378152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450842) (lf 9371900838335818137628) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 846754804398145544) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 999907980739330118) (lf 3326223) (lf 3326223))) (node (node (lf 2080595983) (lf 900825487919087680) (lf 2080595983) (lf 2080595983)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1071986462813962248) (lf 16040960235) (lf 16040960235)) (node (lf 3473749) (lf 130850474541136) (lf 3473749) (lf 3473749))) (node (node (lf 162731479343112) (lf 1026943869671735392) (lf 162731479343112) (lf 162731479343112)) (node (lf 14966972559) (lf 98416223453204) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 96768030310420) (lf 2056403) (lf 2056403)) (lf 105562781081664))) (node (node (node (lf 92919001325701) (lf 783713205909569566) (lf 92919001325701) (lf 92919001325701)) (node (lf 9002857884217955877012) (lf 1144031962760986710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 135804585738334) (lf 16846151899) (lf 16846151899)) (node (lf 1148555360443678910) (lf 107763952025668) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237015) (lf 1035923581135798318) (lf 1237015) (lf 1237015)) (node (lf 1135011022429913244) (lf 9150449844055423057960) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547813) (lf 846761401468010504) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 999906882033008708) (lf 3195179) (lf 3195179))) (node (node (lf 999903581552427150) (lf 1135012668542779456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1477224663142154248) (lf 891787497708085256) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1135039063399366860) (lf 1062934183984447502) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3457381)) (node (node (lf 6789194545579406164104) (lf 1117018061242564708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1531287650685304900) (lf 103364428193818) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852433461) (lf 96766956404756) (lf 7852433461) (lf 7852433461)) (lf 136349106659448))))))
set_option maxRecDepth 524288 in
private def p31618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1c088d1119a22fc3f9844b08ae231c6d688c28fe722fc00b800f011a1bec3a38f3106f23d0a3a3c37d06f63ca237dcfdd0df60ddc3a34381802e0eb41138d3f1416151c297836f074a003c011853b06b21fcc1c0808d1fba1bec3a3837701263f7a3a3c09319c608346a646fb812633841068d4287031fcc0dc8017075a151c297836f074a003c011853b06b218c41da801f0896115c22e83f91f723efc7f082af03ba1bd437b86fb0d7e1adc35d87630f0a1d743a38381139a27dc4d689c913be186c1f78361099a10924e6cfe3136227342fd834907de0ffa7f1c61b09ae14541b084d313893f86049897312de259c6d689629f7f005c1d6836f074a003c0118359047a022c7df4fb980460edc010852f0a7613842a3861f1f711fce0dc8017075a151c297836f00460edc010853b09c20e9400783590c62187c1da801f1fc23f8c225845708ba0fe43f98fb9931a3f9c4af823d1f713f9e3518697133a268431f867f1fcb0a442f447f380d6024c7db87eb0fce1fdc3f98dad86c20d24795820d1b593f8e1d2800f00460d640108823105e20cc7ea84d70c3608f40d7881f055e075c37a86bf0f0a14541bd83791d393f86035809300da3f7e05b87e29f67095413c4a0b9416024c7d9427d84aa09f2505c8d50372005c0078a0b1fbe11747f04fdf9fc6115c7ef8fc79f8e0ed41d28095092e12640ad82f304813f8e00b800f1fc302347efcfb70ff53f760498d55041a33927dbc093016d282e22c853508be114c22389e7141620d44da89cf0c360ad41f7810303ba1bd435f876309a2109a69fcd3f1f6d3f6e00b800f072a3eec0454fd9887e12627ebc7e31fab01b43e14fd3876a3f461d2849c9f9f132c24e438186fe0e047e6836113ee0d244d84fcd93920d244d24fcb876a0e9424f4fc985de12727e3c017001e3f0e094808c9ef7192c7bd4fc18402254a69fcd3f0a5e3f2269fcd3f0126005c0078fc11f8e0eb41d28023002e003c04387ff0fee14ec2a383590fe60dbc3f18d2106c21fac21e87e70692347a7e0c3ad074a008c00b800f1f761ffc29d85470896115c1ac836f1f8134fe1d683a50126008c00b800f00d602e43ff87cf0a7614bc2a383590fe61fdc1b787e300da1f0c22584570fd61f9c1b083491da1089e04982270b0234fc7db859b0b3a3f0c03580b90f9e3f2c3ff87c30a8e01b43f14fcb812601ac05c87f7100e0ed41d683a50046005c0078fcb06de1ffc29d844b08ae11741ac84bf0fc61fcc3f587e70fde12941b083491e4d3f2e049806b0172151c3ff4fc39f863f267dd87fe9f8f02e47e2c39501193f0e0498017001e14ec2a38fc3011a02e43e787f30fee186c04980b903763da43c286bf0dea076c15a87c29f87005c1d6836f074a003c01183590896115c7dd8fc181161f8c7dfc7f30fee1fac3f3834906c234ea7ddc09301753ede0498017001e3eec7db8fbd8176022a7dbc0931f6d3eee04983951f6f02e43fd4d3f844e024c2dc8a1b1a7e3ece03580b70ff534fe2dc88d50b0234fc4ca85350a82117c50589fb106a186c0dd82b51ed207743c287bd0de934fe2dc88d50b0234fc2958a0b0c3606ec3fd823112ee0abc0ee86f50d7e1e1428b8361139e110c22589e7032620d269fc3750c6216e400b800f0aa6168428c8a231a7e0234045845d0462279c7d7c69712ed34fe5118d3f13ce1a5c7d74d3f93f60e941ba800f00460d6430f83b7076a007c2278443136a0fe41a48b7d0bd234fc32885751a8134fe50f8d2d0cba3502113c3b5075a0e940498023002e003c1128fb706ea089c31181cd04520c5419183211f76235450d8977144622842958fb306b227ec4f3845d089e110c0468835136a273c264806d069212ac69f4fbb846a14bc3ff4fb7812608947db82350ffe3ee62a387e29f6f024c1128a1b132a187c22c89e71f663ebe4bb82310ff5089e0498225044e3ebc46a8a1b141606ec30f861b0ff608c44bb82af1f66279c22e844f088620d44da89cf00da040c1b083ef03ba10a437a8fb58f7a1d8a7d9c6a30d2e287c51183231f6318fc33f4faf846a14ec3ff422786ea154c2aa823504661fdc0078021035e0dd400b808b0f9e06ec30d83a506ea003c01183590fe61f7c15781d70dea089c26b86bf0fd61e141b08514844f10f422587e70f860d240368d0e844b089414b82269f5b06740e846e38f1e1b8a7d5c47b028109de12a82768673095c32282de866b0ce414483349f532cb45a986a716ad3e9e5978b590d162d6a7d2c3190d013e8e218836c8e6f1e7c39b442b8c3a10aa385c211050a1c2c3d3871c86df0d041b74fa1945a27ac34b897a8e1b1e643864f9f84b6042c7be41078212041c26083b500553e7604980ac8e0718242f446b38d661c0a7cdc55f07711bfe3d886fe9f3312041dc4f9783f6022a7cac2c5066d3e4e3da879a8e7b1ebc39e4f91850a1c3c7c7c7bd0e313e360f6808a9f1704640ca4f8980aa028a7c3c1f501153e16192863f1efd3e0e36486d58f5e1b52374c7af0dd13e061f784269eff188425d86809efb188c0e282a29ef70c7c17042dd863e192c16e4f798bf63dc27bbc3e101613dd631085a11ee707342934f7189ae139a7b7c2a71edb09341304f6b83f207a41514b4d8c3618745a64b09860a0c1c5844f6989ae144a314c6170c512a6615382b11531) (ReplayFast.packedGroup 6 0x1aa47f6891705ce244a7f8cfed1249244e352868f1fda244c498893b0c420c6433f859d040223927f7c3b5074a12747f48ff105de3fba7f8c8c90d3623727f7cfed124a1a6c49b4fed856e185c12685f304c318b41308feb91b21e8a7f4cfe913de1a744b54fe98d361aa44bf4fe7864a05da7efc01f001e3f5e20b80fa82fb0c5c0bb417982f20a640be49078c42241a7eac3ef0d761d842014fc7832a1b2c3d886f083030c940c04fc5847a02ea7e0c319066d338e1da83a5012a056c17a849685b30c4c16c4181812a024c087818094530aec309825505e2105c13d4a0b8ed227363cc878a92b73ed437248d98f6a1c423f1c64b0d01089e35f8719050907663de87848223089c08888d903b2256c3f187ce8f2f1e643cb495b8c3e117422588c90d561a7c45d88dd120f0c6431f8fdd0d011f8e049890683b3024c4708693119211747e080b70f9d044611385af0222076451686930d2a1a1c4f5897b14521ffc1da83ad074a024c011801f002e003c05b80bb072a3f042ab8559058a1144222835707f20db450541d9812607643fb87e3139a1a544ad896a939b024c4f9895b88ba241e7e080b68fef1aac34989828fc71f7c34a880683b3076422e845f08ae1f8c3f9c8070d261fba3f1c5af1f763edc1188fc683b3024c7e080b703b1168647b8201128d0856487820112b507663e188070d261a1c3f78803089e11643f1806d09261f9c3e1801f001e1f1c07a89cc8223089c1da83a50126338c18c81d9120e3f0410a811101721ffc3f7863308a61a7c198880305e61262088c215120e3f040ec8ce3044e044404987f282233f0418c85af076e0ed404980230042007c31986310a6a1504229844709c20fe405b82430c420ed41d68095012604442608177052a0a742f48677045108564838fc103b2338c1138fc5042a16823f5c20111ed168604980b70fdd08567e080930d3e085431f83e3816e200a10ac69f0c663f0418c86210b5e0edc1d680930d0219fc2d085a7042a0f8c3f18231017108561db83ad0b5e169c00b80231f463f547eb8231042a0a8c2198fdf0fc601b46a387f706c21faa7ebc0930042003c19880b90f86200c3f182f100da06ac6894fd581260a4c5c2822104623f5a2d0c621063219fc3198fc10b4216bc0498337016e090a7e2cfc10c4216bc4f58469107211ac2ab855913321a7c30783f509b20f8c0368a29170a18fc2f44fc1802e003c7e2490783b2338c18c82270b5e005c00782c51fd23f9c092808b066e0ccc1188fc11faa27ac34f89069f8318841db83ad0d021a0c2f08fe30b4d241e4838a2905ce3f027f4c3190c42117c22489eb1fba1a7c340863f14513f9e6718fb703b20c6431082270ffe112c7ee86810c7e1fbc34f8802938b27144f1836113193f761da83ad012a024c0118021002e003c260810702ed07666718319044e16bc1d680930046005c7ee845b058a117422884450aae15641b689d3137213647ba890703721fcc30e8621012a024c035812502ee229408281d90dea1afc3b18f8109461a0434185e11fc714841514fe18c2209f27eec017001e3f1467182270b5e13547ee4fdf812602dc3e14fdd812602dc18c87ff0c66110c19b811104853f6e31083230d021a0c2f0821505453dee22e87fe9a7f0ddc5c04ceb81aa3782671c621044e33ac1918f7b19c2338c31f86811a7e3f561da83ad012a024c00b800f072a0234092844b02ee130269fc093016e34fc0498fbf816e1f7a7bdcceb1ef63efc319845d08861354088c3230c421a042f081109f7f0c8c310822712f61a84514863f1f7313543404f7b812602ec7dc4ceb844e16bc67582471ef63ee63ff83ad074a008c00b800f08ba113c2218fdb08b20d5c1b687e31faa348c69083771a3d3dee3ef8d3f8d561fba675c2270b5e024c12080ba99c7338c355869f12fd338e4b586a113dd33864bd86ab13d5283e7e089069417182426c8623076e0eb4010800f046216a42938293052e17a4199865d05e227ee0d5850a82230254049801f002e0c8c341817d042a044415149cd81ae23be04a814d19d51bee1b08e1e87030d8428b42279a7e089c1db83ad0df60e042dc8a1b0b4e16a431985350a56148447748fb8d761b9a477c9fb074a003c0118359132a23541db8021002e090c1208579035e0c644778835011a282a477c61f0126115c4da80b70692049461382a28df7241c45889030b7614ec297854711fe1f4c11e86fb055e23aa37dc8fb09ae22c40dd861b11de003c0108017035e075c37a86bf0f0a14541b088f5089602345058814870334fc049838114361bec4cc83950fe702dc3ff4181897a060237dc8d9075a005c00783750fe60d1c4e6852906de283c67086fb011a022c30d81b9012a08f44bd82af03ba1bd435f878519c6274c1b085170b1e28b410089531b5b095c7bd4ce392f6189422289eb1f421a8c514863f0cfa12f40c688a499c3024c1be83791b6e08347a249cd8fe60dd42dd88d90042005c007855513fe188c1a489b90ffe08f40d789cd011a20e4505c06d1a2d27364bd83b5075a10fc22889eb1f421a8c514863f0cfa19fc19284c08fe70dd42dd83a50046003c3f989c988260d5a466c2570c42192c2f447f38fe6083479d47f3812636c21c0cd3f044e0eb41d280930046005c0078a0b0b7614ec297854706b2)) (q (ReplayFast.packedGroup 6 0x7c09480fb05e20b641998319062e13243f388bf118e22e4470887b026612ac72e8e6706f234123f3c01f001e05f422880fb058a0bc4199831502521b942228111012602dc3f382b70c2e17c431687a30f521adc35c875d0df2100c0eb83ef037223d2426c3ef108b18b441ec4030f46202e3da875c8dcb1b940a888488dcb05f4222845b08a2044430b82b70302054442b885510b617c431687a10d7e1d8c1f786170dca0d844338623101621140828f81094612ac43b863f0cfa3e942cc88510d4e21aa405c095012605e408484bb02ee21dc18b869110a11b9604a80930852109408284a302f221120c0c17d08a23f2a0bec111002e003c44c818102fa202c372883d0d221a144bf88dd109a21cc443844d011a2674036815111dd221e7e5884d812a024c010800f0dce1354246893702f226f40d580d9115237440af8d64907b202c4708a310d3a17b44c1884d107a05442468876909b270442680d901ae24ec3738876909b02540498021001e3f2c37384d502f206ac4568d6502ce37a2373c09505de056a372c111030205f44058899003e003c06986e511c228c434e86990bda260c51186e7107a03d41779009066920f615c8617089a10ec4d089db00da040c31688fb023d1b9e00f800f0dcd1b96088818102fa202c44c801f001e1a343488685143e25fc37286e781e6123407c46e5803e003c37280f505de338c19a46e591ba034c15c8617089a10ec4ce89d700da040c08f86e50dce1afc35d87630f5618b42e185ef0852280c1b085291425202e41e8685108105f644c8111003e003c405849302fa221c42680f2910f22c4803417d82fa01ac44c8493012a024c44384d5016e05e40c187ca910f01ac04980b70f8d213651480f482fb044415c880b1132007c0078887092605f406980f301ea047c17882bb08760ccc18b901282fb226440581110572221c2498095012622c4426811f01fe0404474817d108923a604a8093002e003c47784d5011a05e42209012909b2264249809501262134468c4d502f12136468884d01b2122c42b48d181aa060c441488782220ae430b86e70d761eac44385f10c59221e40581811132044444389c10d1a26d42498093003e005c00780f510ae22c448f80d511de3f1404348b184aa0bc415d860d04f5221e2458898903b1a34403481593421a344ca480b83022264088809501261354249817910161a4442081891159202e04a809302f2214440f81831115060644c880b030120467f9893e901f222c35388a090171c6480f84931022207c407818510152046408888b031e2112408c1890306214238cc63f0c4213547d243e38f7a1e820c0c6211132044430b8fbf0632407426a901f1f4a1a0c2ef858107c6400c2cc81810bda221c408880f102a20cc40e82b703720c2c127862d0f421afc38c8785050a145c07f810506be10e441448878c2e22c443d887f113e221c4a781b90616093c35f89570f0a03fc809851706be10e2458c617020222c445c88e9129a253c0dc83110d7e255c3c285cb0a2522c608082b90c2e093c1868957116223440de901692af0ae430b894f0d7e1c6414281bb037223fa4a7c2b90f17185c80a41818c2e237441e81812052255c4548a13056e093c18682850e321c7c35f86b90f421e2c80543e38222024c4a7902d07c6200c08888d51132024c00b800f204202dc0dc808d1ffa11342f89022a05b1a643fd8201204140ae815869d0d3225da815ca1f0d4e25fa7dfc8991f7e20f4815897e87c701ac1f1502b8312407c4545029812606dc0dd81b91426242c114c599064608a27dfc1110d3a17b445d9029012601ac7df5029856e185c31687a90d721be40ef4ffd856e185c7fe502790061a743ef50258f321be246ac8dd0d322352811c9bd0d3226d2810c09320423f144815021812608c419b828b0441407e04a8093097605e280ec0952037095c32582e0a03324dc34c8930a02f0a1438c86bf202b1e8431650138206040444a490392061a644854181820604044eb8181115140464c186a913e51e963d387a4a01f0c9421684c093df403c4f9868513dd403e34d868f1461400e04982332005253e4ab8699129d403642f868f10ed402e31685c10a25338e11e88029227279c34689f29133044431383b5074a007c007891309321194671815901f2226419a82bb06660c6480589f30d1a279c11e87eea0171a943478a23201308f44034899a00a4024802882b12d627cc0c081891131338e0888627122611941d283b5092e126404a815b19c60bcc8028ff120131aa440f89830302062c44548fb91f61eaa13fc25504fd401e4088fed1031244e0888409082e105448950058d1e1a444b54ff19fe22322801c59d04490b6604a825705b1400631f86689fff02546f0814f1c693ff60ee862d1ff31be43cc87a899d7095415d827a9227244c04a83a5076a056c24e8021001e33ac12a827f04f606bc15d8ff90d4a1a3c354898312ee18fc7fac5710cd133ae04a815b0042003c0d58ff5124a20ac675885e9feb008400781ab1fe93fee7f6893a9feb134c74849139fde125432f8913102223240c888489227244c17882eb1fea3fe6415896b031e217a7fac2550042003c352868f0d52260c49f89770c4217a47fa8ff784fa13c40d74ff58c420a2433f859d1fe7080447549139fe2) (ReplayFast.packedGroup 6 0xed41d282d88f0b197c2f445c18b82008c1db8021022214fc29984e10dcf1b9c05cc63f0cfe02e47f246e7822214fc2dc85b50042003c0d98e868b83008c1db8021022214fc29984e10a9202d41da83a504aa0bc417a82650c7e17a416cc409093102e631f83b5075a21cc807867e816b044405c85490172044405a8255057a183413d86e7082e0b6205cc111016a095415e860d04f2069c1db83a50af219a431f80b8816b044405a85490a86170237cc68110e61af619185a68b83003c01081b30d7902d608880b50b420b0c3e786f913d61a4c2e08a2c8df31f3c05a8021001e1e140d986f88f9f02d4010800f0df21f3c0d945a18b42279c50d86a912ed168667085a10d4a25aa37cc0b502221af43e7878513d61a4c37c8a2c8f0b04441db83ad0452168435286210c7e1e144b547cf82220edc1d689e714361aa411489770c4218fc3c2c2c3063219fc198822b0e2f14b42d346bd874a0edc2bc8e948b431a9c35489e6816b025419c81110d7a1c5c05a822f141e204435485a082fb18247fa40b582fa0ed41d284990d7a044438b817d0f0a024c05a87ff0fde1aa43ef4785812a007c007815b025203e238bc2c3063208e419846bd8222099411c833485b3152c23542658d7a3e820bec49502f908a648986a50d1e288a0c0c18112d609944f941818fee3ebc51140b9812607d40f780b90fde201c34987fa82fb182c04a833902220edc1d28021001e0604114863f0cd23f7c16c886f02fa1be650d8ce10586170618c8331046e1ffa16cc5490a8615e2114c111076a0eb400f800f04523e842298457087a03cc25f85490a6e170416c896b04cb1a544f3422982220ed41d68023002e08a4132845308ae10f41b684bf0a9214dc2e082d9124a217c41589c501aa380a2e0c3ad002e008c1b6893b10ee276c4d08841142e03541b08e0285b31a4c41a89cf126221ac06a84a51c0d099616183b5075a02544f5895310de28b43498a1b04720cc418b88a5098a12a40998e528453044400f800f01e6115c4f58a2d066a1a4c11c8a1a83033f7c088860b03020b0c04a8339045218fc132894713e61a344f3823906620c543f5426585861a943478a2304721be419842298c1606043348265201a008400782290d4a1a3c0be8a228453008400789f30d1a08a2132c11105860edc1d683a50c420c6433f8331045616dc2d3852d0af106067ef86bd0c7e19a4010800f0302217c4b586a7045305f44f341818042003c35286a912ee21440bec57103663ffa088c11102fa060413282290d520b6445d85c10dce3fb448b46e7876a0e9412a860d057e1b9c13d45c184ca04440c082d90d7a18fc31082290d5222ec0be83b5074a00840078fed122e095430682bf05ea126420484171fee17a216cc111045209940c0817d076a0e9416c85c10d1e3fec47047118c2e17c47c0862d07c70f8c3b142d9858a0c6416c82f306650b661da83a505b11be618a8214845306040888ff1030205f41328229076a0e942e0c8b1145203ac24c42298222060446482b704ca05f430b86bd12d6188431f86a713ce08a42e0862d0d731ea435c86f903ad1b9e07580ef0931170615b86170b8217ac2f785f10be6277c4d48925087e115412a840903ae17a437a84d90d7e278c4e287850a291b960eb82851f1e1bd2114c093036e06ec0dc89e3045223da35ed0052021101649d80db13810b667ec890684cb04440c08fe913de0c640be82c51fde0cca0c0c17d0222005c007845108b60604132849305b21b9c81584050d7a01ac0458fbb046a1b947fe81b911d61a7448546e58bda17c44de46bd9f6e409a16cc09502b6024c16c80b70fae024c05b8fed0f9d101646e869d11750b6600b800f00d6022c7dd82d90be6101446a902b04623ff40dc8902880b0b6411e82f9080a1a4434e8a31063e4072202cfed11750b6649b90190d3a08f448b4265812a024c26a8179088a116c22880d301d609942f885f3123d099616c861704ca230c42688c684cb0b641d6801700460db430b82651106247c48d8923020a0fbc31687a10f461afc35b87630eba3e04214840509560de41b08349127624b449484d91eea23940dc8ffc84cb093430b862d0f461adc388826487031af438b42d9856e0ab445a4263849a098a0c0c11102fa11440c088570be2111442d83ef0dca212415b861710890606372817d088a1144088818105b21f9c094880f070121ce310863f0cf9203e04980b7084b06143ef438182fa0444228845b088a1f9c09483811f6e203c3e584bb10e610944b3869113b521ce4e0869112c5203e43d88bb09761a44470442589461f2c25d842513421a444af4425856e0fbc2f88617012a18b43d087a30d7e1adc3b1875d084a10141bc8377029a340a1c0c617012a024c0bc887b1122223c44a888b101e0adc2f886910c5a22b43d086210c7e1afc340867d0f0a0c8c2c0859910fe227c0dc83808fcf185c04a809309aa05e4433887b1122225415b85f110990b660c086e502fa111422881110c2e025404982d9116213540bc87e7056e219c44885f10c5a1e8c3da889507de1d742014867812a219c0a68dd890cf0254049816702c2358a3f3c44508a2230c46388b50be20fbc12682ad08061d8435d871504c50b660be82c50302114400783a50046116c1ab8445075a005c1b683b5012a))) (q (q (ReplayFast.packedGroup 6 0x1a740ae809301763dec11446bf81261afa39ac09501261cd4723815f1b2d1cd604a809302c2059c6bb472588e205a409b471985320cda38bc0c3026d1be604980bb020f1be43e58107012a024c46846fb8f621cd237cc0951c96024c0af8d9c8d7f02ec3e54107812602547dd81070fbe1aee18b8337051a05da083cfbb012602540bc83b5075a041c25f810f02ee0c7419087db0d6f08043e9462f8d920262212c137080b1ba4364433981320d34132c6d30e5e1cea0c6cf830141041e04a80230042003c00b83ad012606340bc84bd064a05dc08387ef03261f0a0c6c7cb031a1fba114c7cb03121f0a0ffc1290111060606c826281731ef439240b58c2e18ba00fc111003e02d404980b903fe135404a809302f2124c0c041ff876e0eb40ff4215820a1c420c0c1810f8d07fe1618239066e0cd418c83150cce16f429985ac830310943e540b9847602ea00fc0b9022202d400f8977012a024c26a849302f221ac0c288a0803f122c00f8335046e1fea00fc9b5092621ac04a8093003e003c17880fb1262036c26a817910ce228205cc0b5091602e405a8719016a02e42498111076e0eb41d28023003e005c00781810a8614b42a285a306ae0dbc13280fb080a07fc04a83390126044411480b5092613540bc82150d1a1aec45241ff8126199c0ff80bb103a1ffa202c1110172101435b866703fd1ade20282c3066e0a6409781f50cce3a1a0ffc1ef03f61adc0ff89988d6f07fc40a440585860cd419981fb04f30a6409742658c120b0c12a82f1034e09e20c0c11101720b0c05a8493074a008c00f800f06ba060434688771382281c132845b102a0d2420280fb04aa1834178827903de0cd2202c09511621014272c14d1ba909964e085f110ee185c00f800f01ea210445882b901ae24ec132862c8303124c1db83b5075a024c00f800f09ca057435b85a30d7e08a407a88b10d76153422184c90df61be44d689c1130e06044d246fb875a0edc2d1849310c6215443b818110b51be643380d701b6206235dc01f001e03d404a8093145a26e4437883909aa1be406b8ddd1ae605a471646b780460e94007835d09260254049801f0a6e14e44dc89ff10de26641a486b701ea20e426a80d71c2637540b48d6a8d6f28b40ae83b5075a025422289d3099212ac0a68e5c89cb025404984e50a6e1aea272c023074a003c1ae8493076e0eb4049801f0b4608a435f80f511621bec4878841127627045038a170b16036427286b68df7124c00f800f0d7e03d445883ad002e1be435b837506de153c2218717030224a44fb89ad105e036437d4717803e003c07a8023074a0d74414885b134a3f3406b8e168df316342c488fe8d7f117422d854e8d6f124c04a8093003e003c07a88b10d6e116435dc8d111491ade00f800f01ea025448d898710aa208c06c814d1bb906061d68023002e108c1b983a5001e0d74249801f06ea153c22e80f511621adc1b0858903011ade47f892d136220cc2c680d909cb0d2470b4229845608920c0c0951e5639ac70f8349029e215a05cc0b9016a04441db83ad074a008c00b800f0302222c7c289830d1a25ec2a68537089e110c2a1895f06da0d5c4b985a312c6259c4b783610b120d247954181817202d408883b7076a0eb41d280230042007c00b800f02ba08a44bd854d0a6e113c221854312be0db41ab897312c6259c0c0896f06c2260c264834909563c9a114c0b9016a044434689830916135411443ed89da17a2114c96307da259c1f78023003e0ed41fc85f10c2e1394114852d0a7218344b7895f122e0d24156862d0d6e1e8a1f6c5f10c7e188430b8441088a12dc4af881f0d0221cc27282b90532147c296862d087225bc3d183ed06921ade35b875d07fd168608283ef085109967f58262817302d408886a70172099429685a084cb099429c85a189aa139631f8621076e0eb437c4265876e0ed40118021003e060429b8493203e21bc0c288a484c3188425b8681053210e2116c6bb0ec20ffa114c63f0c421a0443982910a3217a20c0c63f0c4213842a78601089e110c1fc85e905223ee205cc6950d4e02d40888a2d0a9a14dc22e844f0886150c4d08a17108227044ed8a070c36135c2fd83ef06c2040c1a484290ec61afc3bc84e4816b099405a8181002e0eb40888265016a168430f86010a9a14dc1b78023076e00842a184e1074a003c1ac80930172169c19181c1044207bc0fd822d0af21fec0ff895f0d5626320ffcd170e8e3aca05ac265022202d42a18261143607fc1144261822202d42a1826503fe08a43e741ff876e0eb4049862106323ec438b81c10456088205ac265022202d43fd8093046e02ea05ac265016a0e941db8579001e0bc401081b305ce07fc13089eb09a63aca130c6a5128e2494127826083ff044405a826505e20bcc2a687d7001e00840d9811105860ed41d28093002e0cdc05d829703fe022422b84988faf0eb429b861f076e0cac11582370b4e3ec43f947cf945a1a4c4f546e7849a09862f982608b8310c426042d9881217a2132c0b50cca0992130c617055a0982132c023076e0084088853f0a6613842a482d9051e0b0c15e86e704c90b66088854905b20a6c310826504720cda16cc1110a9202d42e082d904c91e160ff8297066d0b6617982390a7e008c29983b70042138419b82910f0a) (ReplayFast.packedGroup 6 0xef428388a08ddb157c2db857887371bb41cd49578abe16d42bc4947928e254e2b185610833102c20c85e8929f0efc49f494d8e761b4c04c493f8b7613ec2bc4509927e0ef463c8c7b0ac6158474880450a12141c2f4840f06b9251e1de85bb09f215e249fc3bd008a141c2be849506b90436085810d005524ee36a80a0926f1b5c05049318bc6142a496c51f06d524a61ee8f98924b0824051492380ba00aa48fc8bf069d246e1bc834c91ef067c47b49178ede1e1a1b4c42306d11f060ce802a8e5b1cb43e04913871e0d52487c0c90281242e0178098920f0eec021841f06b9240e28f85a691ff012c05048fb87b20db247bc4f10a32138247ac04b110f0834051481f8096028a40ec3db00c602c2407c0c901e9201e0fa808c8f8f192c18f82da8f7b05a4392800501411ed601280f28f670e241b747b18a3e0dba3d7c0630e61079e0f381f705451e9e1ed806301551e7e1068f148dcb00bc372479d8786221a048c3c301211e6e1ee880e8b4318742d044c78c36131a3ccc3d71f451dfe30d8f688a2b186c28a45178c36145a289c61b0a250d3619d834c86a30cec1a8434b86760d2a1a7c33b069d109e30e84268efb18747c0462b8c2e18aa316c6170c5910a630e84288ceb186433a46738c3219ca1b4c33d06d10d8e19e836286cf0cf41b3425f849a097a1b2c33d06c91dee12b88068eef207c1e1881c8e630f643e3472d8e621cb237ec7310df91abe3d386ae8e5f1e9c3be46b58e5e1ad2382c72f0e091b7e39786de8e431ec4390400b8f62002a3b5c7770ed51dc63cc877e8edf1ed43cd474d8f6a1eca3a5c7b50ef51c9e3da872688e71ef423947078f7a1c1a358c79f0d611d063cf87408e3f1ebc38f46ad8f5e1ab23a4c7af0ee117363ce85cc88e71dbc239439b8e9a0e6a390c74b07351c7e3a4839a850b1c84142471d8e3e0a12357c71d0509002e357800a8d6b1ad400546b18d62002a356c6ad001523be1e78f8891d700fc1ac435b867e0d6a474c6211f6123963108fa491c302547d54143812a050a09fc095027d051604a8144828f02540a3437386820dca1b5c34106d502a604980a891bb024c7bb40b1812602c233ec6210cf923561598a9885c3095c17042df84ae0b7a33fc6210cfd050604a814087f30d0c1fc4357867e0d5a341c6210d05034612d80d084f7095413d48d18c463dca293c6230a4d23262fe8f6e86e30d041b8436d86820db2270c34509c10d5619f835486bb0cfc1ae4359867e0d620d0c259034102be04980ae8157024c05544398c4a10e2284c33f0a1102b61f080ac8f870cfc3e148c78c2e2d32461c3fb093122fe37d86c29177146c2f44509808a0eec20e850906b922e61ec83b890df11e443748b586820e0c3e145c187ae1702456c39d07521262454c2131f591e4610982a28eeb1dd43c848a589de13f42f448a1867e104c1ae489f8cda165244cc3e1112b086c2d34891808206ba447c055067a1b0c36b873f00e201cc05080a306ca040c18881b90dc9016602c805b05451b963eb8071056a1b92445c377006e220c1f34887805e221a363c72f0d8d221e04888838ea621fe365809881230dec1f3408f811e0034048487b867e0eec209804506ad1c6e02787d6836b0a142e68f930e3506b60da8013035902b60498061043a02b243bc16b054521be23b85e8903f207c1e583cd1ead21ae1ca80888e470a1439887228dd71ec43754867804a03e2314c7a50c51218e2ac855709b2149a42fc551088e154a42dc4110bd1215e300866890ab00f40fa81b490a30cfc1dd8393007e2722426c6c30d971ec4365484986860ee2422c33f008a0d623f3c0950fcd0b7612b82dc908325b44c2868f12f9192632486809073015c01d8086906b14040d847898f4e1e22419c3f50bd11e6e3cd85cc905f032407d482b803606ba03bc3fb093d01d603b800100e9039607286e18f3e1b823b3c7a70ecd07060e0822285b7095c16d48298ace15942f4482384da0a8a40fc81d1e8a0f447a0481d878e0f147a54819812a0ee240ac0270771204608980f4901f19ec26248078c8a0b6a401c3b90fef0d142f4478f85860cc238bc3970e2d1b4e39786d28de71e3c37947f388ea13123f5c09501923eaa3f3c0c9090205023f1c6250c4213223efc6250c4212fa3edc1f101191f5e0178072884b05343dd80c308491bb63c786ec8fa708842d647cf84b6096401547c78a3e0e141b74339806e0ce23e1c0430776107c1ab47bb806a054404c44c783763da2261c4c70752130a3b1c3ab076613023aec621063e1f8a340c6210d010d6e01f839106b51d3e12a80eb057e09ea39ac3b5074a1b1620b849e8d7f14840e846b78e9e0e6a1d6c6fb0ea50cbe1f282298da61cbc3ac41078f3e1b1200fc6f9020e3eec00f8802820f08a404a809301761fbc0838763075a1f0c0c586bf0eba0c5c197817705ca0a743ed82210d6d0eb639a8107045219441da83a5075a10fc24b43ad876a0eb47ee8319097d1cd604a809302f21cd435f4763845219447e941078452024c05d87ef0fbe1a8c08342298452135439a422984521afa3b0c319058e0cda169c24f02660b4a35dc24f05a508a604982290d7602ec3ef475d812a024c146828902ed1aee04a80930d7508a604986f90d1608a480f80bb100d08a611486be8e8f1ef43dd42298df2)) (q (ReplayFast.packedGroup 6 0x126424e84150812200e32d89e71005368e06481551ac51e4605587911f3934c615f827a81ef34c407b4275869225c207bc0f71b4609d47488c7b1d8d387e20889e69c0b135424c4d31872a09d2681c17302ea0a8a3c8c3210f2131ee01e805701663e3263cc1550192051251ac3b9028a193416d4a238d86286e365890a88330d5c1ac84ef0831270615186330ab112d60d2802a84eb286c69880f71b4631e463d82751e0e0f6c031836d06de10d425a8149029a05447288e0508f6105c487816d0a460a8c09580fd04da3a4225ac0f71b4634c450d82751e0e018c1ed836d08460d043cc8f11005e026436487490f623c5425a8e5106de148c63c8c7b1d223c4c4e080bf0f4e3e740b68222942705842388424936b05842388136896b0f440b08471096a19b478b427584ea0de44da8efc84eb013c5118efd01ee368c0498c7918f63a445098e5108f628d40a481511c0a105c02080c9121e03d40a280fb02da05ac0958275054601840ce802b06860d141cf85e90c8a127a51ac04f067a00bc19c809907f61b340838a1700e238140898041101d284e027833d005e03dc6d1814d0672026436486cd0e7a041c39b8a17069e284c7894a23805e1f0c702884d82a2213450b405f80be01841514819877a206243bc16d10ed286e51180f71b463c4c1df8a35029205340a88e511c0a11ec064890f082e05140b68a1a946b34c4789804f067a0dd401780f71b460e3c77e833901321b24366873d020e1cdc50b834f142717ec63c8c7b1d2226c478a83cd06ca0d9c1f78a0789ae100c27389df8ee21d7a4c3c3ef084e100c40587648f3f181c3198fb2811302243cf808c9253106c1ab479f83f602ea392c2270dea0772284c5a90a5216b20fbc12b02460a8a07bc09b1e260efc0fb814902a238140a68e5108f603244708a99028a0c7420b849909aa05fc146812301ea03dc0208fb283ef340c77e803701321b2437486d51e2624a478383410a12026c3cf8e05140e261c024800500961e646988f11007604a43928089011a376472880bb03ee05544ef4987877e0d044c3899501423c4450980170f311e7e01b80990d921ba436a83bf1e0e0d0451a8049000a1e6478883d302ce1c940528e51012a11ec3cf88b9868222e251ac3bf0682261c4ca87171e2239441eb84d5086202542608a1302ba0282503c15f140e28d26eec03b1f85203e0aa880e9bb300f4044808d03da02ea6bbc0c91ac5283e03382a2932b0f4c4ca471782be1c5c050499582ce0282494c3cf00aa3c4c6818efd006e3384728847b125235dc1bc8d31141e26543dd8e051bab03246e8c03b1ac7105c6e84995877e1b2436a899511dd283e5078037077e31e463d84e309ee13b44ce83511ac60fec36b849f0d96196c3dd85e91c0a032c01d8dd1825203d26bbc3cf00aa283c01b8ce11ca211ec1df834d07f6127c24c865b1ac61b5c36587bb1c0a243c0648145063a0b6a6b1c0a102ce13547884a0f8e661cec36a86d3141d24a601b8ce11ca201541e78c7918f6052404c86c90d9a1b5439b88ef0142059c7888d630f3e02541df855f0b6a0f744948d73868a26a26b1c4d508f60efc27184f709da0d441fd84970cb617a40678d05885a0fe2681c509136b26d47894ce383f606ba670c055079e057c0a68b4d81423e0c04c450987121422561c20d01492a661df86610842127a494c095125128d60ae815f0fd6394250dc77b093d284e1e083d50772157c78a4995841a3b1c3768f148a133c4c1df83751e0e0f3c02a8509071e3bf401b8a13143638144ca86d70d961bec04c834d029a0fec728847b121e032424f814514630c743bd4a2d823228d24dec9bd0bd1206628386ec8a133c1c02a83cf1e260dd40a485091dfa00dc04c86c90daa1cf4050898706ca05740b384231e22206426a83a7098128a628389068a133c4c2848e90903301541e783bf0daa23bc0508987041a057c0b38f151ca23c442af83dd1031288e1c48f06943f012c03849eb93d6026250dc375006a0e546988a17823201c2509c6c30d821b2c36a8a0f8f7638144cac987014205740af8994940f055472847b187b21ec2501c51f0aa522e62af88b893ff026437186ce93ef148c1b849f388460fec233497f877a25fa0d1c1a3005527be079861301e90cc618a833093d709941a749e78ac6278e2b085e893bf032407980f50c263eca4edc367041214342d349d781b22b0a4e9c86f0bd2158c1dc49b181260f842da855f1361273e3908772939315743904845877a2112481c55f07b216d4481498788ea11ec7888e5107a6261a4e2c5e90a3613824e0c4fb077e16ec0f7893f0afe15640d683b30ac6158433082c10bd209ec204842f137b032c1fc49b9804a06ba422c507108926d61df84f908260d52448c89104f503f607e801101ed26661df850509ea26624d8c4fb11ee26a24d6c4d70376144c2fd87870e96139a4d4c3bf0aea2126330865b10de21242f449a583de268602081af004a03d24cec3bf09ee13b44ccc86f093a126432d82d8932b243c728498d931a0262426c84d01312636366810700e1261e0b480a09143011445049839f0623ba4bfc4f911d525ee1c2835892ef0114283835c87db13dc1f64973864619fa4b7c3890f3125ae2af85b5077e15e24b3c3d511e9258e1ce83ab0af1257e4e6871c9143) (ReplayFast.packedGroup 6 0xb470480b7017e05447898a97152a275c56d4a9791062a5a55fc11903312a5e26583eb07ca1a9c34683c1157e2a5c7c280b10436085c4744a97952e036456f4abf957e2b141188f85016141fe35383ea952703f4846907f211e2a4c3738a94a11f046469a507f8996385467c84d51c4a38ac1be83c507ca41fc3a9508d81fa420e0a88e0891d7123c330860b0c1219948418f0108b623aa0dac4d70369422e0a6903691d7199430486610c1a124c247860b11d6132c26a844521163c4a844c0632111422e0898d351e320df41e283e50eaa041c83080490096013c6d38f0b21130f6c1b6492d87b224b2843c237066920f641e9026a10b0b14199508388b60d52475c07d11d642060a8814d1c1220bc72a48eb810623ac08984cb1e0242040ca8ecb0166369c0b384d51e314206378907f8d9640da40ac815028941f61c18354a0f70df41f24279858a09e4199507982be04d283bc60d0c1206b283ac03f06b941ce1e79040a0e30f241f2506f82d223fa836c3bb06a941ae33286611e4141a60ac80fca0cf12ec1928682a0cb0a5c0e28337047a022a831c25504b63f5a3d9c0630f65247e019891f20c14176077905ca0c30df40198070a0bf012c0278baa8f7b1ba436a83d30f7927ae01b89eaa0bb184c13e505b8792029282cc3c907cd3e662f98f98a0af0e043dc505587860f9a829c6230c42168a828c04b00e5413e02080f2831b012c0c6504d82ba108c259504b82ba1302824c3c911fd411e02a83668937126c1d084a0a08b0c841114f0782963c1a81ec6cb0daa40f404c50438cda12c2820c05506c940fe11483e88dcb00bc025881f01421f5c0388311020206e4372503d8002028281dc04f06c940e61d6834ca06f00dc04c503587c23e72819c38b011a112c1b650318376076a2bfc53b035d15de2bb83a30afd40be0368ffca05b18fc25b88e48c8712040a1464180561f3c0e382a282cb190432183b8822b059408a8194a0570ddc1f25029867e0eec1dc50278be618b2811c63b0d7540861778332a03f018c1ed8f9ca03b18dc33950198646167447450158b321a0a809c2f50e9d3fd631f86809f7705a42388fbb0141368623a83dd07712dee3a0809087fb03dc7fa83fd16f634726b9c0991f063e4a5bdc3751a5e34d42dd80f707862dec39b87551ae52dee01b83c306760dd41a7834d09c60fec4ab8d3716f611b469c855d1b412dee1e18b7916f634e42d8888b029205440a68499093e33c467f84410cc2032473ec3f913c5368638f875107ce16c44ab8d369ae70f942698d3898ef0154050478987f2279a289c5b30f2a1e243b385130b92109a5e8c3ab134b1d8c25f83250cfd261e2af857a87fb0dd41fe83c31d8a013470183c30792368404983c71e1a16e41e28f0918ea31dc1e0803308ea135420b8499029202643668737069e138c78588118abe35cc1dc43fd80660dd402683fd1be23b1420b804f022e1b2c37d8099069e05240a684e31c82261c73e80c90eaa01040838810922f245c26343fd80660dd45e8804d1c06105c1fe83e50ea61b2c37d8099069e05240a684e31c9e3a3c23d89a508b612621fec4d31e1d0136019833b02321eec0a8884d0d9a0ce4002804d020e1b841fe80dd00ea0aa47b681d7202340943894f159e2a243a5e8c04f00660dd45e88417022e1b2c37d8099069e0d340a4814d09c617ec4c387510eaa1cf408383670e3601c40dd84d7023a402e0eb900b09cd261e1f28091099616bc24c83b308f615e472a4117809e2134019833b0d861cfc3a9807106ca0f9408b84cf0322026419c86cd130e1cdc2fd834e97a30dd442680331c122f3c5e885bb20221b2c37d8099069e0d340a4814d09c60fec6e9857f0af211ec33089e70932033c22083f8a02321343a983e509a638323edc4750fb5403e1d98578a01b075c7b8900b8e961bda804c3b309313ffe22984989feb3ffc7fa4a178062285a803c409082a279a7ffc0f706ea0e3c77d8ec3009e213470083c3082e3ffc1f284d31e093ffe01787530eaa1b2c083809900e205240898f011ffe3a32802cfdf07c9400e23d8144927724ec3604fff89f626927fdc61f0aa1278e2bf85790c82278a7fbc501120d3fd61c78d2c9fe707bc1244ff18d621b327f7c93b0ea13fa636f87588017030c0054fe582be02827efc6c70eb13f76027884d805e21323a0c7410ea91f6e1ef84c089bf043c015814509be072418e81a10546049e09387da9fa70f4c0b380a49f9b1b547d54fc3803202327dfc48102fd3eee36f86b68fcf05bc3f3486b825221aa7dcc41b01f120e609488389f6f0c2c3854fb183a6090a055c79102e602aa7d7c4d90bd13eae02a83cf014110d621a836c902300cc1a6807107f620424bfc39312fd24a61c789289f4b0e3c3e14fa3828a28c40a04fa180ba0d041c587989d8f01747634f99855a18aa7c9c20d11dd3e3e2ae82069f130e243d84f8188ea10c426a83730b3e12fa7bdc06312df0d044b74f77818626d27b9c64b063e19fa7b7c17511d13da62d785589e2b0c740a24a8194ea29ec1b08a8089e713cc28185e89e2305740524f078062012c50b86c30d821bac36a87169dfb057c47f493788260e0c1ab400b867a01540af800b126d3b1e1c687b0870f0e1c3e14e9189aa125a733c12d024a0a8a728c6cb0f7538b623a83bf09aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1b40ee50af8bda18aa856c1b903ad42ae2fc8262a1530aec3068fb2a14f0c8c34150a3879206360c6890a8f270f543c950a1893e41be27183fb06a1288e017804b144601ca7efc5b7130d358e15e8611034e09f2357c4e313d5014602880530d5d33ae18b833294eb0b0413d49db879e276a538c61301e233aa530c09502b528d6333857a93ff27fc06e47ef8fe21fbc01541ff807607fa49dc03b1f86358a000c0011dad23d60f285231f5920be33285e883e7099c0f981aa8f330f4c83746f182da032451a4091809e0dec3788090824f000c4da40018002049c1ba8f310f323ca41bd8a608f333cc41a0812706ea000403187991e6e0f141ed836f0a1a16bc41785b91e763cf433683e9026f018c3ab90a10eea0e642c840019e6216bc6d880011a8216e441781368f271e4c051485b88622b7a09bc3c907d23cec02581370ea100067988db10792000479885af07d220be47a8f308003049c1ba80008b2b0f6c3c84127824e3cc42d7882f1b620f241f387530ea21b2c36a8f31079216546a0885b00aa0e34794485b8f7624ec70a4839876200aa417cf310b5e20bc0598d410b2a1b2c3a988f507d520be79883970b5e20bc3a986cb0f76165470a88391a8120be1f39055078e3ca479d821b203d16563dd8e151d420104417435d80ae022a093c595047a3cc41cb85af024e01ac05b835d07860f147948ae91e6d0d7664d8c9d07ce1d4c36587bb12163a8470a8149029a01047808e5f04de032423d814503560c0407d82d7033e0d7442d41279e6235040598db107920f9c000c7530ea21b2c36a8f310f76385475080411b620f2464d8c9d127601240008dd9024e02640908149029a3c0472f826f019211ec0a2890f21460c74151493b932a028479b815d02be11d472f8155121d058e0288163014116562ca8f3114ea23d62698f3c910f24ec03845959e620e5c2d784cb0b720fac3a987510d961b542ca8db111ea08f46d88f311e760f1c05b87bb1d42385401e8fdf0132000444348f589960fac3a886d51e760f1c53888f51a8129c626583eb0ea21b5479d83c714e2022c01e8ea094e33cec02488868b2b1654530cd4118f63a822cac4cb1e6216bc1f587530d96429c2dc859514e242a4485459589963cc42d783eb0ea61b2c85387510e7a1d5c3ba85b91e760f1c1198a61203e3ca402783670b1e29e42ca831907be1a0a854cf3d1e760614525906714f219b426a8f36a14f02cc11e8d410f76242c7508e1500823f7a2cacf3b14f2419c05782090aba165281ac21b20693f7e0a4814d1e02397c13780c90602122c07d482f805e02640a487bb029a38547808e5f082e09bc417482b801a20aa3c9c6dd0eea1652382c3cd2101164e2c987050f251bc67ef8072872f07bc75041378daa221a04fc15f032e1bc437786eb0daa029404f8397000a04da13bc2bd04ed429613781aa8f63018c3d850a383c606740d550a187b61d5c3a887750e9212c4256815d084602c41b982090a1a165a84fc3c507d1045e1e18116a01f0e84807509d849e0c34391509b8376145626b8514933b138c4ce9099829227aa40ac095090a0b5c40a5041879e410284bc3c707cd42562af83bf1b4219241dc49db80aa1b5439e89db014509c60d781ad033e09c42f4509380660df41a65091806e0d32825c38f082641b2820c73d0daa015482080a10846412a847c6cd020e1b2436a804b0142062c830508d877e0ecc2b6849ea103013c1b348c38292230a83fc4fb0aed41d606783f8a00b0d041c18798880b101404c4f698412081a574c0630b870d043cc4407865a07ac1244401880e170c2004a93820a1df24fbc06713ed283e0328a0e922700d404c822920a91126192814686bb1994330804d1d950b2604082c9025d02160b78146809b198430586090cca01344898f00809b11241ae906b0cc2182c30486650c02013407b80391a6a02cc574846b02a2134c0428a929e271eb4316404d9e2601342244f1388920d7483586610c161824332860106ea41b4780846b15d234d41be80f695d300e405980811e26134c0a88a9295bf11d41eb84be8f1f08dc3c749138776244a569d00500e11126332906b091e1122562c04f06f201c2247c4d301ed1126224835d20d6198430586090cca18042478e09120e3c040a490370d961d4c2358375071203dc78583c307c92b060f781ac90cf010443381b2952f075c475cff90c59123e08981491c12241c0aa8f011caa40dc36686cf0d96041c3798753032a3b2c0ae816102be3c646d383df016634d407b906106fa0fac02485b10162086c78f444986ba41ac30686610c161824332848f11d6126423a847b1c12241c7808f191caa13440a68448907b08f419a44498c1a182c30486010bd62bac5748ad715820ab41a48ad308922b841f7883c952b0c5c84248eb8cca19841dd8f010cca182c330860d20d60d74300848f1c120e8408985d1025202dc69a80f706fa23ac0a690811caa0044487814502da0b6a475c4d3206e2bac36786cb0de61d4c83f8198891f03f4704435d8c1a198430586090cca1804249848f11d603f41ae90751c123c0476584cb02a202cc0fd8039152703dc6d3809907921b2c3a983e507d20dd47b4435d8c161834475906b0cc21824332860106b9275e197809886bb124c07e848f15260d541ae8375001a) (ReplayFast.packedGroup 6 0x4d409d809d0732081a250cb6502a2026c5b28bbd0942017401b8253049a40dc36686e101ba044c6ec8c2289430f24250814902ae40dc36486cf0d963e8436a86f30ea6302c267816707d202940cb85af04120c9c60a8bfa8943199c1df83c902a21eec07286cb07f61d4c64584a109963b1c1f48c1b0b620e1a5decb65077e093c1288fa11976054481b86d10d921acc3de8c07012a11ec45c8cb1070d039601b8253049a039481b4b6597ba327c5b28c8917ae01745f483bf178600f404d8bbd06ea2f340fa8fbc979b13ec02e803d03da16ec49f8559075640ca5decc9f16ca32245eb8be9177a1d4c8608fa117c52ef61df80370d961bec81b834d029a0fec5e68bbd1983199c6454cb1841a3e3a644c0370676094c12880550d621b645f483bf1f2632245e44c9f97920cec01b825304a2012c35886d917d20efc4b38c89870e3f7c3338bcc98ef0834103486b807621aa132c265206d2fc61298251006e3fc481b46bd8d7a168a5c7c03d19c50e1e1c38cc089bf0db401d8341012a032423d84df11c10e1e1c38bf1006a31841e4825304a21eec0a886c90d9a1b3c36586d50dc21bcc3a98e59171e214464f833b0d5a01546588fa1199e133c0b383e9032e02942d78327041230560fd8240870f31841e483870d921d4463b8c15029a40dc4858c9f171e322461f4c7798ee134c66c4c7787ca0dd43e18c9f206e41ec74c8b8e870f0f2436a8da3193e1f0c1c38c1502aa11ec487815d18ee0e0c65843878daa0f241c38efd171d0e1e6d18c9f04a609441c38e911962025c19e80550d59368e1298251067600dc356804b171e368c74c814d18293a660a48dd49b4700dc129825106761ab40258b8f00763a446d18c149d231ba4129824f20f1335602090a4991307b4644826f035a141c66a40e581ca1b32461d091118640da3acc33b06711ad61e4833b04a60944025837d00660f9c35a87589cb3094c1268e0d823203723f5c1550fd513ce23c84f293ff094c126803513fd36ae02790609aef0f0c1bd90809a730efc3338c8b02f6323623a8e90991711ec0ab849e903300f47c643698a1a0da4260435d86ba3c5a2cac5270aa50d764118d3906ba1b2440c81fb1d9d0d762ca8dab06ba433478288231a720ddc7878fa11e3a059c7638f2314c30f244cec6d5158524ee733808c90330d748668f0506ea208c69c87bb206e38340a48763825224ea2cacecf104634e4059805706ba0dd46468c8b03f61b7c0478f0506ee3c3c09681250b291b7e01f83931f2d0d764118d3906ba00f474c435d9e420d743a986cb0f7638344118d3921ba208c69c8037013205240a68d771cb10d7676787631e460f1c4118d39191a322c1f283e7099643642d7897f03f63c3c7828395133a154c28686df1b5602cc1ae46df806e0154823873f0e861b2c36f8099030e02823b1c8231a7216dc2d58dab079220643b183e490330efc3a98a611e0a206474c4a618df600dc1a784e30dd91d8e8608f1d08ea0efc4118d39099643647878851067a3c1401b8a610ec6105c2719099093129861ee8475077e32346458e0d02a20ce44f583fb09c6126453088108ec7430478e87630b5e436478783dd08ea0efc6468c8b21be396467090c71b55437e1ee8475077e3234645809502aa1f9c4088dab0b5e41623d2c7a50e5143764288f04a1b3208c69c84cf1f423c7286bc3d70771423e07d802503654126074802a934301244b74823a19a3c1401980f706fa208c1a789eb0e661cdc0a4814d02a21b543aa8e591c1a430423d890f1e3a05740b790491b55208e8668f0501ee0df4411884d1c1a268486090d91e3a3c8c1e383e51e42132c1df841708ea12640a490370d96423c08b90d71b5526868668f0501ee0df4411884d1c1a138c01987530eaa1b2c37d81070132424c830807302920fec08981d313423a6286cc823219a3c1407b837d0066430478e83dd21ba0f94265847521b236ac86d8f0f022e410436586c10132064483050db88620e2449650d9a19a3c1407b837d006643648308191206e1b2c08b90daa1bb0f241e18dab21b73c3c7bbc0631f111d8e82c90551b563c3c0498063082e0efc3b14823a19a3c1407b837d00660124025804f1b563c3c41190d900ea044c08c8e0d1eee43347828033013205240a68e59082e032407a80411d31436636181070d961d5404c87bb029205347068e590fce3c74860c3c52181208e0278f0f0092433478280f706fa208c7bbc6cb0ea643642678f769047074c0258dab0126013c78784e3219a3c140198c8d191602643dd8149029a383472c8e9908f603240a2890f02d601040d6831d0f831f0441150d987ca0f147bb4f81809626527bbc96f1e391fde1a187f69edf052c7bb476386820f6c23a84d508620ee43b184bf092e3e047b750d79ef63c3a86ac045126d434e0319004a1a31cc4867c00d126d3ec61048fb0a19b432479050cb8b4e169419285671efd432627c904aa18f024c40850c5877a0e0c27c8354a18713e48364977877a25da49bc3bb126d430626783e48b57015c05990348b4b16ac1d585a48f830d0403387c0886710cc26050bf8d061d7418c82fca17b17f413150bb8bfa3db2549c4a7152542e630980ef1a6142de0de858b0efd42d615b862a816b0adc05a47b7882e09ea314c6290f6d42ce05c870ea163)) (q (ReplayFast.packedGroup 6 0x404c44190c0a0470f147b050219dc23eb4809c149029a05447248dd51bf53eb61e1803701321b2c3a98fad07c93e1e01e8f869ff718cc2344ff980c60f6c1b78c89a03e0734644426984d203f27f9c3d118293fc630f84689f2f044c07e440d881a3e5a767c4171d9d1f0602087c09f7b16c477b4fbb9eee3b827d6c4d31ded26b602783c300661d4c3a887550df61cf40839093069e42044d680729f2f032c23e4f8f833e13827c6c25d03593dc61a083db01393da64e687a88f670f6c3d9478b83b21e2a791c74121811de67b8877f03b21de2435c05710d5201e01e8395100d3c86066802a8c573fe43154f1d84aa09640d841f183e2078c1514f1786161aea788c2d1040d3c3e1ca8ddc9e0b10842f44efd82a6051249dc39512750d2e1fd834a9d9f09bc8344e9982ea087c40e47c1812605543f580c901f605ac0b687c09d233a445c38379194d3a461be8377170530c61ed8c309cb321dc3f54da3821203344704d05843e05d446e4ce388f6127a66cc5211f5912be0b08471095d0e6e238839b1edd333e0648153209d32ee23d8142996310ec24f4c9f89fe17a2644c7a7208a407a63cc157028531de0ab849a98e7318424c866510dd318624e849b082a21ba04ec47b0139316623d8c7898a7024c02b803d0f9d12d60d484b4989b06b44588248937300444dc426d83d609b40d64c4391ba00640a34c3f87420ecc2bd4c318c461894031837298570efc2bb908d0af9119625d84bd08c903961df866701c9308e311837293a70efc4e94c1f877e15d41d9849684970e741254bc39786430260dc3c5182b11c438f486784de219c0d6811303a601d250bc119142e001406e4c0b8b7641fa2e5c1eb0b9502ae1ef8057016602aa09cc47102c204e25ffc057016600ec7cb4bfb84aa095c17f4bf784b6095c0a248bf86fa01040d681b303a6009482780fb02260fec03a88bf21252fc627189a897930ddc82a4a6589a60d720c5c0c902a6062a378c0c90317010413780fa81cb28d41d9849c80ef1bc40c5807718a6199c1df84e300ee0cec0728bfb029a29945f889eb02c201241ba8377179231620c5c18b0de12f262e18c4c973b133c84f49ff869a0eb41f5418b973a01dc1df86670afa314c2af85af17ee2ffc5fd8bc918c2053453289ff0f760f1c0c5903e97ff056420b908c97ef199c1df80e599160fec20b8bc902a203925d2c3a1076615f25cec4a10de301dc621409d81261fac0aa86f080ef027403b8ba500ee02745eb84fb17392f5e2dd84a094d740fc04c4a69802a00a40d54a6584a6093c01b814d080a04d203bc5bb00ed172e13381ac8b8b102424f42838c4a043c15142818c463fea03bc07714d60a0414185c50b96093c53284fb03de15dc12182170ef629648058a6894d701dc53284fb03de403c2bb81ad077e24fc1d5855b17ae29ac41580b094d7093c12880370412085c3bd8a6b029205340a18bfe97af029c1208b95857633aa532cc2300ef01dc53284fb03de15dc0d682f10481299603b8a65077e199c51a857707560ecc27180b100922f5a532cc0b14ca05741df8667146a15dc1d984e3172a094c12780370292055c04c86c90dd204d45fb4b95806e127424f84cb07f60d4439b8755187e30c41e3907b07d216c45ca4c0b8abe28d203bc209077e28d42ad83b300ed29ae04c86d10d66081a03bc24f04a2199c2bb84e300ee081a44fc3d1113d299604e8c1b0b76305405983bf00d60a04141824f049a2ef40fd8c0b048609242b1821705b629645328a6b03ba1e7c35a86fd14da29bc3d68bdc982b16ec33383bf013a15ec2bb83b309c601dc5eb8049182a306e5de8b9c982b199c1df857b0ab60eac127825101663da47ce4c0b8af602cc127824d03f624fc1218249042e1ad43bd8a64980f09bc0d6471787a63eea005c3cf001510661c784188297052c38b4be390e642fa48fc37d123d2f7634c90ae96e317bc3164b6b8b763fca5b0c2bb204129c61e790469253010c494490f855a409a47bc30f204511f623e8d048e030bbc53846b585e242a2358c2bf20b9164e306901289bf159447b424b875615ea04ec90f09be199c04e824b0aee16bc35a44df813a243c2dd84df09c613ec1df86670af60ecc5eb804b16d5137e2dd890f0943199c2bb4077806e1c0435987370da20d4481b814900ed027604e824b121e199c1df8037067615dc4ab857d0b5e0e1c1d5855b0942012402a8c4d071a0dbc28683d5049e09441068593040d12861ea820d0d61092e27d8c1e813b243c12585bb16e20eac1d183b30cce2ef42bb84e317ae012402a8b61185602741c68bf706de12840ab84de97af00dc19d825304a21ab45f88733029201dc1a84b718b7628d448746b596e21ad46294bcd97860f9a51ac3bf1469224644881ac97870eb41a746b184a6094435886d901452ef61df81fb0b7600f449f84fb0dda06bc0ce819f07560e5400d8b778aa61564819852696cb05546ea490f988602745ff847b012a0efc01b833b04a6093c12885bb16ca31cc45c838707aa157410682070e021acc35886dd00962ddc1c684a102aa3c444874b65877e0cec129825100aa1ac43808bbd09c62d925dec24f04a215e4376855b18ee0e1a5b2c33b04a6094402a86ad0e660d3c09dc37701ed02760a6833b04a6093c1288bf1206e1b4436486b30dd2) (ReplayFast.packedGroup 6 0xdc678882321d6101a1d6c4a10d5e0eb25b7c3bf0aee30fc357849c90ff09b401086419ad2199c6058d6484db0084136864116de00dc19d887f02a20ce41fd80f7072a1eec36486e90daa05445f48f55132a01547a18ec717c52fa623a84d51f423d0c67090411ce2055c4564be39eba3d6c7aa8f6f0cda39c40ab8be315a921fe010826d0c8200dc19d8be9067202644f586c90d961b5439e875320e2416443f90c109a63d8c7d08f5097d319040a88b6f9c4a0f245b7907109a638c25b7c1fb006e1d4c3a886cb0df61b5404c834f029a138c7048ddb16de37ac71790f31d8e05747d58e1c96df08346f58dc7014919066b88dc116de1eec365875307ca134c6e6426d804237541368cf90f761b2c3a9864084db00846ea8021009621345f48e2517da0f2450f826d121537566b88ce7109a012402787bb1b721b2c4b787531b8a43046e04dc782ba43ca6d1c55308a615426c5c8d10aa126f61df8a99093e196c4de4d7f8aee198c4f14d75877e31643f5831d09420b6c3bd85630ae92eb65d58bad0bd132161d9849e987b0f1c6e34c3983f643fa5dbc6d50e7a21fa5b7c3c70786372c7638db88d5f05243574b6b97ae199c51a84f717f630fc24f841116de279a361d00f1cf9008601086c3006e07ec5b580f7176e30e40a48c3c987316ec01b833b177a0efc61c8e35029a0ce44f5809907f6138c365900f0ea6433424c4c398b761fac62c831d190a138c1a787370eaa30e2642c77b0aed2ede01b8bb70292055404c8e550d9233843de8f0b1f423c625dbc0371baa39546708bb71e152dae0fd803b06762dac2dd910f02920ce44f583fb09c615dc17a812901f200647874c818b762f5c33383bf146a13b427b8bfb187e092c1db83b1093e104461a89d2875b00dc1d64b6b82b207ec01b8b6b19c205344f584e3180e3aac5dbc38d0ec52dae1348dd51c7929c61c6836c94470e543b1487fa1ee29c21d6c5bb17ae039427184cb069e0eb483846c3804207ec3618da71b061bc627d882b208d1b0e0fd86c31aea13ec60346c383f61b0c4f584e3180e362a361cbb7176a05240a68d7f1b1643c4378426d8d961b0a010c0b7004203dc51181ef16d609b41e48037190a34d46408a1f10fe1b0a5b5c1ef1b4e09b62dd84fb16d6090c13683150665288e01080f7006e360c5118c3d81321b2c3a98c3994ca41c2511cd0d143f0f2401b90eb030e41ea010c037143e07bc60384e309f60d3c39b8755004227ac0a4904f0c83354c6b0840789a641c2010c03703de301c271834f0e6e1d5439d86d309f6010413781ab0042006c0128a69016e339c5db8dc1121630f40a4814d080e092412180f31afe0cac6d18640943f02dc84b8c391d66344c2dd8037067644444f580990672288c27186cd07f6074c2bb81070492287c17982f11f2d30e661c905122230524887c5bb0cce0efc362cc3f0d8930e668b83c9006e43ac838818701321b2c61c4187830e221e0c88886a12f362c6bacd7520a327ac2718bd69aeb05342dd8ba1173e35d45eb8667077e28d427b8e1f1915207e82c85af103d27fe33383bf09423ec488485af07660fec7e789fe9f63199c1df857c903f41447d8881e98733acc1e48c38987b16bc2dc90971b9530e661e8c390d86345a886c5bb12c5442e2d89096a0870f542388169208544263338c2aa20f059c7d55073872a154a538ca7120e63eac47781bd0efe282e5058a92a20b0c642d45103863a05fa880c1511ad143fe02e8f0e9f77096c7dd486b816621aa87ec6230c3e155a87dc39518f543e612a8259035543d61a7834d09c60fec87a50f791de162c53850f5808209bc0ac908e93833dac4e04a318fd631645188ce2a04f0954813504f806e301c1378cd509c600941a7904f0e76044c3638a1e80eb046403a4f8d80c6078429288a8942f00dc0a881190f7627ac36684e3020e1b8403ac0751f1a285a48fcecf0226247a879c15713722382878cc0718b2104421084f105ae17a266cc06119b143be7288e0aa1db0c641638332a1d70f243a987510eaa1b2c36a8107121623fc0c18a1e999f044c66750e982a227aa54bc2b7152d306660b8c190545280e28f8f8907b224b45018557085e13fc31988290d7a283a873c50b0aa9439602e8370a1c70fe4870c01906d9437e1fd81490671221e0258886a1bb18842d250d9804a004c07d46c38d861b5c37250cd899641c2863c25504ae0bda501c389140542fe50785c2a07340e41f350af8ab2155c26c850aa1531b2c37d88c2a14b125c16cc41505b1427e031836ca13311ec0ab849ca0f30c9c0cc4ccf84de333a671c15519c541760aa87e69f1b074c7c640ad815a3ba282ac3951f0d411e094880681fb105c07e504586260b9c3bd503f86f21c6a819c3cb1829408626b85fb09ce3f543c0501390ee2072202c14d080a39627dec2b90c593eee12a80f89f5b11ec0a34e59829a26d2056c0ad06fa349c72c80371f5a3e8477a8eef2026026436587531f7a2e727d6c0ad06ee3b8272cc0ad06ee3eea433c6090a1509a60948ece82571cf46bb40ada04202fc0568d271dea0f1c7de83e71d96219c74340ad815a3eec62e8c5f1f5a05240a681511d9639246fd8e59082e04ac1344867806e1d4c3aa86cb0df6041c3dd9091069e37ec1fd84e310cd409e15d82a2a043408401b8fa11dde))) (q (q (ReplayFast.packedGroup 6 0xce405583bf1d1a16ec1af8581008207bc27d88a9127d1ed620b8f0102b23a8438dc04103de09bc38d475f8752127a3adc15904de010420b81ef0e3703ec0128cd488e700bc1378041009e1c6c03881d302261ed466a440386ea1f0a1e6cfa5067104ae239855d06f20ce41e6833d0eb604ac1d6c03302b20efc33383ad0e661cdc38f875508da3f3c83d412b8aba22fc019837901a60f3419e81170d961bec390809921260d3c0a683f10bf638f4201905d0ebe3ae43b890c109ce1d4426b812a917f013c0ac88bf09c6247a3adc33908e61d6c0ac8c811d651d6e019837921ea1cec363803306f2013c03881131d9d11ce19c80f70aba00cc1bc80d3079a0cf408b86cb0df61c8404c9093069e05342fd83f108061d6c3af877109ce171c26b84731e4635da454c1af07fa15840ce859490ff0f7c23a84d50fbe1032401c3df081b11d41df8417081a323433088028dbf033c43f46af82de02c219cc3390d5e0d7c2c080ab0dbe22a46a949a58756135421689a4915307bc45446df93fe1abc19c8379009e1b7c27d8bd701ed27fe3578339015627fc2808d3c93ff1abc19c89ff17de30a205cc0b91e2d30a62808f3097df0dd40f784fb0b76302c5eb81ad0ab2198453a49ff8d5e0ce47ee85011c2122a627d85bb18160efc5eb81ad20ee22c449f827b0482158461445ab865a0a8a19cc9ff01561abc2d5833919f213ec5eb8cf086730f341bb80ab067a05443dd888b13d60ce436585b109c60fec3a990c11ac207bc2d782810156302c0d689b920ee09541df89e308fa35722d5c1ef006e0ddc1e6804f109a045c36586fb12160d3c0a4814d09c620ac0d689b904aa33b45f78c4d210611ec0a085cb02de21dc7188e2b115216c4885866d0aba14342d54ced83de26e40d68bed0b76302c80788b10482029c0a08bd71ba52f1e3a987550d961bec083890b2126035c6d549ff8d5e27fc0558bc70a0233ca5e3c3cd01561eec36587531baa14046a249ff86f63f744ff85011c2927fe0f784fb0b7606b41408255128e13ec2dd84a11c011406280904a8d5f02ac5e386af1bce34e468946af81561abc68b8d391bd51abe2dd89ff0d5e33b24ffc03706ee34e408b86cb0df6242c1a781491bc2138c4ff46af86ee05444f584e309421aba73ec3bf07812f1e73e8bc721923aca5e3c0ab178e0f34676803502a2026436587531baa346a5e3c37b1fba2f1c5e28deb128f251c78744f388ee13ca6c1c1611ede11c46c14f97802211f26bfc4cf048d102e1de84f90b763c3c2058d7e9e1f0e3c8614e9789f22f5a73ec0ab1a1e3a746c58de29bab134c2d883e89b170dec7ee4d3986f23f72614c6331b151b7e4268e248b0b0adc0eb40b393ce3ec2055d0fb0166015c36f80ab024a30a2055c0ab0126015c2c2886b867e00fc3e74585824a309a123c47102c205341e884050132002436486cb0e92306c3a984b10b0a2e72055c86b015504b633382f8815702cc02b86df03f604946ea8e151e6200040a88d390f761b3c3798395011e044c0968e670156084c79b8247099e41e26eac1fb0b7634e40598395011e399c109824297d72fbc5f582a29ba315747f94dc7807a43e26c1c6eb0ee612c26b4c399096134e602b80b3042e02a418b824698f705646e84c4d829a05446ed482f8cce0efc417426d806e1b2c37d8099069e0d340a4826c97ff0564072482f991611341e04791882e056424f86b520d116ae3ab87750b2104961ca81248783199c84c4125816607ec0478bff18f6049401b83470b560f0410982170f2216ec87e8e670bca20bc271834f0e761b4c3dd8bc4905f15642a9844b211223423c8c08f0b9e30ec73343c1816607ec1e085bb04850f0605980571f3a0f0480f81fb17fe31ec7598eab048616bc44581511bd508fe32f882e824b3134059837503f6023c63d834700ae04b4092823f18620f6c3d3901f213e170c3c88321089610fc0bd8d390bae42bc1198157218d08fe059837503f6023c62685ab047e16ec87e82430426218c22e8457077e199c61f8496847f02cc1ba81fb011e31ec1a3823f0426085c2e78e671d560ddc61945cf8c3e188c2e785d921cd08fe059837503f6023c0928c4d00ae022c0088f9d01520e741d483df047e0cac0bd8d6902ae0514173849c9ad311440ab8c8b05ce051211fc0b303f608fa626cc4d06ea31ec74a4c4d8b7602cc1ba81fb011e015c62681fb0b7602cc0478217210a0922626c0a9152a091a320c26f0c8130ae20b8a30917f09bc45f4641808219025f4c14d1ca92f8e7df814490ff10241fc41eb88ea17020f0c1eb03c20a8a320c34f069a138c1fd908e880f0b940a343ad869e0d34136c4e307f630aa010c641080e09b40108be9177a16ec1d686af90fe0efc3768e970f761b2c3a98d64804309b42038bbd0c8200846f085bb075a1aba411c3c320551906203826d0042208c27190e90c81208e5de85bb0942360a361c57913ce0e2421790e10d85101e41180f704da2f8c2034823880e00841368823189a02dc5f68d0d009621326b2d10b06b93136203826d104616ec1d64bed8b7607bc27d8c4d1815208e4118be997c603da411cbe302a227ac27183bf0dda337c01b815101321b2c3a98da92216208a5f1c5bb094221fe27190e8880f21fc1368021080e03dc357c6671816379a203c5bb075a) (ReplayFast.packedGroup 6 0x10c0634135818a2e7a096c12d018a057c1e4814d106a1b2436a86e9014a02840028201026920d63dd8bc5184a1dce0ac89fe825b05340af90a305220a54098817704ae095405b8a4716f204b41938201172e134c04f45db85220a5412b825b027e3efc5fb456f8782011c2ed8291052a095c12d8773012a2f5c23d814902ae051c0ae817f0ade20d4637886b17721eec1e386cb0ea637545dd486b87921eec85186c90daa0294050804910d608345c84835903e31d4010837d0f761b2436a88351f422d8a41ac3c91342028240fc37700411efe72886d68adf096c12b847b028e05745eb8157012a157c25783dd205215bc010856f06ee31d22b7cba7191e15bc3dd47738bb6034c5cd87bb0d921b543b987bf182e157c2db8a3502b6207c14a828702a2034c05b812f145a2da240fc85118020ddc7638c048f7f259c5b480c517f11dce1e481510806134c60e45db84ae176c62c87731802107c4bb8bf88ee718f412b8c5917362a0c05b8b69143e0cbc81b463d84ae31641ba87c318020df45418b688bb72efc5eb8157179d15be7e686c8883726540508c5d1711096612c825510690cbe01783c90d921b3436586d5020e1d4c40f420386fa0082062c1ed1b8d011e1e080c5008e080c82584f91999080e869820306ea0cbc1bd887b18590cbe1018375015621ec5b64203867e02ac04985e10bae095412d820300860cbc5c48a49083603ec1dd890702b232346d0856f0cd10cbe19f80930406010c3e780490086095412d802f083603e407d811302922632101c33f0126096412d8203065e2f64426804900560114616432f84060f0c0558fdd17ca0eec20984d508ea12640a4832f09a62fca101c0ab16ce2e040a883c30806134c5cb4047818a0f040558203008e176c31e877311721efc5c5477384ae096c6548475010a1dca45cc29305220a1c14a8fdd17ca2fac1df8475117118f62ed8b7d17a63f7464745db8bb62df41bd8c8e8bb70df469f404781560d04049825904b6018c01580470bb625bc5c48c97142e2f922edc0ab0682024c12c825b00c600ac02385e50bce176c1ba8f7b136a3332101c0c5078202ac12b8c5904062df4600814d12161b2c3a9863d191e3dec64b463d81562df41e1837b07ca134c651420384ae316410180ab0ee62e24654863d18191dce0558773077e11d43df837d117230140a6890b13d61b2c2718753118641ec1e386ed1965230e2698cb691730df409583c3022e1b2c37d89ad1186132c81547bf815629242db855f146a2de23b9ccad1716304431ec377029a286c08b44af877e22e2101c3410126096412d8063005601047bd8c36827325bc5c440c784aa096c7dc40c58782248c1488295094605ec26783c50156024c12c825b16e600240628a4916d60d04031802d005503160a6847102c2133c1e280ab04360f8440e8b81067a031406385a90cd612c43b986eb0e42080c09c40c78abe2e2a062c5b7171500262388161099e0f140178247080a053400480c7018a242c36486cf0d961ba43a48c150de61d4c09c84af096218f40cb90c1173a0c1434a867306f61efc3b3842896e702ac5b48b73177e0544201837d1802104c7878c1096e702ac5b4829305220a1c14a8b731832086c1f0881d01623014006837b07ca418c3a9814914352dce049825904b604ac602834100c600ac0208bf896d7133c1238b90949302ac5c8812b1701248e49183c093af086c1f0855f0b6e169a491c0ab04ae096c62c847b17ae051c0ab815d179e0524267803501321b3c379819502322de2201c03513ad0cbe5b3832f12150f066148c5b08062f2c1e08b730f761b2436586e90ea63dbc8608bfd12462dac634492385220a5412b825b02fe3eb21e0c3c1099630a462d84031796248c1bd8c4f023201ac05f87bb02a21b3c379819502ba059c3d38ba292471eec11490c08807007c524834108061f3c0208c208807007c524892316e630a462d83c50782132c02480631746265436a875120f63124201907092470d0412c825b0076248a524cc4f14922dcc541c417150529266148c5b0bc20a44143829504ae01ac62c8bfd02f6058419b8c690d0202fc0a6879d14921a5452a4c5d82ba12040a34c2989aa0f025fdc15717ad2dae00f805710d631241bb8c4f1f423ddc62d8c630b622e72541c03b02523eea1e0c291050e0cdc1e08c4504ae09545b58a830ca20be2541ca830cce31725ebc47b17ed27fe3338bfa87832f5c62d84cf188a0a4414a89ff077e0f045fe817b029a05842388aa1084a05645e54bd7988a11d405f89ff10a23e841df86671892313c24b849d06760ddc86f4b6b89a631a24ffc0bb017e02b44288c48936b16ec0f784fb181606b42ac907704aa18cc2f4865d04f524fe1df89e30cc215da48fc4f50a0a274a45fc667181522a627b89d290ff0a2c14b83328f6b05343da485f8dde06523dac6e91fe600244da475b81920b5c77e46c5996212721a5c6110bd1099e133832d059d0ce621786de8503138c1a5412b812602ac2c0835f067204ac36282811a1a0efc2dd815916d50a061df85bb008207bc49f84fb0502302c87c83ab07620ecc2b081af137241dc4e9819d08220fe4293885e8d8b02ac68b80ab0eb634d21e6c09310fd04ae1e6833902561ed445485bb077e056433386c491530ce409587b50256)) (q (ReplayFast.packedGroup 6 0x1b8403a8e8a89bb1374779811502a200e404c86cb0ea6430477644dd82a231a437c8c6d08ea04547d084d51dca3bb43dd83c30eb2244c4f5840307f616bc27182771b3a0f7c05683bf183e1b0c32d893f134a15e213bcbb70d91045654181150cb23bca08ac039022a392c0618404822b0dd419d80d318d6319c63486f918da11ec5418eed0f760ddc3658ee50ea60d047d083391d8e3bcc77c8b9d0b5e3bdc1df81151b3a0f6c1e083b909ba279c4548631082a41ac2ac8c8b0c2a07d413b41158f761b3c3798151099e04543658753173a0f1436487490daa26540b380531246029408d820f0b0e1634391871f09661db4237842895a710546464a839a560df477646599f423b941bb8eec811f023c045805b1ccd090e1d182428cab087c46e45bf8caa16fc32c47b785821eda525c31702fd29261d483ab0c9d26364d08fa7131a2cca523d0c11fd22652516c9951fd22e724d0c66b134107960f28cd894370cf481940c981923c524c3c5ff10691b7e23b86de8673120c19c4929856e2f72447c043197d20461e7888e8f83073c83246c3877e204209bc3d1026d09c678e8270807f00fc07b464d8c8e0ee201fc6c31e021f043268d35007e24da326c7c10d863c041c189291b4e2ba403984cf211210bc1ed8093190e320c45a8413126e38248368011023200244918e5502ba11ec0a390290c9a2292494c7c10d863c0445a812d1c1201cc0a8816721451f0678586c31e0224a469a837b1fba1f02494c6c310a23c023e0c3bb12523822361c9871a6a0df476580210f823c2c69c81171c121b0c3658073206e41745f447c194361d4c36590370f822fa250dc9871a6a0df4765802121823dec03947c1930e34d41be8ecb0042321c641814921061f9c03990c10ea61bec84983fb0f823a5250bc03719c127260ae8140930f3b2c4c38293004126c61c581fe930f0a4c6d383c906ee3c2c7638fa11e3e01cc0b389870dae2b0a4c3c3771e163b2c0fd90ff1ca238224abc3c900963fbc83d46c381ee0dec1e584cf0d863c0483d80ad025626b2361c0f7009e3e943618e08928f16c41ae40739d2601cc7648bbd1e3124960898806923f01747c346ed89da22a2283c9c90ea501ce78c8d3301ee01cc1be8a1680e734cc4a3890b00e6369478c83bf0a0e1bb478d8ec902561eec0a68f091c0e3dc47294507923e1d4c37d8d33005e3c64271834f1dfe141c749491f9e320efc4928a471e36157c48f857b0b6e3b2248fc0731b4a0f8478c855f077e024c63f8c7d0c12196c3fb83b908ee247c74949259e320efc07b89250ddb3c643768ec8928f3a4c365875301ee01cc6d28f1918fe31f44d8892586ba442c78d473b878e1cce6ea835c80e7026c05b80728d8700c408c89fe8487159c20c407380e60efc78c40739a663b2478c8c7d18fe251c77f803301ee16ec50d86c31e36255c4c384e3069e1ccc39d86d50e7a1b1c5168f09009e0f0c6bb80730a1a074c4eb8243124a3692516c55f0b76240c1ec851f04323fd42d146c398fa31fc4a38eff006616ec50d8a2d148e1d4c37d834d069e0fec271910d0aee3a4c0f7812b20ee1b0c7844a479aca03da516c021143703dc63f8c7d06fa251c77f4a17a1923bfa4ffc3c306f62b4a2bac3ab0ae9276e1bc89da819b0194066836d021e23824b9c59d12e508be00880190115070611781c093c726347d389b5931a26d24d0c9e31f4e26344d049e38d1a1a543438b34936b1a845af498d8d4e1a444c649a18d1a1a14598498d8d3a2d724a6c037129a0d424bdc47b02aa12623adc4850eb5248e0a88fc70f75245e217836c9187120404a834121ad22e64a99028910f1b5c39f875321ee4162435c101213a3c4a42acf6d2022076a41ac2ab03011f3e30d84d7122d1f2e14d829113c518f631e87cb16521a545ab47cb8d261aac59b463d8d4e1a943468b2c857b0cfc1dd8da083e300f40d782bd03e2016479045e7805e0f2485190eb110e41c22f2c0431925175e5bd8d768adf0c64189864e84b301140f782588783018c1ed836e824b049401043bd83de13ec0d6432f8712147c2ab42958abe0efc6d04293815602b2114c3bd09f225ea09cc4132189031e03f807b005503167ba855681430ef427c8574808f13ec42a40438782011c0218bb5018e057c0a690a3018a0dd411480a10f7640dc5b387c316f903161e480c702be053420d90a305220a54098817700420cbc1af8ce1005a04e40628851184d04e61498295016e01a409c432f865e02dc5c08b7d0706292a20dc753207a1d42197d0c110a2323c7d08c9682731f343e587ce8143031c0af814d0d920f2436a80a100923eac3de90a302722e02063c0c7026a2e2c114c0c5187504d61e4806b005e0dec05b90eb065e0f940c3890a818f031c608412da19e4012063c0c707920a4414a85db029204d436486d504522e0420d8049025a25bc0bf441b84ae096c20d4229a146057409641358292242c5c540c7995a031c09688511802008431e8bbf0f7608a41e4829305220a1c14a8ec71832375460e412d84ae096c7d640c785220a547d0817e8087011c1e0856f05220a540988177025a04d45b18009176211d4021837b175613542e04043829a04d45b1890b0d961b340838009176211d401785e50bc2175c2f384d50b822eb482f8fdd022e01c45cc8ba70226) (ReplayFast.packedGroup 6 0x115422b8409082610fc31586b115ca0b8c12a849d073a0e941cf83a3097e193c0d181450286006401289b9062e05fc1b68b8f03e20b247cf80ad1932325464884cf1501068e01e827b01a2068c138ca8304e1068e1cf83a500f700f403d81a295cf20ac52780b11f892b9613d82ef05e22e9488483bf08a21272570c0ab066d29be05d80790161299e527827c94a707d4527c82b1f0d1f2e30f86250f96303c6698a51149e294c0998a410d362912529ca6f0d36299a527ca4f0d36294a528ca4314da04cc528430d873e0ec42be42d3861a0b4a51fca3f0be2290a054c05701512b7e55e8ab90d1e2ad2553c5f10bee2bda552c2b70372076a52fc2b72159297607b8d2d06f63bea384caf7154a2ac4572870915b909ee13d833494b7297c52e834914b529fe23d849694ab0c5c65d475f873a1d7a526c0810aa90e861ce83a109891f2e3e58a7f14aa12945264a7f894e12a453f41a18ba60682550c31702f5072e18a81cb204d287e50f86990d0a2bd254fc201157106760ce81ae91d706e454b45858372161415b85f111d509ee13d85bb007d2a1630f8a838c46155253dc3a3190909ee13d860d0c2215dc01f49ff9ed615623e5ca8514f612ac527427b84f600fa3a7c20115a109ee15f827b01d21d3c7d990b904aa0efc4ff900f0932421422283f90f9527fe27a9085053621bc4ff8998943f2bcc57b868d15f127fe22289bc8f1315ec61f8788815f0c5c42f4069815e0dac03449ad87f2193c2f4462b8c420c6481341d5856e18ac0ea41cd862a188c0e6902690bf1de40bb47e795922b343478ad08ef32f8c09f47338392073c0e147278e4e1ccc57084ab15d91cce25484a715cd1c9e5508a9f094a2a9a384c1050bcf0adc388458b8b161de20e1c0ed209106fe0e181be87fb1c9c38441ff8bce3b141fe8ec301ee0ddc3f38733135a1f9442f8d8f015a015c50f81ff02a237c242fc3fd1d8600dc07b85e71d8a0ddc3f38ce11c822d946f8815109b91cce1fe8ec30bce3b141ca87e687fb179c1dd885107fa214468e85e71d8a1f0c6f88d8b01ed179e4d680f70bce3b0c428812d116a34740398df1099e0464491815d02ce1e9c6c745e78bce34741c587328bcf03dc1be85e68e6726b402e81ff0e6637c23dec15f0f7a217a399c0f713fe1eec36587531d8e1cca539c02f21d529962ce8222935b02fc42880f714ca26b47624a659d8603dc5328df116ca3e847638e4100e6091c7664a659d8603dc4ff838b01761eec36587530f621cce3998ecc93ff0f1c1e183c507923b3476280731b1e0d040498295015926b600f80bb0786311c6228ec3015a0ddc4d68e41029a287c44589eb074e0d141d885af17e126b605d89ad20ba37c40a88a65080526b605f807310a23b0c86087530d96422c3dd8e4116ca37c24cacf831329179e4ff8ec501ee29cc6c7804b0bce21340ae815f135929ce07b8341015a0f6c1df8a1f029a0544720809d1be1287e00f90370d961d4c6b290c100e60a5476649ff80d61f9a4d6cdf10fd639022c1c58321011f9e68e8a831be203dc0198379009e02fc08b86cb0132422c0a48a1f1c82363c3f38c5900e61d7426790c106ba0cd44ff89ad0cda063c5394a8381ee00cc027811914ca27fa0dfc1bf00552726323867c9227056488448a9878e375403a480381260f847cd465989aa11d421885c30b822b7c0328fe68c2b0e8c804410b8eba0c940bc817f0c92042c0a245dd89b606822c3c5d10bba142a283c109081b12ec0bd427786c2353208ac75913d6222c36582770cb101d62c38075081a3b9203aceed00ea37fc30a85071db600dc08a8d9d19c2392c3f5897b02ba132c37ccfab1fd2208a08ac5071db6045477980751bfe31a437c8c6d100602b232cc7531045103637c81151de60f5c03a8dff18d231b42068ef68c2b01d420b8dfe8a0f01d46ff81151de6107c23a83bb06ba05647024115822a3bb2257c7eb18b205540669102875b053430a4115875a3be408a8ee500ea37fc25783750f863b6c1be8ec71a5512be08a8ee500ea37fc45484af1c9643043a986cb211512be26781151dca0eb477c83d9094601d46ff86f90fd6316423d815502ba22d418e84af1db602b46ce817f12ae03341c68d2a875b045477280751bfe0f4477684cf0a0e392c45a8edb0cb234ac1be83ac8cb301d46ff85070cb10eb603a8dff0fd622d476d833b02ba11ec77683410df2255c6ce80ad07b60efc1dc809d0ab60eb2283c1151dca01d46ff8507115322d476d450791520dd42388eed07a20cec28390c0848f133c12348a99dda133c03a8dff0f863b6c123c037048d18563de86c9211516366e886c8822b3bb408a8d9d00aa291c1bb837b0b1a3b6a08ac0751bfe0454695804f005e133c00489ff1c96044c20b880f00823a2a08ac4cf0c2a214476d8377006e02b45e1855f0229185677c861500ea37fc01b82470cb32d94725407586ba054403a8edb07763bb43dd86c90d9e1ba437988a90cb23bcc2678f6f1c9611ec0ab8851082634ac1ab8119002227240ca46599dda01d476d86591a5604b46c58ee4915301d41c78eda8d87013c4ff42bd90520af232cc0750c2b214476d458d90a234aa2c3c3bf1ded13761e4803901321d644f5840304ee222a08ac4e31f620d7203ac151007213746958115013227ac36684e3020e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13543e18aa10a16161c2ec84d911ca0dac0e181b71d56077c2f68a9683bf29dc544836114f9073613d82e3057e0bbc10a85c9025d02d60e381c9056e11440f8807b0c2209ec17782e305e20afc12a83ff1fc211140978fcb00d6116c53d875f09aa13c42e78cbb0aae43f40e6886f093e0e7c138822f01a229bc2ef832b11ca077c81386fd036e1eb454b80b50be217b4339868d1695072615f807b03920ffc7f084fb057e07241ff827b05de04bc10a82e30b9313542e78cbb189909c63088255096a09c418c805889e30afc1ff807b09e23f821ffc45b07fd136e3e1850a87ff09ec17882ef00f618440f8845104de29ec3e18a35215d072613d82e3057e1f040e4863b14b2080452b41cf8b76142a0e1c0e900f6184413d82ef05c60bc412a8a7b0ebe3f2c138834509b2136c03481c283930afc3e0845104f60bbc17182f1025e1d7c26a85cf0b92072452c41cb89f616f20e4c12f0f82080452b823d066e0c5c35841c780f6072c294807b03960ffc10a84510c2209ec17782e305e20afc12a81c7204e072409784d914f621bc26a8a350b9e050c62641c9839e072403d84d90c2209ec17782f101da03a4137807d0c523f2c3994629867e0e7c2bd850a838f071c13d83170656194c314845104f60bbc17882bf025e1ac63af8a6e8ca70c6414b845b00f6072c26c83ff038e1144308827b05de0b8c17882bf04aa11143298fe1025e06a4045822f00ba031c2938a7b0a11194e22284d90c22095413787c30a1630fc4de41cb88b6071c0f8827b05c6072c3298556839707c42ab827b05c6071c15f807b1fc206a409783ff03e2095435884fb066e0c5c0e58079017623742de46b1865608f40474653839618ee11e8629825202fa2e4c23d14dd147653d8a3487ff07c415f862305360cdc1ff845b047a155a1ffc1c703e209ec17181cb94c6080453641c783e209ec17882bf10162a3c0e582bf1016073410a81f104f60b8c1ff851d057e202c0f887ff1002071a28ec621029a2a4454386b114d9072e15f880b0f8207c454541c7857e0c5419b880b00f6409c0e581c7038614721ffc2bf101607c434383ff0c422a421ffc2bf062a0cdc40587c108a201ec13d82f1204e072c0e3851d04de03a43088255088a04441ff81c28a3b0afc7f0812f08b6206210ac653042a09ec17781f1057e202c521421583e209ec17782bf0ca61f0422882e305e21d3c10a8ab115562abc34c86290b91085613d82f105de07c4228874f057e194c3e082e3042a2b3c579851d143e2be485a863b0f41147618a8337088a1cd47ed84a30e11085615b827b05e20bbc0f884510e9e0afc18a83370f820b8c28e862b088a1cd47ed81b709461ae434c8ad915c6085455146b9856e1ae485a451d8e9e287c85a851d0f461d342e4465384f60bbc3298aa904f60bbc0f88ab905e22aec2f687890f52409415b81d70f2f0bc41778abb036e06ec3158ab7157a188c3429027065601d2329c45103e209ec17782e305e20afc329474f954e17b456e46538ca6080451e46538ca60cdc18c8075107224a4342874e8ca70cac11e87970ca624a61008ace91ef1e843c446538ca620e61008acc8ca7194c1008aaa8ca7194c494479795e22bcc55786730f12194e2f687a90f461e5c3a6820115961a6428e86530b6618d42c0867e90170c5411883368f830c5411983368f130adc3164735863212ec2e7868115421d6c097472d80f604a46b146b1861e162447b872d203919ce2f885ed169118ee31d830f0e8e08043398abb0b12073457745c98c72194c55385ed15b514765678ad1158e2b3431b8aa70c52194a1ffc33f068a0e7c3c4850a86b72b241008ab483e309ec17782f108ae117424d41a3807a068a0f1c0bf052602ea054c317062a02a20dfc7a30c5906863d487a30ee2202c27485c907fd031e1d483ab135901fe0568ed680fb0edc41c402b876a0ebc015407b83c604a415f827b00f6116c22e82e305e20bbc22881e31f9607c41d7851d00fe15643af847b08ea2a842aa81cd15ce09f42f5835b00d62b940d0807d0e6a188c06341a1857e09ec03d845b08ba0bc4177845103c63f2c0f883af0a3a01fc2ac875f08f611d45508555039a2b9c3118ae50f82031e813832b1d0d01fe15f807f03ea06fc06381a104f907c60f1807b04f60bbc17182bf03e2050c26a85ce83e301ec26a827b00f6114417781e306b601ac57282e31542116c22e86b1065607ec2ac8555047a188c52981f1204e17ac39ac1b70e69241e54f8acc8e6b1cd47fe8a5b00011cd65288e3c8d6301ec55081e304f60bc417784510ebe0afc358833700ae0c5405846b180f6078c05d8ae508b6294c74345cf862e2b84525451d88f611dc06841f1857e04a422d8a6683c709ec17882ef00f6114453d8ae505c60afc12a812f08b603a4137827308ba11140f181f1066e0a6c18c82710ab2155428c85bc84e321bc4d641f184aa0afc13d807b05e20bbc228845b025e03a4137890708ba111439a84d505c6078c1398a7b15ca0cac2ac85550b9e405481387330a3a0ebc4d641e38f0a0cac11c8f7d0a9d01ee13d82ef05e20afc24d80ef025e09ec17782f109361ac401e807b0347078c0ce407b84f60bbc178849b0d6200f4077840908ae11540d183b5075e11ec23c80d100f609c20d1c27b05de0bc424d82bf01de) (ReplayFast.packedGroup 6 0x6f42c5425f94f209e454d8b03056a0b1c164880b1622097c5a3849b08962c5a24dc5f909363db212fc2b505e60bc456a8b1701aa097c24dd0112159112e10082e3163d0b262b5833284f3117413c8b1701d2002c22b81231162126a13cc2c916060aa413c845708962cec59e85ff04c6139e7ea8714859315245a2845d167e0b1c22b85430a6e112c59d8b4116862cf41648573066d0b2618a831716222bec50590b684f3115c069845d167e2cec06d8ad505920bcc2258a95210a09e419a8b3d15f60c5418981fb0c3a161c5498b11163e2c0c3b681b905524272164c0d3058e2d1c27382a9160629e411b87190591139e2738b410a762d1422e8b3f0d3e2cec2ff85aa89cf139c59d45ab8b7e415c7b644e78bfe3db438983810ee21ee427385c70cad165e4e784b08b0f04040828a9b08962cf22b9c23714f115ae18a83131622080458f45258c3a0a143b5842a80bf017c058451d80da13b2279c2ab215513c606d80d7103513960a884e489db17f442a44e18c3606f402d44db860e06e41578724897b157c2da85a2896b042455044858556257a23cc6251fe10fae1ad880283c32ba432c417380f6115401781511ce2376c1be803f08f21d4c8608e7703c2208c0b98e6883c3134c73d417386fa00840318c1320f60fac1e385af1cf2086c74c88dd02e638f410d81e11f1a16ac12044798df643d471e41cd8cce073222ac45519fd073651a81cd0a391156683866719fa302c67d441188f2127a207cb4f16a21a7459343ff863e0b821fbc5b100e90fd66308c73081208fa1dec6250c460daa1b7c4f317490d56452904a80370eec23b8479114a0d5420e83a9076621bc28d84e100360dba1dac28d051205fa1d2c0db04c50e4e333851c86b711dc1da83a90dd90d661d8839f04b215ea13dc45d011909c622c896084b70ec41cf85bb0af5096632e86630fed08be1c2840f20d908560de858f0efd0816336889f0b2e0e6428684ad084643920f8c4810281077e0aa81d588f61fac064817e839f10bc84440cb819601040ac826f082203ea0e6c3b31532387a0e4c0670a4a0dba0e1c39310f5011e1378046835309341848f91027d069e18982e70665050e1998ceb0626050a0d2ca6f017d05de2f883ef0edd04fe2fc8f6c827b0b0430388910f3d04be23f84be823f0bbc5ca40ef8c0e29d2076c607058209f2074c0eb05de181c69840e382060fbc06c842912b6047a068c9c910e615ea063c379004103061bc908080f7010c447807b04aa0ef461940af80f6010c12c8c32810b095c12d8481010902a64d089e31671025e03d85bb111d020e404807d8d22200203dc04318a901e625e8325021e1a042ef843880d31cc40068385125a0e8c2b3835706b20fd4452405b86220404113405985360cda015c7a50c59002e005806904f60bbc17882bf093603bc097400b80b601f4055827b0656031c15f880b00f2020c005826f00f60694396806909c60bbc178811304ba0954015862100b2136424d8413133231841fd843f073a0e941cf836d096a030404b808f06a21ce437180e31c3a207c712408f82a23852015c05b00fa02ac11e827b06560b8c06382bf101601e4041800b04de01ec0d2872d00d20bbc178802b02ee02bc0bf813d019e43f404781c30c9e10fc53d402b834a02a43bc81c7005502a605480d10812126a054c0cf0286121487e808f8c2209547d7805880fb016c03c82bf04f6031c137806900f60bbc17182f1066e0a6c18c802b09360fdc52a80d0805706a40d2807d00563f4202dc00b04f6031c137872d00d201ec17782e305e2095402d829b062e023c00c813f13323132047c1a90116115424d405b857e02a413d82ef018e002c137807b03521cb403482e305e2095402d87790032415202dc49b08aa071c047400b857e09ec063826f00f606a4396806903e20bbc17182f104aa069c21f845501d202a4045822f015e016c02e813f0c56130c393800b06561f2c047400b866e0c5403a8e471dbe37e46cb87e715be00d4102800a81d30afc13d872d00d207c4405806b05de0b8c178890706b603b455d85ed01d103b6483835b01da08042f68ace8387292425f41a7857e09ec396806903e2070c0d3407d835206943088255096a01f401580b48387202c03582ef03862bac56b8aad0b0a2ad20e1c2ef05c6241c17782f105c61d3c07680e8834f031c03d81a90e5a01a40f88255034e0c541ca84610c4a023a0d3c27b0e5a01ac03481f105de0bc40d340a9815602a419b40e985de0bc455d8aa90f2e03a2076c201159e03b455541a7947628e45228a3f14862904076c1b901d31a6c0ea40c780f60afc0948fe080b30954813805903a102d632787f680d301ec0348d63025201ec03482bf034e1e140f482bf00d209ec03d81a70f0a0cac6b1845b016a184481385d909b502d613d82f105de114403d80690a7e1472034c45b039a0afc13d82f108a202d43e081c901da18ec0e1826f01d20b8c03d856b0c2209540e783371f820a5c18b85dd09da14a42228129135a031c034802a839f02d42dd81c2839b0afc13d8451016a0724076826f00f6070c2b986110536176419b845b06ae073a0e4c07b03860afc27d8fe0838f05340a88bc083870afc05a87c1038e0724228807b0c2209ec17782e305e21d7c0e6826f18b218ec094845b088a)) (q (ReplayFast.packedGroup 6 0x9540f9801d0c0e1fdc327867701da40d408587c90fba1f340998e5e81db0e7c15d88690f960ccc00a83a70762414c12a81f3075e00a400e880b046e169c35f893b0a56409c05b81af016203b40848790828707bc534409f84b607cc0a1809e8f970ec41d383152209050e196803e813f096c19f81f301121624434809f074e0ec40a187cb0e1216a4100831906660b944aa869912b11f2e11880dc813f050c0a481f3064e096c044833f058e162479884d30f96082410c821b066636c40ab809f1cbd1f2e434825b07620e9c2d385370ffd162679885b11e75050e3e5814310d202242fe88190b111f2e04488690f960054013881501f6115c31488390bf92056044833f0b12139443a869f08ba21823e5c089075e0e7c19f8015004e03cc2c4814309ca21d434f88610e6b113c24f4143858e187c1d883af073e0e9c5fb8143102a1f2a2c4c86904b6022419f808f0c5107ce43483b1068a0cfc00e83a7068207cc19b8297062a0c6418b85a901621cd42938905122224042c48ed883e70cd412d8029002a07cc74348ed92723fb451548dd919623e4493849b13e1234626a817a91230d141a1823e90d3096c42ec33f0001215e25d875c90730cfc2728819802a009c079845101f51ffe53487e7867e3a823e9c7d30fce27d434289f08fcf1a3c34d8a328fa728ac517868913d91f2e31887f68b370d141a0859b11a11e9617c854110421ee4046806d1a7517760998e4c84b71e94186833f04b6312c62485dc8f732604044817312f214ac34f897512da0d8422189688f4b0cfc12d84fb1cfd0be64b082f90a8205ca3cfc2f902e615044cb42f98a7a14ec33142ed85da267a075c4f709f6005400e853d011a0be417e82bf01d609f23cec79d14661a5c4f8479d8d461a2c4fa472d8e5a28ac35489f08f2f00a400a84fb03611e1e06c8e008f0b11344db477985722dc23b8ca2f0d1628aa3b7c61f0bb91d3e19288e88e9b0224396869d0d16419c5174739811226044be86850d362614833896c8e6b3b641068d908e670a6c42447278e621c9c46f473191ae0b0c4bc472d8d3a1a8c4f647278d32236a392c6210c7e1fda09fc2a7027d1c661d883a70ae60b0c3e085ac8e2b266c4cf868513450b2616488ec8dc71b8c46f408788be021a389c54303551c2648289090d32243235cc6b914291b8e45e869d11b51ae6508869d12e9198e4b0899b0d3a267a12dc3b10b7628d412d44dd89ba289c50e869112f1096e2dd808907620cfc1d3825b051e0a6c30f8621192a414c65085b1144e2874348833312f117761d8839f0bb9096e19f83a7073e17941a283b104b519761d7839f08ae117424b456f87620ebc163856f066505ce0b98a21143a1a744bc4653816e03743fe45fd8bfa27b44f8869913d118a643a886d0d3221c22fec5fd14421a9451545fd8d3e1a6c50e45dd868a008c1d3884889bb137434a86a7145d13fe27f86950d4228ca27fca270d16288226ec9850d1a25f2176c06d107d05ce0b989810d3225f20b9c6a70d4228aa0a9c6a713d9037640086991009022619f81530112351479e8ca5194603741d8839f06ba177412c857b0b5e1e7479a415380ea0d0404481530ca6008417680dd1ac23f7471883b1075e0e7c00e83a71eba04ac7b3811704361b2c8548417016216a4485908b1f0a338c0b942ed868202240a9865301ba01d401085b902563d9a0a9c1530b7601d20a9c07507620e7c2bd80dd00f6054c1bb8021025617f412c835c82a70ec41cf857909f63ada06ec3411ea201d41a082ec811301d41a08153067e3cb401b8cb9196e00a400a80ab00420dd404481fb022604a471081510f761b3437087371d5e2e3c0d584e309fe0974698835101ba0fec06186631cd90bb61d3839f196e0d141d88cb904b7008c424825a82a70d740138c7b02a60f0c19f82ed1c3200d43dd86cb0ea613742d783e90cba055c7318ce11b6a02ac03a44dd867e0bb41d88a351e790bb60a983b1073e0ddc17685af0c52054426e89eb09c615e41498dcc8c5316bc1d88a351c610bb61bb80370786010c1d7839f068a0d0c81c888b07f605240a88bf50c51054e03a833f1e6a00dc0558dc319c239d402a83cf1992332c1d7839f004e0d740a98e2902a21eec5a686c902ba1b540a3814105da3e4c7ae8fdf1ebd054e00a80270252054c3ad89ef0fed1ac6161856a8cc70e7c1a28343047e322a044c015003a022232ec33f194a328c1cf834509960fd232cc86906c221722eec33f194a328c1cf814d02a219647318e190fee17742108c8a8cb30cfc1d8839f074e05240a688151cc507160e285268caf1fe42c488088ca73d441bc8d6084eb09d44b2463b8402243214fc3b1074e188c14d829f0c421f4a315c65b0af517f61d883a70bf918a611f849e822b0ddc1e78115206d17f68298cdc8bbb0d1419f83431946329411f45d9851a1c622e7c05d14e1172653087508b8f083482d45bf8b623bd21fcc3bb082641f21d4c0271f450db60068011085e0fe41d4836c890f121c2498fa288c3187c23045ab932a1eea2c5c63f10ad161e06c84f28ae70b0c11c8fc088970bc415d823306610b26486869d121109e62f8862c84bf09e454d82c70592097c2a485430a6e2d145a08b430ad62c4485b844b0f0e2d1c46c82f1162e0aac85d456b862a08ac19b444b8bea) (ReplayFast.packedGroup 6 0x224099872d064e05cc34e8341064a1d3442b84bb00f240542c0859d12aa275435c88c705922c241278639037a13c441d82b102060a14391876b0a0e12344dd450782061a7435083270bee0fbc2e6842909ae0d843cf8a0089e3022419381730e5a04cc25d8325202a1ae40de84eb021204c40bf86bb01361cac386821089d70c9428344e9864a3dfa272c3af073e127a24cc09f011206cc4d5853b08030d244f04397813e150c2a4827393fa0d244db40ed829209cc044869d0292022439683af073e127c228818f1075029e278892101aa209a04fc0a70292027c076827285eb1e744c289810d1225b2175c249130a1a4c4bc40ed813e187c1a2833f06861e9407641f3802a009c22e81f285bb117424c4273875e0e7c39a849c836706cc51086ab13e106ce35086a313d105f6306872481f7241c420409f814e052407d83af073e127c0538149013e03ec0d98981011225f434289850d3625b40a7841702f9096e1d7839f093e060c2288820845b184c24f41b3814e052404480fb0e5a04cc0a78dad036603ec0538149013e0bec11641b3814e052404480fb0e5a04cc0a7809f02fa06cc17e822d814e052404480fb0e5a04cc0a7809f02e60cfc11690670b723b0a116c33f045a1a744aa85dd114d08b619f89590bba22aa0d9c34506860b7413988cc829f0ebc013814510ae0502099c7710d3a1a4451940fb81f604cc0a78027014e05241d7825b034205140bec33f09c9053e12d81a102fa029a099c0a7029200540138fd7026504fe310863f012e1fda099c09f02662464044825b013e029c0d9833f029e2614347896d0916259406d813f1c0106ce19f8c9a829f18fc3108345067e0d0c11f87f70c16259406d8e00826702241a286a90d221a9c099848b120e27a4310863f012e0b62099c0a702920ebc1cf833f093204cc7008149075e0cfc013814f1f0a050416e81b30bba245406d89448367221406d889282670ebc1cf814909320d1419f8343004e199409f814f0c423e14466823f0282025c60088a3026625420a7c9c301b624f209fc345067e0d0c5ea879081f7029c0a4809f01120d1419f80150686009c4be813f091626ec0a7893501f6036c5ea8bd30365053e04480a7013e25f409f848b1376052412d83af068a0cfc1a1802704aa06840a2817d029e20ec06b8bd5036708fc700414f8c1a09541a2833f068634c411f8c03029e2f520d0c60d0c8a0bac334417d82920ebc19f8027028a05f40a68e4c82fb0cfc1378ea0827f05241d7839f120e27b4310863f1252025c3fb860b0931029e04f8089068a00a400a83430f0e08b43f380a705ea04fc24989070c4218fc0d089ed1252025c11f817d03650686044809f0f0e08b43f380a705ea04fc24989070c7e188424a834506860acc35486a713d226ac04b85f1047e05f43c081a10c5904fe396848d14d205cc29f85330d720e5c3c1874b07021e8c2008935027e28aa200c69d121e24e21cbc3970d3a26fc50284d70be213a21cbca01145617d427542f584b60cfc04480a7013e1e1c11682f50801092643486ab0d2a27d2053c0ed0fce029c01480150e2606ca053c85d0f0e187c3f3809f04b60ec41d7839f003a095430382e90cba1fdc43a88070c9e0e5c0f782410492225405b8c8d09aa029c21e87da912b0ec41a283a7068207bc12082491eea429c44a80b685eb022424982f50c1a400448341539252054c4f449298d561aa450e4907920e27d434889ec920f1aa434b8a2e90d3289c34b89e890bb187c1a2833f06861e962f2823e8f0327843548a00880300040b9422d8fce1e1c01480150f4a1004434822d05ea06ca200c25b067e1004000822c89d7135c274422d813e1e944b889810bea1e1c044897902e61a7c4b68443091a25a44b283ef09d608b43c044018f4a1e1c04f825b0112124c24a896d12ca10044bc86930d4a26142c5897c8803027c4b885fb04b60224200897d0d1e26140d0863f121e19a43068918880325c42fd8029002a152429781b112ea03bc26b80d309d2277c20047a58f0e027c12d808910ba1e9424986090cd225b431f89850d261a3c4bc853b12f91e9604f8089067e005400e834110d205cc2a1865d0f4a22f242ec787013e096c044833f0682241c17c885d0f723ca2483c33f05ea050c76b48758052005429d8549035d211e1b0844313950706191859d03811f9e12d87e690730d1419f850b0a8629a23c3c09f10a602241d78345067e0d0c00e83a7004e20e43c388710d521a44353886110f221b431090191f0a025c0588141108e08fc726815f1b3d1e1e04f88531072096c04483450686187c3c388610d561a5c4368879012e08fc2c54787813e214c41c861f068a0cfc00a8343004e122c22e80f510b220342f2823f01de1e1c427483981120ebc1cf849d10ea127c34e844f10e1205650e8a270d0a28823ffc68f14391e465e9823e872f0cfc76b41f3889e03d204fc86904b607cc04f80ed067e0e5c19f879102863a823c8c3af067e00a401382e305de05144368ea119aa139204fc09f10d2022412d833f0b120e9c1d890530bca0d141a1823f01db096c19f8f00813f21a412d8089075e0cfc013809f057616243e5833305c60bbc0a280ed0c52053472f40ed804e027c15d88690112096c19f85890f960ccc17783af05c605141d383b120a6))) (q (q (ReplayFast.packedGroup 6 0x18b43d081d90702237c0dd83970a7a1c5417a837905da201428b82c51016163c486439794560ab42f9862d0f4623642aa845b130e20fa1c0c08903ba19ac1128815013e14fc2a58a0506921c52184c1dd011219ac1128815013e14a41844331852e0a2c11e8336861328141a48531133d0bd60ee8a2b0be61e243d49025055a40c2112c68d0d0e28aa0eec66b0112077411282f5089e0c2415383311272027c221845908ba27644cf883f06920aac50285430a56237c1918a14854f113c12a82a686630224343822505ea113c184809f1266110c22c845d13a2265c41b82730556150c29588d7141a0c8e036836101c50c264df8687136d0bd617a86870d1227a217aca210d2627c2112c5470a760894502866b013e0ebc00a801d074e0d044cf8349137e0bd4297854908ae10f44f88a1511be023417689d9097e12941b08d48844b14ec04b81dd0cd60224344822513c2113c153845d0a7624ac22c8991089e26bc00a801d004e0d0441880f901b214bc2a489f9011a233c036884719e908962a380890d1219ac30c83af002a00741d38341044a0abc17a89ab08ae10f44168549138e12fc29788cb011a040c4f2806d056a0d840dd909b16fe35243c686710e450bd604b81dd0cd6113c153845d089e110c4d3853b05ea152446242f5904e00a400a801d0682074c03681b1011a34441b0852f13650abe4c7844f131108960448689012e0774163866b013e0fec1a4898f0a5e15244c988c1054e2474112844313150896154809f069217d431b83ef044a0e047b642a78c3e0ec41d78015004e117430387f70c9e0c4c1718b6101ea03ba112c4d70c321e342e68215049a093c478891d128608cc171833083bb19ac075809f0112260417a8687089e25e44b281c18a7611644b8813386922582075c09f01120c9c075866b0d160bd409984ff08b2113c29d8101933e03c64df8349140903ae0758a33011203c41938a2b0566040450285ef03821e2c0da41c181d628cc04480f10e5a0c9c51582b3020228140e08663088227642f7861720ce3dcc45589590612093c0829017011205cc0d9854b0dc50706515809f01120d244df8b710f421eb40ec8fb5036a419c4558f7312b2070421d89d88383185c082909d036f02241a28341036e149c35c81bd06c20b2421584a3214d06d60b985810b3a166416486b9032706f43bf4101836a022419380f101d628cc0b985290d721cb451582b30202064c37181b30cc60c8c2ce89730d06419c32584a3096e22ac4ac89d90612093c1b081050a4906d6044832701e203ac5198a2b03261b8c16482b3215a0acc37e87ad0c5a0d141a185eb040223344ac41b382e606ec0dc86b90b360b220c9c0890a7e05ca080c0f101120c9c29e817281e303ac5198089068a0d0c07885430c0614ac29d88df119a28540d982af0376256430d844308ba093c18289d9107e040c11386f503ba116417640f181d6027c0448a0501e204040d940f181d6281404f80f113e2040622c899f0692113c4df40f181d6281404f8547133e0d244df8457032620fa076c60501e103ae044834506821a8c07680eb020206d4430879d03663dd44b9853b13ca17444f0854911960abc0dd8547131e126422b882d00da13b449380f1858203c443a827c836b040407680eb013e113c11281c108b2166c18f8443064616744b990670d0618d432584a308ba15240da81a906120e5c46289b3104e269c1538944872f0d2446789f91062272c4a582a7855e06ec0818361049e14920dac8c113122644412898b1286264c15781bb0bee040c30e83ef049e0c140da41c1844a0224350809f04e60702112c0890d420c9c1a283430a86180c295845d0a7613fc4db88d7106e283422188cd055e186c0dd89d112a20fbc081824f060a0a143b5842906c21e7a080c0ed01d60224350809f020208942278397054e13fc22c853b063d0a9e04486a1013e0ec41d3844310ae419c274863508ba1164153852b0a76169a153c581054e265c46089891322262c4a185990bee0fbc12784f18f9e264a153c2730b3213c41a488fd119e27e441889cb054e252a278c8f3118a26cc41389a7128a0a9e30d806d02060a9a1cbc4590a920e5c4cb431f934628241a489c2844b022435183410f3a06cc47c8079138e152404481b311960abc0dc852f0a76151c4f289e1131e12641b084570a2a20b43c686fd2161040607680eb01121a8c11281b311f2226c2a488cb011206cc3ce8345068614bc2a389e5131e186c24c84570c0a20b4466810100da2524153c24f09b5089607680eb044a152407680eb089e089429d8459013e14bc15389af11fa22744c888cf13f2110c15781b9139604141f78361085211743b4883105d3409485842a78bea0a9c1a482e8854f230447882a713250ba647988c513660a9e15781b92019089607580890d42228c22e8189106d070622c8996835322741a4889281d7022434e832710e205cc396813309e2229c28380eb12aa192c3ae831f12e612dc33f82c913aa166408286b9037a04cc34e87c705d224d415381a881d7022434e80890cba0b442ee808902660c9c0b9809f07620e7c0e08801046a089405681ff0afa03ac05f45dd864e177232ec133064e05cc2ce85dd84020b22283c08902e60d141a0861b0c3a1ae44ea85990a4e12dc14b868289e3) (ReplayFast.packedGroup 6 0x5de47e88cf026624aa0b9c8c511e604cc49040ed889e027c2a1823701c71fd43f283490fd102d601582c7035602240148015003a009c05a82251f82038c11b82ec81c700ac111860508ae03b41638089035602d4112861f06320ccc03d8359068a0d040b980e31072154c7ba81770d3e20dc46b89050556126a0bbc82d055623720b9c39f075e3f2209dc401135503b6229822281c7249c34f8932816b00ac0d583af073e02d407680e304bd03b61638fc1047a151c3f240b580560b1c1ba80ed027614ec04b861f005606ac04f83b1075e0c7c49e860505c602d209dc02b075e0e7c18c8fc1066608f47e487d881db0dd401582c70f8214ec0d5809f01da0fec1a4831f11fa15cc09988ce81db0dd401582c70f8214ec0d5809f01da115c18f88f30ae604cc46240ed80560b1c3e0854901da205c40981338552126a076c2ab00560b1c3e0853b03561524297813301da126c47e413391c63f0407fc23d0fa103b6155806d09da01e60dc81bb120100ae075808901da2464015807912da1a7c4bc853b0a5e0e044b8897510420aac07f8549117a06ec28e40ff81d600ac03c83af073e2584071c453092d01e601580eb01da246413880eb00f2110c4b4844f12ca027c1a489710a861ee445e845d0552208403680e280f3113c4b281c1013d00ae07580ed123217e412681ab130a02241a1834102e625f434d82ad12da03fc015896900f210e4222888d08760a6441089650d0640540c0859d0d721c3c27082c88057022407581ab130a03b448c85f902e625f4156869b12da03fc3ae89410c7204ec099873909d6167409882c9061600ac35d4133827603ac4be808901da24642fc8173055a1a6c4b681330cc6027c446845112ca0d244b885290d720d842d083e30c5904ee04480eb0356261407689190bf225f4156869b12da03fc3ae81330cc6027c41089f312ca24641a0848d082e214c17d80d50276380a099c44112d2116c226882112ca0364273818081ff03ac044897d0d3625b407689190bf206ac4c284a3096e12ec4b4888d020a03fc41081330cc606cc3be8176836703ac4be82ad0eca23640c08177889a2592099c0eb12fa09341568133128205dc3b587ab121d05de075897d020a185c044817303562614215836112ea21ac2cc81b682670414075897d0c2e02240b981ab130a0d141a1864b119a3dcc4b985810b320b2435c8311037a1c7414289cd0ed61dfc3be89710c1e259207fc0eb03562614044897d0d3625b425b89690976223408284a301da246415684510e222592076c1ab01d626143108089068a0d0c12a80ed12fa17b434d896d0266214c0bb87f7119a18d44a081b312d203fc25184bb111a0b4c08281830e5220843b384510efa259207fc0eb06860d140d5898502ee23344a0824f01da25f42f680890d3625b4099814f0c2e05cc0da888d0e720c9427581790b0216742cc817b1042026c16486b901fe0ae418581bd0e1506d607580ed12fa17b4044869b12da04cc12d8852836706ac075898501da25f42f680890d3625b40998853068201e4222888d030620820bbc0eb01da25f42f680890d3625b409983af073e08b2099c0eb12fa02240d58985091a25940998663088225a40bb85d10c2213a44b8888d020a116c41082b904f21c443d084a303b206d433e417792fa198c22089690c2e05cc12a8621068a0d0c3fb88cd0c6a250412782f90a9614c44b886e30d72135c15b8177037d04ce075848d12ca03ac4be808902e6027c1a489710a7e1b8c0d98a9681db03ac04f8089072e03b44bc869f12da113c221845d08b225944b4882112c20d241f7810312e2150c29587b9117a25d421482b503760ba43b440ed813e14ec2a380ed026625c21cbc0eb01120c3c4b6869f12f2151c4b080eb013e0ebc1cf853b12e20d244b2844f093904ce0998964870314ec4b8809f08ae25941a4845f12c10c3e22784e485db1ff434f87ee844b289c34f89f484470ebc1cf849683bb0c6480d41ab81d6022433581dd044a2054176868512fa0e0404486850612088c1898935005200540138335066e0b9416182c510e206ac41d80f301aa377a111c0890d0a255418485d9126a0c3c2fc824d0c6e18641a1834109fe242418a859b0f82284414582a505860b141cb822311b620ec387858103761d1c33a82270946040c21c89d489ff02243428499840225521cbc2a51ed90e060ee80eb01120bb4342897d0cd6089440a809707020bbc5b082f50c220c3401f438185760224342887106120cdc2ec83170016229c0c1883a861308f440042e385760c4c171833285db02240ee866b044a2054075898105da0c24177838106690c2627281dd01d62604044866b044a20541848381847a2012184c66b011207741128815012e03ac4c082ed0c260bd415d833685eb0ec41d7829b062602d2176c1dd145603ac4c080890cd6089440a8939055a0bb41618533142a14fc5028b710f42076410a856b12190bb646f82ed137e077449c80890cd6089440a87d305ea113446f8a0514560ab42aa8b710b361ea4486902514bd0bd617689bf03ba28ac49c85f3055a0934044866b044a20543e985290a7a285438a81bb0c32114421d862d107e27643d0810306c20764113866f0a2d0bb60ee8a2b127217cc15680eb130202243358225102a1f4c04f8309142a)) (q (ReplayFast.packedGroup 6 0x112c7ca87d90f8a088e4c38feb1f79088604f853b08b2038a0f5c09f01121a3c34988010ffa14ec2a380e2835706ac0f540ed87f600ac3e880ed02ee202411087fd0112027c34688010a9a150c07142218a7e027c2a580e281db1f4407685330e3103b63e883fb0f9603b4161833681db0ec41d382390456169c296853901d908761bc821c8357128c25281ab0fd908761bb8d2283d712a43e641e5868a0d0c12a834a838b0d141a081c483570d0c1a0810f087103ae075800b1301022e00581ab1465021e00a801d010e022a0eec4a713b9042e23b810a83a30ecc5e8411786f2045a0e4c4cb05d507063018838837f00cc56241b78bfe0e920dac6130f6d031619380c4816b1a5405a41b3806e0d3a0c9c5f10f11060e26a81ea830308740f2406780ce23d20bdc3d9039105de18c88e8801719440054173805e204209ad0fd140504ce23b85c4823f026c09a410b8bbe2692084d0fd10c503761e1888a818b26844f140b58b5e26d203cc0311c19016e1e38dd480572014005c02b011202d400585fd00f208f402d40798056022405a800b0bfa1f4c2b98fc105760a94145831914ca01e40da88da80f31a6c46e405b8052005400e802710021a6c3f7400b8016116c02d802b035601e40848843018a0cd406e82e5030621e206ec1ab005601e4084884300b6031404f895d030621e408583150f82037414580ad0441042e1008910821300ac02d80b5021205cc19a817b021625541008908821700ac05a805b021205cc7e082bb0ae60a942f6800b00b614c429e862d061a05dc3d087a30b7a076446c85810216234c0c988b28217131c7b6892e821315cc11e8233023d01e602d80b5005601e408483190ae6053c5b0810b047a20043e88fed0fb1042e0a781570669042602d80b5005606ac51788af018a0c5c19b82bb0dce24f207fc82f015901e602d802b035601e44578317018a176446840dd80560cdc147833500b6025c1d883af073e0d0c172864f07da15f2062c23d101101e602d802b00f20c640ee85d902e610344408201111101e611e87cd0b72419a02dc00b016a00ac0d58089003a016c18c8441018a185c34c89d100f2037449982e316c22544314824f08b620dc15c81030306228c83384bb0b02042c04d9035043608dc38488d703723eda06ec0c50016022434c80dd08b620da06ec0c50016022434c890f0f4623642c38784818b022405a80c50e1206ac02d802b07620e7c0c040c5816a00ac06282311001031605a8a1d0112031403580bf01b9031605a802b011206ac02d8319066e0aec49a85f906820d147ba8a1101d60b0c39381bb054a2152005c0b5005606ac04483450682002c02d831901fe042419b82c3026603144844133816a00ac04481ab00b60c6419b82bb126a03ac1618727054a126a084c0b5001603fc0158089003a0e9c09988db05860422099c0b5001603fc04481ab00b600ac1d8839f03a604cc38481818af600fc24c817b8632192c17082e5029d04ce1a28341018903fe0158089035602d4005805b068a0d0434c80ff11ae0adc09980c50e1104ce24d820112660b8c4a840ff805602240d580b500b603ac2f68699132e01e407f801d074e042611b856b1f3a07ec32940ff868a0d041628731106e40bc0dc81bb0e123dd4506407981121a6401581ab016a016c18c80eb066e0aec3988fed1265016e5178699144d002e05a802b0356027c04b800b058608e42b985330ad60cdc5178a1912220c5c18982f50c2e17b40de88af12ba14fc18f8613127a0ab44358180801702d40158133001614a403c88db11a603fc2f6861706323f042ec833502e60a9416282bb1166204c45b81bd049a18b43d087a300b6236443e84f3097603540bd8157109501e603c899b056e1f9411e8fc102e60aec478849b123901e629483190c42025c04f8029003a06cc16284450f823f040e8823d0546042440085ed08a201e40db8fb511ed06de7fe83790fda1f342d087e8836714a40d9883b056a0c247e08173057606d6484849b126906ce2f682b7036606e40da8fc1205e0aec24d881a836b08f481787c4836717b40d98233102e24040dd902e83673f0415d81731fda239a0b9cfc105160c64532400b826602d40d58089145e1c54471800b1fda24f2005c1ab016a28bc2f6809700560ec41d782bb05c618443e0864f12221fdc0dc82a1001606ca099c0b5005606ac04f8089026628bc18f871511c617b40b987c1122206e422881b3a05e210a0c0c451108505ce5048a2f11c60b14421877900da1ea42aa90250b362a944884133816a00ac0998173002a007401580b502660b1404680bf02660aec40086e70fb105ce01582bb054a08f411987d10faa126c3ec41338f823f0411e811f90021f443ea85ed11d503b6071809e816b00ac0d5809f058e02d422780ed0a76116418f8fc1047a038a076c0b5089e00ac163861f0356027c076856f06660a4418c87f70c06116418f40ed816a116405a844f005606ac04f80ed054e097c18f89c3127a150c295844308ba238c50c89dd10860aa419140ed805602d41638fc10c3e027c03d835901da0604227811f01c602d401583190c0620e45b0830e823f00ac16380b5089e027c1d7839f003a0e9c40580b70162419c865852b093e047c0b98177069223c446081331239060600a801d04f5) (ReplayFast.packedGroup 6 0x1ec0c9412f825e05f400586e7145506162fe808882fb002c49c80eb063218840f2864b12b203b41a28341011205f47ba82010e1105f615d802b066e08dc2ab40ed8056025c076823d001605f40d38a2b0356061449c41ab812e069c0d4c00b0ae63fb446f417d81da002c015823d06323e540be883f1456281415c87790bde1e8c46c81a91eda24e20d4c02b047a061615d8fc082fb00ac076823d06323e5404b80830e4a064c2f5860d00da06141a481d9044605f20c2c6e7124103b604b808301da03ac3928193034e3e140d4806d04ea06ac249818510b106ae04182b30bd60d240be862d0f4623640db849310b20d2443240ed812e03b40d380ea81db06ac041809712e20d2407689648357025c04180890e5a1c940c986090f020d244d586a91375069e304872481db064c0754083834e025c07680830356076c11280ea83b7020c0768961131e07ac4cd41ab92c2263c4d186970111069e07689610106263c116899681db020c4c781ab034e076c18c8f950442265c0768287066d088604b87250c16180423541db834e06ac041898f1346076c04b80890d1e266c30f85490a7608841788334844300a400a81b1066a096474341db9346020c4c781db132d069e0d5802b046223c4822822081db1c9404486010d4a266a041c083132e03b44cd81a7134606f63468088834f020c4cb81a701da06f44cd42158c720c1435d41bd805602243538961046e0b0c7e040ed81da268c00580d5133d03b60d385371326186c1658083132e00ac005899f08ba2094044854308861a544c8898b12c2040c11b86b101da0cdc478891d060606f410a824d0909069e0d381ab8016267a0d3c1ab1336020c4cb802b011203544d1869512c20b1c40581a711e20886100894281ab180406a40d981b22f7a0d5c0830c4e156404189970112002c346899f134604be30480d580f61c92041c0d5118204bc4cd82b70016267c04189910bde18b43d490251336230452f88f10b361552097c8c10056025c26583450686187c29d8443055e002c4c8898b0bf6267c1f786010bd219144a1812f046a0804478412f8016267c30f8097025e09640ff412f8016267c30f8097068a0d0c30085e90c8a250c12786350a7626442de85810a5e13c2071c02b01b708f405f40d581aa15244cd40d58a6600ac11d80970016267c041899101aa258416183350e320cdc2de829b04b103562f7800b133e022404b82b30d2218b44d187a30e4a236430688c91239020e01580970c1215c4044872513461a444b0807d847a078a036c0db137500ae03680d501c601f43f4806d012e00ac30587250356020c04440e3889e088206dc99b0692280203ec3fb013e036c06a812f08ba01f4071412f81b603541248443025e01f41fd81ab013e02243fa831f06921a444cd412f81aa00ac1a183410c7e098203ec1ab011201f4036802b0c1204ba124c0db07f601b406a822108cd076641283491061036e0d580d508b2116c06d82b1056620ea06dc02b01b6076430487f483b306ac036808903b21a4429e8a0083b301b404b802b0e4a14f4504417d8c12183449540db81aa00ac0ec817d01b60364249880c82fb076406a802b02fa20ec06b849310e105f60d580890d22092403680970056206c0be88428493035401580d709261f220ecc06d012e00ac124880104b60764392425b811206ac3488808849320042fd862d0f46236485e406d81120354036802b0fc21ff412486a71f0a20043e6845d03121f12124c08900da1f843fe8695101108e612a860d0bd108b6355808883d71aa404440d581aa022209fc345067e15c428540d580da04fc3f080d50fe1054e0a9896d12fa1a944bc413f8056180409f87f083930724124896c83b318343ec41ab80da1f8209fc06d0fc200ac35586970ffa04be09f880881ab1aa4400406d805601b419a82e70fba03540978337062a08043ea412f85e20a3c1618259020b29a474340d580da0a1c148833680db00ac03d81d90c161c94404822d074e07ac11c807b00560764305872500da022400a8105068a00a41a180270d1e200430f8457087a15fc2f4812f0d6a03cc3e281ab0fb21f2406a8de8845b01b43f8422b84561a4c34689ec84571ffc4f441eb845601b404481eb0fe108ae03d802b03b2182c3928808844b1804392406d80da1fa4245802a83e70ec41cf834500460e9c39941eb8d261ff20edc6930111076603687e88327182c392417786f23542082c02b00da12543f440ed9162124c0f940878d1a1a944fa406d81da00ac1a28029002a0d0c00e8027011201b4310863f02ee021c3f781050ffa01ec35285e90c022002082c581005618fc31083450686025c2cc85e90ff21824300860d0fea20043ec84c71ed2243a043c02b00da3e143e6902d0fda041418c8ff5094618fc31080ed068a0d0c03d85e90c02179c400406d813e022407681d307f60ec41d38341101207ac3f881930ffa1a34400845d010e116422187c501c61f943f6806d0a56168c3fc865704ed064e1fd81eb0fe2027c076822110020adc112853d0a521f943fc819303761e843d481d9204a076c1bc806d0a2e1f142c782c50f821f52112c3fb03d61fc404f87f501c608943ea822b042a14c43fc422b844a1f541fd8221100203b43c686fd14bd08961fd8221100217c40158233062a)))) (q (q (q (ReplayFast.packedGroup 6 0x213c40685ff106a23643d1845910e205f47cc409781120204013801501e6113405380970c8a18d42e88023099601341a080e9017a116407180d901aa37d437c8d670cb602b206ac02b04760bdc534813f01a903a617b80f681b303644be8919128220842f882d3216620d206cc8d501b21a440c4884281b324d44aa85ff04c642cc16940bd88b2137204bc081002a009c04b845b01e6113405e80a700862f7a05ec027002a03cc42c884f101a010c06c4097817a008c0268081012e02240be84dd08b6113440c854b0a7a029c17b80d481c7270c4dd869112c9035601480150362378205ec257017a0d141a182e105be0a6c11f40bd875e2fdc01381450c8a025c015814102ba008c265804d0102022426e80bd01aa02ec07f8fa281ab188c026802b07620e9c1a08235047616b45348c41185e30d437c812b174102f61d78bf7068a0d0c11f83af0751025e30f86010fed008e1d78027004641140a2402380f6020404b8667005600741d383350462008c0588395016d008e1d8839f068a008c1d38ceb051e212204bc02b009a02041ba83b1068a00741d3834103c608f411b823114d216a406a809701620c5c22c85510a4e0a744684097805600840f1404d81020dd4015801d074e02f40268f85012e078c11880b10041025e026863f0c42069c04b80e9029e038a074c4930099025e05e803e809b01343108345068601ec11f404d817a025c2c580e9005602240a9804d066903a605e900081ab0d1419f8866812f188431f81a70102152c2a3808901aa025c247892711963fb44f640e387fe0bda06ac3a7203200747c280b10c4218fc0d380810a9602f41ba80210209025e3108097112102f604083b1073e02f42a2854b0af102f6310863f034e1e5c1d8839f068a008c1d388490107010c619408180da020c01583b1073e005400e8341010202f404580eb0ec208dc11e808d0af6064a05ec081017a01b40158015003a0e9c06a82c710160bcc6758335016208dc04680b681ab042406a80bd01c6125405e40d5817a01b429d80d50112124c0e440e38926038a040c0ed01d201b416680bd07620e7c040807b05e607cc19940ef81de0ddc1be8d4881df05dc7a040ed80da115c04480bd01d6180422e807b0e4a038c29d81c881d302f407780e9021203b2074c06d08ae002c30f8083068a0d0c03d80e90bd2070430080f0821301b406a80ea81df01b422b800b017a020c2f085d101da1c9407580f101d20702076c06d08ba115c05e808b0b260704071c08b0112020c015831f02761a4c34b827304ea0bcc41e40bd80f601b407186010c3e0d141a185e90cbe01b407186010e4a03bc05e802b07620d141d3834101da0b1c19a880b047a08dc19985a903820a5c2ca40ed804e038c03686010e4a022405e8083002a007408481c901da117422780f3014e050c0d08543011906861a080f706ee0df467a4143810609d41398695063d042603680bd0106152429d8029002a06c41a080f706ee3a3a077c07b00da1dbc07140ed90da214c34a887881c701b430f802b01c6022c0758319058e1d8403d823d06b20cca071c0bd00da020c1a283430016022c0758319058e0ccc0e082ff01e2181446640bd80da00ac1a283430582181c00580bd011603ac466880b0c76256205ec06d04aa187c1a280150686009c05e823f01de06d407a40bd80da0ebc1cf845705b902062be853b0af501b603680ed00560d1419f801d074e022404586090102137403d80e3046e1ac41618337066a0a6c18b8259016202f40fa850a81c703b4040807b00da022401584dd01160ec41d3834121fa038c19a82310a1221fc08440e38c120d1419f8029002a0bc412c89fa810301b4076808b0ae202040f1802a810303b4045808100da15c4304813f0a5214fc07180830682050c0c98015003a02346ee8d3082fb21e4438869110a5038e04584930916025c044808300560d141a18027068208fc748829303c616e438d81430342135480180e3038e18941a0865910f219b465a40e397ce32ac5d98c0f00723382040c06d01da022c3048571027e025c044802b01f608f40e580ad053e020202cc28f00b10206076808901f6022c1a28343010101b6076806d037a0692036c06d01da0ec41d380e30ab205f435885a881b700ac04480db010f08ac5178087144d020611f833480db01b40db8081091606ac015408181da06f404081a581f60222040c1bd036e01b43058345068601ec2f4864501da00ac1d783a7004e071421f849501020b1425f81450ab212d411e87c1034907160de81b7068a0d0c03d80ed00560ebc00a801d074e0d040468469047e1e3c14c8317098a10e20dec06d091606da0d5c623149a11e2097c12f13ea0774457412f825e226c2528896825f12a425589c680db03b40458089035604bc04b80ed063e01b4041802b068a0d043488275047a0cc407185bd0a4e0cd42aa81fd00b209620dbc0ed011506ae041812f01da0c7c036802b035609d411e85b503c506ae348808882fb15640e2854e825f01b404180ed063e06f413940ed825e03b40be8559005603ac0d58319046e0cda0d5c0eb058615620c9c19306f20ddc6a941939a960df47a1417d8c4218fc0d3812f01da020c0be86e712560d24490848b032602220d3c345068608e20c9c9330d4a249a0bec12f00da) (ReplayFast.packedGroup 6 0x874040c06d038604bc0d280ab103e029c0358081011e385401a8d72834b04bc053806d035e070c0d281491dae01fc1bb8037110e1bec3208eca835f04bc0d281511bf50696097806d03863b5c08a807e825f01b40d281ed0de204ba0d2c06d03ea04bc27d8c0703fd04be1af806d014e16040d2897f025e05440ed8df2825f04bc01a80a7004e01d2097c0a7025e37ca0d2c1ed007a13ec2dd81a5035d04be1fb80dc814f01b40f980ab03b2207c053812f044207b420f8165007d08860f68043007e08040cf8cd4825f029c0f980ab03b2207c428808e814f07cc0ec812f00d62144053412f90a207cc0ec80ab103e04bc10ec06d04d23c02097c85100da07cc055804303b2207c0f6803d00d60f0c0848c9d0002385402a85ab006a1eec79b8b4d19c21b24367847507ba057472f86d50de623bc79e820909a613541ca87f30f3608743e3814700320094097421d83da090419380d90332044c07c41f390a207ca0fec1511c1507ce0f981fd1dad080664e808f029a062c72f41fd83e601b40438ed883e7076c0f98ef51d9601b426f8115006e010c62f8ce102a239240c58dfa83e7076c03f41d9977a01b20ebc3bf1981072e2108e1e8377056404f41b584360f742dc818103de0904196832b0122022a0c5c0cb03161d6c782416599aa056413790d88277199c0ac826f05fe0c0418982e0817b02f403641278ac606d2092c5611f1d047e69b80ab1b51029e6af8ef5014e3cea040c81f021101b60ec83c300da0ddc01b80210102013c0448111206e04ac08b813d0df6134c0c89091036616cc83087950d821cbc39e8f79210104461bb83c30d921b3439e81070e6e420481f8dab212206cc0dd82b509ae03c62fd900a8103076403683770042049403d8d170256020468c406d83b201b40788d8b1f4a43246f54103805e013c1bd83c30d921b34365873d020e1d4c840903b00e21f5c1f390c107ca040c08e81bb09a6075c28986f503963ed41f9842681e3076403690c910a2345a036c04300da047c09d8d8501023a82036cd0f03f6059404d835f1d42049c74f8ea5022203c4751805b0ea21b54036412780aa441c2d586d71bc61bac5b28e37029a049c67041f186d2169a0f4c3df03d207e4045400b801605fa0f5c0271b69079679d812b1b6107761b7902883970cf40e541d99d0e07640edc1ff01ab0ddc06a41d9839239fa0e5c71f0e7a160a0e4d0c91d0d07162668ed4838319ec2d441bd8aca0fd203fc07f1b3106de16c8c8c834f0f740d341b588fe03820d8c5bf00e906ae1ef86ae830b0f7c0c241a98c8607c416b80cf193e26e20d3c47f0ace038204fc1ef013d06960d1819f0a4e41ca0d0c0331785066e0cd8f10831311f415e40b187c2157c2da90530161061626a84750fbe0efc0bb417d88ea0f7c0bbc0e102170efc0a1810a82cb04346874109821235020a9c12b0159053e8038496828b134c2678f6482871984569410b8216279a09fc4d3099e3af209ec04f06f60f0c0198823003a1b0c3a9875102321bec39e9093069e40841b2413b9d4604ac6c2412f8d7e24ea086cd85015639fa084cdb101563b5a082cdcb05263cea080c21b012103fe30d861d06c503ee673812b1abd03e60088fc281eb134c03a40f383ea2a12005c00b021903c6005829481db002c37640eb8016314a04ec00b013903a600589d281cf002c84a40e380160592070c00b0771036e1c8884481b3120420381f081ab199c13687531792208c2d784cb16dd02f62af894e8163002c2da83bf10060d6c80740a786ee049204fcc0705021c6a04bc50d1131024631190dc8103157c2dd83e113ae414c040408b9a06017a044c3c306f62f3481c8bc90bae024426b85fb0eaa06ec083900b056a06fa043c4fb12d5020628c800b0abe0f8404983bf07d626a203ec25104a61ab2036cd851d363e4c751404d8c1e20ca015c21d1dba0df4690400381ce000c070402982a2133c53540279106016a011c00b0c92193434040158c4a1182005c09f002a002c075401d8786208c3a083668017002c00e8015004628ac2298080804700743138015075e008c1cf849d0e0224e4013808903521f4a013c6270056008e00e844f089a01b200ec327002a007418c80270052008c19b808900160aec16188ed0e4d00ae00a8184804700a400a802b046e08c40058023145500a600a801d00161d84876802908be0202014c02b046e237c118890d137e0ebc1cf883f056a42b437b88d9130e24e4177849e804f007400a802b047a002c013853b0a8e0402013c00b002a0ec41cf806d1456152c29e857d0b7a1674011c8df137e1614486401d81160056040804d0046005404b8088802b01f401582f3003a20f400a401d80fa0bcc843802a802b01f4179833500fa0bcc0158023009a02041ba83af0052005400e83a7004e08c48228089010e0b1c223845308be0e542a08ceb097e06bc09e8147016204bc68a8d8901f238ec7838de880fb01f4011804d01020ebc1cf80891ffe021a03ec0810a8e029c011804d0056022403e80fa814f029c0408023009a022407d839501b5029e03d876e812f07242a380fa8047008c01384930102116c00a844d01ea22c402680290112116426e80970a7a152c0d740978c1a09541a2834304fe09f4147823e8047124c040845b009a008c04b844d10b2)) (q (ReplayFast.packedGroup 6 0x1f472741a587d204de1ed80630cda0f1426681e4823f00dc1e281cd14d605340fe811f1cae01f603e814281ab027403b83c5099a005c06a8ed90cda00041f48ed10ea2018c1ed81c481ab0f142668017015606d4336812b07d21d4c3a886cb0e921eec0d28efb00c60f6c06a81c3026d069609583bf002e03445a981a51922045c70741e58ea2071606a81370e92070e104850d103a41341b941b59942350c01781c314d5027603b85b1036a02740ff80170cce41fc744409d8b62010c01b81c5099a005c04e41d981da24fa04ec00101360efc1e28f0d023e0f6c004907b1cae1d4c04e90ee838b00040558093002e199c250824b09c6050c5e18d4d17260dd4031891701d906d62d880770126010c00b8ed9194202ac0008d431e5600241ed8e611e060efc33384a102ae04cc0764077877e0f142668017036a071433681d900ee00dc123802701a22a3405b81cd03ca35e45b2910083cb0f1426683e90ea21d2436a80010cda28b40b3816300a62bf482d84b109660ed4675820f08de18742148b330eda0ca439141cd806e0fa4535875302921bec0e641d9836a07141e284cd03b20fa43a987510d961b543a487bb1b3e3e048218d2d1c9a2d9470041d98cda0efc1e284cd002e28d4068855b144a0fa454687530eae1d4405b86cb0eea3fcc3dd889f041a35ec5b28d6a838b133400b81d90389076e6328a6b02a207fc08b8dfc83b300dc1e284cd002e0fa453587530ea205240a686fb0daa07340fe8da91cae3e045b28d36839b12848378392838b0f146d98ca107d2059c20d81c382a23c0c08b8e16836b133400b85b1036a070c6cd80bb0002059c77189571a520e3402e8f871d11070e0da85b10086005c1018021038a34dc0fd8da9002e0eb472b809506ea43f41bb83bf002e3c3419c81c309ee0fb44f3862a838b00841bb8375067616c41df8043002e199c51a84a104960edc2ad81c503f643f407681330292055c81b86c91836070473541c580420ddc10185b1002e33a46a68b9301da0eb419c8d088387154c2ac851b0c6203a42f4865b031507063338a350942092c2b183ed085e173a0dac5b1002e3c0c00b866720fe3a8a06ac3db00c616c426683d10cda1d5c3a881370eea1d24286889f06e60e6406a41af80023b420d2c13700db143403641a18a560fb421783708323279c4e240b18c7a02c40c886a90d2e2d6a0c8c0b10c7a2ccc3478b2e82070e2406e810283170e742ba418787c2087c0e041739862404a0a9cbfb0315050e1be81a0827b05343de41178ee6045a026c625009901b61ed806c826b0efc0a1412589ea0492097c3d10409045e0ac81cc810f0e2409a401b870a006a00bc087002d04563ae831b0b49044605d8a4e81ff1a7c07f4103941e10d4151408982f6022207fc6a50d562cd2073c40f01ce2d543538b2a81cf1a8434f86991651008e192802281cb05b432a40dd8c4a308a06bc1c500e902d619283210b5102c631e8fa9169e1a4459340a9934202a44c680b50d322cda044c283141e23ea036c063078211041b94017802e01b47414083864a3fd2036c017186a01b475380830b6e240c10c80bc802f02240368043002e344405880d721923a6a06bc2031d01005e28f83d9097a16d42af86bd01ce005c7c440d5884612b205ecf8900ca283c7b58633065d02267638088811f01744d840898b6a157c51a806d1d1d020626984cf1e9901f62718d7480db00042af85b5146a03da027cbe117be17a200ed0c11ab100060368501010200bc1bd83c30002013c485801d030e0f92027c02f009e0dec1e1833d0d921b2c39e807d01fe05ca00ec02f009e0dec1e1833d0ea21d5436a873d00fa041c07f86e480030204081801d0102242c0008f01003a022400e80811b163802044c3bf029a30ac726400181120204485801d06f601b41e180bd011e1b0439e90810a1a00046d8804303ca08042b28898811f00740a4808106f601b4239808e817b22fc036408983fe02044858149003a0dec1e18089020e1d541f383e50b5e132c0728ed6811302044858149003a0dec03684731b1637ca00ec08106f602f404d80210102045c04080bd0112045400e8ecb01020dec37d9091017a022408a801d029200bc036864101aa06c2044c02f011103561fd80bd022a0524040802f009e02246fd85af178e035c411906109961b04456861513b502f60408117010204440178089017a00fc00ec08106f61bec0d984e3212217ec2d7802f009e0f0c19e83bf201e15e4854855b09961c84361801d07e2035c50340bd810202f409780dd010200bc03680d5103e0dec87a81531b1638ba06ec08101ba04be37d811681bb207c0408111029200bc04485af06f60f0c84883fb01ba208c26586151132143484087430d8e064206ec081027a044205ec0d500fd020605e80811a82037405e808100da03ee45f8d2c81bb02f40408d1e817b037404d80bd103e020469340dd810202f4097807b01f60ddc040806d103e0f8410d8b8d007e03742d781ef030206d41208d59065a0cac86082a300be1d4c0b586cb2116341a06ec377006e020403680dd17921d4c37d90f502a233e205ec377010203540ed80bd004204ac69b413d8eaa041c09e8191832236aa088c111206d04be0568ce6814f260c3dd4081814e02047fb806c814f04bc0d280ab103e) (ReplayFast.packedGroup 6 0xf5c23a83890216230c0f0401b80f6021a004c009003600046908d1f21aa0024685801b8012006c05080171dad0286004801b035e028476c83c71ef63b5403a80d70b620692050c01b00123b6401781af1b22012c76b8c4b00f601d42d8801f145a009c76a814907ae38b200dc5010392002600d80091a8203ec687401b8012006c03488a100023442034c0011a95006e03d8009003501162ae81d880370e1486a8d1709f2431411485bb045e10740068013014204cc0c540118b760132004c01b001201147bb8010808b006c00487af0002005c2808eaa801f069c3ef8413077610647cb83548013006c03d800f0022005c08a90db0012397a008c01700023ca2007c01b00f601a40078001038d003e0008017009632bc20983bb20963e941c784fd1c3a0d5c2d58011001e3d242098188803701ec00d80ed008901661df83db00b103b60008093021e3ca42dd818501d9043e0878f3b0b763dec0268f3e821f0f6c000812f0126043c06ac5bb01a9043e7bd8f37026e3cf2076c04d1e5901660498475024e038426a843103a1011600d807b008a00046d98f2b00b2428c0a8814d1e06385c730841703ae3cea02cc15d02ce060c79c4045805e011402c8ba91b6216ec08b8d6b02a207aa02cc045078e012c08785bb117e199c51a824b187e0164085804d01da059c2d590a302920e4c20b8e18821713543ef810a80b3012c4268a7307ca132c02c8bff17a9043e08785891e79043e0258a2d1e6e012c000855d041a3ca43c9866b01bb135442d40459b3e02dc01f85bb0096011452e8c71128e0efc51687fb00e611d41eb8176808b251c022401b80360372016c0011d55006e016807b003503161e3902280ef11d421b84b901d2198424b401b877630c41ed8093070a435445a801b00ee0f0484490290a3600bc2b480e30c8e1b141fc8413029214ac29484971216132c36786f31d8203140878abf1c5d043e1e385b114d500b601680dd8a0200048648eaa805b04b4016404594e64162016c07b005a000402290c91b710116000804b008a16ac52383750f86073a022c0011e922284754402d80f606640a085af008a0eec0bf8413126e0e0c1fc8011001a00b41b68191009613bc27e810f026608fc06e814912162d3436481670daa3f9473b41338c4a04ca0bfca3509420eac281817f126e0e0c1b683bd13cd011686480448323372c2d88dcc808b24dc0228e9482ff07cc4a941418332064474b83bb082622d449b838307f20044006836d021e07f426580150401043e23d815719160504801831d02fe0a84087823f09b20dc20c8d0c9007d062e32d8190814313e486283850142062c1de895281bb127c3af80dd10dd0806452801b0cbe125a0fec02f14d60fa40a887510daa376c71587991ae107ce1a983bc83cb01d409bc05b0b6204da0e0c3c90381076e0008d4c83b3083444f41cf97b638742058e0283870f5c0e1406987b20e0c1de85b90a3e01a435e80bc839b36ec0e3c0171b71045686d8114838b19b4752411587b204541c483bc822b16e428f83d91f1202f400c8219022a1af42d283b30891070e4b78431090200642648f73028d00260048f36810f07bc2dc808683830f1c6cd4199878a066204ec4cd013906d6271894c813b02741f441a19f423b820ccc3c9187904ce3118370825f30c4648400b8fd611ec04a804102aa032400540b58b4e02d47f140ef871a247a076ce9f06fa3452068c6230c3e153a03bc01b218a0f6c45c404fa192013603b804f009a3b9a03bc04f00e6013c02680171eae3cbc65e83bf00f6199c51a84a101da045c61f80d10ac6138c7378e23029a422c4a686c90d9e0fec36a86f3092e132c03b80ab1b7e0f540af8ac280ef138c4f58375002e3d5c65e80ef1aa204644b381991b7e031403181a0809b013c03b804d00e5047e019811e809b01ec3338a350942075c076824b0ac615840268623105e0dac0008caa81db01ec0974077809e01cc1df807b0cce28d4250807702920e4c099860f13ce105c0e34077802e013c03d807701da16c41e384d30399053e01b8026823f0df45e640ed8942138c668800113d63d2c1be81c11ab501de64c8f391cba045c0a68e13006a009a02cc3bf0cce28d461f814e809f013c03b80ed01ee39f40eb844f17f6199c1df801701a204bc02c80a881db01dc027811f036a03dc51a855b07a219b419d84d101da39120dac0171dd504be1df866703ae055c51a85770266183c4f3404f80ee013c08f4099884614341b8404f81ee1344097866d009e01ec2508a350ac61584097812b036a0f442ad83b70cce092c19d80ed013106d60eb882f009a0b648448ca681db11c40b085968133302473280ed0712073a027c12f094228d42b085630cce0efc0da8099029205441c98133082e183c02741b5917e361a04cc16707a200dc04c899d0d9104be51a85610ac601ec00b8cc7022e389c16c81d7142639ca08fc07709a2005c799866d01ee005c79983d1192a01ec51a81170ac615847088d831cb60b640eb40d58712422421781d8813b1d5c3a887750e9204ba03ec3bf006e40dc0a48577187e428203bc3c5099a005c03b809d01aa00dc03e811f004e00041f48151026e07fc62881171be9047e01b81da80fb00dc04d83c5099a005c055811f0256091c01383e9039a054409b8d2f1c06))) (q (q (ReplayFast.packedGroup 6 0x2402d85b30f2a07ec66d8f531eca43fc0b38e330f7605442d5892302361b2436780510daa1bcc82d8307032d00ee0248033805216c403a803b007e00a42d883c9001200cc0fd8ebd21fe08340b38def0f7e029201dc03f003a3a7c267803f0002026c00e80091d3e3a6c0b381fb071a01742e386d70db61b2c37987bb1bc600ec0468113024204f40ca8e370292075201fc0290b6201d40048fa1006600a42d8801d1d4900a6014803f00b2026c05d80010792004400b80091dc63bc40478167173a01a46fe405b8022005c0a24059805201260008011002e00247d08eac805b01e46fc4029805a00dc04d803f01760f2400080091d023e840478e850052377a01fc03f006e012400083c90022005c0048ead1f4204fc75d8a6b075a054471f8b651bd9012601f80370792004400480331f4204fc1f48a6b0ea605440a686cb0df6012433385bb00f901266f08b651c6900ce004800101363abc010814f06ea07ec019403f8022005c00e8ea3005b00041e4801d00123a6c02e8fa107163a7c2678167173a07143ab87510eea1d246b48058804f055c321401180ee009c004801100023b840f180ee804f00240088077052600740f6881f004e36e476390ff020a35c40a8814f1b99009e0048077052600841ba801103da0f24013802d1d8e3e8487f8e2f1c56083403f8e30805b009c1e4800900ee0a4c0108375103e00dc00881ed1c3a04a482380f900922d9463d8be91cd2057c5a6402780220024013802d1d8e3e8404f402d80ee0024149881f0022009c7a48caf0f761b3c37986c90daa05441e4803703da010c01f8f5109a6053c5358f4f00b6137c0ae815f1cd2055c0d440278012133c0b385ab004e248a008c00900ee0a4c01b8001002236640f18ee1079201740478fa11bf63bbc0a884cf14d63e240d840118022002401681fb21fe37aa008c009005a3e8403b82930f761b2c3a980110131027e0a8809e802300240168ec703f60f243dd86c90daa058c36587530d9e1bcc0a88fa1007e01dc035809f099e0eb40b38b9d20b6065c008838719ae3d9c73c84db0d421a540ab8ab110e62aca04fc0771ec2053c7b1409d825203e463d405b8b5e134c82d81970412016a04ccec71b8a06445ce407f801216c404e4077803a002403581091dae026c0008f2900ba3e841c58f37099e059c75081ed1bb243fc08989231c2901ce039814902a2288c6b640738002053c6de406982a2106a019c009029205443b1803280b70c9c12040598b220264259403380023792013c049124900764288008802316c47604009801200440138069002e009c00881db006600740eb8001004e004420b8cf51a9e007e0a8814e803b009c00080111a0205340a78d4e802300cc00f8027001201ec02d8011003a02dc010837500b20f641de85b9017a0864195824480b335646af8ce71ac2059c02c401d802200741ba8d590f62357c09b8d60803b00dc00e87530d961bec81b87bb029233e43208d1680230d1c45f801080b700cc00f800921b63dec0c180dd064a0f5c010837503c2170c0ab80cd00323dcc42f40118022346a019c001004e34bc02d8033003e01ec08a405b8002009c697802700b634dc013807300ee337c0b385c70daa1d4439d407780e604dc1ae405b806601ec01f83bf118615841eb809501ba0ce409a862101d101662e4805a806701640048027006633fc66f8d372116057c53086c8806700cc02cc017007d00ce0498001004e002403d805907be00cc0ad8077170638b46a540779ef6016667f8d37048e01ca019c001004e01ec7bd83cd1a95007e0138d27004e002401b80171a52007c6928d7f19fa01d40a781ff02a2075c20b8cee803f009c1df80011a42007c5ba807b08ea0f5c09380e10ac207fc33381b6804f0024013803300ea0df41a3807f079229cc269907a8067009c00b805900ce00241a38075009a0df42d783e70ea61b2c08f84e3006640e41fd9037029242347d881fe80b3005c000802700120df403b8ee300ea134c02c81c11b3629cc83d4077804e00241be8077018a028404f8d6700f3054403c40c580020df404f8d928143005c040409f94e622a2040c3bf01ba060c20b80a080ef0f1c01380bf000200241be807700b237d40a880f5080501de00b800100f6417403b8e43029a01e60a7807480ef11d41df83df012603842b08c310f4e018c64481cb00ee0dca033c3c7078a3bc2013c0ed001200cc1be807b004e005c1df8067000201e43bb808120f61d4c36586fb069a0d3c1fd84e3206e422c3dd81492212380c5188e4e80f30f6c618809301a9019e00b80930309016600b8058804f0024019837d00f200040138f4921821d4c36586fb206e1eec0a48e1d007e1904755402780f60024076807918620df401381432182138c3a986cb206e1eec01f809f189a37ac0f785cb21e621dc1098066813f0df401390c10ea61b2c81b803f02921bec7bb809f1d8204dc75f40278066031471581511eee3d840138f62818b0df47bb80c5021641ec3a98eb90df606ec01f410b89a63d8a03cc0ed0012043c085800106fa04bc70e884d0f76054400286cd13d61b84271807904ba2b02097c00100660df482e8e6921161b3439b90f5007d043e0008eab02173dec07640fb809a3722076c2030011035e06e818301431d3c6464087877e) (ReplayFast.packedGroup 6 0x422c09b403f8016259c0034035800200d4093809b082e048c0208058806b026c01a84170246010407b81d7033100d6005800700023e0436b86dd0d961bec3ba8189000200d4097841312ee075c6f04035800203dc3338115008a01f2005c007034615741068001023e050c04d8fd30dae012437f8a2902820eb40058454800f003c0578007082e026c0e28123008200fa003c121000303dc00780070192043c3dd86c90daa00d40868fd30136053c03886cf041616ac02981671f560f4c0b186f302a200041c3802102ee04243a284d101fa089a01ac00f000e01c408580c9021e053c3dd86c90daa00d404d8fa109aa11d40cd809902ae3eac010815d06ea32ec47081fb1ee603e41d08fd90985009e73e845103ad001e07b802700ba1eec36486d50da21acc369833b07aa01c41068fd3014a028c0ae815f000e023c2ae82070d6e0b442368c78811f11547d080c4804f03dc3dd86c90daa1b4435983d5041a15747c98fd3014a028c047815d02be001c050820705a2009a02ec0d30192016c03880c90282054404d820d01ee029c09e805d07163e846ec81370226059c7e986d70db61bac3798f6f032a03ec2658e7c814f083405340fd82360652069c7bb0d921b5403880fd034501c608c80c901a61eec36486d502b61b3408386e9009601ac007803500e2053c0158f8102960f54082809f11fe05740dd40d38f761b2436a809b00d602dc00780d312ce06bc5f6803e8193432406440fd841a3f4c47781911f42065a064c38f10f60662022c5af008902be00790c9035d006e00d810e813b10bc23b90e2812b06bc095819680ff02ac085812b00fd0226086812b011d015604f81c300cd003e00780550036005c0768851025a068c0e18196801f006c0578055090202541ee801b07761354007405580363e9402a80170321015604480170312059c1e9801b02a216ac0c6805521a201fa044c8510037064c04e801b0712005c04490db0321022600b809b075a03b40aa847b0192176c3f5841707b20ef40bd84af011207dc06e8465058203f20c9c017027d04a672483ad1ddd048e407812303bd027600b817f027e026c0108193003607ec07b809b00420dd404e401b802e04fc00d812900d6026c86d8193004205fa094c01b031206443df8f808037068c00d81d11dae04f4097803500aa0f3c2f2812902a21eec2d58b4d0d9204dc0ae83dd08ea1354219879b03ce0f7423a84d520820dd42dc81ce83a306240bf809b00420dd403d801b0b7207ec0cb80550f7616ac3648191039f1b547d5815d21fa0f7423a84d5098a073c26086770aca167c21685e90c62155a0e7c055079e1b5439e8fab11de057410481f0837b071c0ab81bc8037006c76380488037006c7638066839b08fc63b41cb8baa24c20e4c33b0e2d071e04a847b01c1071606a810f075a04320e1c02f19c1036606c82408337035467080988017002c0cd8c5883833ec40e58912816b024405a41bba1b6070a0dbc48320e9022e1ef808a8003000466241b180022e120d7c0011eb506a60008b8681ef000407b41a78002330a0d2c001198d068e0008d5283330004759419780023d0a0c8c0011ea9062e0008f5c83130004712417f80023ba20bbc00106fd056e0008ed2829f000477541498002315a0a2c0011eb1050e0008d508283000469e413f80023cc209ec0011e4904de0008f2e826b000479a4133800236ba097c0011c2104a60008c94824f000471141218002389a08fc00119ed04560008e28822300046fb410f80023cca086c0011ead042e0008d54821300047af410580023b9a07dc0011cb503d60008dd681df00046be40ed800239c206ac0011ce503360008e38818b000473740bd800239d2050c0011cc9027e0008e44813300047a2408f80023d02046c0011c3501fe0008d4680f30004753407780023b7203ac001194d01ce0008f4680d300046ab40678002348a02dc0011d3901660008eb080a3000474140498002344a021c0011bcd00fe0008eb4807700046b74033800236fa016c0011b0d00a60008bae803f00046db401d80023392008c0011b8100266ca8001803e00440218017001200b41ca80370002007404980ab030a3b8c03383c1028a01d402785af0a6629ac87f81511bf90076000801f0052004400b801d0012366c0e685bb1f4201346e7402d803e00a40088017003a00246d980ab1db1007e0048033015600b40f2803b006e00b46bf8001001200cc0558e4316ca01d400f8df4805b000401d8009006602ac04980110086005c00e8395030a3b7c1e0802d21fe01d4299804c807700cc01d803f001202ac0f2403f8002002401980ab003a3b4201dc01d00660024055803b1daa0024019838d15d100ee0008033012600440218017003a06147934033801200cc05d803b01de00a46c040338066128c00885bb009e00240148bbd1b1900ce0148009006602ec01d80ef1b1200240198fa1007700040148d92806700a4008801d0b7603ec0048fa1006600240fd8001005201ca019c033003a00a46c84033801200740148011177a0432014c009005207d400884fb0066026c1ca811080670024014801103da13ec2dd910d171e067c00884fb105600240d1803d002e0e545bb4029803a004401485af0076013403a801d002200a42d7803b009a005c01983870002)) (q (ReplayFast.packedGroup 6 0xf8401d847b003201540b68f6b0481006600185b904360f8423d8009000200442d485670b4a1464290809100f6411416c8033006a00f4332877b090e0064072403d8006124c2b3807b043616e404883e10076005c4148669019e06dc16a88e1088200fa01ac52d048100ce00185b9001211ec10d8001002200cc00b80b1031500ce00185b904360f8423d8009000200442d485670746024400b807b0c0200d40de866880231d7404180548003000c004807b043616e404883e1007611ec0198001007a0e8c2d488990eba1484295853500aa05b4008403d8006086c2dc8033000202441f0807b038e159c2b28045006b000c10d85b9012201ec22186310dbe00f2019c017031500060018009043616e404883e100f6000401a81c70ace23942d2852100a60c4c16d832d0065014e00185b90436002400083e1006a071c2b388e50b4a148423d807b012201540118876808b0b6453f403580060024000821b0b7202441f083a30b5223940228023865a03da000c003000a01ec10d85b901220f8401d858108f604c402980a90eba01540b684e900463dac31a804509221224152803500ae2c3c5928b3516022c742f8800080af0a9402b86a70ce62c8c5838b15000318b418581b90f421c1c000405795ee063c54e80f7057e0bea01ac0570d3a1a845848b13160a2c840dc80350429015e02b86990bda18b458c8b0b01721e8202bcb0d16362bfc18581b9006a1aea02acc4300050026001821b0b720f8423d816f09aa1fcc0d5879b0cee0064004405381ce03fc02986a30d362cba029c0ff16621aa45ac40298052000a024c12b00e5011e001807b0512085c0b940458006191c03d83e1113219e429080328083000c19c88bb0f6500f600185e91052146444c403b80060a3414c816b00bd00e62ad80968067000c43b805e805b000c016812b02020692014c02d0256069200ec0950005004606889c08013000c0b78481028e0f7c3f1808503d2036416d40058126000e00180050011000e008801d008a03dc1df81d70826105c001401d81ee04c400e401f8f6a18ba00ec039003a00bc019804502f210140b0814d018628dc0ac803a8013009c004801100524324043801e8043038c381401d8042007200fc03d003d00e605d8039016d00f60638046807302ac010403587fa0002013c027006a00840558050804f00d40108039006a036c025804107f603dc1348027007a01243ac894d06ea138c0794049806a03dc1348027007a010420a840901b6012c01080eb07f606d405940278042015c013880680730a4c428804a806b00d40d140379f4a012a01ac0670092007400b807f07b603dc3338093035206c401a897712a6077201ac0f7036206a400e8093002e01fc1ed800f006a01a2007c00f0382032c28280e8806b005c025801d00fe047c0a8826501ee00dc0d881a9001e00741ed8093006a138c28281b306a203a41ba83fb013900d607b81b10352003c00b810b077e199c2508fb10036158c26a82d90286322c01a8454805b30c403a4003809600ec00183fb004200740a88d39206e007c36486e9000a004400580450186396406b80328017075c07b4005802e0042001c02d0042007408c803902a240dc4a686cd09c6041c370800b0006001412e806f03a606b2021c5bb0085012e09f815b002e011c087812b027a011c03185bb026a25bc026400180020842023c0010265011600080ee8077000401d4033800200ca016c001005900a60008028803f000400f401d80020072008c0010021010642880210082005c149813e808701340a2404190a20084055815b029e0cec149855d008604141e880f703ae027c1cd811100820142021c02110a202ac0ad8293077e052403d809302f900f60a8814d01e90086010800980020022010c001002225fc0008021005900d633683d109a2360a010c00102660004008803d03da005c2dd84fb0042258c5c7882b033a0dd40cf8b768063035409580a0801700c4005401b876615842b1856d214900562dd8116801f178c2e984f50165002e08c80de800f0a3414c80650205000600d8001002a003c2c0800b000e02041df84d5082e25ec02a8076803700542dd80010016001c26a8bff01ed000600a800b0002026c08f80350036023406390c9025d006e01a800b00020054003809b025a04bc0108bef0085005600580070002026c0bf8189034600547d2813e802b223c0638021032e0dd426a8417002a11d42e081e102e2006a01fc2830c6627fa00dc43113ee42fc0fb8ffa801f006c0058007001e13540008121082e06940d3843101ba060c192838913ee07dc231401b8016001c00784d50002048420b80af0036042c017809b0132338406a897b077e031c0bf400b807e002c13480f68017002c01f8c3910a200fc5b2805b00f2285c066403f8002002c0c48bbd0085002e0058050806b0004088400b800204440ff8047006a2d9400580371c9204a467081a0806b00046fd400b90a2056a003c03f001600d40b4800707aa05340c64035808a00d40664045807e00d4005804b000e000402280f50312157445081c9025d011601a841700a601140764053882e00fc005802f00961e6436c810701ee3b3c089806f03a60592022c0f700830efc0ac813b0cce104201fc0350002049c0628059007e1b5c36581911452) (q (ReplayFast.packedGroup 5 0x440138001000e000c0088151206e001c00d8005001a00240078017002a0cec2c64009800e006c00b807b010d0016004800700360efc00281c70ac61584009807b05b2002a004c027000e000c008800180023f7400440078192012a001c0070012009c45a804b0036005c1c4806b0032000a003c007003a005c00d8036803b3e94025801b004e0de40178015003a1c14286850f0a22049400f86cd020e1cdc81f81bf123606cc08e80f0803f004c845800d02a603da00ec0270e7e1d0c36586c7211606fc0068ccf01ed0006000802a800700047fc80028037000c00080ac8033000405f40158002053a009c001029100460008110801f0004082400d8002027a004c00100ed001e0008050800b0f6c0014001800e000400280d5002e03b2003c00500f6001c00b8009001a0432004c0f7000e005c00280090242005c0d280148013058400b814d004e3dbc37486ef021213447c54007800e00240c8847102c2003c2128188801f000c0038f770006001c0048191004e065c1e58fa50096422c364873d143616e401c80c0800f06bc002c001000e001409c80ed0006001c00290d3004e00bc0088190800b009c03d802f000200340028191002203b2002c58100f60034003804b000a004c0214005800600141ed80290002422c3dd80f501ee003c066401380961604014807b001a001c36886c90eea004c002800307a20cec1ed807b0002157438f846d077e038405e804d0cda16bc00d806d0b21004e013802f0021001e0018581004e01ec0178007001a0224008c55d029a007a006c0031ef6002400e8005030a000a004c5b9000600b403d821b001200340c388990a42022a006c00300f600b4004800d0436005c008808b03d201840c086bf0a420094009847d0396368a009c003000a086c016807b00120044045852103d215942b383a307be17a431885510c1e0084646401180060ecc0ba84d50f35003600180111a0a061c00682428023000c10d83df011607a402f829d00c21afc05a80130485002600181f90436008c1204007800600c4000c001000e00242dd801c80130004003800900f600740028003030a013a004c00300920422003c003001201ec3d9852300c60f6c02381030c66000401480071ed60e24844851b067203dc0e6832d088a0b3c135801900810026002800300020f6c19c83890f66148c023807b000e018c0818413211210fc20a80290a3603a4004801105b203dc00cc15705ae197c17e4011800608cc11e901e801318cc014807b1ed642bc13380f68003000c10d85b9012211ec00480010022169403d801900aa148443b80230006086c2dc809100f6) (ReplayFast.packedGroup 0 0x100d6009a000c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31618 : (runProg 6 (evenMask 217) (s31618,get4 s31618 0) p31618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h70 h80 h85 h104 h108 h110 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u6 Z1098 6) 21) 22)
  have u18 := (R u22 (R u21 (R u6 Z1101 6) 21) 22)
  have u30 := (R u22 (R u21 (R u6 Z1103 6) 21) 22)
  have u54 := (R u22 (R u21 (R u6 Z1105 6) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4040 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4684,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6254,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2973 121),(R Z7238 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z184,Z4200,Z184,Z184⟩,⟨(R u27 Z1362 27),(R Z4884 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2317 101),(R (R Z6521 u30 30) u54 54),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3260 u128 128),(R (R Z7503 u18 18) u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u27 Z518 27),Z4404,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1552 u86 86),Z5371,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u116 Z2583 116),Z6770,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3521,(R (R Z7694 u30 30) u54 54),Z3521,Z3521⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨(R (R Z1844 u44 44) u52 52),Z5994,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2806,(R (R Z7083 u18 18) u24 24),Z2806,Z2806⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1195 u85 85),Z4716,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 Z2162 110),(R (R Z6354 u18 18) u24 24),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7264 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4238,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1392 91),Z5066,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2381 110),Z6564,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3279,(R (R Z7528 u18 18) u54 54),Z3279,Z3279⟩⟩,⟨⟨Z593,Z4436,Z593,Z593⟩,⟨(R u91 Z1596 91),Z5702,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2627 116),(R Z6820 u24 24),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3578,(R (R (R Z7731 u30 30) u54 54) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R Z878 u85 85),Z4586,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),(R Z6116 u18 18),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R Z7119 u30 30),Z2850,Z2850⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1249 u86 86),(R Z4761 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2254 108),(R Z6396 u18 18),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3136 121),(R (R Z7332 u24 24) u30 30),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z406,Z4276,Z406,Z406⟩,⟨(R u91 Z1424 91),Z5120,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R Z6621 u104 104),Z2430,Z2430⟩,⟨Z3351,(R (R (R Z7565 u18 18) u54 54) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z666,Z4472,Z666,Z666⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5778,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2687 116),(R Z6845 u54 54),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3645,(R Z7771 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u91 Z967 91),Z4618,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,Z6172,Z1958,Z1958⟩,⟨(R u57 Z2916 57),(R (R Z7149 u54 54) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4816 u8 8),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2270 108),(R Z6485 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u110 Z3201 110),Z7360,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z482,Z4310,Z482,Z482⟩,⟨(R Z1499 u85 85),Z5165,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2537,Z6738,Z2537,Z2537⟩,⟨Z3415,(R (R Z7657 u24 24) u54 54),Z3415,Z3415⟩⟩,⟨⟨(R u16 Z728 16),Z4516,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1773,(R Z5898 u18 18),Z1773,Z1773⟩,⟨(R u101 Z2732 101),(R (R Z6882 u54 54) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3713,(R Z7846 u54 54),Z3713,Z3713⟩⟩,⟨⟨Z1016,Z4652,Z1016,Z1016⟩,⟨(R u101 Z2000 101),(R Z6204 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),(R (R Z7204 u18 18) u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4048 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6264 u104 104),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2977 121),(R (R Z7245 u30 30) u54 54),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z189,Z4208,Z189,Z189⟩,⟨(R u91 Z1379 91),(R Z4896 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2366 110),(R Z6525 u30 30),(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨Z3267,(R (R Z7510 u18 18) u24 24),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z544 91),Z4412,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1559 27),Z5529,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,Z6777,Z2587,Z2587⟩,⟨Z3538,(R Z7700 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u16 Z783 16),Z4556,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6010,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2811,(R Z7090 u18 18),Z2811,Z2811⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z4722,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2194 u44 44),(R Z6364 u18 18),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7271 u104 104) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z347,Z4246,Z347,Z347⟩,⟨(R u27 Z1396 27),Z5074,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6582,Z2392,Z2392⟩,⟨Z3283,(R Z7534 u18 18),Z3283,Z3283⟩⟩,⟨⟨(R u108 Z606 108),Z4446,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u16 Z1625 16),Z5735,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u116 Z2674 116),(R Z6827 u24 24),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3593,(R Z7738 u54 54),Z3593,Z3593⟩⟩,⟨⟨Z929,Z4594,Z929,Z929⟩,⟨(R u101 Z1895 101),Z6132,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R Z7126 u30 30),Z2856,Z2856⟩,Z3862⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,⟨(R Z1253 u86 86),(R Z4773 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2258 108),(R Z6454 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3143 121),(R (R Z7340 u24 24) u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4286,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),Z5131,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R (R Z6626 u104 104) u128 128),Z2434,Z2434⟩,⟨Z3372,(R (R Z7638 u24 24) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z671,Z4488,Z671,Z671⟩,⟨Z1726,Z5812,Z1726,Z1726⟩,⟨(R u116 Z2691 116),Z6851,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3661,(R Z7788 u54 54),Z3661,Z3661⟩⟩,⟨⟨(R u91 Z977 91),Z4626,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R Z6185 u24 24),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2926 57),(R Z7166 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z139,Z4172,Z139,Z139⟩,⟨Z1345,(R Z4843 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2274 108),(R (R Z6490 u24 24) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3206 u128 128),(R Z7367 u54 54),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z488,Z4374,Z488,Z488⟩,⟨Z1532,Z5172,Z1532,Z1532⟩,⟨(R (R Z2565 u18 18) u52 52),Z6746,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3441,(R (R (R Z7664 u24 24) u54 54) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z739,Z4524,Z739,Z739⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,⟨(R Z2748 u85 85),(R Z7042 u30 30),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3721⟩,⟨⟨(R u116 Z1022 116),Z4660,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6221 u54 54),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),(R Z7210 u18 18),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u24 24),Z4700,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u110 Z2150 110),(R Z6282 u54 54),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2981 121),(R Z7249 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z193,Z4218,Z193,Z193⟩,⟨(R u91 Z1383 91),(R Z4902 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2370 110),Z6536,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨Z3271,(R (R (R Z7514 u18 18) u30 30) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z560,Z4420,Z560,Z560⟩,⟨(R u27 Z1570 27),Z5550,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2613,(R Z6797 u18 18),Z2613,Z2613⟩,⟨Z3564,(R (R Z7707 u30 30) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z790 16),Z4568,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u108 Z1859 108),Z6022,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2827,(R Z7108 u24 24),Z2827,Z2827⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z4730,Z1235,Z1235⟩,⟨(R u108 Z2201 108),(R (R Z6369 u18 18) u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7291 u54 54) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z352,Z4258,Z352,Z352⟩,⟨(R u27 Z1400 27),Z5086,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,Z6593,Z2406,Z2406⟩,⟨Z3321,(R (R Z7541 u18 18) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨(R Z1654 u128 128),Z5748,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2679 116),(R (R Z6831 u30 30) u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3620,(R (R Z7745 u54 54) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z933,Z4602,Z933,Z933⟩,⟨(R u101 Z1899 101),Z6150,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2867,(R Z7134 u54 54),Z2867,Z2867⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4781 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6460 u24 24),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3158,(R (R Z7345 u30 30) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u16 Z2445 16),Z6684,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3378,(R Z7643 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4500,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨(R Z1737 u38 38),Z5848,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2695 116),(R Z6858 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3689,(R (R Z7795 u54 54) u128 128),Z3689,Z3689⟩⟩,⟨⟨Z985,Z4636,Z985,Z985⟩,⟨(R u37 Z1972 37),(R Z6192 u30 30),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R Z7174 u18 18),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4180,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1351,(R Z4849 u8 8),Z1351,Z1351⟩,⟨(R u37 Z2291 37),(R Z6496 u30 30),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3221,(R (R Z7374 u54 54) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z504,Z4384,Z504,Z504⟩,⟨Z1539,Z5187,Z1539,Z1539⟩,⟨(R u116 Z2571 116),(R Z6753 u30 30),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3470,(R Z7680 u24 24),Z3470,Z3470⟩⟩,⟨⟨Z766,Z4532,Z766,Z766⟩,⟨Z1815,(R Z5981 u24 24),Z1815,Z1815⟩,⟨Z2790,(R Z7050 u54 54),Z2790,Z2790⟩,Z3750⟩,⟨⟨Z1029,Z4668,Z1029,Z1029⟩,⟨(R u57 Z2070 57),Z6225,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2949 57),(R (R Z7227 u24 24) u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,Z4708,Z1183,Z1183⟩,⟨(R u108 Z2157 108),Z6288,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7256 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4226,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),Z4988,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2377 110),Z6552,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3275,(R (R (R Z7521 u18 18) u30 30) u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z576 16),Z4428,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1586 91),Z5659,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),(R Z6804 u18 18),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3572,(R (R Z7724 u30 30) u54 54),Z3572,Z3572⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4578,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1885 37),Z6102,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2837,(R (R Z7115 u24 24) u54 54),Z2837,Z2837⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4110,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1245,(R Z4752 u8 8),Z1245,Z1245⟩,⟨Z2222,(R (R Z6389 u18 18) u54 54),Z2222,Z2222⟩,⟨(R u57 Z3112 57),(R (R Z7312 u18 18) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4266,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1404 27),Z5112,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R Z6600 u128 128),Z2415,Z2415⟩,⟨Z3335,(R (R Z7558 u18 18) u54 54),Z3335,Z3335⟩⟩,⟨⟨(R Z642 u5 5),Z4464,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5752,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2683 116),(R (R Z6838 u30 30) u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3637,Z7761,Z3637,Z3637⟩⟩,⟨⟨(R u27 Z941 27),Z4610,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1904 101),Z6162,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u116 Z2892 116),(R Z7142 u54 54),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4787 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6473 u24 24),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R Z7352 u30 30) u128 128),(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R (R Z3184 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z475,Z4302,Z475,Z475⟩,⟨(R Z1494 u85 85),Z5161,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6709 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,(R Z7650 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u110 Z716 110),Z4508,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1761,Z5869,Z1761,Z1761⟩,⟨(R u116 Z2699 116),(R Z6875 u54 54),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3696,(R (R Z7811 u104 104) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z1012 u18 18) u24 24) u52 52),Z4644,(R (R (R Z1012 u18 18) u24 24) u52 52),(R (R (R Z1012 u18 18) u24 24) u52 52)⟩,⟨(R u101 Z1996 101),Z6198,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2936 121),Z7183,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z172,Z4188,Z172,Z172⟩,⟨Z1355,(R Z4867 u8 8),Z1355,Z1355⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z6502 u30 30) u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3252,(R Z7395 u54 54),Z3252,Z3252⟩⟩,⟨⟨Z509,Z4396,Z509,Z509⟩,⟨(R Z1548 u86 86),Z5192,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u116 Z2579 116),(R Z6761 u54 54),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3512,(R (R Z7687 u24 24) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R Z772 u80 80),Z4540,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R Z5986 u30 30),Z1822,Z1822⟩,⟨(R Z2802 u86 86),(R Z7057 u30 30),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3775⟩,⟨⟨(R u116 Z1033 116),Z4676,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2112,(R Z6238 u18 18),Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R Z7233 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4032 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z4686,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6256,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2974 121),(R Z7239 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z185,Z4202,Z185,Z185⟩,⟨(R u27 Z1368 27),(R Z4887 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),(R (R Z6522 u30 30) u54 54),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3262 u128 128),(R (R (R Z7504 u18 18) u24 24) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4406,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨Z2584,(R Z6771 u104 104),Z2584,Z2584⟩,⟨Z3524,(R Z7695 u30 30),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z778 16),Z4550,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u108 Z1846 108),Z5996,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2807,(R (R Z7084 u18 18) u30 30),Z2807,Z2807⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u85 85),Z4718,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,(R (R Z6357 u18 18) u30 30),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4240,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),Z5069,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z6566 u128 128),Z2382,Z2382⟩,⟨Z3280,(R Z7529 u18 18),Z3280,Z3280⟩⟩,⟨⟨(R u108 Z595 108),Z4438,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1597 91),Z5703,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2630 116),(R (R Z6821 u24 24) u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3579,(R (R Z7732 u30 30) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z911,Z4588,Z911,Z911⟩,⟨(R u101 Z1892 101),(R Z6122 u24 24),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R (R Z7120 u30 30) u104 104),Z2853,Z2853⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1250 u86 86),(R Z4765 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2255 108),(R (R Z6449 u24 24) u30 30),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3137 121),(R Z7334 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4278,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),Z5124,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R Z6622 u104 104),Z2431,Z2431⟩,⟨Z3352,(R (R Z7633 u24 24) u30 30),Z3352,Z3352⟩⟩,⟨⟨Z668,Z4476,Z668,Z668⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5782,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2688 116),Z6846,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3651,(R (R Z7773 u54 54) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u91 Z970 91),Z4620,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1959 37),(R Z6177 u18 18),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2917 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u30 30),(R Z4823 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2271 108),(R Z6486 u24 24),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3202,(R Z7361 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z483,Z4312,Z483,Z483⟩,⟨Z1527,Z5168,Z1527,Z1527⟩,⟨Z2541,Z6739,Z2541,Z2541⟩,⟨Z3417,(R Z7658 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u16 Z729 16),Z4518,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1786,Z5958,Z1786,Z1786⟩,⟨(R u101 Z2734 101),Z7037,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3716,(R (R Z7847 u54 54) u128 128),Z3716,Z3716⟩⟩,⟨⟨Z1018,Z4654,Z1018,Z1018⟩,⟨Z2028,Z6213,Z2028,Z2028⟩,⟨(R u121 Z2942 121),(R Z7205 u18 18),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1162 21),Z4694,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2145 108),Z6273,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2978 121),(R Z7246 u30 30),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z190,Z4210,Z190,Z190⟩,⟨(R u91 Z1380 91),(R Z4898 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2367 110),(R (R Z6530 u30 30) u128 128),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3268,(R (R (R Z7511 u18 18) u24 24) u128 128),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z550 91),Z4414,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1564 27),Z5538,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2592,(R (R Z6794 u18 18) u24 24),Z2592,Z2592⟩,⟨Z3539,(R (R Z7702 u30 30) u54 54),Z3539,Z3539⟩⟩,⟨⟨(R u16 Z784 16),Z4560,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u108 Z1853 108),(R Z6018 u54 54),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2813,(R (R Z7092 u18 18) u54 54),Z2813,Z2813⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4094,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1232,Z4724,Z1232,Z1232⟩,⟨(R Z2195 u44 44),(R Z6365 u18 18),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3074 u52 52),(R Z7284 u54 54),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z348,Z4248,Z348,Z348⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3284,(R (R Z7536 u18 18) u54 54),Z3284,Z3284⟩⟩,⟨⟨(R u108 Z607 108),Z4448,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨(R u116 Z2675 116),(R (R Z6828 u24 24) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3594,Z7739,Z3594,Z3594⟩⟩,⟨⟨(R Z930 u86 86),Z4596,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1896 101),Z6134,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R (R Z7127 u30 30) u128 128),Z2857,Z2857⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4128,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z4774 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2259 108),(R Z6456 u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R (R Z7342 u24 24) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4288,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),Z5134,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R (R Z6628 u104 104) u128 128),Z2435,Z2435⟩,⟨Z3373,(R (R (R Z7640 u24 24) u30 30) u54 54),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z672 16),Z4492,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1733 u38 38),Z5816,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2692 116),(R Z6853 u54 54),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3663,Z7789,Z3663,Z3663⟩⟩,⟨⟨(R u91 Z979 91),Z4628,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),(R Z6186 u24 24),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2927 57),(R Z7170 u54 54),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z141,Z4174,Z141,Z141⟩,⟨Z1346,(R Z4845 u8 8),Z1346,Z1346⟩,⟨(R u108 Z2275 108),(R (R Z6491 u24 24) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩,⟨⟨Z497,Z4378,Z497,Z497⟩,⟨Z1533,Z5175,Z1533,Z1533⟩,⟨(R (R (R Z2567 u18 18) u52 52) u54 54),Z6748,(R (R (R Z2567 u18 18) u52 52) u54 54),(R (R (R Z2567 u18 18) u52 52) u54 54)⟩,⟨Z3443,(R (R Z7665 u24 24) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z761,Z4526,Z761,Z761⟩,⟨Z1812,(R Z5973 u18 18),Z1812,Z1812⟩,⟨Z2780,Z7043,Z2780,Z2780⟩,Z3722⟩,⟨⟨Z1026,Z4662,Z1026,Z1026⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6222 u54 54),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2946,(R (R Z7212 u18 18) u54 54),Z2946,Z2946⟩,(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,Z4702,Z1180,Z1180⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6284 u54 54),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2982 121),Z7252,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4220,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1384 91),Z4908,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2371 110),(R Z6538 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3272,(R (R Z7517 u18 18) u30 30),Z3272,Z3272⟩⟩,⟨⟨Z565,Z4422,Z565,Z565⟩,⟨(R u91 Z1580 91),Z5581,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2616 u52 52),(R (R Z6798 u18 18) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3568,(R (R (R Z7709 u30 30) u54 54) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z796 16),Z4572,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u116 Z1860 116),Z6024,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2829,(R Z7109 u24 24),Z2829,Z2829⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,Z4732,Z1236,Z1236⟩,⟨(R u108 Z2203 108),(R (R Z6370 u18 18) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7292 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z385,Z4260,Z385,Z385⟩,⟨(R u27 Z1401 27),Z5087,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2407,Z6594,Z2407,Z2407⟩,⟨Z3326,(R (R (R Z7543 u18 18) u54 54) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4456,Z621,Z621⟩,⟨(R (R Z1655 u80 80) u128 128),Z5749,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2680 116),(R Z6834 u30 30),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3632,(R Z7746 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z934 u86 86),Z4604,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1901 101),Z6152,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),Z7135,(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4782 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z6461 u24 24) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3180 u30 30) u54 54),(R Z7348 u30 30),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨(R Z1470 u30 30),Z5150,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2455 16),(R Z6688 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3380,(R (R Z7644 u24 24) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z703,Z4502,Z703,Z703⟩,⟨Z1752,Z5849,Z1752,Z1752⟩,⟨(R u116 Z2696 116),(R (R Z6860 u54 54) u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3690,(R Z7796 u128 128),Z3690,Z3690⟩⟩,⟨⟨Z989,Z4638,Z989,Z989⟩,⟨(R u37 Z1973 37),Z6194,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R Z7177 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4182,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1352,(R Z4858 u8 8),Z1352,Z1352⟩,⟨(R Z2299 u46 46),(R Z6497 u30 30),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3233,(R Z7375 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z506,Z4388,Z506,Z506⟩,⟨Z1542,Z5188,Z1542,Z1542⟩,⟨Z2573,Z6754,Z2573,Z2573⟩,⟨Z3472,(R (R Z7681 u24 24) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z768,Z4534,Z768,Z768⟩,⟨Z1817,(R Z5982 u24 24),Z1817,Z1817⟩,⟨Z2791,Z7051,Z2791,Z2791⟩,Z3752⟩,⟨⟨(R u116 Z1030 116),Z4670,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u57 Z2076 57),(R Z6230 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2950 57),(R Z7228 u24 24),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4026 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,Z4710,Z1184,Z1184⟩,⟨(R u108 Z2158 108),(R Z6289 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7257 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨(R u91 Z1389 91),Z5020,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2378 110),(R Z6558 u54 54),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3276,(R Z7522 u18 18),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z577 16),Z4430,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1590 91),Z5660,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),(R (R Z6805 u18 18) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3574,(R Z7725 u30 30),Z3574,Z3574⟩⟩,⟨⟨Z830,Z4580,Z830,Z830⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6106,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2839,(R Z7116 u24 24),Z2839,Z2839⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1246,(R Z4754 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2250 108),(R (R Z6390 u18 18) u54 54),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3118 57),(R Z7315 u18 18),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4270,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u91 Z1421 91),Z5113,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R Z6609 u104 104),Z2418,Z2418⟩,⟨Z3337,(R Z7559 u18 18),Z3337,Z3337⟩⟩,⟨⟨(R Z643 u5 5),Z4466,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5760,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2684 116),Z6839,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3641,(R Z7766 u54 54),Z3641,Z3641⟩⟩,⟨⟨(R u27 Z945 27),Z4612,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6166 u128 128),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u116 Z2898 116),Z7143,(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4789 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2267 108),(R Z6474 u24 24),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u110 Z3192 110),(R Z7354 u104 104),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z478,Z4304,Z478,Z478⟩,⟨(R Z1495 u85 85),Z5162,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R Z6711 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3386,(R (R Z7651 u24 24) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4510,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1762,Z5870,Z1762,Z1762⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,⟨Z3707,(R (R Z7815 u54 54) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z4646,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 Z1997 101),Z6200,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),(R Z7185 u54 54),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨Z175,Z4190,Z175,Z175⟩,⟨Z1356,(R Z4876 u8 8),Z1356,Z1356⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6504 u30 30) u104 104),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3257,(R (R Z7396 u54 54) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z510,Z4398,Z510,Z510⟩,⟨Z1549,Z5276,Z1549,Z1549⟩,⟨(R u116 Z2580 116),(R Z6765 u18 18),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3514,(R Z7688 u30 30),Z3514,Z3514⟩⟩,⟨⟨(R Z773 u80 80),Z4542,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1825,(R Z5988 u30 30),Z1825,Z1825⟩,⟨(R Z2803 u86 86),Z7058,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3776⟩,⟨⟨(R u116 Z1034 116),Z4678,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2117,(R Z6245 u24 24),Z2117,Z2117⟩,⟨(R u57 Z2954 57),(R (R Z7235 u24 24) u54 54),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4034 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1053 21),Z4688,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z2141 u44 44),Z6258,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7240 u30 30) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z186,Z4204,Z186,Z186⟩,⟨(R u27 Z1377 27),(R Z4888 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R Z6523 u30 30) u54 54),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3265,(R (R Z7507 u18 18) u24 24),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z531 27),Z4408,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1554 27),Z5412,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6774,Z2585,Z2585⟩,⟨Z3525,(R (R Z7696 u30 30) u128 128),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z780 16),Z4552,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u116 Z1847 116),(R Z5998 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2808,(R Z7085 u18 18),Z2808,Z2808⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u85 85),Z4719,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2191 u44 44),(R (R Z6358 u18 18) u30 30),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7269 u54 54) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4242,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨Z2388,(R Z6568 u128 128),Z2388,Z2388⟩,⟨Z3281,(R (R Z7530 u18 18) u128 128),Z3281,Z3281⟩⟩,⟨⟨(R u108 Z600 108),Z4442,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1598 91),Z5723,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z6824 u24 24),Z2639,Z2639⟩,⟨Z3589,(R Z7733 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z918,Z4590,Z918,Z918⟩,⟨(R u101 Z1893 101),(R Z6125 u30 30),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,(R Z7123 u30 30),Z2854,Z2854⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1251 u86 86),(R Z4766 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2256 108),(R (R Z6450 u24 24) u30 30),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3138 121),(R (R Z7335 u24 24) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4280,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1426 91),Z5126,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z6623 u104 104),Z2432,Z2432⟩,⟨Z3353,(R (R Z7634 u24 24) u30 30),Z3353,Z3353⟩⟩,⟨⟨Z669,Z4480,Z669,Z669⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5785,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2689 116),(R Z6847 u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3652,(R Z7774 u104 104),Z3652,Z3652⟩⟩,⟨⟨(R u91 Z971 91),Z4622,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R Z6178 u18 18),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2918 57),(R Z7164 u54 54),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1331 u18 18),(R Z4826 u8 8),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2272 108),(R Z6488 u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u110 Z3203 110),(R Z7362 u104 104),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z484,Z4370,Z484,Z484⟩,⟨Z1529,Z5170,Z1529,Z1529⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z6740 u104 104),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,⟨Z3432,(R (R Z7659 u24 24) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u16 Z731 16),Z4520,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1787,Z5961,Z1787,Z1787⟩,⟨(R u101 Z2738 101),(R Z7039 u18 18),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3718,(R Z7848 u128 128),Z3718,Z3718⟩⟩,⟨⟨(R u116 Z1019 116),Z4656,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6214,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R Z7206 u18 18),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1164 21),Z4696,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2147 108),Z6274,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2979 121),(R (R Z7247 u30 30) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z191,Z4212,Z191,Z191⟩,⟨(R u91 Z1381 91),(R Z4900 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2368 110),(R (R Z6532 u30 30) u128 128),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3269,(R (R Z7512 u18 18) u30 30),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1565 27),Z5539,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R (R Z6795 u18 18) u30 30),Z2594,Z2594⟩,⟨Z3540,(R Z7703 u30 30),Z3540,Z3540⟩⟩,⟨⟨(R u16 Z787 16),Z4562,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u116 Z1854 116),(R Z6020 u54 54),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2815,(R (R Z7094 u18 18) u128 128),Z2815,Z2815⟩,Z3792⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨Z1233,Z4726,Z1233,Z1233⟩,⟨(R u108 Z2197 108),(R Z6366 u18 18),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7285,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z349,Z4250,Z349,Z349⟩,⟨(R u27 Z1398 27),Z5081,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,(R Z6590 u54 54),Z2403,Z2403⟩,⟨Z3317,(R Z7537 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z611 108),Z4450,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1643,Z5737,Z1643,Z1643⟩,⟨(R u116 Z2677 116),(R Z6829 u30 30),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3596,(R Z7740 u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z931 u86 86),Z4598,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1897 101),Z6136,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z7128,Z2858,Z2858⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4776 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2260 108),(R Z6457 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3149 121),(R Z7343 u30 30),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4290,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R Z6678 u54 54),Z2443,Z2443⟩,⟨Z3375,(R (R Z7641 u24 24) u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4494,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨(R Z1734 u38 38),Z5829,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2693 116),Z6854,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3666,(R Z7790 u128 128),Z3666,Z3666⟩⟩,⟨⟨(R u91 Z980 91),Z4630,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R Z6189 u30 30),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R (R Z7171 u54 54) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z161,Z4176,Z161,Z161⟩,⟨Z1347,(R Z4846 u8 8),Z1347,Z1347⟩,⟨Z2276,(R (R Z6492 u24 24) u128 128),Z2276,Z2276⟩,⟨Z3219,(R Z7369 u128 128),Z3219,Z3219⟩⟩,⟨⟨Z499,Z4380,Z499,Z499⟩,⟨Z1536,Z5177,Z1536,Z1536⟩,⟨(R u116 Z2568 116),(R Z6750 u18 18),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3446,(R (R (R Z7666 u24 24) u104 104) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z764,Z4528,Z764,Z764⟩,⟨Z1813,(R Z5974 u18 18),Z1813,Z1813⟩,⟨Z2781,Z7044,Z2781,Z2781⟩,Z3724⟩,⟨⟨Z1027,Z4664,Z1027,Z1027⟩,⟨Z2064,(R Z6223 u54 54),Z2064,Z2064⟩,⟨(R u57 Z2947 57),(R Z7213 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,Z4704,Z1181,Z1181⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6285,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨Z2998,(R Z7254 u54 54),Z2998,Z2998⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4222,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1385 91),Z4918,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2374 110),(R Z6540 u104 104),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3273,(R (R (R Z7519 u18 18) u30 30) u54 54),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z566 16),Z4424,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1584 91),Z5582,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2618 u52 52),(R Z6801 u18 18),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3569,(R (R Z7710 u30 30) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4574,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6025 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2830,(R (R Z7110 u24 24) u104 104),Z2830,Z2830⟩,Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4106,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1237,(R Z4733 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2205 108),(R (R Z6372 u18 18) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,(R (R Z7309 u18 18) u30 30),Z3105,Z3105⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4262,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u27 Z1402 27),Z5108,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2408,Z6596,Z2408,Z2408⟩,⟨Z3327,(R (R Z7544 u18 18) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z639 u5 5),Z4460,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5750,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2681 116),(R (R Z6836 u30 30) u54 54),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3633,(R (R Z7747 u104 104) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R Z935 u86 86),Z4606,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1902 101),(R Z6158 u54 54),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2886 116),(R Z7136 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4783 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2264 108),(R (R Z6462 u24 24) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R Z7350 u30 30) u54 54),(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R (R Z3182 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z471,Z4298,Z471,Z471⟩,⟨Z1476,Z5156,Z1476,Z1476⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z6701 u54 54),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3382,(R Z7647 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u110 Z704 110),Z4504,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1759,Z5850,Z1759,Z1759⟩,⟨(R u116 Z2697 116),(R Z6861 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3691,(R (R Z7809 u54 54) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R Z1010 u18 18) u24 24),Z4640,(R (R Z1010 u18 18) u24 24),(R (R Z1010 u18 18) u24 24)⟩,⟨(R u37 Z1974 37),Z6196,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),Z7178,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4184,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1353,(R Z4861 u8 8),Z1353,Z1353⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6498 u30 30),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3237,(R (R Z7376 u104 104) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z507,Z4390,Z507,Z507⟩,⟨Z1545,Z5189,Z1545,Z1545⟩,⟨Z2574,Z6755,Z2574,Z2574⟩,⟨Z3508,(R (R Z7685 u24 24) u54 54),Z3508,Z3508⟩⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨Z1818,(R Z5984 u24 24),Z1818,Z1818⟩,⟨Z2800,(R Z7054 u18 18),Z2800,Z2800⟩,Z3756⟩,⟨⟨(R u116 Z1031 116),Z4672,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u121 Z2093 121),(R Z6232 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R Z7229 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z4712,Z1193,Z1193⟩,⟨(R u110 Z2160 110),(R Z6290 u128 128),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7262 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z317,Z4232,Z317,Z317⟩,⟨(R u91 Z1390 91),Z5054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2379 110),(R Z6560 u54 54),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3277,(R (R Z7523 u18 18) u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z582 16),Z4432,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1591 91),Z5661,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2624 116),(R (R Z6818 u24 24) u30 30),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3575,(R (R Z7726 u30 30) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z859 65),Z4582,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1889 101),(R Z6113 u18 18),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2841,(R (R Z7117 u24 24) u128 128),Z2841,Z2841⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1247,(R Z4756 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2252 108),(R (R Z6391 u18 18) u54 54),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3123 57),(R (R Z7317 u18 18) u54 54),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4272,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1422 91),Z5114,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6612 u104 104),Z2427,Z2427⟩,⟨Z3339,(R (R Z7560 u18 18) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z657,Z4468,Z657,Z657⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5767,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2685 116),(R Z6840 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3642,(R (R Z7767 u54 54) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u27 Z954 27),Z4614,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1937 101),Z6169,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7144 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R Z4790 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2268 108),(R (R Z6482 u24 24) u54 54),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3193,Z7357,Z3193,Z3193⟩⟩,⟨⟨Z480,Z4306,Z480,Z480⟩,⟨Z1496,Z5163,Z1496,Z1496⟩,⟨(R u121 Z2525 121),(R Z6712 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3388,(R (R Z7652 u24 24) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨Z1763,Z5871,Z1763,Z1763⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6877 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3708,(R (R (R Z7816 u54 54) u104 104) u128 128),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4648,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1998 101),(R Z6201 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),Z7186,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z178,Z4192,Z178,Z178⟩,⟨Z1357,(R Z4881 u8 8),Z1357,Z1357⟩,⟨(R u101 Z2313 101),(R Z6514 u30 30),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3258 u128 128),(R (R (R Z7501 u18 18) u24 24) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z511,Z4400,Z511,Z511⟩,⟨(R Z1550 u86 86),Z5309,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 Z2581 116),(R Z6767 u24 24),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3515,(R (R Z7689 u30 30) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R Z774 u80 80),Z4544,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R Z2804 u86 86),(R Z7060 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3778⟩,⟨⟨(R u116 Z1035 116),Z4680,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2137,(R Z6246 u24 24),Z2137,Z2137⟩,⟨(R u57 Z2955 57),(R Z7236 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4036 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4046 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4690,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z6261 u104 104),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),(R Z7243 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z188,Z4206,Z188,Z188⟩,⟨(R u91 Z1378 91),(R Z4895 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2358 110),(R (R Z6524 u30 30) u54 54),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3266,(R (R (R Z7509 u18 18) u24 24) u54 54),Z3266,Z3266⟩⟩,⟨⟨(R u91 Z541 91),Z4410,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1558 27),Z5413,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,(R Z6776 u54 54),Z2586,Z2586⟩,⟨Z3536,(R (R Z7697 u30 30) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u16 Z781 16),Z4554,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1848,(R Z6000 u104 104),Z1848,Z1848⟩,⟨Z2810,(R (R Z7087 u18 18) u104 104),Z2810,Z2810⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),Z4720,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2193 u44 44),(R Z6362 u18 18),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3052,(R Z7270 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨(R u27 Z1395 27),Z5072,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z6572 u104 104),Z2389,Z2389⟩,⟨Z3282,(R (R Z7531 u18 18) u104 104),Z3282,Z3282⟩⟩,⟨⟨Z605,Z4444,Z605,Z605⟩,⟨Z1606,Z5734,Z1606,Z1606⟩,⟨Z2646,(R (R Z6826 u24 24) u54 54),Z2646,Z2646⟩,⟨Z3591,Z7736,Z3591,Z3591⟩⟩,⟨⟨Z924,Z4592,Z924,Z924⟩,⟨(R u101 Z1894 101),Z6130,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,(R (R Z7125 u30 30) u54 54),Z2855,Z2855⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4124,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1252,(R Z4772 u8 8),Z1252,Z1252⟩,⟨(R u108 Z2257 108),(R (R Z6452 u24 24) u30 30),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3142 121),(R Z7338 u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4282,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1427 91),Z5129,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z6624 u104 104),Z2433,Z2433⟩,⟨Z3359,(R (R (R Z7635 u24 24) u30 30) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z670,Z4486,Z670,Z670⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R u116 Z2690 116),(R Z6848 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3658,(R (R Z7775 u104 104) u128 128),Z3658,Z3658⟩⟩,⟨⟨(R u91 Z973 91),Z4624,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R Z6180 u18 18),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2923 57),Z7165,(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4170,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,(R Z4842 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2273 108),(R (R Z6489 u24 24) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u110 Z3204 110),Z7365,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z485,Z4372,Z485,Z485⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),(R Z6745 u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩,⟨Z3437,(R (R Z7662 u24 24) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u16 Z733 16),Z4522,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u101 Z2740 101),(R Z7041 u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3719,(R (R Z7852 u54 54) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z1021,Z4658,Z1021,Z1021⟩,⟨(R (R Z2034 u8 8) u38 38),Z6216,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z7207 u18 18) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4054,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,Z4698,Z1168,Z1168⟩,⟨(R u110 Z2148 110),Z6276,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2980 121),Z7248,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z192,Z4214,Z192,Z192⟩,⟨(R u91 Z1382 91),(R Z4901 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2369 110),Z6534,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3270,(R (R Z7513 u18 18) u30 30),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z557 91),Z4418,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1566 27),Z5540,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2606,(R Z6796 u18 18),Z2606,Z2606⟩,⟨Z3563,(R (R Z7704 u30 30) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z789 16),Z4564,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6021,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2824,(R (R Z7107 u24 24) u30 30),Z2824,Z2824⟩,Z3823⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4098,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1234,Z4728,Z1234,Z1234⟩,⟨(R u108 Z2198 108),(R Z6368 u18 18),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7290 u54 54),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z350,Z4252,Z350,Z350⟩,⟨(R u27 Z1399 27),Z5084,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R Z6592 u54 54),Z2404,Z2404⟩,⟨Z3319,(R (R Z7538 u18 18) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z612 u80 80),Z4452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1653 u80 80),Z5747,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2678 116),(R Z6830 u30 30),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3613,(R Z7743 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z932 u86 86),Z4600,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1898 101),(R Z6138 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2859,(R Z7129 u104 104),Z2859,Z2859⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4777 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2261 108),(R Z6458 u24 24),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,(R Z7344 u30 30),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z450 65),Z4292,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1446,Z5136,Z1446,Z1446⟩,⟨(R u16 Z2444 16),Z6681,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3376,(R (R (R Z7642 u24 24) u30 30) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u6 Z676 6),Z4498,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R Z1735 u38 38),Z5847,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2694 116),(R Z6855 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3670,(R Z7794 u54 54),Z3670,Z3670⟩⟩,⟨⟨(R u91 Z982 91),Z4634,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),(R Z6190 u30 30),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R Z7172 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4178,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1350,(R Z4847 u8 8),Z1350,Z1350⟩,⟨(R u37 Z2287 37),(R Z6494 u30 30),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3220,(R Z7372 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z501,Z4382,Z501,Z501⟩,⟨Z1538,Z5185,Z1538,Z1538⟩,⟨(R u116 Z2570 116),(R Z6752 u24 24),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3469,(R (R Z7679 u24 24) u54 54),Z3469,Z3469⟩⟩,⟨⟨Z765,Z4530,Z765,Z765⟩,⟨Z1814,(R Z5976 u18 18),Z1814,Z1814⟩,⟨Z2784,(R Z7045 u104 104),Z2784,Z2784⟩,Z3733⟩,⟨⟨(R u116 Z1028 116),Z4666,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u57 Z2067 57),(R Z6224 u54 54),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R (R Z7214 u18 18) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z4706,Z1182,Z1182⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6286,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7255,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u22 (R u6 Z264 6) 22),Z4224,(R u22 (R u6 Z264 6) 22),(R u22 (R u6 Z264 6) 22)⟩,⟨(R u91 Z1387 91),Z4920,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2376 110),Z6550,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3274,(R (R Z7520 u18 18) u30 30),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z570 16),Z4426,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1585 91),Z5616,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2619 u52 52),(R (R Z6803 u18 18) u54 54),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3570,(R (R (R Z7711 u30 30) u104 104) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4576,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1879 37),(R Z6026 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2831,(R Z7113 u24 24),Z2831,Z2831⟩,Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4108,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1244,(R Z4751 u8 8),Z1244,Z1244⟩,⟨Z2207,(R Z6382 u18 18),Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R Z7310 u18 18),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z4264,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1403 27),Z5110,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,(R Z6598 u128 128),Z2414,Z2414⟩,⟨Z3331,(R (R (R Z7545 u18 18) u104 104) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z640 u5 5),Z4462,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5751,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2682 116),(R Z6837 u30 30),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3635,(R Z7760 u54 54),Z3635,Z3635⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨(R u101 Z1903 101),(R Z6160 u54 54),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2889,(R Z7137 u104 104),Z2889,Z2889⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4785 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R (R Z6464 u24 24) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u54 54),(R Z7351 u30 30),(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R (R Z3183 u30 30) u46 46) u54 54)⟩⟩,⟨⟨Z472,Z4300,Z472,Z472⟩,⟨Z1483,Z5158,Z1483,Z1483⟩,⟨(R u57 Z2490 57),(R Z6703 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3384,(R (R Z7649 u24 24) u54 54),Z3384,Z3384⟩⟩,⟨⟨(R u110 Z707 110),Z4506,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1760,Z5851,Z1760,Z1760⟩,⟨(R u116 Z2698 116),(R (R Z6862 u104 104) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3694,(R Z7810 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R (R Z1011 u18 18) u24 24) u52 52),Z4642,(R (R (R Z1011 u18 18) u24 24) u52 52),(R (R (R Z1011 u18 18) u24 24) u52 52)⟩,⟨(R u101 Z1995 101),Z6197,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R Z7180 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4186,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1354,(R Z4866 u8 8),Z1354,Z1354⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6500 u30 30),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3251,(R Z7389 u54 54),Z3251,Z3251⟩⟩,⟨⟨Z508,Z4394,Z508,Z508⟩,⟨(R Z1547 u86 86),Z5190,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 Z2578 116),(R Z6756 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3509,(R (R (R Z7686 u24 24) u54 54) u128 128),Z3509,Z3509⟩⟩,⟨⟨(R Z771 u80 80),Z4538,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1819,(R Z5985 u30 30),Z1819,Z1819⟩,⟨(R Z2801 u86 86),(R Z7056 u24 24),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3763⟩,⟨⟨Z1032,Z4674,Z1032,Z1032⟩,⟨(R u121 Z2100 121),(R Z6237 u18 18),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z7230 u24 24) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4030 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1194,Z4714,Z1194,Z1194⟩,⟨(R u110 Z2161 110),(R (R Z6353 u18 18) u24 24),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7263,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4234,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),Z5065,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2380 110),Z6561,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3278,(R Z7526 u18 18),Z3278,Z3278⟩⟩,⟨⟨(R Z589 u44 44),Z4434,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1592 91),Z5671,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2626 116),(R Z6819 u24 24),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3577,(R (R Z7730 u30 30) u54 54),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z866 65),Z4584,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1890 101),(R Z6114 u18 18),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,(R Z7118 u30 30),Z2843,Z2843⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1248 u86 86),(R Z4759 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2253 108),(R Z6393 u18 18),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3132 121),(R Z7318 u18 18),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4274,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R (R Z6618 u54 54) u104 104),Z2429,Z2429⟩,⟨Z3341,(R (R Z7564 u18 18) u54 54),Z3341,Z3341⟩⟩,⟨⟨Z665,Z4470,Z665,Z665⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5773,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2686 116),Z6843,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3644,(R Z7768 u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6170,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2915 57),(R Z7147 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1328 u18 18) u30 30),(R Z4793 u8 8),(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R u108 Z2269 108),(R (R Z6484 u24 24) u54 54),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3194 110),(R Z7359 u54 54),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z481,Z4308,Z481,Z481⟩,⟨(R Z1498 u85 85),Z5164,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),(R Z6737 u30 30),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3390,(R Z7655 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z726 16),Z4514,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R Z6881 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3712,(R (R Z7817 u104 104) u128 128),Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z1015 u18 18) u24 24) u52 52),Z4650,(R (R (R Z1015 u18 18) u24 24) u52 52),(R (R (R Z1015 u18 18) u24 24) u52 52)⟩,⟨(R u101 Z1999 101),(R Z6202 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),(R (R Z7203 u18 18) u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨Z181,Z4198,Z181,Z181⟩,⟨Z1358,(R Z4882 u8 8),Z1358,Z1358⟩,⟨(R u101 Z2316 101),(R Z6516 u30 30),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3259 u128 128),(R (R Z7502 u18 18) u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R Z1551 u86 86),Z5370,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u116 Z2582 116),(R Z6768 u30 30),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3519,(R Z7692 u30 30),Z3519,Z3519⟩⟩,⟨⟨(R Z775 u80 80),Z4546,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5993,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2805 u86 86),(R Z7065 u54 54),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3780⟩,⟨⟨Z1036,Z4682,Z1036,Z1036⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6249 u30 30),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z7237 u24 24) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4038 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31618 ok31618)
