import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s45101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 1026919682631024772) (lf 123157785346106) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 96718788228420168508112928) (lf 1112477078286237708) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9076870067985174806694) (lf 8781316789903305113614) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205152083657170948) (lf 3260753) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449468943) (lf 1144006674798854184) (lf 7449468943) (lf 7449468943)) (node (lf 1477224663142137864) (lf 1071953476324278320) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2007251) (lf 9445615752638705991700) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 1144037461124431968) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933445) (lf 8190984947447971807240) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 130853695766576) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165839) (lf 98966247473176) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 9297969756748374245422) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 5903597691702104670220) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969537))) (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 882783596854009870) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826572574767) (lf 7231970431693979353102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 147337511018500) (lf 3162463) (lf 147337511018500) (lf 147337511018500)) (node (lf 1450033) (lf 864786796436258862) (lf 1450033) (lf 1450033)) (node (lf 1679499) (lf 13154803780) (lf 1679499) (lf 1679499)) (node (lf 8121131093) (lf 7231916398394055458848) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 8264916051025648255006) (lf 1564839) (lf 1564839)) (node (lf 12618104419007622332438) (lf 7231790284410349322248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140754468896956) (lf 7674737355146901635140) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 999903581552427150) (lf 13423050824) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138605) (lf 9372062981116543303732) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 9445399575458545303564) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 828759099802173576) (lf 139654620758136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1613893) (lf 936847138716516372) (lf 1613893) (lf 1613893)) (node (lf 1144046262788374758) (lf 8191291195521168441358) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 783713206178758790) (lf 3244397) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783081) (lf 1008908581582143546) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 1153057307581481030) (lf 5302181903) (lf 5302181903)) (node (lf 16443547829) (lf 7674737335355692335136) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954912905) (lf 86871888715806) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 7231916385199915925512) (lf 16711868617) (lf 16711868617)) (node (lf 9445881521099734106302) (lf 8781587036667273412678) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454621) (lf 94569274638376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 9372081019704308629600) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 7231970430594467725324) (lf 123710025113761) (lf 123710025113761)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 4094042157) (lf 1008893188419354654) (lf 4094042157) (lf 4094042157)) (node (lf 98531217785703672605851654) (lf 10737836064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323012656) (lf 8781370836397368541204) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 86321931657363) (lf 3506547) (lf 86321931657363) (lf 86321931657363)) (node (lf 417811) (lf 1144024266984898632) (lf 417811) (lf 417811)) (node (lf 132505178579145) (lf 15972810803) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249018101) (lf 9445579739234849751088) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521223348365) (lf 1080969471201927232) (lf 88521223348365) (lf 88521223348365)) (node (lf 8254890043) (lf 9298059827641410191404) (lf 8254890043) (lf 8254890043)) (node (lf 1117010369560772760) (lf 7674737322161552801800) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889590881)) (node (node (lf 12148121763) (lf 136350985551916) (lf 12148121763) (lf 12148121763)) (node (lf 17114325179) (lf 891811141637423112) (lf 17114325179) (lf 17114325179)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549)) (lf 3227925)))) (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 116561118134336) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 891811141905858572) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389533797) (lf 7231844330904412749838) (lf 8389533797) (lf 8389533797))) (node (node (lf 756688309476966532) (lf 3391829) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221927) (lf 864785696924631084) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 1112497972228702268) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 8781541973183208931348) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 13087473688) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 1144039660147687524) (lf 466967) (lf 466967)) (node (lf 5704818709) (lf 5460875831733246869512) (lf 5704818709) (lf 5704818709)) (node (lf 1056893) (lf 8781532987974186729532) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 123155503644696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658630518499585720364) (lf 8855301942174068244526) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 12913288357932668928030) (lf 7674485122781442850828) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 141304224751857))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 125359358771296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933595480224) (lf 936826793187762190) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13503521126143398363182) (lf 8781496933888400261134) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 918828892453707914) (lf 3342687) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695688745) (lf 1026916383021891630) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925259) (lf 1153029268759904324) (lf 1925259) (lf 1925259)) (node (lf 8389566517) (lf 96767761055776) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188937) (lf 15033524320) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023591) (lf 7084324435803647606824) (lf 2023591) (lf 2023591)) (node (lf 14430134423) (lf 81372987424776) (lf 14430134423) (lf 14430134423)) (node (lf 115457138711704186634747966) (lf 9445624786226239815748) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293663) (lf 15302099044) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 9371954901322555981888) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 7305631306099873546252) (lf 70925010329681) (lf 70925010329681)) (lf 3162371))) (node (node (node (lf 1155205) (lf 3408193) (lf 1155205) (lf 1155205)) (node (lf 1342104577880981538) (lf 1080949682677350424) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 11953940559313576148996) (lf 9933086740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144045712696983726) (lf 122055320911886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 188435) (lf 3162479) (lf 188435) (lf 188435)) (node (lf 132503030833321) (lf 1135009371148746810) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 13960110160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1040503) (lf 9445624766435030515744) (lf 1040503) (lf 1040503))) (node (node (lf 10268876937) (lf 95667981738030) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 96766150443016) (lf 16711950549) (lf 16711950549)) (node (lf 2105473) (lf 130855172161606) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624773784) (lf 131952670539816) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 9372081032898448162936) (lf 8523358271) (lf 8523358271)) (node (lf 17248821409) (lf 7305793435686459179020) (lf 17248821409) (lf 17248821409)) (lf 3244301))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 1134993977985957918) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575462789314) (lf 1071955128343183392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 1117009266290393172) (lf 1466515) (lf 1466515)) (node (lf 123159329734856) (lf 17180917811) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056315) (lf 107763951239216) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413179532) (lf 1144021520621748288) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 104466222637234) (lf 8855446056262632734764) (lf 104466222637234) (lf 104466222637234)) (node (lf 16846151899) (lf 9445624753240890982408) (lf 16846151899) (lf 16846151899)) (lf 70926889394241)) (node (node (lf 11611218053) (lf 102266258800686) (lf 11611218053) (lf 11611218053)) (node (lf 1581121) (lf 1112503466297262088) (lf 1581121) (lf 1581121)) (node (lf 134155788370116) (lf 8781650055176219508748) (lf 134155788370116) (lf 134155788370116)) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 136352327729216) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 9395658764) (lf 106115557171361) (lf 106115557171361)) (node (lf 200119438671972) (lf 8781370833098833657870) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 900812294652502150) (lf 3490135) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 1026915283510263852) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 1112519962461585468) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056371) (lf 8781587009179482718228) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 10603749406) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 1144040759659315302) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 7305550239107557474312) (lf 16443416773) (lf 16443416773)) (node (lf 1024061) (lf 108864268189756) (lf 1024061) (lf 1024061))) (node (node (lf 122606352326799) (lf 139648178307096) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 9150593962542034059310) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 9445372553860781031436) (lf 122610245099679) (lf 122610245099679)) (lf 141304224686273))) (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 1333096279248805896) (lf 139653010145376) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 565315) (lf 9530433550) (lf 565315) (lf 565315)) (node (lf 140203907735787) (lf 107761669537806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1216014782356905990) (lf 3391845) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446953) (lf 1135002774078980142) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 13288128563) (lf 13758931085) (lf 13758931085)) (node (lf 16980582645) (lf 103364830920736) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598984) (lf 15436636262) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 6641611585233067819048) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 6936696422425988169736) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358985951) (lf 122058944790596) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1297089473536073758) (lf 16912711804) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 139100905971869) (lf 9298276011418640646208) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510223393) (lf 9445453618654073847820) (lf 6510223393) (lf 6510223393)) (lf 3318163))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 8855211858086892765208) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 792721498770374688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584210993) (lf 140747018862606) (lf 7584210993) (lf 7584210993))) (node (node (lf 945853788350218387) (lf 3309935) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8855301943827497320616) (lf 1116998271174115392) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 62128917192783) (lf 1071971068510322768) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089207) (lf 9445669802431304302624) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 116561320050772) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 7379535393577343860780) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 103363220307976) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841345) (lf 8781650092559614853200) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1335331) (lf 95669054717996) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 1112467182413004808) (lf 8523341871) (lf 8523341871)) (node (lf 6778806307) (lf 8781532961585907662860) (lf 6778806307) (lf 6778806307)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 837761900137103400) (lf 1433647) (lf 1433647)) (node (lf 1035945575395639430) (lf 882803945067020336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663295664) (lf 7231970434992514236436) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1080981568782991446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 5239505895649074839560) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 108863462883376) (lf 17114833147) (lf 17114833147))) (node (node (lf 103364630315148) (lf 1117015865977405536) (lf 103364630315148) (lf 103364630315148)) (node (lf 137451705688242) (lf 9298239971626505338924) (lf 137451705688242) (lf 137451705688242)) (node (lf 23354671188) (lf 9445669789237164769288) (lf 23354671188) (lf 23354671188)) (lf 70926084087873)) (node (node (lf 15369314437) (lf 131953073193006) (lf 15369314437) (lf 15369314437)) (node (lf 70922862567473) (lf 9127780360) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400238163494748198) (lf 5903624714399380570126) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 123158724870216) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 1153019920293822476) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639378441600794668) (lf 7674638246268285353998) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 1135001674567352364) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 22146564162) (lf 1112497972765573188) (lf 22146564162) (lf 22146564162)) (node (lf 9224480056518695862450) (lf 9445732846229017837588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 13087637548) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 1135043456009207928) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 9445372551661757775880) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 122058407919676) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 855771900802154638) (lf 11678220334) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399665325) (lf 9150666020136072118318) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008928926708973726) (lf 7674512144379207122956) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141303956119745))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1409392645) (lf 1409392645)) (node (lf 12416589993) (lf 136355548954736) (lf 12416589993) (lf 12416589993)) (node (lf 1614019) (lf 1112485874916261908) (lf 1614019) (lf 1614019)) (node (lf 140203907735727) (lf 8191246159524894654478) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 3424615) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333661736) (lf 1080962877085319220) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7449747535) (lf 1071965574978715718) (lf 7449747535) (lf 7449747535)) (node (lf 16980549861) (lf 8191237162221244547104) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 16913031292) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 6641611587432091074604) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 8191075019440519381000) (lf 16711868629) (lf 16711868629)) (node (lf 141304358756543) (lf 140750642741316) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954589) (lf 117658348077086) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 9298240000213807661152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321425) (lf 7674638245168773726220) (lf 15101321425) (lf 15101321425)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 774706007795662878) (lf 4094009357) (lf 4094009357)) (node (lf 8412670172895966150788) (lf 1112496870838009888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657969233) (lf 7305631310497920057364) (lf 8657969233) (lf 8657969233))) (node (node (lf 10182836929063844724740) (lf 3359091) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1080969475564863656) (lf 1008916278163537992) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1513271052884099144) (lf 14899634270) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1693423836756623476) (lf 130852622024736) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 18924945426) (lf 136352529350776) (lf 18924945426) (lf 18924945426)) (node (lf 1531963) (lf 9298023798844391161900) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 8191237149027105013768) (lf 16711753881) (lf 16711753881)) (node (lf 70927023743073) (lf 130856782774366) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1859747) (lf 109962706092076) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 882780298319126536) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331)) (lf 3293455))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436111) (lf 1008898685977493544) (lf 3154436111) (lf 3154436111)) (node (lf 44535120453641) (lf 11811577904) (lf 44535120453641) (lf 44535120453641)) (node (lf 111830139851395718072385586) (lf 7674728321559367811092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 1026943870812586080) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 6936606350433440595976) (lf 14698602707) (lf 14698602707)) (node (lf 17114816747) (lf 114361021104176) (lf 17114816747) (lf 17114816747))) (node (node (lf 2214846479) (lf 10470227992) (lf 2214846479) (lf 2214846479)) (node (lf 68723839311931) (lf 7084360467899201519662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 130851011411976) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 810742502202294404) (lf 131953475846196) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 96718788228421268288241712) (lf 639588116323221516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846534) (lf 7305577264003856629774) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 1026919682631073924) (lf 131953878499386) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115691421873) (lf 846775145632071692) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 9445399576558056931342) (lf 16040943843) (lf 16040943843))) (node (node (lf 110511187370119) (lf 3293521) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 783720903631814700) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 882808893070671932) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 7674737328758622568468) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16443154581) (lf 1080989265364385892) (lf 16443154581) (lf 16443154581)) (node (lf 5704933397) (lf 76974940848136) (lf 5704933397) (lf 5704933397)) (node (lf 9372081034554964132026) (lf 140749300564016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311925) (lf 7084387489496965791790) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364353055) (lf 6493893502061884063756) (lf 69825364353055) (lf 69825364353055)) (lf 141304358904033))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 882803942785318926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438291503) (lf 7305757407988951777294) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 3211615) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365801) (lf 900815593455288366) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794243) (lf 13154312260) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 7305703374689027883040) (lf 8121131061) (lf 8121131061))) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248573974) (lf 7305577260705321746440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089087) (lf 8191246189211708604484) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 14228357204) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 8855446067257749012544) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338129) (lf 6493974566855176880140) (lf 6510338129) (lf 6510338129)) (lf 9482770506746634698944))) (node (node (node (lf 1122437) (lf 3309885) (lf 1122437) (lf 1122437)) (node (lf 3959808045) (lf 139654889193596) (lf 3959808045) (lf 3959808045)) (node (lf 55531042054213) (lf 1112503467102568468) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080995317913796782) (lf 114358739402766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 1026922980091658298) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 999913478498795600) (lf 7449862223) (lf 7449862223)) (node (lf 16443416757) (lf 8191246169420499304480) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349909) (lf 92369446854696) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 9150368781461153497132) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 7305703361494888349704) (lf 14430052505) (lf 14430052505)) (node (lf 9445881521099733975230) (lf 9445669823322025230406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123708011454617) (lf 95668786282536) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9298276037806919712880) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 7305757406889440149516) (lf 141302345490593) (lf 141302345490593)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 3288702989) (lf 1026907586928869406) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821735768159698950) (lf 12013797408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141303419363537) (lf 9445453623052120358932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 1008922875233304660) (lf 1482931) (lf 1482931)) (node (lf 132506252353741) (lf 15973376110) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114361) (lf 7305793455477668479024) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914654638229) (lf 1080971125838446656) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 9371846803936382615596) (lf 516155) (lf 516155)) (node (lf 1117015867253129368) (lf 8191246156226359771144) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889590849)) (node (node (lf 15369347235) (lf 138550008840236) (lf 15369347235) (lf 15369347235)) (node (lf 12819226783) (lf 891787500996575240) (lf 12819226783) (lf 12819226783)) (node (lf 1603345245797105732) (lf 8781587004781436207116) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277077)))) (node (node (node (node (lf 286727) (lf 3424553) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 123158187999296) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 936847138179645452) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584129069) (lf 7305631307199385174030) (lf 7584129069) (lf 7584129069))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 900814493943660588) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 12617932860) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023603) (lf 9445624759837960749076) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 1278091) (lf 5838725143) (lf 5838725143)) (node (lf 516135) (lf 1080990364876013670) (lf 516135) (lf 516135)) (node (lf 12544308434414017740820) (lf 5903597689503081414664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8658067517) (lf 9445615774628938547260) (lf 8658067517) (lf 8658067517))) (node (node (lf 88521357582479) (lf 131951596797976) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696767532) (lf 9298023799943902789678) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 140202833862875) (lf 8190993956846249820172) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751841))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 1333096279248805926) (lf 131956428636256) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 9445602264933327044768) (lf 936847138313863182) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13503584177088541343790) (lf 7305793436785970806798) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 1035923582276649006) (lf 62126769446959) (lf 62126769446959)) (node (lf 1053962173263921290) (lf 1153057307447263300) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 7852564565) (lf 8781442900588476366880) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330320810210796666888) (lf 15033172035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2023575) (lf 7379472340983537303592) (lf 2023575) (lf 2023575)) (node (lf 14967038151) (lf 8781316786604770230280) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186634616894) (lf 8191291225207982391364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293657) (lf 15436316774) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9150666030031676768320) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 163830319906850) (lf 6346436649659320827928) (lf 163830319906850) (lf 163830319906850)) (node (lf 11953940565910645915652) (lf 16577101844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 8781650056275731136526) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1144016570403504186) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 13959618640) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 8191291205416773091360) (lf 974951) (lf 974951))) (node (node (lf 12416393365) (lf 107214061928494) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 8855247897879028072492) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 8781442887394336833544) (lf 15101239449) (lf 15101239449)) (node (lf 70927023841401) (lf 140750776959046) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453079196) (lf 136350717116456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 806221308240166920) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 7674728317161321299980) (lf 141302345375905) (lf 141302345375905)) (lf 3260685))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 1144001177240715294) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 1153057305031344160) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140753663541456) (lf 8191147083631627206676) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 1135023664799907924) (lf 1482805) (lf 1482805)) (node (lf 131955422757064) (lf 17181335680) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523849851) (lf 8781532981377116962864) (lf 8523849851) (lf 8523849851))) (node (node (lf 87971467526284) (lf 1008916274136809539) (lf 87971467526284) (lf 87971467526284)) (node (lf 1126004373065261234) (lf 9150593961442522431532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853434066) (lf 8191291192222633558024) (lf 137453853434066) (lf 137453853434066)) (lf 70926621089889)) (node (node (lf 15369347241) (lf 105564793733166) (lf 15369347241) (lf 15369347241)) (node (lf 35738356260913) (lf 1112511162878771208) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 9445732841830971326476) (lf 1892455) (lf 1892455)) (lf 3375385)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 138551351017536) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 12013633548) (lf 141300197728441) (lf 141300197728441)) (node (lf 200118633267244) (lf 9445453619753585475598) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 900812294652502148) (lf 3539287) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 1035922482765021228) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490495625) (lf 891820483057057843) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 9445669795834234535956) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 13087522846) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 1117024659453182064) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 8190993954647226564616) (lf 14295802005) (lf 14295802005)) (node (lf 141304224768189) (lf 8781541995173441486908) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365609119) (lf 10604478494) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 9371954891426951331886) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612319) (lf 5903624713299868942348) (lf 140202699612319) (lf 140202699612319)) (lf 141304224555201))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 131956697071716) (lf 11879653543) (lf 11879653543)) (node (lf 581699) (lf 16577052686) (lf 581699) (lf 581699)) (node (lf 132507192090799) (lf 8781532962685419290638) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1216014783430647814) (lf 3457381) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11215908654132681343016) (lf 1144009973333737518) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114362968211596) (lf 13289021510) (lf 114362968211596) (lf 114362968211596)) (node (lf 16712114405) (lf 8781496943784004911136) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345582600) (lf 16107044931) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639449) (lf 8855220874082240544808) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 7231844327605877866504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358985919) (lf 8781650085962545086532) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1297089473536073752) (lf 17046929534) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 139100905906333) (lf 9372062987713613070400) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838113) (lf 6936768482219049484300) (lf 8657838113) (lf 8657838113)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 6641611576436974796824) (lf 4094042157) (lf 4094042157)) (node (lf 7822338331541218279556) (lf 792721503333777440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 70926084202577) (lf 9445804900524521013262) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 1135012669683630144) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192777) (lf 1112519963803762768) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 12416393353) (lf 126456924700774) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 8781496930589865377800) (lf 16711950537) (lf 16711950537)) (node (lf 70927023808625) (lf 130855843250256) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 806225706286743560) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 9445615748240659480588) (lf 15504023779) (lf 15504023779)) (lf 3211535))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719375) (lf 864783497901375528) (lf 3288719375) (lf 3288719375)) (node (lf 1646665) (lf 1112497971423395888) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 7305757411287486660628) (lf 958563) (lf 958563))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 1117010365802020950) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 16980599019) (lf 8781541988576371720240) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413179532) (lf 1144037463741677664) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548349) (lf 9372026947921477763116) (lf 1548349) (lf 1548349)) (node (lf 23354900576) (lf 122054918258696) (lf 23354900576) (lf 23354900576)) (lf 116061638510497148659695680)) (node (node (lf 12148121733) (lf 102266661453876) (lf 12148121733) (lf 12148121733)) (node (lf 70922862567457) (lf 16577003528) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012120989734) (lf 6493920524759159963662) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 131954818023496) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 1153057303689166860) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 8191147080333092323342) (lf 1957999) (lf 1957999))) (node (node (lf 17985282052) (lf 3277149) (lf 17985282052) (lf 17985282052)) (node (lf 1071961176731410574) (lf 1144008873822109740) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1679555) (lf 936856486645727300) (lf 1679555) (lf 1679555)) (node (lf 2007157) (lf 130851816718356) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 13087653934) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1144050655263965304) (lf 1564851) (lf 1564851)) (node (lf 52232641470535) (lf 5903624711100845686792) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153060609606975676) (lf 8781650081564498575420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999887088878010510) (lf 12080873524) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 103916399599773) (lf 9298276001523035996206) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144037465621479582) (lf 8191020978444014092300) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141303419248833))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 11879653513) (lf 138554572243056) (lf 11879653513) (lf 11879653513)) (node (lf 1630403) (lf 882803943187972116) (lf 1630403) (lf 1630403)) (node (lf 131407411994799) (lf 108861181181966) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86871016292486) (lf 3457383) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318524526761) (lf 864793393506025530) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465167) (lf 1112519963132674118) (lf 5436465167) (lf 5436465167)) (node (lf 16980549845) (lf 107762877497376) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 7084333445201925619756) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 87970057289736) (lf 14430150809) (lf 14430150809)) (node (lf 140204578824415) (lf 9445804930211334963268) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677910169) (lf 123155906297886) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 9372026976508780085344) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821471) (lf 8191147079233580695564) (lf 17248821471) (lf 17248821471)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 499757) (lf 837756402578964510) (lf 499757) (lf 499757)) (node (lf 1630279) (lf 891811143248035872) (lf 1630279) (lf 1630279)) (node (lf 8657969201) (lf 7674566191972782178324) (lf 8657969201) (lf 8657969201))) (node (node (lf 10182981044251920580612) (lf 3391859) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 434227) (lf 1080973872201597000) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 14899142750) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13872528070710259515448) (lf 140748226822176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18925174814) (lf 1008900880973979692) (lf 18925174814) (lf 18925174814)) (node (lf 4228358203) (lf 8486403088396713525292) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867253227720) (lf 107761266884616) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023743041) (lf 140752387571806) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11611218083) (lf 123156845821996) (lf 11611218083) (lf 11611218083)) (node (lf 17114341567) (lf 882803942382665736) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 8781541968785162420236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326223))) (node (node (node (lf 9740205143286557491204) (lf 3178833) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468967) (lf 1080956280015552552) (lf 7449468967) (lf 7449468967)) (node (lf 44535120437257) (lf 12013928496) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 8191237155624174780436) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622741) (lf 1080987066341130336) (lf 12416622741) (lf 12416622741)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (node (lf 17114816731) (lf 8781587024572645507120) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (node (lf 33539064504365) (lf 8264952088618760306734) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 140746616209416) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 1026919682631073954) (lf 138550545711156) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 96718788228421268288241696) (lf 806222408020246540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720846502) (lf 7674512145478718750734) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293467))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 882803942651101196) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 6493974567954688507918) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261111943) (lf 3342673) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943850287122137102) (lf 810742501396086828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 1112496872717058108) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 8191246162823429537812) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 3211649) (lf 1677910035) (lf 1677910035)) (node (lf 9002857885867424759956) (lf 1117018062383415396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 8781280757807751200776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 7305793462074738245692) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 105563317338136) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311917) (lf 9150422825756193669166) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913288357932668993614) (lf 7231763265011608305676) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 141304358904001))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 882783600276701198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503584177088541540430) (lf 8191201123528620867598) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 918820095354028164) (lf 3277151) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416622125) (lf 954858788983832622) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925315) (lf 16577495108) (lf 1925315) (lf 1925315)) (node (lf 8389566565) (lf 7674638256163890004000) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619768329) (lf 14228676692) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 9298023791147809767454) (lf 2023615) (lf 2023615)) (node (lf 14967038163) (lf 7674512142180183867400) (lf 14967038163) (lf 14967038163)) (node (lf 70927023726687) (lf 108864805060676) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749209) (lf 14362574934) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 9150593972437638709312) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838175) (lf 6936696424625011425292) (lf 8657838175) (lf 8657838175)) (lf 9482770504547611443392))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 3959791651) (lf 756690509506084888) (lf 3959791651) (lf 3959791651)) (node (lf 11953940565910847266882) (lf 9932529684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1144046262788374702) (lf 8781587005880947834894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 1080966175620202554) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989263) (lf 1112511167710609488) (lf 6375989263) (lf 6375989263)) (node (lf 9298276040562678857908) (lf 108862389141536) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10805780629) (lf 107213659275304) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 9371729710346070769708) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 7674638242969750470664) (lf 16711868569) (lf 16711868569)) (node (lf 9445881518900173848766) (lf 122059079008326) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 864779649745649816) (lf 105564391079976) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 9372063014101892137072) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 103363488743436) (lf 17248821457) (lf 17248821457)) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 1080950782457413662) (lf 4094009357) (lf 4094009357)) (node (lf 127008023060679) (lf 10738393120) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419363505) (lf 7231916391796985692180) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 1026937273742819412) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 15972884590) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018041) (lf 7674728336952530599984) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914654638221) (lf 1116999922857476160) (lf 103914654638221) (lf 103914654638221)) (node (lf 1007675) (lf 8265105209906579554348) (lf 1007675) (lf 1007675)) (node (lf 1117015867118911640) (lf 108860778528776) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889525345)) (node (node (lf 15369412771) (lf 139649520484396) (lf 15369412771) (lf 15369412771)) (node (lf 17114325167) (lf 1112497968739041288) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 9445669791436188024844) (lf 15369789637) (lf 15369789637)) (lf 3293461)))) (node (node (node (node (lf 548871) (lf 3457321) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 125357211287616) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 999897532962947084) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389533741) (lf 8191075022739054264334) (lf 8389533741) (lf 8389533741))) (node (node (lf 900812293645844612) (lf 3424599) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458762415) (lf 954857689472204844) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512009) (lf 16577429564) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 8191291198819703324692) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 1278019) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516119) (lf 1117019161895043174) (lf 516119) (lf 516119)) (node (lf 14295916741) (lf 6936615357632695353352) (lf 14295916741) (lf 14295916741)) (node (lf 8658067517) (lf 7674737350748855124028) (lf 8658067517) (lf 8658067517))) (node (node (lf 122606352326807) (lf 136349643374616) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900734477227950124) (lf 8486511175887282241582) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025162911) (lf 78074720927756) (lf 123710025162911) (lf 123710025162911)) (lf 141304224751809))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 1333096278779019272) (lf 136354475212896) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 9445602263833815416992) (lf 9529876494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332299202606) (lf 7674728318260832927758) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 1080959578550435886) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432133) (lf 936857586157355078) (lf 14027432133) (lf 14027432133)) (node (lf 7852564533) (lf 7231970441589584003104) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428900450345598996) (lf 15033983072) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 8264916056523206393896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038103) (lf 9445399573259522048008) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711701987074490430) (lf 114362363281476) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1297071879269629976) (lf 16107405424) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 103915996946589) (lf 9298239982621621616704) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329633) (lf 8191075021639542636556) (lf 70925010329633) (lf 70925010329633)) (lf 3227907))) (node (node (node (lf 1220741) (lf 3506497) (lf 1220741) (lf 1220741)) (node (lf 163831125229612) (lf 6420241640352802766872) (lf 163831125229612) (lf 163831125229612)) (node (lf 112713432342661) (lf 1071955127537877012) (lf 112713432342661) (lf 112713432342661)) (node (lf 8657969263) (lf 9445732842930482954254) (lf 8657969263) (lf 8657969263))) (node (node (lf 14161191059) (lf 3260783) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 1008911880117026880) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412361) (lf 16577593424) (lf 53331750412361) (lf 53331750412361)) (node (lf 974935) (lf 114359947362336) (lf 974935) (lf 974935))) (node (node (lf 101715631349897) (lf 109964250284104) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 7231970428395444469768) (lf 16711852233) (lf 16711852233)) (node (lf 70927023841393) (lf 9445804931310846591046) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880453079192) (lf 138549740404776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 1112466082901360648) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564843680) (lf 8191237151226128269324) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293453))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 774711505353801768) (lf 12684992653) (lf 12684992653)) (node (lf 1035937878814244998) (lf 846775148047990832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140753663541424) (lf 96766955749396) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608782356) (lf 1144030864054665300) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131956429430988) (lf 17180917879) (lf 131956429430988) (lf 131956429430988)) (node (lf 8389615675) (lf 7674737344151785357360) (lf 8389615675) (lf 8389615675))) (node (node (lf 103364831715476) (lf 1080987063388209219) (lf 103364831715476) (lf 103364831715476)) (node (lf 1126004373065261234) (lf 9371954890327439704108) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402709) (lf 114358336749576) (lf 8389402709) (lf 8389402709)) (lf 70926621089857)) (node (node (lf 12148088965) (lf 109962840309806) (lf 12148088965) (lf 12148088965)) (node (lf 35738356162593) (lf 9127223304) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 130851279847436) (lf 61029808136231) (lf 61029808136231)) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 139650862661696) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 16577036300) (lf 106115557105825) (lf 106115557105825)) (node (lf 200119438671916) (lf 7231916388498450808846) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 1155211) (lf 3178845) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 1080958479038808108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399305) (lf 891820490371940420) (lf 14027399305) (lf 14027399305)) (node (lf 1859763) (lf 122055723565076) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 13087604776) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 1135039057962696816) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 78074452492296) (lf 16443416725) (lf 16443416725)) (node (lf 141304224719037) (lf 9445624781828193304636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 11275567144) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 9150620984139798331438) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 6493920523659648335884) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250849))) (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 131956831289446) (lf 11342766217) (lf 11342766217)) (node (lf 680003) (lf 1071955127135223822) (lf 680003) (lf 680003)) (node (lf 140203907735783) (lf 9445615749340171108366) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1216014783430770703) (lf 3359079) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11216124826914795126824) (lf 837768497206870068) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5436465223) (lf 13288529990) (lf 5436465223) (lf 5436465223)) (node (lf 16712114389) (lf 7305793446681575456800) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 9150368779262130241576) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 7305631303900850290696) (lf 15101255893) (lf 15101255893)) (node (lf 141304358887647) (lf 9445732872617296904260) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357631641) (lf 92369580261406) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084401006900703232156) (lf 9372081002112122585152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010214945) (lf 7231916387398939181068) (lf 70925010214945) (lf 70925010214945)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 8855220865286147522584) (lf 3288702989) (lf 3288702989)) (node (lf 8412634141899923931268) (lf 1112485875721568288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 70926084202545) (lf 6493974571253223391252) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080969475564880044) (lf 1144019868938387520) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473473078771784) (lf 1153057308252569680) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023639) (lf 8781650066171335786528) (lf 2023639) (lf 2023639))) (node (node (lf 6789122479188201341064) (lf 131951865233475) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 7379562415175108132908) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 7305793433487435923464) (lf 15101141145) (lf 15101141145)) (node (lf 70927023808609) (lf 140751448047696) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 811043) (lf 102266124582956) (lf 811043) (lf 811043)) (node (lf 12953575611) (lf 806232303356608520) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 7674737324360576057356) (lf 15772459235) (lf 15772459235)) (lf 3244303))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 900812294920405032) (lf 7449485359) (lf 7449485359)) (node (lf 44535120453701) (lf 999897535378866224) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007715) (lf 103364025614356) (lf 1007715) (lf 1007715))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 11363716799950764785684) (lf 1135024764311535702) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14698586323) (lf 5903588682303826657288) (lf 14698586323) (lf 14698586323)) (node (lf 16980599003) (lf 9445624775231123537968) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 1117018065000661092) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 9372062976718496792620) (lf 35738222026805) (lf 35738222026805)) (node (lf 23354900564) (lf 8781650052977196253192) (lf 23354900564) (lf 23354900564)) (lf 116061638510497148122693696)) (node (node (lf 15369412781) (lf 105565196386356) (lf 15369412781) (lf 15369412781)) (node (lf 35737953509409) (lf 1071955126732570632) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526599) (lf 6936642382528994508814) (lf 131407143526599) (lf 131407143526599)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 136352864600136) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 806232303759261710) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574823) (lf 96766553096206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 147337511018500) (lf 3293533) (lf 147337511018500) (lf 147337511018500)) (node (lf 8781505959783715618958) (lf 810743600907714606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794253) (lf 1112503470323793988) (lf 1794253) (lf 1794253)) (node (lf 8389599349) (lf 140747421515796) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 13087703092) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 1144052854287220860) (lf 1466535) (lf 1466535)) (node (lf 47834326425623) (lf 6493920521460625080328) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946108) (lf 130854501072956) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 999903581619609750) (lf 12483526714) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100906021037) (lf 8265105214304626065460) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144037465621446814) (lf 81373255860236) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482770506747171700960))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 139654083887216) (lf 12416524425) (lf 12416524425)) (node (lf 1728707) (lf 891811142442729492) (lf 1728707) (lf 1728707)) (node (lf 140203773485231) (lf 8781541969884674048014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 3178861) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751783085) (lf 900822190525055034) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 1153030368271532102) (lf 6375989319) (lf 6375989319)) (node (lf 16980549813) (lf 8781532972581023940640) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 774702703288090648) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 7379481350381815316524) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 8781370829800298774536) (lf 16711950551) (lf 16711950551)) (node (lf 140203773386943) (lf 8191291226307494019142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454623) (lf 131951999451166) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 9298276029010826690656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321377) (lf 96766418878476) (lf 15101321377) (lf 15101321377)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 368653) (lf 954849992890810398) (lf 368653) (lf 368653)) (node (lf 56630687899719) (lf 936847139521822752) (lf 56630687899719) (lf 56630687899719)) (node (lf 7583965233) (lf 8191075026037589147668) (lf 7583965233) (lf 7583965233))) (node (node (lf 10182981059645083369476) (lf 3424627) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 483379) (lf 1117002669220626504) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 16577708126) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1693419988264583224) (lf 8191201142220318539824) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18925174802) (lf 1080958477897957420) (lf 18925174802) (lf 18925174802)) (node (lf 499771) (lf 8855337969871575646252) (lf 499771) (lf 499771)) (node (lf 1008923978503880856) (lf 8781532959386884407304) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023611969) (lf 140753461313646) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12148088995) (lf 126455380754476) (lf 12148088995) (lf 12148088995)) (node (lf 12819325103) (lf 882780301741817864) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 9445624755439914237964) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 9740205152082650513412) (lf 3211601) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243471) (lf 1116985077034582056) (lf 4228243471) (lf 4228243471)) (node (lf 12101424440460528091144) (lf 11812134960) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2056437) (lf 107762072190996) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058197) (lf 1117015863360159840) (lf 12685058197) (lf 12685058197)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816699) (lf 122057602613296) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022421519) (lf 94568200896536) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 8855247898978539700270) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 9445804897225986129928) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002305)) (node (node (lf 1026915284316078212) (lf 105565599039546) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 96718788228421268288176160) (lf 806225706555179020) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1108012517094375590) (lf 8191020979543525720078) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326235))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 548869) (lf 548869)) (node (lf 2751782947) (lf 109964048269376) (lf 2751782947) (lf 2751782947)) (node (lf 141300197744829) (lf 1112496869495832588) (lf 141300197744829) (lf 141300197744829)) (node (lf 137454927306978) (lf 6936696425724523053070) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 837764099160358956) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 891816092325429308) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 108861583835156) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 10201096216) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 1135032460892930148) (lf 516153) (lf 516153)) (node (lf 7852433477) (lf 9445363544462503018504) (lf 7852433477) (lf 7852433477)) (node (lf 1024123) (lf 107764756545596) (lf 1024123) (lf 1024123))) (node (node (lf 6375596047) (lf 109961363914776) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913153249393488019486) (lf 7305550241306580729868) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 141304358772929))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 139652339056726) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545760) (lf 891811142040076302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13503584177088541540398) (lf 103363622961166) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 1008901984512376878) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925339) (lf 1071964475467087940) (lf 1925339) (lf 1925339)) (node (lf 8389566549) (lf 8191147090228696973344) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619751945) (lf 14362894422) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 6420241649148895789096) (lf 1368215) (lf 1368215)) (node (lf 14430134471) (lf 8191020976244990836744) (lf 14430134471) (lf 14430134471)) (node (lf 115457138711704186634747998) (lf 8781541999571487998020) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53328528793625) (lf 15033663584) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 9298167925027583557696) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338081) (lf 7231844329804901122060) (lf 6510338081) (lf 6510338081)) (lf 9482761497348356702400))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 3959808035) (lf 774704908015599640) (lf 3959808035) (lf 3959808035)) (node (lf 11953868501719538221060) (lf 12013699092) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1144046262788341934) (lf 9445669792535699652622) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 172051) (lf 3342701) (lf 172051) (lf 172051)) (node (lf 106114751766697) (lf 1116994972639232058) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731087) (lf 13959299123) (lf 7449731087) (lf 7449731087)) (node (lf 991351) (lf 8781541979780278698016) (lf 991351) (lf 991351))) (node (node (lf 101715094446217) (lf 94568469520428) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 8191147077034557440008) (lf 15101239497) (lf 15101239497)) (node (lf 9408965512754617893054) (lf 8781650087062056714310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008894837821505688) (lf 123156577386536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 9372081028500401651824) (lf 4362592287) (lf 4362592287)) (node (lf 15101206689) (lf 9445579719443640451084) (lf 15101206689) (lf 15101206689)) (lf 3195149))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 12685025453) (lf 1116979579476443166) (lf 12685025453) (lf 12685025453)) (node (lf 127008023044231) (lf 16577200160) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507191877809) (lf 7305703368091958116372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 1080980469271363668) (lf 1466531) (lf 1466531)) (node (lf 1080987069898653896) (lf 16577839214) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1153058410315284664) (lf 8191237171017337569328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386137229) (lf 1135014321366990912) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001528627387) (lf 9371909854331165917228) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070931) (lf 8781541966586139164680) (lf 14967070931) (lf 14967070931)) (lf 70926889525313)) (node (node (lf 12148121769) (lf 98967723868206) (lf 12148121769) (lf 12148121769)) (node (lf 17114325151) (lf 936847137911209992) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 122055186694156) (lf 16443547845) (lf 16443547845)) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3506473) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 131954281152576) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 1112511163147206668) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389435437) (lf 87970459942926) (lf 8389435437) (lf 8389435437))) (node (node (lf 7379454317793297612932) (lf 3473751) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 1008900885000749100) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399365) (lf 1071960077420576828) (lf 14027399365) (lf 14027399365)) (node (lf 2056403) (lf 114359142055956) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 1597596) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 1135033560404557926) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916693) (lf 7231763262812585050120) (lf 14295916693) (lf 14295916693)) (node (lf 1024117) (lf 8191246184813662093372) (lf 1024117) (lf 1024117))) (node (node (lf 105014166282383) (lf 138548666662936) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696718380) (lf 8855446057362144362542) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140202833862815) (lf 8781289767206029213708) (lf 140202833862815) (lf 140202833862815)) (lf 141304224686305))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724719606218145800) (lf 138553498501216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1597507) (lf 12013649934) (lf 1597507) (lf 1597507)) (node (lf 132507192090855) (lf 8191237152325639897102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1215997190170861574) (lf 3539297) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62126769446957) (lf 1116988375569465390) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432077) (lf 1112503470458011718) (lf 14027432077) (lf 14027432077)) (node (lf 7852433461) (lf 7305757417884556427296) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 15302418532) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 8855211866882985787432) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 6493974564656153624584) (lf 14430036119) (lf 14430036119)) (node (lf 141304358985967) (lf 9445669822222513602628) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1297089471455674392) (lf 16644276344) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 139100905971885) (lf 9372026958916594040896) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 87970325725196) (lf 8657838161) (lf 8657838161)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 163831125213218) (lf 7084324427007554584600) (lf 163831125213218) (lf 163831125213218)) (node (lf 117111747289221) (lf 1153057304226037780) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211025) (lf 130851414065166) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 1080969474155085888) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 62127843434569) (lf 1071971067906097203) (lf 62127843434569) (lf 62127843434569)) (node (lf 2040055) (lf 8781587015776552484896) (lf 2040055) (lf 2040055))) (node (node (lf 10805780617) (lf 116558702665812) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 7084387488397454164012) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 7305757404690416893960) (lf 14295834777) (lf 14295834777)) (node (lf 70927023841377) (lf 122059750096976) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008911880453062808) (lf 139649252048936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228243487) (lf 806222407751811080) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 107761535320076) (lf 6913040483) (lf 6913040483)) (lf 3326221))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 103365905588364) (lf 783718704608559144) (lf 103365905588364) (lf 103365905588364)) (node (lf 8486466154191170060422) (lf 1112492473865175088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507124760752) (lf 8781442893991406600212) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525703317) (lf 3506553) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363716799950966136882) (lf 1008923974744932438) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131956429430984) (lf 17181892736) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523833403) (lf 8191246178216592326704) (lf 8523833403) (lf 8523833403))) (node (node (lf 103364831715468) (lf 1080987068958376032) (lf 103364831715468) (lf 103364831715468)) (node (lf 137451571470514) (lf 9150666019036560490540) (lf 137451571470514) (lf 137451571470514)) (node (lf 191323345518676) (lf 8781587002582412951560) (lf 191323345518676) (lf 191323345518676)) (lf 70926620958785)) (node (node (lf 15369412777) (lf 123156980039726) (lf 15369412777) (lf 15369412777)) (node (lf 35738221944865) (lf 12013600776) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219110) (lf 140746884644876) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 116561655005256) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 1071955127001006092) (lf 141300197728433) (lf 141300197728433)) (node (lf 200119438573612) (lf 7305703364793423233038) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 1171595) (lf 3195229) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410598) (lf 1116987276057837612) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 936859236700815496) (lf 891820486345408580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 8781650059574266019860) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 11543273516) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 1144046257217454192) (lf 1515671) (lf 1515671)) (node (lf 1098995421161226388) (lf 8781289765007005958152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754468946164) (lf 114361826410556) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122608365592719) (lf 11544002604) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 9298194936729743179822) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144037465621479638) (lf 7305577262904345001996) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141303956250817))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 138553901154406) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 1153019920428040206) (lf 811075) (lf 811075)) (node (lf 132507192058031) (lf 7674737325460087685134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961593105864873598982) (lf 3408231) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124835161333678124) (lf 864790094971142196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376005711) (lf 16577511494) (lf 6376005711) (lf 6376005711)) (node (lf 16712114357) (lf 7674728328156437577760) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 16644595832) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 9297942731852075089960) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 7674566185375712411656) (lf 14430150857) (lf 14430150857)) (node (lf 141304358887615) (lf 130855037943876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910173) (lf 105563719991326) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 9150666047623862812768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12987084341976450596896) (lf 7305703363693911605260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 401453) (lf 9371729699350954491928) (lf 401453) (lf 401453)) (node (lf 8412670170696942895236) (lf 882803943993278496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856716849) (lf 7231844334202947633172) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880040) (lf 954873082634993736) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513262256791076936) (lf 14898937907) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 9445732852826087604256) (lf 2039929) (lf 2039929))) (node (node (lf 155035032076306) (lf 136349911965816) (lf 155035032076306) (lf 155035032076306)) (node (lf 9150449853405299277976) (lf 8855301941074556616748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 7674728314962298044424) (lf 16711950489) (lf 16711950489)) (node (lf 70927023808577) (lf 9445804936808404729936) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 846775145363636232) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8191246158425383026700) (lf 15772475619) (lf 15772475619)) (lf 3260687))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 954855490448949288) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 1112511165563125808) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 7305793440084505690132) (lf 1007699) (lf 1007699))) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685090997) (lf 1144031963566293078) (lf 12685090997) (lf 12685090997)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 16980598971) (lf 8191291214212866113584) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214846487) (lf 1144050657881211000) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026797) (lf 6862999539014284247086) (lf 35738222026797) (lf 35738222026797)) (node (lf 191323345518676) (lf 9445732839631948070920) (lf 191323345518676) (lf 191323345518676)) (lf 141304359002361)) (node (node (lf 15369412741) (lf 123157382692916) (lf 15369412741) (lf 15369412741)) (node (lf 70922862469153) (lf 1153019920025387016) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 7231790287708884205582) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 138551887888456) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 846775145766289422) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856897071) (lf 8781442890692871716878) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17985536013) (lf 3342685) (lf 17985536013) (lf 17985536013)) (node (lf 1071961176664227982) (lf 837765198671986734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925325) (lf 999906881429028932) (lf 1925325) (lf 1925325)) (node (lf 8121131109) (lf 9445804903823055896596) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 7895981169550786134046) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248672278) (lf 6936642379230459625480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105000128700) (lf 140750105870396) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 999903581619609742) (lf 12886179904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139100906021021) (lf 8855446060660679245876) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915530088606) (lf 8781316788803793485836) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9482770506747171700928))) (node (node (node (lf 9463472261) (lf 3195197) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (node (lf 1859779) (lf 1112497969544347668) (lf 1859779) (lf 1859779)) (node (lf 140203773452463) (lf 9445624756539425865742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988618) (lf 3195245) (lf 95668115988618) (lf 95668115988618)) (node (lf 132503030849709) (lf 954865386053599290) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731143) (lf 1153030364848906310) (lf 7449731143) (lf 7449731143)) (node (lf 16443547861) (lf 9445615759235775758368) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 1080947480969371672) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 8264925065921484406828) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 9445453616455050592264) (lf 15101255833) (lf 15101255833)) (node (lf 9445881521099734106334) (lf 114362497499206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677893785) (lf 139648580960286) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 9372063005305799114848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490641) (lf 8781442889593360089100) (lf 141302345490641) (lf 141302345490641)) (lf 3227913))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350157) (lf 963857192145567774) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 1112503467907874848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926083956785) (lf 87970862596116) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10182981059645284720644) (lf 3473779) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 417827) (lf 1135017067730141256) (lf 417827) (lf 417827)) (node (lf 123709085556937) (lf 1153057309192093790) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693423836756623416) (lf 103365904662576) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 155035032076306) (lf 1008913531800387648) (lf 155035032076306) (lf 155035032076306)) (node (lf 8254890043) (lf 9150485875051465343020) (lf 8254890043) (lf 8254890043)) (node (lf 1117015867253227672) (lf 9445615746041636225032) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889590897)) (node (node (lf 15369314467) (lf 131952938975276) (lf 15369314467) (lf 15369314467)) (node (lf 12819325087) (lf 891787497708085256) (lf 12819325087) (lf 12819325087)) (node (lf 6778806341) (lf 8191291194421656813580) (lf 6778806341) (lf 6778806341)) (lf 3195157))) (node (node (node (lf 9740205152083657170950) (lf 3244369) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449600047) (lf 1134999475544096808) (lf 7449600047) (lf 7449600047)) (node (lf 1477220814650114056) (lf 16577331248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007267) (lf 8781532965983954173972) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16443220149) (lf 1135030261869674592) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 8781650074967428808752) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636831121423) (lf 95667712540696) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 9150395804158429397038) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 5460875833932270125068) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969585)) (node (node (lf 1026919682362589316) (lf 109963645616186) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 96718788228421268019740704) (lf 806232303625043980) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720617126) (lf 81373390077966) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p45101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc84f86990e5e428c3d087a50e0a1c4c84e86651c4a386c1308575214f1854852d07f1139428e206841f0659427e24d84a11e370ba4173802e9bd33de430a4b61893611ac36a846d1bd2392c74b803901361f3c422889f0aea1c143888f1b08321e843d38b610cde17ec7d6868d05161d1a5b0c4a1043a02f21b3c5a11eb2126c242846b0a5e149c36a846d096217d42fb8cd9093e128485190a50dca1b8484f832d0d32362c20683670c8a1e8c14687131c3609bc1318b5c86cf362c24f849d0cca1e2470d870304c60d9c712826f0e222d82852c56502a20cb420687a50c6e392484480c0a1471cbc39b8699065a1b840a88564a14312d425b84d1099a12e425d849b0b623b0c76a8e0d090a01b484e846ca13f127c25086e5065a1cdc14980c10c8a127c24e87890dca1b84196869907be1c0a84ecfad0c6e286a84dc4b71e6142663d386390f41425e84b84b50976168424e85af0b6238d4794908f1d7d425e2d78f34a12b1b942af4827914e209a849c1910b623ad2848ce330b62064475e508f8a5606442cc508d913e15c2822c03b2089422e01c809aa113062c0c7832ca10f082c5cc50858b621372841c039210302847bc8612a0ff229c462507d896202aa83dc05108ad18c631884aa9fd71b441f08fea8e871b443a15079808a124c22b507786a6090283ac6eb0d921d343108728a0e70b8c076834706090da61728368a0e3198c276506f828a073a836c3170626068243bc877093141ae42a887ca0d300ec04e906789ae41963e7884511090da61ef8368a02f02743e4807d0f7f238c3df48f9a02e23e2831c7d320c323d445f4fed9fda0bc282fc2811e0141762b1855d0efe416e35a86e6a0b30f6c3c2842aa0af0c5c189819891f723ec47c5055830e0562829c323085541460638158a09f410c04e504d8136000c0ac504b8fa6215647a8854a0930564823cf7f0f89411604d844720871f3c422885ca083218c47187d4a07f0524045482f91d620ba36fc6c70dbd40f635c8200a077042c80d50399df23bc423a8ee8a06f0d141205035842a17f2817c3d7205d40ce80082f0a0630ecc0b7502f84220b0414a502d829e022a801c2db0d46400a815c49509d140a62958598a04f053c0e4502584220a52801c6c7066a400a811c3e50c72084414f4fe38d9e0d4c7f1502186420c4c120501f86960f6c16684248dcf1b3c1a986e6a03b1b3c373501b8d8e1a8407586dd1117405c4454f8f84560c3c7c7880885e30b6c178500ba01604ba80cc2e3074a0d0c35e83049fdf1b4c7f7501791f62392117c33f0d8e08ba406c8d71019405618a8294a0270d0c2125011868607fa807c3a90e39403642588e991d623a2805c7b511dd3fd61728ff4845f08bc36e9009901a235c476500785c60d0c1825005867e1b1c16d86a320071b741779001905a239a7ffc10f1ffb0f9c0cc419f87b206620cdc19b0646067a7fdc1af0f8e3fe647a8802909f1ae42f4868d0e2d1ede3db884e9fef174c2f447ef8fde04c27fac3d506d1223e44788bb91ae22ea46cc6cf0d6e0d2437347ed91ee1fb23dcc7b911b219e27f9c82d0fd93fc618a83130e821a342fd4fef8ba617f27f6c849105b23dc4164feb8dfa1d0a419c7b910660c3a7f4c84b101723ac40548b591f622d27f3c12d061e3e3c3f54fe5843a18dc2ff47ef8fde23ac4254fe38d621b9a7f0c3ab02dd3f7e37886989fbb1b441f287430e8a1a44144832c9fb7053c0474fd988ea2f823f8c6f10e2d1ed63da87f09ee30b947b84fd78292023a7b8c6fd1ee13f5645a88fb0fd53f4e45a88fb10113f4612e86149f9f23ec445429b8de21d0214cc29906420a6a7e6c7e301b508860eb82208fc72164390c8cf0fc51c76390867d0e393f2e17283689f931aec38f442d8da608642ec85fa885310b418984289f0b12640508f8510d92f165d58bc30ea22f127e3c6bf0bd13f161a882409f8701247bb4fc182c23efe04a80470149107620e840b06593ef6295846a9f77230442bc8e310ad3dbe1a5824106421092291c6cd0a45207e0258f6e850b0a14187881f11d620da7dcc43b08d93ede04a804b0962029a7dac34b06a207327d9c269014d3ec639a85bf0c8a129c2cb4faf842a17fa7d6c09701793eae2e0859c9f5308742e985fa9f4f0ad47d2c7c711ea208a7b9c097017602f4046808b02360f8c1a88f728b1b12bc04a843b00da11ac01784e9014a02f405d811507c616340dc819c9eef02547bb4fa391e6204a3d7c09d0f921ebc42b84489f4315cc7cfc7cb1037233c44d47b18f62206a7cec14101f1205647a88149f3709dc0594f9981663dee7bd88149f2f09d41254f9591ee236a42fc8f310bd3e4e32886129f230c3c4158f8f91f620ca7c6c2710c960b4a7c5c23b01193e2609381ae9f0f204c7c2c8f30f893e0e02f80b29f031f143e8c8f30fa13dfe47987f49efb1fdc7bdc8f50fa53de646288a70f993dde25780a69eeb127c274430d86120c341fd48ab915a22aa075c4f10a3d038607080eb005d3dce369821506593dc61f0837086db0f8437e836c83e3077c0f8802e9edf12c422a4f6d878e06a41ff4f6b8da218fc7b4c21d0c013d9e10a85fa9ecb14cc08985649ec7085423285fc9ec301bc2384f5f865e0dd41fc4b998b9e17ba0f4c2af054a2e620edc1db03d200ba36cc6c70db1) (q (ReplayFast.packedGroup 6 0xadc13880bd002e029438e81b714253abe2e584ec8b0717cc75782610b06025c86e80bb017e005c02982711e1a12bc05281610c2a230c467889b221e22fc47a8823056e0fa427481cd024211cc45f88c311ea233c3de889b21b2348c2ba8509091e355286cc07b006a3a1a786d0dd04c2436c6b0861507d222f446088c311e6238c46787f50fc2226c2b985a1039607340b081211d06031c01a815d06ea0362757c5830be63abc6e18f0d04c643846f48d4f006200ec01c80611e0a39cc2488f158282022a787c27107d20ada757cf0f0be6098488382a121aa438c78a84c31d5e09bc4ef89e31e9b198c38e4f159bae43846b14f0f8b0617cc1309107012e06442e090d3017e23d41388823056e0fa40e687758eea072a757d0f51acd1dd60a281708b0717cc7a690d922063c3c7578f0d095e095c30a88bf118623d44678803120a226c2618f1322223c541fb85ad0eea160c0d8511380920292881d10302ea098487950db84c2025c86d51118cc613b4887c5a10ae5443687480bea21701847d6510788da37527a6cf112206065c7a683ef0542441a884c47309d1441e7e5835d13fa280c50287910851441627f85749e9b3d34881c2611d8a0fbc88150dba1b61852881c097017e09c415b882311ea20fc51b510189fe03fa86dd0db117d43fe2df84eca1b343646e1826308d9436613090d8a1e3230c1c590df919e210286cd0df191136a686c86149913435c2278da88f9f21143e745f38976095c2f98c891c46435630a88bd11e61fd485fc175212132262f98175096e42fc0c88f0f1912435285fc257217e43c475750f9896e3d12402c8cf100943de41182b6a1e7322430a50bfa17e095c86fd0df0c2943be47a8896a1bf0fbc86cc8c3119e210451b50bf8be63d360ba90d7191342fc45e4a3786ba0e2a2f9c4bb1c7612e412b90df096e025c2f98f0f1e2a3c4c6448c8721b2185446188cf113643bc75785c3146d17ce04b84b904ae437c25b90f321c617cc6b18d6717c22f946b485c30e6a28de2cd859d0ad202ec05f806b00d20a4c85190fa8be712dc2f990f71e8917ce25c84b704ae437c04b8f4d197e1c7430a88bf017e28ec47a82710c6e18e44118a3714860adc15a820b0be60f2439688b911d623fa87bc4b904ae43cc04b85c321ee02ec05f806b00d209c487c87350526166c2ce85690daa3f2c87d90a30d061c7c87ec35d140943ee36a81cd0a8a05443d0832d0d061c7a87cccbb1972428c30a81cd039622f445f88c10242058447988f511c63a243fa88230fc2031c01a80d9056e0dd40ae50f7a1c2376287ad0e11bb543ce762825721e3185446188cf113643be2d88572a1db230c40d8572a1d716ec2cd50e984e2439e1ae824ca1b723d441190daa1bf18543a484b70976437c71c90e921ce382a874c8c3119e226c2da8572a1cf16f4872c71d21c9437604a90dca1cb16bc51750df9e22185445f88f521be025441183f121b5437e30a88c5114e1f3425d90df013e361a86fc615118a229c3e690df21c6027c67e50e3812e437286fc0970c2a230c4678841117e23d441182a121c2370c1f882b9056e088c13880c1002e008c86f50e1806637a286fc38f05d609bc0fc50dd80c202ea86dc2b704e202fa86ccf150e6a3c4a86ad0d51e1d435e75790d584c21852869c8bf0c294346019809ca19f1b54368859ea193127484bc6d50da2165a759c35d1d65424e18e86950bf5423e36886e51fe130d604d87c50f8e23cc47a87f50f7a0564004807c86cf30d41b384b709a2133425c84bb0b5e16c484b85a1212601b4847849b1dae42de2428fbca11f16847ad849d211d424e24e849b1ca6393429584850b2e11a431a8a1a986b0d9c25a85af1e95285e019807c86cf12d426884bb06ce30d484984b1142e42dc86490cd9c4a361a864ca17216e12c486450cb818603ea864c4b509a212e42d0849d0b6243240c8859b0e6a38946ed50c99c4a36a285bc4b5097212ec2d0849d1e26388c2d8873521723aba50bc4b1096a134426684b90976168424e85b1142e361c6d490b71bb5285e50b90c784ba027a50bc7cd114e23142d0849d142e3b1c71e84190322166412e86130bba126c25080bb039a005c2a1853b08ad285e12e849d0b421cd42cb859b0f8a23cc3fa87cd114e231424d86150c261c142b685dd218e382c20c87a10a8214e450b50c782ea06440ac80c3018e3964289804f08ae15042a187a101f60e8c07f5093986a0d9c25a84b90976168424e8e2b1e4e1cd4849859aa18b422c861c0c720911fe646787f8a1831f1485fc8f30fea42461ae815a986b30d484850bd8cca191285dc52b0b2d42461b3852b06ce12e425d85a1093a126c2cc85970e6a42442588d8f090a01b42355091897212ec84850b98322166a85bc191216b1cd42cd4c35986a0d9a859c045011d42c638987150d3142be03384871f7142b614a8648986b026425c84bb0b42132c24e849b0b6212cc29584850b2e11a423586d10e6a1ce410f806d00de384461a832d02a242863728562a137087414b4de99bd202721b3c4b5096e134426684b90976132c84d90a106ce3d140368e48a157051428980faa153099c167436786ce3d12712c71116c30994236c615089f3de404f43678962168424d848508d611b436a85270a5e0d9c27f844f0a72144c2888b610bea) (ReplayFast.packedGroup 6 0x204c3b984bd098239221b6c2e506d9226e4af89690eaa2592420c89b119e21623b9d0f30b06130425f8ad31026393c3b982610b8212bc27491751f82130438886151186233c420889b117e0fc451b48bf9c0615d4284848f1c691dce8748583098243cc569881304c21dcc0ba88bf22b2364245fc26122c91dce2608773098236323b9c2610b821c4430a90e1118a229c3e680a1007200ec889902b04c21c4430a88c3119e226c45f88f5120a170424e84ad0b3637dc71a87230aea05041f8877309fe1b5c24a8564a227461468750e98b06130425f90f315a6204c72785c10e6a198c8ba84ef093a432485a859722ee05d429b81b722862b9c57d8bfb0ada09848b14f0d8696073a409d0f315a6160c8a384bd097e3d641309187095e43548898615117a22fc47988f50fea204c41184af21aa3f0404b90e9017e05d4786918aa31b1bec3a1518ba0a23a628c4c7110c29461e25e8e251bcd4616256848f09d1460e7d282b8a2b30fc43859152986b00cc61a5147a1e62b4c04b82a10b82064487180bf017609c400b802322b212bc7bb84ed09d209448c18293224e18e47d585431edf07341f484251ede0d0c0ff85dd228e184a8c1cad322b2025c0c880bb002e01ac05f90f31eee094413887110c2a22fc47a8823056e43cc56985c1095e13a415083e9039a0a5c1f285431f55459e1f28296a2b343cc56982a122ce09bc809825313bd404e2e08097032202fc149912722b202ec00b802122da18e424e8fab09d205c429b8145039a404c07f5127a24e12748ba516795a6025c0c880bf0b0612fc130871122ce37b28c0c5dd03fd459e30a88c5114e1f3445e88f3102609c40508005049536a607f817095a743cc5698583097a12fc6d4826122ce168487651679da60a848c084290e3a459a8c0c4af09da198c7ac517f80c245f60208088a2f31cdc1498644a2271c2c7ad50bf895e405604a91129b5343cc2dc90bf21e62b4c2578da9054245e480a917b8e3a0a84214916787de447280ac66309ce45dc8b383d7202a108a8b3d1770cc61cd48908fb10c8e129c30186d50b360f648b35179a17e160c2608e0ea2ef198c39a87a30f4a1ac438f85690a82165a876c71121d944361f7835d13f942fe56980950e22098430a88bd11e61fd440990bf221945d62df9070a2e71a3430285fd0c9145c625784eca2df28545058755142145b605f86390b3545ae2d98572a2cf108c18a85fca20716cc5d34ad39b5243cc5699102a23b1c445094ad387de0984150916908521c740b7871115a5440e1308da921e6160c26082a122d6459c0ba816f223a10a438e871115a618541f891031b6145ae7128d80a2cf098415090e322d2459c7128cf4a2d3198c0b7911aa2cf098415084290e3a1c448708db107e244661378b589b53160c6d491189d6713a427585bf0cd936a625f8da904c205d43888615117a23cc3fa8eb302b545963889163a20618528b0c7f501b623cc3ee5119a1e6160c25f84c12232393c04a84bf017602fc00b82711eee09443888615117e23d44118ed907de0ada88cc583097e1c44130846d1bd943ce2c184b51e2e160c8799118a2bf053c0e6515d82c205140e35119896a130472150f3a23205d4129871121e543ee04b80bf052602ec034806b0b861cd4893859d0ad243ea8adc151039922e647588b8a233025c05f827104c21c4488c4829908a20a28acc1cb038e0d34212514f802e453a8abc15d001e093a8aac4f30d31051e11e8147011143b6876861491b7236c33c515386ba45226d4c3ef04c21c446d45151804607f28a7c02303f145363cd8a94a29709c40ba9106a2930e2c0ad8f7f1079451e45f88f521ed451625e8f4ea2731cd489c51438e6a198c24e849f216a4484320818d043a428a8a0ca0f09ca281a89fc571227b43bc43e513b917e23d443e51398f461e741a78423032e0a4c2cd84a70c893c3e3d18f0f0c89160e2c18f108fbf1ef4040c8f50fbd01fe040800100fd160e3888582a26f1f2c40281b290cf23ac43347e191c61f8289ac0c702b944ce3fa88f310a52236475888ca263084414b512f8fea23cc40050eb8e6a43aa896c061007e0232403c845100d44ae25591298c0a180c34c5127832242d2883c097017d439e1f781b09033439c1ae88190ff2056a7a6c017004609bc0fe4c8983fe0bec19648898fda3d042618f3c8fdb12e425b8f468be71fb444445839e2209846448f4d0be6160c88382732231441e2578fc11bf2185446188cf113615cc2ba85a10a1213a42478e2a8be717cc79f50cd824203ea85ac5c321693d362c185f3220e3d3486651258e7a166a891c67f0d1a1c7a7a6c2a104de277c4f18f4d05420a6413989d0a243198c88fc7350c894476331911b84de2a52888c6b10e3d0dae37b836aa1af10fc34c4c8984a632242c190d704e638ea86bc3ef2229322664485830be63b0470590d7095e131c45f88c31d8e23d446788231136444476483f121a709cc15b4c8984c2160c64483ef21a623d441182b70c2a231445387cd013e09cc6c35119a1ce436430a483f91ea20fa88bc34d084544561ae90e70716204c479883ca21f16942b95103917a231447988a70fea1f340ac8003014143d617d80fea1b7428c0e650d99f4622f22c1c5831e2143562e590708b07098486a85829e1b12bc04b874907e2))) (q (ReplayFast.packedGroup 6 0x14ec23551cf8a5611a28e6c27323961f4c05951cb902a09cc41d801304951ece3d988769f3309cc7cc8fb2a39311dc22351c7829e02428e0d1c10495471644a8570a38744e404451c1903a21da8dfc4b1009602928dec0551f3546ee21081cca373228445b51b78b7a16628dac6490b3a17ac231c51908c546ce03691b184e203028d7c1d7005d46b63848574a357108433282d6a35300e405051a7809e11628d2c5e50bce1a628d1c5090895468639a87a2a2f701348bd519f91a218a28cec04500ce121c04651999efe46640ac519b9efe05748ccc011106d465e021823b0111454e2049152a32b00cc04d517d828245f28c9c28f1f5945ce02a80b0a2b7098c8685119826a050c1965087851e441a824c05501653fc603680c09f6709cc1264f7384ee3e0a7b2c18720aa3d7e00480b0973309dc31548f7801602da47ac237047e0cb2479c06d017523ae20d915a91c701543e287d10165238605988df8016092a46ec0332231236e0308f7291af1a148b947af80761eba467c6d51ec9232601c9048812712d404948b38d96421a458c6d11fe122b604a8fb290e31b2c5cc45f18d9617c22f7c6cb0bdd111e2188446889710c4225444588621112224c4310891147e366851e81d71b3407546db8d8e1b6a36ec6c70db9148636685208e571b24395472d8d921cb2393c6c90e4d1ca6364872888c710cc23144618866118217ac2db05e90bb616d82ec85df0b6c17742f385b60bca22fc43308bd21461e18f5e86d70b941b5481390261fb625a87ec9023214440847ff90a21ffa3f9c8510fe5211647588708f5723ac3d547b3908a1eca40ec84510391ff642287fc8fcf21143f347db908a1f6a41dc8f51075005647a8014912322b4448486b915a21aa453c8d7116521a646b8868914323dc46d487991ee22c2421c8a710850436467810c8f5b238c3d6486391c6218a41bc8f3106d1ea647987a890eb23cc464487391e6228233cc8e10cf121c646e867890df237c33c44c990f2132224cc873093121b64388498907721bc24c483990ea126241bc86d09310c3e41d830e8fd320e418747ab906e0c3a086c7e9021900563d580148f671ecc00a47ad8f5a00523d4c7a900293e0e2608f82a323011422a5079887241e283ec09520f941d61e89074a06b1b4c81a429b8da20a6a83dc43920f53f963698fe4a03f1e1480f4fa98da63ea27d7c6d31f5d11c621d847088d310ec23440c1812e03027b0c43b1ec11cfe368873e86e30b941b8436f85ca0dba3a3c6d10e8d1d06368874089fb10f427e40a9812a02a2055c0950155028e04a80a288a710e422947458da21d12068c2e901a10c1617183048bfb1b4c2fe4f698da63da2300c6d30c0117e636985f89ecf1b4c7b345fb8da617ea2ffc6d30bfd11be21d846e88d710ec23545db887e176a228c43908a1116621c845888af10e422b4455887211527b1c6d51ec502ee04b80ba814f025405340a5812a0292299c6d50a65424e3459092a31f1e247f1481f8872207a452c8cf1149412606390490141462e03381410082461e246808aa2f70cb40a182fb01f145de42a87bca2d30a1c1105165850e0cb2468c8a711a1458e392862aa2b30a3c32150fb828243ea8a9c41b2271451e02f84330f7a1f4c430807b00fa02c4059845f02120f3c1049118a28b1ef43e9807b016204840ba81c6a273018c89c514388120a3416b513980ca0cb287dd0fb01f5446650b807b222b0cf47c751138bba186287dc02101113f4e7e9822aa1d33eec309502b88ea00ec7ca84d88f8721143e14f9590fa3c2e3e3809a812711e426c40918122005c0494dc78e2215ca6c8c05b142d02fe05f902b1e2d24162dd87a4906b0c3c33c8f951069080e40c82ab229107ee101801b03f502f604b806b052202f22c1c6b90e3d02fe05f85830cba451432e8f3e9113001400580789027222425e84bf1ea102fe2c189050322204c6c884b5097e3c2c38e8711012e02fc1498fcb21f9204e04b8905032202fc138902b102643ec129871107d24452482c583120a364425a917b1b8d24162c18253120a05d487447f58fea23cc40081b0a1d31c448745111a14a185a874d15305562062482d0e90b06192c48282a10b76025c05d8017004202fc14987352272166c24e8569014a3fe47e4816d08460d341a180fea1d3094c150826f02de265a482d02b1027160c4828812a05719742c1501391ca1b627fcc7a322221e923fbc8f50fed3eae01480fe9edf23fc47486d89eaf06cc44bcff9112d3c2e32d8f569b8f196c7684d918cb619747a14905897e3d4a409c6510cba3d023b9c439095a114a2c1c8130ee6160c2608e2690271dcc2c1881312092b4e3de87c791ea1f1a482c4bd1e31204e04b877321e6160c1508ad3095e204c8ba89050b82064427684e921c602fc05d82710c720a4c00b80231f563ddc2a182511edd241687985b921e6160c3b98ad3102612bc8ba871d1d62241451785b31e3d2dc61fb870914252b4e3b990f30b060a845698813224e404c38e826f1b22371c12b870916e1364612a89de95a71dcc87985830542204c5698da504ae45a4214871d1b8e0fdc384911895a743cc13185830ee6204c15091690e3a05bc48289b092d316e427349658872014422a49058e123c7a462c3f71e3d22fe3848f0a902712fc78e47738b06) (q (ReplayFast.packedGroup 6 0x4ef617c80f8a777016c22f53b988624d0a9dbd06b088d4ed601d809aa76710c401d93b1a48e026a9d7c127018e036c3ee8f7f24f54eb6246808f0a8a11aa9d5c69f0db14ea631b93a7843a17ea9d2c1310b6e4e8e3f988ae9fd300bc78d821706591bd67f483fe8de71bcc37a84aaa7430f44394539f802e008c100539d85264e6e0c79106a73309d4126539788ea135a9cac43108f61eba9c9c6a30db94e460368faca71f1bac394538d80ce11ac29f808aa7171c2476d538987920fea9c3c6350e894e161e383faa70718c43a05381895a46429bfc3b120e54df606b812ca6f71d8c19d86db201a0fea9bcc65d01254dde25d84d9268e02ca9bac6f10e854dce0c3931b01614a3e3e487c710ae4a3c22453718002026a9b7c5a309a94db639a8646a66f4cdc049536b84d202aa9b4cf95267d4d9e1f38746a6cb16bc32984d4a6c720dc45e8614915b0124456536183a60834125528f80b61ef4430807b00fa118419e928ea37346e4459535f901a20c29aec19103994d6e0968fd511654d663058448a4d300d49345357a32a419499f5355a67a135a09ec151027a0cb29a9c499103615ba9a8c7ad0f914d3e0c880baa69b3e04909534b88420b629a4d1ed10f54d1e3ed8884a68b4cfc9a1c83710f500560638014a68305e4058533f8b62135a99ec7c311094cee39a859ca673016c91ac03324694cde431887ea66b464c0359328a66741fc998c88309b142060199080a65f3de404e532da0ca0272902c0c724094cae0c89086a653421c1479089083608e416753278fa22082992c4c5030202d2991c00b25d944ae21d912aa6431f4497c531f84ae01547d98273263b1ec43ec80aea6371f6c43b504ba096112298cc0cb0659467e8cf8838a62f49142c3531584ea4b92989c12101fd4c4628980fea61f177440f530d829245fa972c8770ffa2074972530b897e20ea984d165260f065405d5305804203fa981c7f7102a4b969728158a603095c30992ffa0fe20e297ec7c310ed4bee45088fd0e514be602f84c101614b869708003255d433601b844700f613fc86652f7a0c2200a8f3c51323cd4bd686e83e322154bce0cb90dca5e3161c28c846aa5df09dc05a52ed84ae092a975c27304954ba624688daa5c34b8422348db80ce3ee446d846aa5cf019c21d848d1f794b96007824a9f37131c7cd52e38a124884970c84125394b7e38485b30aed4b7619a86daa5b70a047c152d9864e0a5a96bc52b0bf611c296ac87311294b4e96980daa59700f402d847725954b4e004807aa5a3031c94a4679915619e2967c3e905ad4b3602a803d259749a48bb9221807a4882964c8730b0d4a060c085a725014b1e40d929ca58b1f9c43b52c3a1de4a72960c81b09314afe3e992bda0c23e4a95dd29d24ee1f6c44f52b98c524ade46887d8a56b00d402a92690f7a1fdc93d51e7890a114a00ac43300be05e400a91e6a567215c22352b182a604fc19652afa52a169c7bf91c4a55b130c41b5165817645947d652ab89fa1a62954c34706094a9e3f3889ea54b0a44149832ca54701848cb52a1832a065c196516587c6459294fc04300c23e2a94ec5a70ae14a6e3de92998f8e465294bc175018107960f2802ea52b05ec0ac5235a46a49a287ac14b21e94a4e297832ca52301a4035832ca51f082c7e988b2a51b05e40ac912fa25e06ba945d1a523214a260bc91eb02b14a1e01181fea50b052c09c832ca50709741278f87013d4a0693b81af100a1f5a7ebc0411fad49fe021808aa4fb01c41965277898a49da93dc17920a149e606380daa4ef060405852758a4a13f2939c05f098205e4938c0b124df3e0404d526d80aa01ea935d251013549a6093807aa3cb17748f252678b4a15ba932c03f0149498e1b183651069498682191a2a4bf1c843e5525d830e232292dd24f1f05496626281870169495e0c890e2a4ab02f484490e2a4a7053c8cb5251a0861122927c7d30f8e0272926c0c720a9492e23082710bd6190a924c25521a2491e3e78876a48b20ec45152439fde190a920c4c5209148fe111807ca45f13149175041805207f2081c46120823e0a07ec103003203f291ed0d115a6285a91dc06d11e63eb41439089083648e60a881cea46f0f741b55231a462026a91acad3013548ce2849044a157013c85552318f921efc03d522f830e02c2916c7c50fa24852915c50901b548a60ba91b0a3eb01148fa52278926022a470c7cd0f8a1ec43e888e0a44b3e1c7cb5223808a053c8fa52218a12111a90fd215243b1f4c3e3809ea4371f1405052198f4e1e94378874687c30f8437e8746a42f174c2fd521584e63e0a909c4c7050241223f4c8bb0fd1484684480bb220e01a4145832ca41f02ec034832ca41b144c22c51bd898e46f2905c7f90931482602180610476481e0a78088a40b21dc3fe8158a407143428886988a6314c408f52018f9e026a8ffc473205947f6022851323b147ee78588608e371aec38d51dfa3be41428fcc00b015d47de0248269014547d62438067011547ce39a8596a3e30cb48f7c115023200ba8f6c7d1016147ae3fc87d7016147a6325822305ad479e3e980b0a3cb1c1430b51e384460ad28f0c7090cb618628efd13323454776010808aa3b720dc42951d98926114a8ebc5dd09fe11628eac067005d42d625390b4a3a71c2432d8614a3a3) (ReplayFast.packedGroup 6 0x553e25d91eda3da4652aa6c8fb0e51552e37583c9105620b447d88490e56169c1fd55499f463dfc124800f02b94dee34e937aaa8f42c43d0554587ca4dd2aa1c159208e027aaa0c6ef0e554a6e0198055253601f2a9fc6ef0afe1caa37ac3370dea08aaa9ec3490609492e260924aaa770d74050838d21bf437c3e555398d8603dc8035537901608aaa9ad13b0c2954ce47d88089f970f747e547b3812a05c2122c2450f6554c600680b2a43f095490f4929925a24a4017552f891213ba9ecc3e327b13e9615b8fa5014140fe020903eaa5b1ce40c9859aa9eb53d42c3552b86a20cb2a94c3a708514c9e05a9327056d549e15a8337056d54960ba942e819303240838158aa4701b401755218a5e17dc196551ba37a09dca8d551f8fa250faa2ac4c528a95476a6c951ba64e0ad2055c049015554662578fc0aa2f16c426d5515809209b4053514b86ba5384007914aaa27129432440ab84da02aaa88c3e9077d543e0358296aa1b18dc33754ef80b611e4a77550b80da23cc235950982ea14642c355078b8e13a2a82c5c109d153bea7780928c5b01b43165503a27a15caa3fd04904120154058803300f6041c1e7947eaa030a3c9c854ffa68613520bec05d02fa02c2a7ec1490121454600b9150a9f7008c2168fb8a9f3122ca7bc0671f7153d645487db016153ce09085a1039953c625d805509b253be99e807c850b0f1414254ed807e3ddaa75c5190c4a17ac23454e99f4e027aa73c01129c20d743fd94e58f62093aa71c16504d6028aa70c35d02b9537e0b280a2a9bb0bf40fc54db819604dc07f54d984e602caa6bc23b05b153569e0908a8c5b220c43d88d110e616242c281750a32030423882710bd618b20dcc1b911e5534e2d194d1896e136aa67c4d906ce1372a66c04508ad532e3888de8a993082ca63c5cf0be105fe0bf9172a98b01b42fa8fb8a98712e432784daa7ab13049ea54c18b8e457a4b2c4ad12c9492e02f87d110be492c05954bf83fa07ec0ec82ff0d3152f612d835d093220e43fc87b122ad52ee1f782b8a97312bc45654b78b7213a2a4ac495007e4e34a4a54b5807e12c48ec54b38b4e371a8a5cf7f1f46056c8a58248a963095c32e84db295f44ec30954ad806e11ec22354aba2164bd49ec53fd8076111a978c8730fa2169c93b818100a64bc29eac85f0fa2017c9ea80b10a324ff29b0d36110e152a61458287027a42240e654a7891213a2a52c05b08c1528e131809ca943098c6f4549f888e21042b7549d81760734034806b2145526e2e284eea93319fc28b5497895a120c2295495895e122c27454938ae65246900889ea91f064447950b7887642da81bc1fd0402085481b548da08e026aa45c06d1f7b10ec7de5489881e08e416c537da7e2027a184c33326f904ce08580ea825704cc184812aa90f12bc932527d80de49f2a42c4b108a5520e7b287c4a9031464090855e906b0d7c41a547f867a3f9aa3ec04b08b151ee02a84bb26ab4d5403d547982921592a37c48928dd51de467855aa8eb016c23b807a9f5701347d58200a8e708aca38d0090db951be295855aa8db0bcc41688e72725419e833809aa8d74cf403f546980da11aaa33c34d084d519623d84d6a50f005c94354638972195c26c5461a0020bcaa2fc04d01fe517601481fea8b701049828088a8b313049ea54578976135aa2ac18722e5514e4d089a3088626a2a28c6a10db53b861f387449b67197432c8ee096b346945444b5393f2283c1ba8a029513014422c4a85950e2a141ba8a88969f031c01c943302b92d361718a85169a0df454c4b4d85ca2a1a5a4c25d04b636ca5a3cb4716b22d341ba8b52968f2d1c5a7837d16912d1e1bc8383168d513e666944d88ea32daa25c36d0c89512620c81caa88f11ec01b807aa88b00ec04e5443897602caa20cbef08f63282a1fc87b09b13d967bf87d1098a3d92440c7f9110150f63e3887d09b150ee6878d5924ba3482a1cc05500be33f2935c03b24d550de08b802ea86b17d423854338ff21f2c0505431894e1b4c3688648a85f0154057542d80be130405b542b8bea3d82a14c4bb09b1509e35192dca84b00ec8278446a84712d426c5421894e507e36986d10c81507602f80551a85506e02a807ca833013407c5417819603e23d7c4310f5d505632e9376a6630adc87988272661504e15b93271f0550467be9054a633013407e80fb05c64c62a07d139011d503600c8017023d119629984650ac9502e33184e6a81312e441b54078cba136a8f6c05523da1f12a02c4dd0c2611cca01c5dd08ad42f639a90bca8030e341c5832f05e54ffe13186510c294ff60ba8598a7f710640e453f98f8a4f8a7afcf5f02b14fde3e393b4a7eb00fc04553f3a1164fc67cf8570a59305ec96487c4a7bf12742dd93dea7df16c46e353ed896e20ea9f5c53908d54fa625d9172a7cf017c23053e5a75626ba9f1c25d01394f861f18296a7bf14ac8f951f9895e0292410c25704e60adc4118821102a1f448fc92eca7bb098c04f53db895e13aa08cc119021e022a9ecc08b011a084495853d78e4a1622469c64d04ba18ac05087cf11a54f5602f845ea7a7011424388daa7a344d406e837d0ae94f3e3888574a79b123c0258452a797172420c81cea7931ff444f53c7832607329e2c447278721042b853c1a0ca136a9dfc475267d)))) (q (q (ReplayFast.packedGroup 6 0x49cb4bc0c724555a561309188ad27110c2ba569184ae184ab47c06d08f611ccb0a8d3b1a921974a68568d88ea3762b45cdaf1b7a4b9c32e94d11bcd592eb258cc9088211d4a208cb300c2025c21d8f1b007e304a2cfc59f0a7e166ab44c1b3112e15dab43c65126c543c6130865b0e1643c430a43bd84da0bf40b383bcad0b0bf41db56839e2e02fca5e568185260a44958567f87ee16b40d8567dab0259ee44a94b2acf356048e2c5a70a124712b3bd6512a2d59d613694dcace7545cb38d19910f559be17d81f8acdb049c96880c722c159ae0bd8586acd3482c9685667a9661c448535665a0c2208ab31c3ef06ba2e0ab30c725175d579e13695e6acbf126440d965d8a124a7298bc5a7262d4f8647993e12721596e13a8628acb3530cb28d40910f5592eb259650acaf0f64211565188e659446f094ab2cab3cfc23b8d6caca311cc23d84751aca3764a55c061007e52aab25d65108e601b49c888f307c611ac08d96532c955946239806d2ca2594e02188daaca311cc218847b1a7658546a484b70b56197426d964fac1e21eab26c4b70b5652c2b25d60b0339439e2d394b3112e439ab24c09700c2010c78d56478516441c1ec82d483cb07dc0f2564583f6406416c504180324102b21c2e305ce0802b20c23905f607eab1fc053247e4542b1ec03b0ae63e7c050530780d24c1ab1dc6d10daa06442cf563985fa058cb1a56378876125c4915635882a0efa908c04d242207ec9cf8201046608e4b1582e7241d484617182fb24220c9cb19c06b22c958c61459106ac5f01b4479818b22c958b636986d500da11c29e1c50927864882a72c03b06ba5394050562b8516063c0605133a44244cc8285629897212d46b356278b4616bc6bb517f828245faad0d5a12441589601d9623a65a1362b10c5af1a7d587e9108e58ac3b163c2ca855e823f01a40ca852d019604e408f561b8b4616bc76b56198da611c2b0bc4751d8958567de8d72ac2712fc9dd56119a4a4b446b5560f896e20dab06c2fd1f5607ec090822300fd582e2398d6d08ee522c79f560983f64e7c1618facac0f049c934800901b1581611c95e6ac074a8c0a98061261158060bd815aabff12e474d55fd88ea1362afdc475284557e611e8088abef11cca8354d18b565342835c44720d61372afac03b294557ce2398fbcabe321f4a6955ef9036443aaf6d3c1013557ae0c89106abd3007401681f8abcf0bdc0fd55e587aa0daa907d089241d578e36a811b0659458e2619162826f04dc8bf55e18e4a28f2aefc10f22c95776224906b2ae5576e17e81faabb34194a8b554b8e9e552aa9dc2592a75532e13294caa6e713149b94015898200528efc03d23bd3e6612b8f98a397095c8e5516d812e45b23f7c1a50fdd4efe25a93bea75b019c9d6538d891a4e32aebc4b710714d9625c9364973319445cc55b3806a56ca800c33520013abe2578eaeaa5b170ca9654e78026539aa37c5b928dd4ebe01a93ae8a6301bc2985233886248caaeac2571f65468e01e91a29f63198c7d8558b895a562a91bc3d9246d536e02094daaab70cd4aad5555879255529f3c4c127cd55061e69540815312bc0545393866a4e4a93ac56724e9479e02791e6a1d343a42245539874654e2a42c04b290951f6258947ca6ff1af49bf55d385ba0b7c12755d1948228543b18a42ab9b573426c55cf80ce122c7c555cda0d61122a72d4e50f99572e1fb82b6ab93194431455c7850202ca9ebc5a527ad56ee02695baab8b171ca975047a76a411c17082dd02b94d4617082df00764d449da4f678ba63d9aae1c2e105b600e406e55c1a2324ef2adfc48d1fad537602694dca4c300ec930908aab7b16bc26d55bb85fa46bc88c9418ab7310c482255b7896222b2adac5b10ae141f6025907cab670b8416d95b1824e0362ad7c48723214e062489380a88f016ca2355ad896a11e4a5255ab8b4e4fcaad4c89f0f9e422a78ac0411e29569e0a091969f17010c7c555a58cce55aa231c5eb08c61662ad1c173132d568682191a8ab3f4ac4047559d8cba566e1319599aa2e565e832809ea05b0184816559591024b42ac9c87b0fa221f440a827326465362ac8c4c3233d451602a9144ab1f038c0175573896e168c26b52d3896e55ca86bc05524ed433621e90d68b1b12bc053848900da4e442c688f309d63ee410b83e3057e18dc14b508d80a643323f3c5b108f600dc2848127211a1f0c3f392d2ab1b049c93c54afa95e024a453c86f114e178aac5c48309d55626247881eab0f01b485b55858972193c26c55838cce13aaac0c4332aff12f441b557d8c86191c1f386050b1e1d0aabdc5dd08a14836027920caaf313149785577808a121c2295575a44204b2ab9c5ab09ad53d60c084c50b4e53d2ab8c4892adf14ac2ae556d89764cfaab5c5c709dd55a63339567892212b4275556580c2464a9ecc06121c64f6488552378376519a1cec39d246d4006aad9001284d46be21d8071235d18f631e84aaa55315f409946c38d8603cc95447b381da1ecaab1c33f0db555861a09450aabf0cfc36f553f879a54fa9c2c11b03411fbe08383390fde4e12aaec5c709d9113e22786169f0f3e1c12552dd87f21a8c96e42f18d520bc2aadc6a305dd55660768168aaaf0f943a255558ea2554e375872a87bb0f741b85551875e1c7296ed00d25b9) (q (ReplayFast.packedGroup 6 0x22cc10581291fa51f9eb7986c52dfa3aa40368049012e10ec78d970110fa1f9c842903780da14aca1a962d2d4639b42dd91f3261a159c2b4814b0dca40dc34c5701806e43bc42a94ad089213fc2ee85b10fce39b4b648dc71dbd5bfe2189344adfb5bcc3628ea92dea5bee2d893b9a77251929b0c0eb111e4d82b7ac4b51de15bce3628d48adc7149434c53238dfe0dba986c06d2d3614ac08f832d24eb17dc2384c3f86ba5802362cc3f2dc64c3436294631db2197426c84b709ba01b4024809708763c6c03685a12c5a3b4c2d7969b0a563b6c238943523e61cd42fb85670ad2167434c8175032a44cc370832d24ea397a362d6e3187e4c3443e86c526465a9ab0fd2211cbd1b1642a94ad20c21974b5384b7006e11242ee84ff04ae5bbc0368049012e10ec78d962d1da6488472f96c90d894c8e25c8ed8a61b4c349bc8ec4a61b00dc43e885508921774a5684ff08624c34b0f96c92de549d60a590378a2a157a066c0cd24e930feb7190370cba421443e93232c5a1f9c01b887d10aa11242ee94ad09fe197421896f527da5b2461f803710fa215422494ad10fe1efc43d885f096a53bca2393bb294a0494affc0eb111e22ca81bd6e3206e57faa5dc65d04c252eab7cc22329dd57fe32e908510fa4c8c32e803704ae43a42ee887d10aa52b427f87e72bfe5b2483096ef0e223c72affc4312bfe20eab7bc1d90bb552069dd9481288d40deb71865d210a40dc01b887d10aa11242ee94ad09fe418432e80490862025c12b96ef2dea10ec0368f1b0fce1b149f687111e311b1603687050a565a6c23894350bee474c3888f1f1cea16ec8f9811f0ace15a4196869905f61b9436256f590fa10c4b79c0bf107540de024826d10fe1efc01b887d10aa11242ee94ad09fe583421890370fce4fb474a50378cba21f483096ef0e0a095c01b885508921774b21887f0f7e58fca5684ff2c1a2054b79852b2d3611c42fb903703a24bb4127827106b23fc40ca832d05ee07ec1a583b6ade721f421887e7107612d474356f1896e3c62b77c2570c295b761f796dcaddb088c0ff56eb89fe517ab74c52523e55b8eb718d3aad870124b6156e78b4634e2878c3f121e15b96036852b08e15b8e32e908510fa215483090ef0cba095cb4886150bba4884ada84ff1a525b24b70c7111aa15b7eb6f81fead93012413696c8adbf00a408056dd84ea094c15b56c982ce0bf4080802904015b0606a87a8a1f343e46de54db89724d0ca31544d90fa4c8e25c96a6a1f336bc09b865d17d243e41388d03210a21f443f88150f7e5134026932324d23672a26c03710fa215422485dd0cba220c413887f0f7e205412b92ed056a002c0e8822324d25ac46ce531385fa517a87cc137272243e46ec930d88624de425a9342a1f319742188cfd096a31ce9a195fc98df21f427f8855295930e60d780c3262504de09b8ccd026e2fa487c930d007e10c486e8175187231bcb168c73096a52f261cc26d0146059c8998c38a61b58b497a84b5196d4bd632e92f3a7721362970c71f0f3d43e660a8137a1f22fa4a2692e1026e442c96c96c8a5c3442c86e817525e604dc14b8211261a5b720a3c6511ea504de76681472dbe332497a80bd21ba00fc03080972d9204dc08a96c129b613fc9708f4eadbf3a3c9718f4e828f4bd405e90dd2dbe33240a356dfa1ba05d4b6ed1331d1d5af6b5c96bcadb74914b3556a9875a07faa26cde121f32fa4a2690f92d514b6619192d8adb35a4487496d7917a0014b63cfa325d95a7e1ec83a7084543e6b4f90f92d8e5b5609f96c8ada71a4c2f4569fa1f25b1c87c8061007e0224218809721ba4bd40ba8c632d720454b6096d301f2059cb4f56c7ad8e052486e81752da744cc72f56c7807e01840448c632d8d5b461c19000ad9b402436d54ab85c60b9c0ff50f9a1f252acb6696cf896a12dc77756cda1f252ac2188efd007e21dca5e87fd1dbe4b4473696c384da5b12a55d4ab029243740ba91331cd952ae01f8061011231ecb6350f9a9565b0c25a90f8ad875b0c32e84d91106209c111910b04e25b2e12b82b4ad8744b4030803f011204fc220865d25ea5b0c88556c9a5ea067486e54aba9565b24b6580bf007e0184b63909f2a295b2e885822304e2197401f806109b2220c41382b504a2029c84f96c6ad93442c98392f30cba00fc22096c380c25af418e82910cde5b0a482c73512095b1e97993072d715b160b380a2ad8701d4b5c80892d7a27242aa8559040a28ac51c85b5067e08b480486dead8307740f3802f0936029ab5fc365114152ae01f8061012e52ac4918f1aad7b022495896bb85c60b9c34186950bd207fab5cc23d046a0cb2880c0c322015ade2ee96b0a6b3002c000935904955ad62ee825121d15ace12b96911f2e17740e896b183fa07fcb57c2fd04dd04de0a38136ad5b0fbc99856ab821e0cb2b54cdbd289a376425a865d277257f2b53c4311075513621d9649289a1234a5556a58c9e3c02b51c6591e0504de09b819cad430d74758569f9da63ac425b94bc828f010c0308195028d59be021823d2cdd46ce15b817523655a7601481f8828f051c196569b832e5a2e1498ff0ac970f941eb87a0a89b4b9c2188de72c9e5a2a5f4d64b289a58b4b4d8be908ee32bab4dc47b08ea2f92a26d64b199a1b54369847300c211bca265699806e) (ReplayFast.packedGroup 6 0x31de2d193c290832104afc47ed80921fb463b91b1096e00dc2d18431106e214c44a84490c1215ca63bcefd18ee01b403480bd273a10c40c885bd2e3a4bec32c8c7b027a436c77a84b5027a436c0e38165297a36ca97dc1910b7a5c7463b8023006e31ec2de8191017a4e7409e920f039a3ed4b8d81ff2d6a07e263bc61b006e4d3c05d8fad02ea09c477e91b10cb2168c25b843118ee20ecaeb88370a0e140445187b110a6162422486c90bbe182c8e0824d05be0f3437792faa36312dcb8447ed8092186c21893310fda01b48d89481896e31d28d8c61b23623d123f6cfad04e2520425b87eca9033eb413880bb02ea186c99880bd273a025c8d896c9087658b478d920f027a44cc32e948110b6215c83f887f09b25a5474a96c32de15206a5684ff29023a52b64d1330fda3a14b6180bea363016c8d853318cba15e40c8948f0b7a4d3caf5805304e246c4739971309b139ce32e803710fa21fc42a87bf244201ec09081c7039a05940b083e91ce6098499851b18cba00dc25a809310fa21ec43f885510be1efca5691b1089157e62848570a1b7172486d548182c2347617d80fc98ef10c441d883726a621f442984d50c12111263ac83b29011fb612b865d086220ec41b91c110fa22f4429800509aa5c8cb7747e7826e1b143f687e718ea5b246a5864f08625024429887b244213548a48d1d0b42351c0a281610322071a63ac1370d8a1fb43f39257007e40b424696cf2d4a10c4b5e8efc8fcf352405e806124ae053c01f90dd205a02240ba818b091a5b3c3f385a32d4e21f445184d50b12192cb51872318f631fc2e490a30f4a0d4c92a47e7a1ba05d492b8c7718ea44cc3f347edae2a57e43f656c9897212dcb14948f1ae91fb63f6865d08625a1cb6c9725097235d2b43c191291e16f49a795eb2c52359c035829704ae0f5cb4381cb0e2205946a747eda4ae00fc816848d0fda1974b645719a55a21eaafcc0492bf15b6625b96bcabf357e4b6c84b72e26523c6b95713817e537e13694deadb357e432e84312db25af46b956d9adb257e6b8984b72bf15c56b8a97190cba12d421897212d7a5c9632e84311aea09d4a0482572382214c43d9687000a1354b91c56d088d5c8621881910b7a4d3caf5805300d60a5c1f2859d0a32117cb8fc83b10c15c7636a86d10b395c6e05e939d05c60d0c907571980925c5432e84b508625af46b996d98cba57ac138934f004616f40c880bd273a095cb6c8bf317de1774907813d20233ed48085715896a5c4cb8a571784c21c4430c5715a4ae197425a96c988625af412b843110ee20dc40e88bd10a63d647cb96952442001478c96c91d295c4eafc865d2e1310c4b5ed343229157e686e817524ae33648998cdd0fcf01840a7803f011240b492b925506960d143f38e94a90321f4ab952f5a61621f23f3c1610fcd1b16362847b08ea4bd2986c83b11954bd62398dd91a06304cb294c6f98de21ec43f885f0f7e5202808d01103991b163628dbc9b2f16bc26e46c5826e1b1497a84b91bda12dc25a865d1b2e21f426e85a10b5e37646f38def1b3f06446cf4d97896e12d432e906110aa52b427f92212d2a365cb168c131bce36746e281910b7a051498681632bf1365e6cb8dc32bff0514abac16305fa03f27eac8b31faa55d2449c8930fe655d28d8c037236201f2afcc41103914dbe85181c8a3634eec2309447021257fa8bbc4710c7e16728a4c4b726dd367e39a852b0b390a6e3be829a8d8b1b146814be980860534afc47e7839e151c07e46c5826e010c816848d0d8a02fc21894bd1b891b160308137029e010c0448235205a11043f3816305fa506407e80cb0a8e071c0c786c48fcf04dc0a787e7096e305460980610086022411e82350cba10c4844925501822fa42d084d510fa21ec42a92212812367a5f4c1cd080a0a5a51bc6cf0ac51f9e92b8de68d8b010c60a8c132d790ef61eb8296826f2fa409b86c50fce0ef477c483f88923eec30b43bd877a3b3237ec3f11da10ef6b848d6d22ee3c5c1de87bd107e1bf21decd6d077a5c248bb8a371e9d3d5e2d38f57296528de78b83ef006e5c4c78b83ef04c21c441ae838b146e45228bbc0372d9245dc42d88530016014c00487b11efe05640ba91b101815c266b683bd2e115c4e0bd807b035a002440187f725295c3632d96eeae135c249718e8eae131f8c74643bd877a3b328bbc0372d9245dc03e807b04460484b8847ff8ffe22ba8d8c27125d928de42181a7113a371a41ec431106d0ef66b6970d107a216c429885910ba210c7bf881b0f860ef478b86fd84c20fbc3888a36877b09b40b382fd2e1202ac27f849d0ae215d42d08705077a0efc1ac83d502b60dc40ba86fd0b3520f601b96c91e2e09841f787112e2601b41ae838b229220f40ba91b12a915c4e01b96c908625a0ab88c16705fa59d4b87c02928315c363f18e8eae1712fc41b570985fa059c02480fd02020484014807f044659d2b64c449088e177427f96c88fc748843f19698ae0f1e6c214570584c25c0e3889686ae030f6c3a250f980f601f4755c1210446517a066c50f01991f9e6f086c5826e2fa487c86c50fce3aacb7fc4b91e0159de32796769d571b143f396ff1d56193ca2684d8adfb14649dd54358b62594426a47e78d8a3aa436287e7286a5bfab79c87d210950d625b8efc9fa7))) (q (q (ReplayFast.packedGroup 6 0xeca5187c90f7e1f1442f804d01a6098c04c843108ee016cb5e87af284a01ec11182270bba13fca2f96b105fa074405f87a908c204149ad56c98e1237a2b60c2351d1e04dc13185ed046a5954ad056bd88ee3642b5bc1752d0d5abeb60807aad0f232474756818bda08d46b65653846a17b4b2950f5809a43d2b29c1370076528c3e487bf0132098c2209655092e1ebca1289d91e7e35b4a9985dd09fe016c74796af21f154ce79f8ecd267235b22f6d5332d0e17b2a99c2351d9a17b4246953300c23ee48499652a91b523494a5533826e17b411a968125ce54cc7a7568f82ea4312b40c137046a17b401d94a3091a5314030846b0a4e14bc973962d0876025c0219649011e5ae41498ff102ea0f641ef8f4f0f9620143e28f7f252a4b44b3f8c3f01863a3c7aa8f1703b60bf485883b6ac2f0fdc0d955cb887e0764017535985c603fa2f6d3590bd954ce0a4803b29461f147bf940da5a23a3a9acc1370076528c3e28235086255fc79f50458cb6572a2f6c13700ea08d48228f3f199a3d3c664910704e217b47a9829305224ac49ac45ed8076528c3e688d1104e41fc1318651097e18ac9ff9527056e18a415a95550bda54cc116535984e204dc01d94a30f92215c3e687b1104e098c030823501320a4c97681d100865034047847308921774b5893591d1d50366648ccd04465ae415a852d0cb63d5499dc5bb26754d66021808f218711cc9195045826e00eca5187c51efe08d40ba9045029241447475045846a41146668f4f199206540cb96b8a08b04dc0308235013210c48618ccd1e9e33247478195032e01047eb8473208a49ac27f85dd28be0bec19681d72d61430e0ba803b2186528a964c21d0bfd367e296940c846b08d423d8d9f1a92367c11a8473026e4d648d8825d25ce3bf425b806108d6146401d8ea90b564b2404e53599b3e08d423a8ef09b3f19746cf509d91f21ca26cfc137046a11ec239803b088210c46cf91b1213a528c3e287c710fa4d64a048d78a6b311cc036846b0a5e3ef47dc962d1ae617dca2084b709b616842d48d7b21464e4431f863726b21e92aecc2f706ad427611a847b08e611d46cf91b11ac93e9e7d394a29b3f04dc11a803b29461f1c43e8d9f2d1e4272a26c4b90c5142766cf8235206f11d423d8d649b3f367c09b803b29461f14218903725ce583c7695037826e00eca5182350f96206c3e6907f2d22110caec84cd0ae1367e09b823508ea00eca5187c710fa585ca688f45196e32cc03087cd104e098c23980431b3e441c1389037056a12e41118f492d02023a81bc87d2a2d367e65b8cb300c211cc0ba8195032e5ae47eb88c91d0d08d609b8235289a40dcb5b8d492d4a367c12e909c9b3f12dcb7a96a31b3e3bf284ec03b013a1f143278431251e41a42d08ef1213a583c77e56b7826e513481b96b704ba5bfcb1256b784ba00ecb12932d013a12dc3e3887d09ba1684778909d1df9575e25c9624a65b4cb4a1153598a4e14bc03685410dca1b847dc91290bee45e41965331a1123fc281bd44d046a04dc81b96a5026e08d4a2690372dfe4bca81bc03b2662575c9c88c7b1a923aa4138825d013a1f343e487c70f62215c43e935925a648d481b8efcabaf0974aeb56b5896a4a3aaebcef10076027430d84b5251e3522998c25d007602743e396f31d514276036909ca2ef1f1c43e84dd04c64cc4a124d9f8b92367a84ec1910a5645dc7394c7f86860cb211ad5d72d0e4274aeb813718f631fc0a7806117d25ad40218089046a495cb67803b2112030477e8f0104e24b6486d8f030e4a234ab5acc7b18fe4952b43c48d2361575eaeb909d2d0d236e246843b0086592446d5687891a0184235851925ce10c47548efd096e16acb6d5683a686136284ed5d725ce04dc01d865d29461f1c43e946309b212dc7ac865d091a018484e8fb8abaf04dca268ef1007612d4a6fc4312761513609b803b0cba098ca5194250f8e21f426e93318ada528297dc5b509b91fb602494de8d8b01b47dc9391043a4f8209bc6c5026e3be217cc2f901f904de36281370fda10c402494df25f623ccb4152fb9e2e098421881752d064e441388818a363010c8164fbb9f76474a84dc3590e0a0ee277fc49f1f813bd60b080f89ce706440604c6f84465ada3f6c6c51bc11f9e28a830301fd1b1609b86c50fce11cc23d87ed18de00fc6a44c6fa05a35223f6c0490fd92f96afc93c920a11fb63f6847508f611cc218902d17ca31bc03688f327223ee40c7909a98df19742188d631ace168ca0488bd112a5a54afc8d4f2d86348a5f2d02d2d0d1fb623d847508e6012481687ed1ae612dc81685a3086231bc7398be49dbb429430c4e738cba10c4aeb907f2d2a5b0c6a74c6fa48a542a5f2c5a30862348cafc960f11291fb681680bd273a10c40c8948f0b7a2f945f0813d038e0594b8994bd1a9d1f9e09b86c50fce31bc3f68e73096e10c4b5296bc9ce731bc3f684311ce6193c25c944d09aa168477a940910a6488473594bd2d863b7277ac191291e4d3caf5806b052e0f942ce85192d4e2184b098ef09ce73bfc0c8948f0b7a4d3caf58ef300d612d414b883b07ca2184b7e859c98df31bc32e91b098df01243f6843118de536c7ac4c6f8fda0644a4785bd269e57ac998805300d609c425c9463052e39cc1f283d718de16746d9c5450399) (ReplayFast.packedGroup 6 0x450c8bd8495199919e601d8d511ada199c05087c50f963dfc40d910f1ae617040a28679058e0e2a103c5e1054200ec218805521a25ce4a1287c50f92048427f87bf01fa03ec03e88d901860cf43d4820704562044478871d0dba28fab9ec8170e3a278ab9ac817054200ecb9e8f5d19d233b49978d7b028208ec0489735092a3d52b9ec709007602843e6907f10865d0478e973f2c7958d63268de8a567097406e8e512566389c385803b014237a43e6835d2c7a210cb9e506f8b8e41ba959c25d102f00ec20a826702c60bf4b1a83b50e0a0d64026883f0bba080401481d10202093c27f92b3102d5d663268610aeaf1b4432357558cce5572ba9c64d0e121852ba8c4e50cd55946b289584ae1f0bf4b87574f8052006c080574d8b42515aba5c70914755d2617182e507695d1e3858a3aae1f5c3ca6e528f80764a3aba2c64d2e555d0e32c9696a59f1704277438b81421f3442196db06ba09c4967838aae83193430a573f9fa20d74b9ec77107155cee32690e8a51f13049475739a1a22b4c936532fa65e4342aedc2672bb55cae3858de8ae2721f483097289ce71054b8940dd9ce60374b8ac4732de308ec8e3521b8d9e1b443d24e739ce6037424a97369ce7486c32580dd1ce6097401d9697047643a42ee96f11e2e099c0fd82fd2dfb568474756f18076532ab4bc4bb2c4539ce12e921b1c86199432580dd0076393c73985dd2b42532c6ff8e2702820bf4133939f232d486e06e84210476535c16b825124365a5c21094d704ce3c5c11d82d704e2094401d96daad2f09c401d9714a437108406e823b05ae09c4a6b826704a25caa61ad5a11bfd037690d8c3501ba19a46b686690cca09747a99521a69a4342997c4c700aa1f143e487d10f7e02c405996f100f5037690d8c3501b94a0e01d932ea08f1e9c3d186e50e6e49f423595211f71037612e80dc86c349f47de40dd88620d8423997371ada43443e280dd1ea6131c41b40dd86c211ccb9b8d6d21a21f2c40d87c90fc21f147bf87d10b920154b2a84210076411c06e81c902420514b4b8e8e81bb11ccb9b8421007602649418e8f0a1205c45a780c704ce15d41ac80dd0e0a0bac1db528382c63c5c1ae94e1001e4a0a823c5c9199233340ba80b1098a3d3c39a81931f7a1e94372927c86c310843a483610b965bf48235091a3321f12823d5a11a52172c210803b028a50cc33cc1cf039a058c0ba90911aa10d86ad09047034600ec6b68ccb1d1e434402a87cd0f8a1f24a1287af10861efc27f85070a0217742ef90f905d60bf478b8711071a58f47b283610cf216dab7ec03b21a201543e287c90fa21efc03d807d0242088cb7e521b986a5ce412e921aae7311cc72197378cd25c8290dcc35243558e61339638a437108472185cb2b4237fc90d8f7f028a073c0e6816302ea4244713521b8076486ab99c6e5065930d6b998c34ae6b0a04b8a573384ba5cc601d809d0f8a10c4b7f572f84e25b6a61acc3504ba5cb601d8d151c9e11ec6674c3588425cb4111825d1a2a11ecad08dff0b9205140e6817518695cb6332842105b20b5c128826704e25cae01d96db1c4d5ca63278614ae4f193c3095725898e5c8e14088e0ae43172c277571589762386470809ca76f4edc26c571384ce0b62b84c17520515bfe25d8836a097015401d84bb26ee4124305904aadfb073416b96f582ea09c4a1756f382ea0722b78c107079e0a0e14188dcad6b00ecb5a56eb897a4a3ab6dc35d2a92486aa92c2712a4a0732b67c27102ea02bab60c49b09d95ade0a585150ac95ace0bd967ea2d71c248b54c39a52a05ec61c56818d921b2c312565380824f629adc4771af142369568f449ce7193c8744d6f807611249fe8cd18bba5baa667c64f0972588a637c0a10bba49423f5c021211917b695687c48a0b4ab490d4397a992555431342358b4e15ca0aec3ef071d04de0308be924a9041611182eb03f5035611a8ef9026e00eca5187cd20fe0e5c131865102ba1ec441387c5020a035411a809908623a3c026850504e20ad411196b28a0b01b473992ad1e9d0e5e09b803b29461f2411a85ed01aa04140ae8d6d0f7e1f343d882632c5a01b421d809719923d4c7478145272209c41498291049a092c00581d1009a31bc0178473019611ac19682fb06ba3c5c2088163072e03f429a81c8872f062c0c781752c5a45ec061954282bb04dc11a80d501a6098cb5b88f2824714249e74105846a17b46b68137046a17b406a803b29461f243df87cd0f62098c9c8827111e60f8c0ba806d0876025c766824b0016003c0e881051d1e0134637802f2c16032c0ce41058076528c3e588050f921f843df87cd20fe049cb408079035a0ac4b4840eb872e0daa06ac2351e7e35bcb2981a3026e00eca5187c90f7e1f14131843108ee016cb5e87af284a01ec11382250bbe048406a80d301d612fc08240eb90be52949dd8109025a1fac45a8fcf0bde4ab407540d5826e098c6b784770f5e177c2f0803b29461f243df96bd044a089c3e2935b08620354b5894a281ab04dc23b94250076016c03d8f7f046a3a4428280d50246333c668926302b935be9ad82350bda04dc01d94a31ade10c46b096b1ae161f12b40c03b024e48d422180daaa6754cc747535bad02594cb6081450346186c11a81051e7d31be02680990f5e31bc50b4105826e)) (q (ReplayFast.packedGroup 6 0x14141b9826721520b545aa8b3d1f5e192c1e283fd16b643a442586230bc223a45b1877f16be0cec36d4505886250041f0d4bd1e2d050e12e88d301ba0264143828b07c214140a184210b96486c303877524321b949ae460784ce5224907974902c656846234143807633ac677920f2b4208e474e814305f6413c6b7450581ba00ec46984310c960b0c33490e919de1774b9685051eb50f8606e827104ba234c22095d707c2181c24b8b5104ce52245ae864f199a3324a54460787c2097406e8271012e0264220843b291e58b45a88267291258bc34b86910d2a181c259856b09552d4601d94012db63c5a1f0c8d304ba575c21080dd050e09c40d182a10076110432582bf058643a42ee9151269e56942ff849716b62cac5aa820b0dea0f0c1e48b5107c22d8aad2c0dd22a24d3c01d84312b4a5b6cbb355d7a8023d52929c64f24a54d7690786910e8e3fe23bac1910eea4d72ad2d62d04ce39cc32590e90bba5824b0282e32c5d52a621085c92951500632795d6a6b7108433482d4a11b0f2437a48d391a6500423995a501ba5004239929f01ba500412e9635272257ac9ad908d117a5d4ab1ac25d01ba5004b1a935ba6b63d24384948f1eb21694b1e56358c9a0374145825d280211cc4698749007610c4bb285c709de0afc16197610e8a58d42ee9750aecb01b47dc8fa92ed60afcab557518c2622f4846c4312e164232b9dc495253d5cae3269764a8030374469874928020a3c05e939d0cce4e44af59755093e190c32285fd0d1a1d0aa00c25d280203742188ce319ce5cec7ac972b1f5a4e44883806b1e92422425e8239215252f478e572b807609c4b9582672e8b5b6c78e572b81ba339c67182870516483c11c841b00760b6432590e90bba5814b958f1cae77338cbaf540184ba037401d864d2e8a57acba880dd04ba5d14883818f1f5a01ac00b939100765cec2ee91512c8608e49079401196d5d1601d973b0bba193406e88d30e9210c4145976d2ede1d14ba896358c9a5dc405d97452c695dc63a49151273e0b0c16088d916ae2dcc3ab8b6eac6b09c40c580b92ee258d4bb357718c9a32dc66e91632616232ab1ad605082a4594b1a82e305ca1c141db576f85160a1c9a781910b82005cb8e972d04720aecb21920eaedb00ecb9d85dd0c9a0374218948f2ed65d46133972b1e32130cba8576ba91e58d4382976b0e165d9abb5d62d082a5814b1782e305ca0edabb3c5051e315d96261930da61a458aa00c4bf2ea1234e06e940108e64a7ca00976501ba00ecb2a9391051e234c7a9540181ba4824bb280dd2ece0a3c05e939d2802192c6668cc9241e106cbb4c23905ad5006bb2825d2ece037401d80bd199a3324a009328aecf5d947a9976504ba1d2433580dd0076110432688d3092e2d74a00c2672801234ea4793911e9e09c439284c311a55d9606e86592eca11cc94f959188f611d42398441086251046b2975f272201b47dc8d7304e20a3c2f595911af15d9612e865901ba5d9414793912bd6081cb1284b51e895d96bb2865901ba081c671975f1eb15d9632c95d6ae831c2cba0576384ce5812bafd5eb051616f40c8971d269e01acbaf5473867e51cabb0d34f032216f4af58017004601acb8e828b03f20b8cbafc13d241e106c9ae575d91a2220cac2575b912a443aba8c70908624bfcba0572da69e06442e095eb260e005c011806b22a20a2ca5581ff065a0af41a381cca15310548545401ae563c5a103c4b72c49037610384732802569410384732de25cb412e80dd086235ec7ae8e5121a2131c923573f9af65cf623b8f4aae6b46a482191a2ae5b1c2410384732802171c277864b04ba57be01d8de8a5074a0c30c55a7a1a257bc3e55525898a20da46ac4c311a9500606e94011eaa500410384732de235b4103825d21a21f343e5907f10361c24a2dd6930c2d5006103847301ba11eca0096f11af5500612e803b0cb25b22959c8590e42037a929c64d1ea945ee011801b011543ee033925289331264676c81b0ae933a6033846e91ab1c2421885a5255a4d4c45e84432eb120463478716840f097410380dd11aa204461a95a10cce186c150803b1d3a1c2405087cb1036443c74a85c12a5e13bc7438495251e34a2408c8d51022097410380dd054200ec87d917b1eba33a4676932f1af608ec24a91c6a2f7568401d8e9b1cea1934a6551438c9a3d4a87dce511c9e5d147134817ae5a3912408c26704ba081c06e803b102e235405087c910ae11242ee88110cf208ec8a892529023204494d8667044639ca46ac81704ba081c06e803b2b423a3cba18e9c902f09741038c34902302843e287d104ce1054b9c929b13b204841118e73059e5d44a924679ab4234a2330d1db24410e2e5f98bef0659081e06e825d2566205cb9a82070f5e33b46748f1f0c36034c150803b0bc2177cb9880a10f9a1f244218857088e0d7e28087111bd2198446a882f28020d7c42242078e121ebc2ee803b2e865cd440b973d040e02843e687c920fe215c22384ff102219e40a0823b2b4e516c17182fb1fa2192c8a1913907163232408c03b01421f2442b844709fe1efc3e6907f102e1c7402a90f911b23f4451f876b0eda28bc0e08a12840f00ecba1973d2e6a205c02682070cf2050411d80912b4e43ec010806500c613fca0c844705c6216c83f8fd10c96) (ReplayFast.packedGroup 6 0x1c747138711143d0d6e02b825d06b60cc43f5c5c52a5d1bd62958fbd0aba03b43f543318c3600ec04e87c90f7e509427f87af0bba1dd43e6907f269a0cc21adc05704ba061401d809d0f921efca1284ff0f5e17743ba87c50fa21f3483f86670cd20cc402a927721f22364a37934d1eb10cc67278e272e8239420c2c03b013a1f243df942509fe1ebc2ee877501ba0a847588e0f00aa285c87c82eb013a1f147bf87cd10861ec40ab96db06ba54ec0c2820907121c2c37a42bb80b207fa142c5dd13be591430489e284ff10c4b8541058912139a02cc2e318fd015e0828d6d020a0374150803b1d9a332c663825d0f5e02742ee87c90f961efc3f088050576390c13f8f5306b60a3c5aa95331d1e3fc409392352c0e05d403f81ad00ae0164198828496ab00ec06e8ecd0f5e177404e87c90f7e0d6c3e28f7f0f9a1ec4a1284ff198e332c15087751e2e23760ab835d079e05dc127800b03a6237213fc03b01ba3b343d785dd013a1f243df87e1198e332c150835b04fe09ec5aa8e8f024e48d4b03807f00ae0cc47c74b558076037476687af0bba02743e487bf0576390c1ad8271284a13fc21887751e2e02743e28f7f0f9a1ec40ab970b02ea3fc479f477584ce58321adc09d0f921efc3e687b1198e332c150824d0496002c0e99235142e01ec7478223024a576c46e835b1e2d0aee06e8ecd007602743e488570f7e1f143e887cd1086509427f87af0bba331c6668ccb19920a8404c8055265e5ce491a9277142e3d4c0908e8f1e9e088ca2f80cd16aa576c17583031e2e44a44698f550cca1cd43208645043a0a340b79318820b041412e80dd007610c469d8ccf0f5e02746bc87c50f8e21f43ba92d31af635ccb7f8d150cf21cd4332828f0c8a180c323803b01ba34ec04e87cb103617745f98bef05764fbc6a8481782ea055a15dd7632bb608cc81a92a11fe1041612e82bb102e413c150940100760274b5a87cb1036412c082826721523fc49f78f10a15300ec04e87c51efe1f343d882a128025ad40ba815704ce4e447884105807602743e3887d20964b4c3e487bf0f8a3dfc3e687b105425004b5a942509fe4e542ee963f020a03040ba91692152055c73a50a982ea0134b2096432152055c78c50a982ea055c7888c8d215145a6bb1960d188e312c7438e9521533d8c950504f8076027482587c90f7e1f147bf87cd0f620a84a0096b5284a13fc9ca85dd1e923fc40ba81571e3a099cb0681051d35412e01d809d05425004b5a80dd27223b127b1c06d046617dc8b448178576097401d809d0f8e21f415094012d6a03745b1877525a632447288e49102e38ec33287350c8e19142fa86051ec6099c713809906de0d740b7899c9ec7199439a8645094e191c4ec82d31ec635be2dd91f296c70374b988e0e8577097401d809d0f8e21f43e488570f9a1ec49ca85dd2802037413882bb1ade0a1c147828b19c6339c76c824b25a6002c7ac9235202e3a6c1118b629adf02743e487bf0f9a1ec41508c2d1862383c126824b0016074c91a901700f637fc11181252bb623741ad8e26992302743e3887d0f8a1f4425d973922e6069ca2b41058076049c845926b0f9217743df87e100fe0414b034b6396aa047c1964b5d80765baa5adc04d1f5a008c03581ff05f64a825aac2fb029635ba0abc35d049e003c0ab4b51882e0b4259ed32f251d238e3a5900091a71c2c1f9838e8eeb196497d42bb807612ec82588e30139050e391916f0eae1d7451640dd81ba0aec88580dd05764e440a1847311a640dcb2a97372e7d1a163428f4308ee35c2342c47508f635a215dc14308e6037494f82ba8c0f332423a8cb285770374145828f050e050c23988d301320aecb9b85c709de0afcb9f828b051e0a1cb1688f300da3ee40c590931f520cb491d96412c0a05c215dc4730576582cb2a962d11e601b47dc818b212617ec196813d0cfe1a3420d82390e8e3d542e486e524761e841ab83b10e3d0aee23d95910c9e35e20a1c0dd2412050a103c67b0d0a1b44970414381ba050c14780bd273a4e44af582070cce5d5424f86430c8a507c2fe86950d1a483c3a182392355081e06e81432326014c843818b051e4e7405e82072356097411182390076405c1c5420781ba050c14790872bd602f4469825d040e192c34b82d70472181a103cf55040e3d6a0a1c8d301ba050c59e82bb1f5a441c035818f19c6339c7ae8697241e19a4bb445058ab2073a15dc0dd167a050c12e8441050e0a2c5a884210b9619a490d850504720aec90786830d2a17a4ad092111899141633485cb2e6e1084145828704e200ec04c8e730eea48642ac86e50a0a07325a8c14311a63d7259ec25d028603745a89391167a088c01d8d791e92016c80b4b3d81ba2d44af5814304ba234c7ae842105ae192c59e8f5296a32d4411c88d3028603747ae8ce319ce52a25a8cb5516a239ca5aac25d028609c401d974496a3050c06e825d0076192c15f90e90bba45447a9934f167b081c7ac4505adb6324464790888287234c06e81432bd614147d6910700d6063c34b8b3d0472181c9ad85cb0cd2099c90d920f0d224d9c7fc4b3d81ba234c8838fad00d61a5c9c8843121520b5c3348f4b1e3e12fca5e46978842106c303cceb19de4222282c0dd028657ac9c8803b04ba234c0d182a10882575c24b88130842))))) (q (q (q (ReplayFast.packedGroup 6 0x4d661ec819ca6a34f0404e532f88e64a7a97dc16305fa0ed2970c9ad133e1d6c4d9528f875a03fa91dc16320dd484611c8233065945a60bc8f5ea19713fc8654c6f82c631ba8b2d22110b2206c39085092266031cafc817529e6036a8a5c5a91da542a6033848b08d5413e25a93968a533fa410d832c89fb14a427e4f1580ce122c78a504ba5ce3b4a7f3c6e70ac93e3e1ae915699130cf402a9049016208246444f6182c610540e74ce58b7a55ba66dc4b91c95335e01d809d0f92215c22487c710fa1f1442f87d1284a5a5c15d945699971f4442f82ba998f16e48144c89820e0f3c7f34b55a83e2d52637c41520dd30d60bc815885770aec4474b5b81860562168c055283612eca1480b304463e320bec27104460b4202bc05705065cec12e8057050600ec5ad95cf18de02843e687c50f921ec442b8449088e30d4644885f0fa205f2644c25d2b423a1a61ac25d186a31be02b82830cf308ec33c4b63807649ca5adc0dd1c1e037402b82832b9e3b14142c4c127650a0e142805704ba0a0c0308b6316b63c5a5b1c0570506559412e803b16c602746678ce719c61f1c43e92d32c063d625b1c0570506018412e828501ba2d6c758428384ba0a1401d8b6318de3c5c05087cd0f8a1ec47bf82831c8531be12e8b63007602743e5881b27de31ba63fc0672b7d31be01d809d0f8e21f4142956d1c4d2d8e06e8ecd04ba2d8a5afc7cf097621da5aec8dd05a60b641eb841d28cd223e9f3945925f23e0c1068871111e4aa25adc03b01421f147bf87cd0f625b6c914815696ab0cb41af82d716570f6c322435f85120d7a46fc2e926b10a1614280571656097411d8b5d253e1254b7e428580ae099c595825d04762d7446f956500761ebc66782851e92192c9964b2b84ba015c15080430476099c5aa8b5b0f5e17748a881fd03a231bc469803b013a1f1442f87d10f9a1ec43d785e1284a01d4125817d04f23cfc2468b2b275a08bc5af4c6f84ba5cc45ad4b5d807631bcaed4b5b84ba015c11d87af0bba576c61a4b5584ce015c11d825d01ba1ebc2ee915116aa234c7664b5581ba097402b804304761ebc2ee803b013a1f343d8826703fa0744125827116aa5a5cba1864b16a23b6a5aac0dd1c1d2cf601d972491bf123494f48dd85c60b9c0fc48d3892a3e2a40bc17525f11dd6334949a8cf31254a7e4427892a52da1afc28d06590d6eab68331a0ca4ed202bc17f0076015c12e833101421f147bf914b1aa10cc612e805702fe00ec1338bf317de19e417e80a10f92215c22484470bba13fcb02939f1f56577c05d405782fe097468a817f01ba34ec02b803b013a1ebc2ee87c50cf20cc46a88f7f0f9a1ec4141433184ce0bf49cf92731eca3594244961485773e0c30f93e682fb130402f93e728b24b6c0be927726c10a0e0bc815684ff0134a55802300d232220c2c5b909dd05fe02b82a1007609743d7809d0bba1f343e287c90f621efc42b817f030a0a0c40b8a1704460cc491a8c4b1d0e09fc74d8b5d0cce0a3c05e91931d2a441c16b8017004601a40cb82ba850700ec04e87c910ae1f343d887c501ba01b49c8919304e2587c125800b246a3a6c218923509123ef49568e94830b015c0bf803b04ba02743e588050f921efc3e688430f62509427f87af0bbe17842ee80dd054210c40698775030a0a0c40b8a1721f20d6c11182e305d60bec46e8b5d11be234c9a8835f0cce0a3c05e9193220e0b5c034817507d20f640d8832d2bc6109c2d0942123e633721afc4cb054200ec672835e91bf3c746468f19051e2d6c88348dd85d63c4465b8f4911a6199c14780bd23263d2c16b80690816016240bc00b00a63eb4138824a86b700ec04e94250f5e1f143e487bf09fe17743ba828306b61bd67bf914a86b709fc7884283807602743e487bf284a13fc3d785dd0f9a1ec49c8827111be4e4414582870876013404b806d1e36464c479962d00f643e409082fb26324594af180e51ec210b40174185807602743e487bf284a13fc3d785dd0eea1f147bf87cd0f6203741508c6318ce3ac40c28ec500b643e417d827f1db22d7414780bd1da64a848834185902e23ca0bfc03b04ba02743e487bf0f8a1f4402b82a1030a0d6c14186f500aa5ce491a812518923114743817f251d1bd66ff93391c750a0e01d809d0f8a1f44a1284ff186a0154b9c9277246a048474a85b92ae105fe02a84c702fe0a0c059435b8f92215c198c0dd2c3d061601d825d013a1f243df87c50fa2509427f87af0bba015c1508775030a0d6c1988669167a1bd446e8055251e49dc87c8f11196e32cc7a28303019a1cd4894972f0c89237601d809d0f921efc3e28f7f0f9a1ec46168c311c4e2374b6d4b3d807602743e287d1242609fc71d4331807602741ad87c90f7e509427f87af0bba1dd43e6884305420cc459e8055251e43e47888f4b05d6234a59ece271ca238ec02d88d305d643e237acf49251e393a1adc0dd054200ec6328c611c1e2cf476241858076097404e87c90f7e509427f87af0bba1dd43e287d10f9a210c02b84cb05420614244835b16aa1d242e2804d01a600ec04e87c910ae1efc3e287d10f9a210ca1284ff0f5e177c2f085dd18fe015493b90f90dea3c6466d8cd706bd31fe01d8c2d18620d7c7134b5589121dd45aa805524ee43e417588d928de3d6c4698f1896ab) (q (ReplayFast.packedGroup 6 0x11ec7ec4283920e22a463d84cb02fe48242d8828317b6327c6028ca7232a1f2c40d857322d61c143888ca91906199420b87350b761e8a141cc132412132ca208282920f31ec626828f210e464c9c88175002e241c4c18987187a323c61d49878d221a0c997871f130e321c6418c8f896a59c49df498786ba0b943888a04930756dc63d497f85c60ba4988490798f656dc904831f0622034c0aa8c4d2326014c1479391120e2f84ba28bda920f0b9401a8127120e260c4bf8987192a031c23c82472cd5261e09384cb08f6125c4c34c4d8d2a0c7418d831f2ee205d40ce8c4d00da4b5a626cc4d0972193cb394c4d89965d0c65c84b508f231340238c8e989b5d0c65c805b189a49a43de87f720a15dc626588f32e865dc465c8433096a11e402d80bb002e323c62692fd24d1323e9978c8eaee3132c25c90430176441c029864f2eea23ccba1920906220c7c1728155187a00d409380c71316241c4c182bf048a25f2454c8a918f5582e25b8033291a0044785d247232922a618d831f0af2067425b9209099622a4bba977b2eee10ec04b82e705d201b40178031241205ecb059771087616ac25b935708e63c2ab05d60b17955dee904976b2ef310cc25b847918e95dde2d584b705c62f846049357232a11ec3e287cb192a3dfc402804f0a2630e2bbac047210e23cc9978c8f190e5dbe12d960c991f10cc82194bd191d5d0e9048bf520862f82454d2092ed60c7c18d8579033a132cba188a9210e23ccab9887d0fee4b44626904318795d0e90485ab096e5dbc401887d11464b4c239847902f65d0abb7c7c70fee5dbc9688bfcaee710cc41d5771812e0b9c174843b00da00bc0238c12aa174824bb548a988e616ac25b847908f622a4adb8c949153025c17382e9087601b4a8588f3005e22a40ba804b100e3e2461d576fa11646545e94f0b812e0b9c174946900da1464017858700623c2c451576b863a0c6c188831f07155d0e2c38f890a3251a461e50678072419a8eac2e705d210ec8ea560f80c2583a7f6c6af065e0dd47f68850a9cb00ec12c80a129ca1f140078f7f29c105fea57817f2ed6376432784b92a2e21f443d87c72e86026ab93cf792e4d5daebb5817eaedb16ac798576b8c9e12e4b39817511e55da60069408aca711ec02b417fa95e3cfc0bf9652aecf1f149da575980da58b411982392eb15d962ee84ff08ad5d867bf8f8f84b63e3a0bfc17f1bc15d6695080ba82ff01b49049759216e05fc7de568584ce5a12bacc03301361f147bf9758ae830994ba057599e9e5d569568011252905fe239817f1e595d0e00394089f2b3e54a615161a2c24142b7fc5a709865bfab89c5d70bf521a6434886eadff06bc2c388731001587e32784b9086211ecb41551185d65442a57d4af2c3e410c023932f097e10cca5e8eb0a95f410c9048d3b2e265bfca575713a08636bab22c033199d52be7669043a08612fc21996772ca550d63e7809ea087587ca1a8047265e410c2588fb7241a09442ee94af2ea9410ea1a961f008e4cbc82184bf2c8a11e4b898f06ac8b50d4b0f8047265e5d52a1ad743286952be32794aea86b37840199644a087587cbac904321f3011c9975043a86a5d64b0f847700b637848ca904305fa00dc22484470bba13fc87c8ad327695d6623b84bf268a5d52b89c25b2e255d5678b9751897e5d2621994bca86b11dca1a574588ea4fbaba1c47928694d162199344ae5f09ac7db52f58c9e10cc97a8092a61710cc98557138c9e16c4388971309a95b5602d8093267a49a2b0fd72f2daa4824adb97432c3e11d423c8d32ac3f3aec219961f2812214aba1d72f097e10ccb3b54358c9e12fc2199434ae7709ac0b6573189fe5212b97d6d5241256dcb988e8f2e5e3b32b98c45b2caa3cb2b97cf2d0fc635b2b8cd2b3088d5b56b6a97191bc15cb69018452ae335b5474784332d62422aa54d4a90f915bae9198e5eadab4824b6a97191a06367423c805b097e5baab8ccdaf2dab12fc90497192daa193c69497258b625352b8cd2091a765bfe23c80332dfb09746675365a6ca44ecba956eba4d21efc43f933eadab11e425f9356ad8b23a49d556b588f23cb2b46c477267159ae3d487bb24d1594e9048d6cac8b4f8cb1ec4332d61580e3849758aacb0cfc11552a38e2215da94fd2ad112a08d2904d29f0926559494f84932c7a4a8c0a7929f0926580c94f9209091a3c92b01d29f092608ec02196bb0866591490496031e615916b2292091d755916b22929f08e65c649695645a53e124c904806111a63cb2b1fc045092640b2b1ed209194958d6239950aab7f56fc9685565a412559479b560f8872011478d560da9ce52f2b05d48d01360044b0787c4ac0f124c81f5605892a4f62aefc8bd0c25576e7db826b2baf05b48df55bfacd656963fe88a88b6b16d426d5591a3322252ab8c04509264ac4045556f919239f2a99d13b2e4d4cbe13596c4a4134824997803f00c222b494f92a3093a427ca9996d5254554ceb018555212d4e5e12d8156a65f442c145828700864cbc030823b0112304c9cb54fd88ea3d22a79c04311b952a642b844aa8df5a346f054018b62168c6d653ef8b624f0a9e0c54b01214e5e60a92b0a72b1254b2951bb829e17248dd53618daa157a9aec171039d4cbe9978056a30307448c0433186624efa9adc10f0339) (ReplayFast.packedGroup 6 0x5e762ee947cad5f00d4b57579b851e46aabccc6490c861cd433857978ba6480abcac26304e62382bc9c01700e2485c22a579188665c2a7dfc1671f7d5e3e3289694a897550447c93929f973f2ca2551a18b864682bc6c14519c95e2e48b8836af1309cc05a5787ab261362bc2c2632f07027cbc0c7cb2eff206c8b5577d8b7e502a822c25704e6474cb32904490430fdc410577b8cae12e426d577780c203022ecc2190bb217f2b68c17925f14d7e3cb901ca3731d8cb684abb85de4d7c11642f38666035c1794ab78d96173c8dc4ab5962e2c4c3aa8afa950b2a1455d8ab506ee2ada55dc38106f62aeabbad7752eee2e943ad8bbeaeef1d643b88bb2aeeb1db43b587531751044602682fd0401043e087811101755dc63a58a12ae87050c51853eb8a9a4faab9dc6591e3d5ab612e8b3cacd73eb41f180baac2f0584932536b8b7254ba99bc5b32c2d13ee27d811701a14796024936a938727244e282ab138520763fe881d22ad2d861418c9a8c674cdcad644d38c66134c14180dd1941134e5b0805105060c7418d831105ce0c7c17282e3071646543e687cb20fe206c12e84d31916105413383b723ca0802269c4730e22389430b84d30bba15dcb31c4ff20f52d8623996f1050518ce61786332cc6193c67146338c662d84b31865919d5598e25d94292c1f548c43e4b61986e1964b078c1f0e162d82b07c2830d221a0c17282e3082a099cafec717076d18ce617863310fa12eca91c7c727c6515e003883a8c671994141842101ba1a4418e831b06220b9c18f82e328ae1684650805104ba55cc66c87351ff218cc133809f02c622a40fc87c9188e0e2c11187bf0072506a2c8c283009e1642a5dc06d1f71518e2588fc09f3b518c32b887d2c46205477ac0051f2d321e25d904898b701047ce4a3585c60ba40238ef494070b9c171804d03fd260e23d9463268e46f24bfc2551679237e04b82e705d210eca914831a4120352319c2e505c6105413383b48b2305044bf428385060a8426588df01aa19742c8954b2c9210ec64a86330f8e21f4643463385064f744c145918506260c131959705060a8426589830cba237c06a95fd28c61374a1194cf0b22421462d459184c6025c18d831f087601b49c888f31e3609c4018809d29421f3483f88270c26549c15b82b50d4a583ca5d8471106218cc2558591033920c617282e3140627e451a837505de22cc45d8830a9770b9417186370c7e280c4fc8a3d06ea52eaafec8df012e57f421d806d1e360144a20560f80a2329aafeccb30506197464388deaa97025cb07550b82f22fea417c82f11fd52eeaa582eea82b01b4af953279f42027a643c45b2846320e04b84cb063a0c6c188831f0c0e32cc65084792c1e0e2a4c1cc1313062444a8582830542132ca0a8c8318ae316cb358c1c9907132c14182a12a16260ca0a8911007e0c6c18893110846321c25a94bb1906308c32e826107de09cc0bc9326990f0a8418e831b052a0b946138c8704e6598aa5dc2e705c612d4b358c1f0cba57f443e888320c2209cb4894bb0bba5bb2b35c4b5242a1f4443d865d2bf94c4601f86950d060b9c171826d2621505601f809506220b941718061213e3c6c93280a7123e247486e969f12420dd406a951519054cbe01f80a6a21b0fbc4f54bd587de24824c1c28305420c6c18897430846542c172898318ae4434641498385060a84265831d0636035414a80950092260c78d82830542132c06a805306360c44ba18423265e11ec5ea8bd7179e0fbcb35532f85060a8426580d506360c44211932f05ca0b8c4f389e913d60dd4a0a8c1e93070a0c150831b06225d0c211950b063a10ec01289832e760944b5682952ee210ec17282e3123e2474490891b06ea0a9c1558bd7190e00dca775771984632545ed84bb2b264de2b56c2830542132c06a8fad18ae320c138865d2d595cee02482e705060a8418e831105c65ceaba1c04905060a8418e831105ce0b8c136973b848207e2a85c4b12a2a542ab6ac4792da959c61288fb6aa17542c645566b84e627aaa85c28318c60fbc150831b0622108c34886830e3e53ce17282e3268b27d44fe837d14254cbe1398c2ea6431a5434182e705c609a402495b7262317a410042838506237e46f8c629223025448848df91be30ba918c0950872012c78d4f5f8a26521246fc4bb11be3d7c7eccfd901353d7e0bc87c51efe12ec3e88f5ea3ab11d402b516984d222a2647c4b11f6e46fc8fe973a91bf304c18d831f033205e425d88df018e4a240ac800d2415244601f91d491bf02540bc84bb05ce0ba446f803f12262444017805301622f4e3e984bb1075237e46f906717a5237e0bc84bb008e16c46478801112a06bc2b8812109fe237a833c4bb02f245cc3e980552512004441d4fd98002000c9444cb98f8a323e3e88f7f22d131363b381b0987b4c843e24be1897655b44c3c87d10f61fdc3e89168920f105c1db48a9847653ca141cc6318f622a4483828319b2561c4c3950b08f232ca4c3d209130e2f845fec4b52689261e4c38439012e013c78d80531826013c17182e90066144c07f81212461261e65989870996410c02d8c3d181a2ff460b9269051e1eec3df885f10fe56b404986590bd6192c9b68c18987b12d49ab4987a4122f2c5e98be1096a16c4833498393062f6c23c8c949307))) (q (q (ReplayFast.packedGroup 6 0x615c6469210b0af1b0c1f49857191b323463386cf0daa04842ad85bb1eae3372c2bc347060a05241a3830501c641cc07882e3083a46bc361987103ea41eca4d96b51341402656e8a752abe4024ab256b5a06e615cb5a8f24b0e3075c16981fd0436243c0f2586f86ba05e452d586d9e0e373c55ec35d04b22a1a545cadf157a0dfc545586b8b3a297c78c4467843e17f4233855ab0d31b441ed805884530cfcb668228b0cf0f5c369821d00b1618ec318b18b0cb19ec544c145060907b61a3815501c6155424b96c109da1284c3241dd84760d1c0aa80e3046607740f684391512115c24284a10aaa619601780732c8e441c1fe90c90339370612d8dc0b0c7167452f8a97158e0dfc78c5861860a1a04068585f95822b1c3aa8acab0b32c1c561837f1521086610c9858b0bb5ce4c2dc0571c61616610f958eb0af40dc6ad573980665ce257bd5650d3a402436c4aef8b761e72535c33f3061298613287111531297e52f8a6115de16045804a618afe15f457b4a5f94c2297c2bd8a6ab0ab01ac05d50df80d60a1c06043898712437c04f58539362269c2b689a2a037042c19f901ab0a31c442848aeab09f150c7dc8532ab1f03c4ac7584d8dde23ec13a93a0ae6311ccb98547f8f921efc3e287d128fd612e82e8596b093053c2498090a30f019c0a79186b08f053c033848d27e9611631c8296b087181425554598e12443a9aacf8124ed493e01d924f24ed413e26094590206224e28c84a723e5147e25a803708ee016c827935510fa21ec43f885510be1efc22393bb00fa1404084833d1126147ac20c0571b89494601b925121a144de89b9194b07f12ecac9940697a712ec0bc9289016200445e9583d902a20ecc1dc2753073004c976583783024bbaa95c061017a022c046966b021e54aa222c83929fe20dc83f88530c2215b422258358dbe26bac19c69f0db560c6310875307a21b6c47c872cb05f1be439f54798a2651e2c16c431255960ae28493f29b3f1c3478148f584220a7211fc48f09d508de0a791c7047e08dc6cf8193031a578c51b88f49b3f471c0a7971d039a454c204808b1b3e23d2c14c3ab0e39609e2e294a6b04b1314c11c431297960861ae8f06b03f44442b9456b8d261a342b54ced99da230ac0ec8f9284d606e1ae8f1eb033131402a91ccb02f546476d5815903a231ac09c4af084d603e40e889e999712d401d809b2b7249ac81587c71996603ac08d2f9268e413ac07c87d209d60360c6980b83265ae2c04c6450c8208742fe58078a324bc626292f0b00b55e43e29194b00705ec7fd93b4acf75e44b3d4f7da49a3df4a2a55a5a0a256942c35801895a123ca5b57ff802e1dcaa99d53329855ff602d9354af77225494e57b1895e5412819c4c52765332e66587c4978f1424ad54bc58122023403292b096db05d48284b678b3216742b497ba96cb1afc28b86931f8d2c8e10482a30455100610897b087fb0b8c1a2832c860f100418383fc96431a8c8199426963f2c7c5b28b210b022db258fcb67163e15ec5914b678afa15fc5b34bafaf5e2f145e38bae99d3019c243804523ea023429d8f6719d15fee7e180d4aff312c493257e1808a121c033808eaf8b05ecbf052398b9248e2bd9c4ad2f895ebe39197b2ad6f1d5cbd752e991be4ba2821c1a32085450e32c9142ad4b1b8cb5b41478cba051a3f3c04d0fcd5a8e32e96a4acab1974b515037a06e5952b4fc1b72d3d59b601a966cac3716c4b0d548984ce5222b17d62d2c5d2e662638b98a6bf0d3c9af46af895e560a179c6af05e54f4eaa593d298bb0a0c62e51478982451aaddc1632b75498e16e92628c5b130c31654bfa95652fa8e6c25723995eb6bd6910aafef1be4255540baa5e18d42cb53718b8a502a978d2f129ea1f149b857f5890a05142898ce4afe703348d257f18fa2217c44757efa5ce3c62bf6c48d207d4d2625d805526925192081c05f0e6a191432082710bd6040abf5c273098a061c8e592e50fa6003405b57e98b8245c2bf3c4c50fa220dc0069276afcb02448ee81e701f15f8e05e939d241d5f8696885ab225f049c8975239883e48e2a26c64f28995f7e26195c8afbb1224a454fd9898e05e48cc87c51fb15f6e9be87cd0f8e13fc83f887d28095f6600292eaafaf11d466b57d5807611d499651d1a3a25332be9d13f2a2d5f460bc8a60a67b136499e926caf9f05848fb4c91806632429aac4b508f24d5297fd2ff1f255f362198876a20b01148828452af97179490157a3809e5e8abe4c4ad2f515f1e0279496a5df131c97757c5892213a2be1c6371f515c8e12e9722af8311d49fe5227808a489abdfc7090e223c7a8b2c03d22c9477600c91dca7e314249f891a89f433e848d457bd9dd2196c79c56a9ad5207f2bddc63907ca1d0200dc02300360232bdcd66b052d5ede1eb83e303995ed65e38bc517932f1c5e457b3af6a2f145e397b2af6b1d4c3ad874d17612f263b38bc8978f1db43ab8bc6af671d4c3a58bac978f1d8c5e357b187c6578abd7c74b0eaa2e9a435c86b11dd52a601d94a901415eb60a784950122171c27782c304225eb48d88294af5b0f5c1f194c0af47123cbd157ab891e5cc2bd4c48f2a0d5e9e0c397a5a0a23df497c57a38a261dcabc4c7d32f115c4e31d821d2e25480694e92bb113e000490057a19ff6422abcfc5330abd) (ReplayFast.packedGroup 6 0x32320eec1dd30d207b49b280e3050e067c0b485430512297c24e85990936128410d82d319ba016420481e1111b0d1cac7802f00860552143c21b1f5a4d9415e83d7050e47dc4a8421b82d215642a1828903da12749b28ff505c6020c8fb821b00d661a42cb8a25220e297cc35827114ce22345f58a7d806629d612c96da944b06ec9ac421b83da127c51283d7058a086c533941f053d28960b49365144a156415086c31919299e1eb821b00b1289610981dd83da12740b48543051261a42cb9365058e47dc16082cd08e63fd436181ef12a20f64204964714be07745128adc92a307b424e81690a860a24c34859726ca25440dd819c81c70d1c0719860833f06ec0cf4a2580ae379a4acc37f151d255e3a58b0092a701c493a49499e72251602b8dee9287297c2ce8deb00ae3cd2480cab50ebe1d2c58b46738ec22c5210cc75f15ad07b64a481690aaa0524339923723ca07b421d8439092d07b6339923712920514071819f02d215548f2809703da05242a186c30432079455f488d981e0d7420e985f1bd519ce4a481ed0d860a849b286731fea05a423991f7028a251444685430aaa24041eb82bd1292038c078936523ee0d1c4a18951b0d22894c35494387ae0ca44858fe892031b0c15093650ce63fd40b4847323ee25240a281ed128a22342a185550dae250cac781e103ae2404c34986b14be167412c8de6928b0b0416381ef0182469c55e895130d907b64a48149028a03c49b291f702d211cc7fa86c30046251416682c1058e07bc11991a7157a61b40f6806d033e2546c20805714e9251633986d726ca0a84361894521be45424a2c949029205140b485430aaa19cc36b80f126ca47dc17581f5128a0f5c162821b28ce2d74c34879d0e0a254405c819e92a35c74c358a5f17d6303c019953a92973d148218f58928b1b0c9b286730dae0a84646488d928a254444686a130ce51cc1058952920329b45468b1f150522364a58945163e2542339c94926ca05a47fa86c30aaa150c0a2855915fa2bcc5748ac7120261a458d857b111a19cc35586a7160a2c640fa81ef152e29f44ab946700b21d243c886d32a822c4c58688ff0c3a082c45c85ee92af2b1c1eb8243155d22369b281690ab215542a1890130d23fd4563888d07b20d74c35488d9fea4d940b48559158e2404c348b1b0dde155457e854315e615ec16e86c315d213c4366895912ae0514071946700b21d243699541161a23f447f88a1111a173c954856d160a299c58c81f503ca07bc0cf80b90f220b4a480cff526ca05a42ac8ac712b2255c3618ae90a862bcc2aa8afd028a0c840eb94672b1e1d24035819f14ce4aa42be88911202550458d877d0ada2c624a4d36523ee05a41508ff50d860d1c1718305203219ec340869b0cfa1adc5ac94710aaa05542048421027a484410291431292253c58c856d15f9253ea398a7114fe29b453c837f0ec23c7a4a4cae315d229dc575876115ed250e4a7895712862c7c4a45471868e0c1435b816926ca3fd4361814f010e4824239819f15ba450cc20805714ea2af29b2c1bf24a703b40b651e58cd213b210cc2e32c5a01b410c8470a35f4824c2d8d8ca2870a8486fc2bd19192afe8d384968f67075c0fe421984321072144c55502d305a43d9890a82d30a24162816920e60b341508abea0130824a394abf8d862afc646c995134626644d78b1f8412559419f86a128e12afe3cb88d8951752bc69a4a75b0de3632512d86900b21b54b8e8cdd182a096458f4467898e5c8a0b4c2890d7a1b0418182cb1fea1b0c1a3816920f647dc2338a8b144a61b2233d07b08cd2896c2c8443129b2a3455f837f15d5119ea298f0682671604099428994ea1b047fa86c3068e0c0c83d81690512070c8a1428994ea0c0c34080d105c60d1c3618ff514ea19ec35e86b70d820c0c8d7840900b24844210816923ee41ec33e84671f160a244a682bd0e9a437cc36494d9f16075c27782d303e600bc646894c851313bc3a0828905a607cc8044467868e3fd453a867b0d820c0c35e86b702d21b0c8d781bb0812016421084ef0cfe048400b80650436119c8048a24a35f05a483d914382aa48240cf8adea1bf3a74c288f1e82d306fc0aa823b1f164544134816894eb0d1c182814514e94026c348c8d1545289638e8647144a323402c874d19dd323611991af05a65ad40fa8456944b47dc1718a2504ba4024908805905a6437c0fa907b191940266778ce726ca3332646c05730ba356a512cded24a62b6a4ddca31144a16044dd4ae1ae763c5a56fd45315bb3c1c75d986f1c6129d61a383050292323453a4ad995ba0dfc5638a9f15b229c256eca6d15062a5c56cc20915ed22fe38688be956b2c5458c875316391d3655a8ad70eca1d345804ad796321dac57f4aa395ae2b7c2b68ad894eb0d1cc2b946707ae0f6c7fa830520e603c4150901d15464794a5c8f5f04d2127c3228a752d6a53ec0fe8ff708d214fc56e985f150e096c78f4addb036450c55a4aa3868e4074a3383db1fea41cc1f4812115462b8456e835d1d62371489b8d5095c32b14563875315952af66d78abd1d612b762d085b32d42617a551cedb1af637bc89b85a10b6213bc7aa4a7595b629d45518add15c208243a99008b0af519c1eb8ff520e61b0c16381ef03ba47dca29986c991b1b0c1f482e30816)) (q (ReplayFast.packedGroup 6 0x2a6454d869d0dda0f3456588e511f61ca483a861d1506619c5494acb8db22a5a563c083074a0e441d183a114b6152c3a4879b0f0e2a1c3068b1915d62c7452e901315871bbc1e688fb04861ca4558861d30ce2c3a560c69d0db12a1e5438ac50c1a2b2252dc5570106296c07989a2954b0f6c3a14a5b93521564041834714b62a940aa4ab587b61e042154aa9807a468c28492b2954f1c0c8d24aa583ee07bc36782e3178a101c46c4a5b94b6020a54fc04901452a46c1f8e30951b100c7814a89807e028a540c79b0ce129e612b8dbc81bf00e406f49a981060e941d183a1132e26c430789a894d30f641eb977694cf11dc02b4a6384761e6252dc41911b126fe25d933c93470e8c4acc3a530a5255ea378dce92a305ec5f2494d830e2f9227bc4fb01a213dc2ad47998086454404646218d9e1b5410d8cdf0c4226ba361c3292c6518864d387611361187e3b089ae81bf422c92f80de86ff00ec1bf43c188f658921bfd4a304aa460a0b4c93512360aa448a40e38afe0f4caa94083868e05a40418321084606fc36189a3068e05a40418321084606fc0e180e30ada269a071c0e302d2020c7fa83470642108c0dd8425037e070c36189b10efa269c1c4895883bb188430f8b1081c70d1c0b480830642108c35b8a88810705a4071901906fe077404189510d860e264d186a1135d0dfe3c6838883db0a1c27341dd82d2038c1bf81ed010625440ee83d930d23fd44d38a67129a26721bfc1c30f2610a20f6c08312a226ba071c08312a207741ec98691fea1b0c07181f503da0dfc1e08ac314c62c245728b0515f215fc52e89ba87830dfc0f6808312a207741ec98691fea1b0c4df879930be0f04078c0f112ae2bf23ccc6c3010625441bf8799137f1a7c3558ae88f331b0c7fa986903ba0f64041895103da0dfc3cc8959933a299c4d7894d937626ca3cccae30d56299c4df43c1963a29a457f89bb16310dfe0f680e303ea020c4a881dd07b261a436185590a8a41ec2ce8a5f28a63cc20f6c0e3010625440ee81ed30d205a47fa81c3156a10a43a4879913321b0c1e081f506fe25345848ae516062c1483a8a5d1edd25364d683c103ea0dfc4d9907511fe23a49f2437f95922c745588b07162a2c64377862114f21ca2071c08312a207b40b48ff506fe256452d80e3156a2a0430786091529038e361894d14b6038c2b68a819592090c54c49bb8eaa26ea53cd6c511fd29de12b8ede94e326c44d9874b135d29b65598aaf0eaa2a9a535c2a31329256676f8257132d0e260a2842886ff020c4a881ed30d205a47fa837f1dbe0e2435b8a6b03de4d7c4ac8a8314da0aa454a4a6b95862aa41218a9087133b7c36189a903de0e244acc2551b890e2654c8a8d15362a1c5418a9714da1a9c3a5984d11ca558a1bfc08312a23fd41a398590d820c140a281ef010625440ee83d930d205a41f482eb08520dfc3cc85450b3a297c6f38efd04be0d741c4437f82d210a43618ff5010625444a681dd07b20f040f6986914ba1d2452d895906fe2c6453f894315310dfe3a48ad906fe296454d8a6d0afe0aa48a68a8e86ff0dfc1518a7094b72a7c558837f150525664ac8a5b153e0dfc5584a5d8d421a9c58c4a5b92b2296c563837f1631296e36c894311ca29c454088fb2a81256654c8a9b152e3dbcaa94951837e55624a1c2a32011020e0ee83d9078207b4c348ff50d86020c35e937f0e3a1c7c3a487930f1a1e44374895914b625444a18a5d154a2bb45748ae714ee54fc104833f055254dc47f4a5b96022a9c5718afd15f629e43508621213a558a4acc04926fe079c051494381061c743c8878d0f2607741ec81ed30d2250a4a8ca5b15962b1c2bf872b11fe23a49d5955f158607bc5384943a6fe012405181e7135e1a844cc89b314ce26b45358994810705a40418429037e1b0c4d18429037e070c4d3856d136103c63b0874f1635020e0418149068e05a412082e303ba0c94851808301e21b0c929894307b261a41f4895915822b7c4a84af39e2e353423c8f0495bf494c14380a492a31b0c929894302422b7c2ac895094d32bfc534857f16392b7e09089510a8661ac52f871115bb2c645348a7f15ea406c5754ac187d204842aa85bb12a3514c4a8495983ea028a071cac112b22bfa041c34705c6077419290a324a6038c1ec81ed1fea055480a849b15ba012404a8083005e07840514add868e055488583050d821b0c4a18ade95af09746de82611b892afe2d385a31d492af62848dfe956b070cb834a67934e264c2bf89b2944f029413749bf95fa2b0458089bb8db226e647c954092a33c1c75d8f571e61253e32882751681250ea3e81f520f9223600591c08afb16acc1f42898b4660fa143c49d0b35086e4dd821b137e15ec4dc421b8afa15fc51341dd868e05a40ee41ed82d20d1c1eb81dd8846619402c416982d24d940f6849d0512150c143819f0b3207741eb821b30d201643a6ca5f19b9086e9b281dd23ee0b141eb81ed093a05a42a1828901c60a1c0cf85990436156424d84a108e60d1c19482171fd2563c446844d203210847ee874d128507760ee8321040a07b424e81690a860a247fa936501c60a1c0cf85990436156424d84a105420d1c0eb82330442563c017888d060a40640f984210d360b4c9c3894f30c507760b493650ab20a8436181dd059a) (ReplayFast.packedGroup 6 0x259e1058aba85cf0b74305804311ba1774325826d185e269460942dd85ce0214325831d0622088c849824129f231ec6718c2f05ba32ca4a7c4af2a29244613b84c72a391d3656996bc8d1722f43e897691f35182e02194aa8b9f173c45b88790bc5100e17182e918b50b9e042866e85bb017c26082772a390216042932105b9021604282dd063a0c4412082e687e35a4483194d885cf1a4434182e705ca0b8c02481f904da322c38f83918e2243f2042c0850c16021416e864b0e9a0e446648c2f09820a0c8b487ed18da1c441f84391922232ca042c2dd0c961a2c1c88911007e02544a790f3010a09cc05682a1063a0c6c14a8967123654740298f1a810b253c05682a1063a0c6c1888fb7052a02140f59849050631742118403221a3c5a042d231103e02141bf494fa6222086258951487230b74331894f0d061a44988871905420c4418d842519d60e44645468b85ba2084664868b185d253e4a797b29043244401f8095099630bc86e910b00c2552c418817504e23c6c64a842f074b12d497242dd85ba30bc1d288211826332413984bb2f2a2406002800104963deca21482198f6304c1d282dd09a633221d2c66718f62404331866705ba192c1d28a5b0446208450289ce94b7192c16e86670cc624041d282e705c6010c0ff85dd14b6208660c8bfb17fe542c4104a5b934a273e61b978518390e961d28223139d0e961d28c1314b6281461b4a5b988e289638480391bd10e96348868306360c4417182e90082050407c81630e2e10941d28a0518320e446014a0584e653a24e7c0432f925aea480c6631202182a4d2d691117a231c7d187cf2fb2528a4d1c2732d22599415a4901aed6304c8ad87cd20fe474c675437f80a252aa16ec2dd06fe182e3338c7a86ff0b743a682dd199231ec141864b051e4cac9c8837f17de320c3058cb286ff2f2c6048c0d0866593c04942dd8542192c1bf80d513460184aa582dd12022d8487192571f5a05d464f8271096e2324a918c3b1046478c8bf49a3854203545f78c131992328486887c710fa4de4659805111bd0dfe150831d0622268c4d2837f13530904b5d437f934a268c34183110cc6407404b864b00c2442c78d8639127624dcb5d8ceb18263284111875706fd269601886630c9633acb648c1293470144aa589a306220c7415082412955268eaa5864b0bba2fbc8408c1292cf088cb5d4959847661223a6d2090e99253e24a94ed270252d44a1c1eb27811a2e33190dd0d06521ca76831105425a7c345831f012a0c6c174803f00c2442c7f486910e2e5eb46758c630e120fdc4b349019062552c64d474d9062552c63846ed82ca46fa339c0492955188625d97948c1700cc996440384e630aa1f8c43326c50f364fd837514090e9661b8c1f07230fc4a794389a276501a16ec8312a9630120ddc59507ce046c3a1868f0a65042e23d803700aa12ec30584d926ee26fca78887b04120cf43e88b2301622024079c3cf020e20ca041c05509760274648947f247901665168a2f0e9628c200ac083074600541a3810b02aa03cc02c89588217020c02c810b0a76268a085c9a903de020c0dd8a5b07420e8c1c883a5136226bc4ce8995134a264c4cb869d0d8e0cfc16e810b07961b744a188e5133220ccc33820b135507de3b086de802b053c04183a3074a016400a854f30a500564d4801503ee07bc0464229957e3a9a0e1c257129d067e12b825d1b6900561a38083002a101c02c83a305c60194030913930d2067c36a971d0e9900561a3808305fa26a40fb83cd00b2296c1d083a307220e9417181c30a76153c114808d033e019403398690b3a297c00a84030c422f1200aca9f08560f5c1c48f031dde36ec7358e1b1d4e617c5368039048e00521c4c99914d6265a151c43d0872145a10cc2a315fa086457d42a385462c643b28b128387020c1d083a31512070a151c76b0ce5070e1a38083135207dc1e6805914b60e8c17181c307ae0b1421582a308e6124c4a489af134e1dac4d642a38ab61b545e241c381060f3403a805914b60e841d183a5038508a69048a690855070e4cc899513620e244d789a7132e0a8c1048761045101664d481ef00b1060e3a589ce80b3016404183a314b626ba02cc08307460d1c0e1818300b20b1454383a50dda29fc3068a7a8ddb020c1d283a314b6070c2a58a5d068e060c02c82c5150e0e445128ac9162a1bb44808b1d2ac62b0c47246ed83860f5c215853f0dda3f742bc8adc944b0cfc04183a50746296c0e1854b14ba0d1c0c183d708560a841629867144a61a429f86ed1fba08142bc8a8d0ebe2b9c578903b14c92a3619f82a12ac623b4406822a944b0cfc52e89012ac623b4406860d1616082c1154059950e020c1d18a9314de095c04183a314b62abc1d28ab10d3a2894476880d067e060c11583a507462ac4102820b30d22aac55986d30e962a3402c4a93950e020c1d183911525297652e869d15d52a4e121899c950f020c1d083a3132d0b161eb82c50855289619f86dc8ddb163c51243cd83de26a20c1c08307461d2420b84070f360e941c883a114b61e1c5438a9316262a5458b8b150dda060c4728ac083070f3436382dd11f6090caa08729155a15e430d8a25052e29941028211030629ec19f88329527020c1d2839107460e8452d87490f361e1c5438ac7152e)))) (q (q (ReplayFast.packedGroup 6 0x2e1c0a78091146e159427997c9172e14cc5d1d52d2d712e6e08d85c7092a13bc042814f012228dcbe486e70aca13cc5cb980b0a652e5e8c58516972b171c5c3832106360c9419181cd21b60f6c5c58b950d0213cc7f34b958b3614ca5c5c55d20b6158a1eac3d507be530251bc6d5146d2e1e24e84e8871316bc1c491e0970b08443544b8383a25bb25c0c4bb26a12dfe5db8bb90ec62e8a5bcc48d0bea53da5bbc6350f412d8625b85a929464194a034b5d8fa220dc0068f9a968b17fc7f2821f1f592cde36a86d308d12cd65df8bc10ec62ea2598c35106a6158a07dd28f01f52c8e1a1834b03fd2c8633e85e8963f0cd45904b1d8e12499a58dc65d09765e1a58cc6bd06091c8606385092442214c42c8f7f0e42206c9e84b17896a11e499f4b11841a188c4384b0f8226613a33bd8411e0d148647d8fcf0e5219dc2904b0d878a4dea3e1c4ad08a10b4642b887f10ba1f0c42987d105a1111621884449617193458442bf857e3eb2584c7091dba5162531c493046f16f411b401b8476298c00d809103f21b04839490189760974140890111c12c1e27f957a9603098c7c988bd118e1f443e78f9b0002528a57ed13f280d2b462b384aa959b2bf45688ad50eaa2b3257ecb0116361d7457e4b018eae1dbc5804b05903e5f2ca424b03acd6067257fc0710bee3ee257cc65d2fa92bd6328951a95e3019c2468f8a95db45440fd9253232d2aa61758aa895d7096c8c44ae9882e1e7a0ccc52d03312b9e0ce83e70c8e2b963228ae38bae17f256fc2551dea528a56ecfad00d20b4cb23921095b326544d682b1133d222e16d83c71f220c22099c6a10266222c36d4acb869e4072564c2fd009a5b7a563c3e323e11aa61f196aa86131aa41c182ee85e70bcc7f98308958715a42cb4131821204c235bc04d01fd0e7e35b953c823b0474a1b412f821204ba1b5c39f06d52b0625c86532b792afe00280a0957713fcbce4ab181f603fc17e816e955710848d04a9f8e0a524a54dc4d31533241c6504a97897e21da549c127018e4a32543c47300ad241e5438c7b2972241a502c0ef02a9241e5028a9314b6134c63d86950d060b9417185e91826015c2398bef18c611dc65991950f96206c54b8cd9046a52cca2c87051916241c6754a9785c64e7c7de4a05940a31ea549ca5b18f60c7418d8311063e0e2c13382511826015c64590d10f9a1f2c83f881b0e22516a546c4c710ed2a1e6648c7b05060374609932118f529fe92587c494db0214534c4950309296e2698c7b0476010cb5d48a982d6264a305c4950d5d164627f920089a731ec2698a692f46113e534859114b622a411d860b04a2099c2ee8f170e22113a535c4ff20f129a652d920914d225641418c5d1856310401c809b0f8a3d9466192e724e632b2534c0852acd134e34b84d294bf17042764697895a021411f44d398f60c7418d8311063e134c664838b14b600cc14180970872021418e805111be3c6c6598c8300a612d412e96fd202e588c67182230cb20a3c843869705ad29762f5944c93d3168ca4944d39992134c63d49a98e6a3fe24b3c5bb217523762e38719891e13ba335d2b52e624eba1bfc31d062226a21bed7af2f6a2ed214ed5810f8906f60de80ba810b0a7463d825701090a76042932104ba304a042c37d13d20a7404282bf27220dfc334866b19d632cc609843304ce322cba0970b117919aea5c829c86ff33241be829d010a0afc9c8920913d209a418e831b06220c7c4b34085853a0df490489e9010a0dfc335871914be4c84a2088dd00ae304a46ecc052c8a2f6a38cc29d06fa3edc90489e9010a0c7418d8311063e237438c896799060e2cb228c128e33424c38c48dd86fe332238cc48529750dfe1be8085212627a432586950d060dfc2ee85e90e9a32cc219970b2bbd0dfe14e837d05c658221bec29d06fe22a41be89e9050230ba1bec29d05920b2c15f88dd06fe0214849866900ea099c34186910e320c4480e8c8b12ce0df246eca5d19910dfe4f48a5d06fe30ac5348c0b2a422f9a1bfca6913d20a7404286910d060c6c18882e505c619a43a0901d14d60144609837f179e2fdc46e82bf0596099c5eb87190e160a045c58b8106ea2e1a46ec9e9053a237416182cd05022cec5a2875716850dfe14e8a6b06fe1774325908094d7021414e909314d20c7418d8311063e3284617838b1826015406e805718c611cc23b924f1966473c66c4a6994ba297c14e8085297219aa52fc29d0cd2332252ec29d09a7134c52d437f80a20dfc164964294b74c846094a0581ba304a4f4c08519c5279e2d38586939f12fc972429d853a0c6c042831d052e441c0ba93e118f6338c6598433097e4c524d2c48929751d3624194ba8ce700cc3a6809c853b0a7463d42e7a1a20b767bc8f92853b0b74042864b063a0c6c188831f053a338c617838b04ee131c8de80550fa61f643e39061104e0adc8688c130ce601242ee88dd0c323e64136837919150a7616e831d0636021414e831100860b9c6718c2f2d76322c13b89a506fa612421149a585ca0b8c4f3837513d10df6348868305ca0b8c5bc8b8306fa1c7c5c5496785ca0b8c4d28337139e2e045c38b9b172e0dd43518966939f0cdc17282e3139e2e545c28b7f04160de43548aba939f0b94171876323723c7c1bc8b76934b2cc459a91b9166d) (q (ReplayFast.packedGroup 6 0xb2479c8d2d128a0074012843b08e63cea80bc88f202e3b6a79dc08d2e7d180610a860099af24c430e893a8d0b10ec7a58f550d0a094466b90171e0610e479c8d2d23aa37ba66bcd2d111e10e421d8db11d923afc8058cd71c1d1a164478edb1eaa406c4478f1f057e406478142bf84a2027c3e2885f094a10e421d9209057e1a147948d5f208656b479d85eb22b11a1621d868500ad0afe01282bea03734b46f750179e3e223c15090189a5b405c7aa94b91a5a223c24d801d014e0294a9489209a5b52e48158ff5093610ec81d8f1f04da3efcbfd901b20b235a468c8d2d20b7031c260805f25114166217843b20b23a2c71f8509275d416623b87e31c06414e260931b2da1406e8158ff5111e128c21d8ec91a7e406c70784772f4e48849e18ed710a616849ea503ba9723c0c44783ef1db540aea76902b04da3c7a815c88f1db6521c44794ed297254a45ea8f02a037605c7315017a02e3c0c24d88aca03310a45ea50179fd20a842658670a0271b4c19283290da242b2806c49b003a029c1d380a4930f16c44c3500b911e10e421d8ec908ea3afa804c88f1db53f9e490893907062472079c0f3101208aa57cc43b1e95252678180d515f238fa447cfe71e06126c456888f20123f9c7818439129108c619f8230911f223c7aa5009911e10e421d90090d0a3ca423c8d5ea013007401291fe9ff310e421d90069fcf223c21c843b1ff23f9c803d6b52c6d3f9e447849b08763fd47aa8def1e964994b0b847502ca3f9c74e4ff988723ce4447843b1eaa3d2c25a8ff90c9640aa7fcc88f1eaa3fa632e8934911f04646bd90091e063fd4803803b0b8e126c27484731fd200b400e843d004a00ac21d892512523fe430d93f70f7a1f4c4308f4b00b65af403d82230242098c3d785dd111e07fc72888d901764d3c0c5979e9ff3402421d8ff90876171c00e802b004a00b4494843d1f5a02ec9a7818b2aae3d6c299893b0af6249a804cff501ba401e2e38fe9003a37bc803871d005a0074012802b124a24a42b689389ff33d2c7818f5d097e39448de87db2f993e067c090d09fd3171c7f4801d1ff23c7c6f7900782ca47e27fccff51fd2126c27484730e4237bca8c8e9c9fd33fd427f8fe92b713fd621c8f389fe73e7c2ba4fe9823210ecb9f4fe79e3e1c8601e87209fcb1ae42f44fdd801e3ebe7bf8c349f4f025c2b498429f330c5c829412ba74604aa420c84123453e466de91bd1bd93dee9828fd69edf1694a4f4f57972e3fbc3204ef5ab5215d2777c5a529253b76367855a96eb616c70e4b7396e6276c3ac876b16e92dce5b78b730eaa2da26f5c5b32925338e216921703fd175e2fe85ff0bae1cf43224cdf86421cdc2fd4cc3851a42f264fc4c523993246a42881f09fe177476e8574991b1944131891104ee00047d34c8ba6aa422a2b7d0ef0b5e1c242b74c83886221da636c7890e392e161a88b8498b70f640db842298830d2c166905898770ac4115830b07fd30de1f4864b0562270a60fc26d20f91a2e3459728983b1bdc38f4c199636383a118d6cd046117ce1a0900b0be51b761ec83d7220d17ce35086dc89e3041c1e38832825f13c409785f30a15303e1d19006981b1e34565436b87be0daa1b4c39b06d1302602097e4858f0d2c1638424980706fc88b4bff86960b1c2114bfb86860e842114beb824e51b2448c33b07fe4034c1946cd892642ca291d43d013d0c3e366830f1122148a5edd7f727052f0694880c0977f1b2c10680f297530d0c1d0842497471b4c10e832c9737415cb2b4b978c8208743224b958e6a19948f985410f492d1e3e687c50f6260e441b45d98bb217f421f802e930f12ec4c384da95af197438494a0954f4e544184a7989623efa53bd1bd04ee131c95c45db84c609ccbca80050002092c7bd94d887ab3aec08cc14f0b8e125451b809102323ed42778085176a2e5489c927e82332b5c5538495029e02442e384ef0ac62e2cb9b8119170e612c3cb81cf2152198c7d787890aba1ad482e8175010a3dd48bd8a372f5a5ae41ea870314ee176c34c850f1782059453c4a77892a171c0a784ef010a024456b856317165cdc08c8a372d720f545538b8730961e5c33187890aba13fc85481752f5a17740f781eb29da0edc53b8b471b8a52a45df4a7784b629da553c495029e171c04884ef1716158c3c4905d166215740428f75170e28dc9c092270a1a44e41ea8aa68233010c08c4ad78b8e12542778085029e024451b8ad70d02046c02196b9230e064c2994ad782ea171c24a84ef0c965eb45cd86632e6e2e5c29c8ba317522b5c5da8bd704ba2efc01d8bdb1bd21c447884bdb807602843e287d125f253947134bbf97b610cc5df84bf098238ca5edcf231e4e3c14a7384c3177d2f5e0228772976b010c8c34ad7892a171c5cd8b9709de2ea45d187972e6e5eb45eb951915ae2ed25ebc14f0b8e073c2e38495178305c425784e8977f52f49728edf04e638825d4cba3029e171c5cd849509de2e5c3cb81cf0a725cdc33181752f5a05940b18043230e1dcc53cca7917522ed66de8d8d2fd6379a5d4cbbf175200ec0508bb50f892efe5d4803b286641447434bb59efe10cc828970b1d352ea64648e7b1cca5fac6fb4a7984ba29e25d1c14f0b8e2e6c24a84ef023602145c38091146e2e8a5cbc4951736171c277811b010a) (ReplayFast.packedGroup 6 0x24e42c08939010e18022c0c1eb0b0123be0128f6a8c0324d430689188b3f335c49a4581925e182449a4395a13a509a1c2c275050238621a0c43f087618020fbd0350c85021e0438938826354540b640878762021c2e2849b010e13a424a81310b0208bc1d88749087e10ec81a8931124224241a587970f0a09040fb8937127608441a086db0dd60e1448d41318936021c274802d003a0094015839503ee04c448e81ef03ce31aa098c3b10e920cbc184882d11ce04c22c0c49b010e13a4016801d004a00ac8238928866b0cd4a30942688bb10f421d8401823614ca1c2c8f91ffd07de21f84390d361a7435285e912e904c636d8936810f07dc09883850e460ec4016801d004a00ac04387a1072b24a42a69042810f0e140988921079207dc043890907621d2411787950a8e24dc492956111ca23ec9c7861b0cdd07de1c2843f087640d40428723094a10e400e8025087624c44918ff9011607dc1ca8b850c92246c3118bbf1e6d0e564988723087a009421d89130b3e2c3c493845d0b023d120fbc43b0daa249c22e8cb682630e14375872307621d2421f843b206a0214251802d003a0094015834b0f2e1e6c0988ff9011624c449b89290d3a1b6447288fb01c63ffc489891b08022e1449385970af63372098c3b10f361e5c1a583850dd61d2421f843b206a02141178439005a0074012802b092e021c03a8931126e24a4484834103ee239447788fb0f6a038c7ff891312360f6420089270af604c4aa081a3123e108c1ca890e9fff188c9d04385876240ec82e83b1070a24ec3c18b0d1242068c016801d004a00ac49481a91ffe244a043c4390876021a586c02d003a00940159058810f021c24b4385a0ba24ec1d8877f204624dc490891b161a0e141c1891903ce247282ec22f004a3eb410890191275416649089290356242281dc78512753daebdc829898d724e4497860f123123b624d843b08e613ac81b48d3887210ec81d479f8b965b02117c22f07621e1c3cf880da0563fe23cfc23b045d1e1e33482cb84763fe2117c3b1045e24dc15e8ff90cd231aa15ec01d004a0b2a117c939057a0ec448a82a10dae1a7434287a70f3e17147b58ff900ea08ba342c915054210fc21d86650cd217e47fc893100ea234a15ec3b10d0a0af449b4685803a00943cb8c6b1ff20b2e342808c857b0ec43a4891505421a74ab188e511da23ec406905905960af449a891b041241d4117893b00ea1e1cb608ff8a0b32454016801d087655940fe820504163fbc4984f6b887e10ec104820b12363dac49850478a9e410e2b68924a077125c815c5c52d81406e3888da4a0330f94c225017806e51d2568c43d15a12aae3328aaaa01b124ca3c500ba41235425e4c75b1791402601d844881c71d3c0714ab5869e2ad2803c793305130363588c0c97af12445eb429b87b60a6a638c90718e13fd601991469ed3486c82341038982040a79dc03d2e3137067d1976084ff01ac13f415784ba055a5e4c64b179134b601a95b082ff068c0bf42078d9e081a5dfd4fd1ea5226e1338dc4888724bc491844312490706106891a827304e40e0890e89e30ce421f843b09e22efc1048931206a24521cdc39b06d9213e427889a92ef1b443788085219925ce21f84391a59213e42789730eae25c2427c76f0eba25da1d8c3b10e1201fa1d8c90f087200b400e89390e3a0ec41d9884f040134b635985e899971ac43f84cc18d6a0a8a65ec4a516570f5c5954cab8936007480680a7059610a2654c58f1fd531ae24d96c11883154c2754bf784de24625eac6591e592be612e8dc0954f10fc21c802d003a17a417f81f8952f481c80341bd804a06f24a4c6bb0a2d251621f843b0c6e3da2469c20b045d223e36886f121990c261978308858b1294620834b058a1922342c559011103ee79b82811c6101fe07d843b00fe406c7fa973f00ad0cc60c0927080ff34b46f78f0304c601fc48c40fb95f203ec198802511a50cc607d84951e060cc4781901b003a00941648e512216438c045808d19de33ac5c242c984aa00ec1644331a03603ec21c801d195232acb028684859309cc92d40fb9eaa34b444780fb1b62402c21c8ebf18d60a0c9198e6319962a9c70940fb9eaa223c6968439003a00ac1648dd301f616c49df8da110fa0524877857109fe2ac2164cf5506623fd209cc02d003a0094015892881f736c4ba28de480ff34b46f780fb09fe09447fa94450f92215c9fe84730f96206c24d85710b4213a47fa825100fe51143e488572f823d5207dc0fb1a5a223c0b5890e81f7007401582c901f605247fa8251288a1f3c3e588052012251403f803b0f921efc090947517aa168425185a71292425c21780250272052c7d68bf7152d2f5609084a3085e00940d7980302ea03044a490cf02922fdc09c814b152f4a9454b8d7c929305246bb407f88763fd44a2807f08e6330465e801d27b25cfa15fd5f924f2069c828407f88760afc7a18ff500760944a2287c910ae11242ee942509fe330465e89450f7e0b24016801d0056488474580fb272a04846b4807f04465aa456442bf9fea09444a280ad201210ec26582bf1291251657c8e5120122d8c7fa459f8946167a342d21f1c690b2621c8f390d0a126c164864b128a13ac23980572035251644784291e063c7c5ea90088593405c78189350872))) (q (q (ReplayFast.packedGroup 6 0xb0463890b102721af460e829a827304cc0de802d003a04e44b9820082730b04043807f002a10e4638802d003a1e9481e888e826706f403f80eb121e005421f843b0f121de415e82e5206a0bc40438015094610f4012833306d607342cd8139161e24dc49d8913124a04cc4934333805a0074012802b125224dc49d891f0276512c48e42f1810e00549bf81cd03de0dac016801d004a00ac49489371276247c09d892f0d3e26ea172c2e5002a10fc21c802d003a0bc435e85e903f90bc617295e882670cec09942e5802a243c1d9826e854703dc15142c58792239447d813b0e5506f604382c5124206f449642c5802a1ac40fb422f87661c72075c2c501d607de0fb892c81d708bc4878087002a10fc21c843d00fe03ac1d982e5243642c463882c112410b96199801481d708bc1628015087e10f417882e50dee03ac34c42f180fe08bc00a82f106671e2449b42f184de0af414d82c192320abc49a429b9dbe24641bb891e845f0b1404380150dae08bc03f82f10582223c3d2864b05361c1421f8439087a42c462a8c5918020954af7429b858a08bc03f82f117ee0a6c0718da2853709541308da4845f1b5c0438015109e0a6c447876b0ede08ba178c015121e021c586813926fe24b44908749002a0cec0d48925123a514448988e706d620b448f83752ab50b1600a86b1058a24dc496807f010e1dbc49042c5921e0b14166c0150d7a2472162c0150e2a05cc358893701a61d2434d833485830214b608c5c857b021c490429b810e257c00a884f12e2223c3b6808512dd08be042896283ef021c49080150ee21d7449a8977127506f63b7893682d303546e54087810e243a075c6cf126d021e00a9007125a021c0758fe1002904e60778138810f03ac00a83ab010e54e435d81bd03ee57940b4893a83ef1df43f8416982d224d20dec0150f2232aa0b4c759123a04ec48f89b902d1021e043892482731aec15140eb81d606dc0df81a3002a0eac04389250272242448989352a721aec1518107123a034c199812d0fe623c40b487490eb21c6c378893a82d3005403f94270f1a24da075c01507561e4438e4027887e10ec01385f8810f0ec40438015005a0074012802b0f221df43c9878d126a24ec4948937067e1a8409d98311376246c48f83d701d504ee09d857e810f005421f8439005a0074012802b122a021c14d8341127605a449a8cd7037a1d243c9878d125224dc35086d911ca22d447d81f71fca24ba0fbc3411262005414d893b004a2c44438891b06160b041eb88f50e5a04ec05d41bd802a01fc3a98fe3126d05a600a87910761021e48a8015087e10ec0b48085206a1e448c782c500fe24dc0de8087111d06f649d95130eaa40bc0de892c82d324540138cbd02d20d2c00a84a5087e009421d877d26ea10ac9a7902f03ed05a6252843f08760b3416081f681c7096476f4087802a1af435c802d003a407c1d48200802b021c00e8025002a0224046854f124a24e42b68087002a00740128089011a15544964015876205a400a8087045e00b400e80250056245449c83a31236251449882bd0f2a1dfc3cb8973125224ec490892f055a0cdc48c80e311fe22e4459861b05e20de41c3890e85e3038c47e882d05e2243a071c0e307265552178c56d124a330406980f705e2247215ec90f010e24540b4801512720e8c48d82bd12420ab448c8749126e1a7419f86db11ca23ec1178025068624b43c1893b0dd60f24394861b06da0de41c3c91f06d202ec14c436d925a1e0c49d87490d3a0cfc36d88e511f61bac1e487292aaa0ab448c88f10f6e192c21c842f27124ab445e887b112a3e4ca6885710bba46e427f891d075a3c5c27284431e0d0d0e043891502d2005449c83a312360af449082ad123208bc2d090990f420d0c1cd85a1124224dc48f83c30ada4dec47792d9124a068c586831514090d0e1b9837906da247a15ec749126e24e434e8087122a0cfc36d88e511f60054117802d003a009401587850f3624ec49480e3122604ecaa0891f057a24641e88373070e243c62d834312390f46802856d123a2494a9c890e857b126c00e82bc87471d24016801d004a00ac15389210f0a1e6c3cb893b125224dc1e8833f0d3a1b6c47288fb01c6554c1c9c13b12250af61c98369144d05a600a8087045e10fc21c843b122a24e41d88ff90cc617e4498820b02d23bc47748d4908ee248c272892107621d2457b89370efe156449d8b0d211905a604389151262082c49c83b10e9200543cb8af7126d04ee2bc857b08ba249a00ac13b1ff200541d88087003a00940468089057a180209dd02b076100560b480150746243a00ac01507621e7c09d401582d20d0c117842908460c8c00a85d88277021c0b48ff9003a0094044813b0029167e06a8e1e82d3021c0b4802d003a07fa0b4c3b10b3e243c0438581003a00944068089069a234c11788ed08460f5c0b448ed874e2a9a469c439003a009421d879f152d167e2cf8087154e09442ee822f093610e4a8a8dbd1dd20074012803b01421f2442b900908e60234476459f876217642cf890e8c0315543d3459f845e3b7c21d8fe718060c8465e8f011fde300c1ed859e8bb3021c24d801d004a022446984eb1ff115fe2bf8912804f129400e8027004a00ac21d8b970bb219022c0c915126a0ac44904087810e) (ReplayFast.packedGroup 6 0x540ed402f802a00ba342c87b29a519d6ba9913b158119061f385930599128e2ec84a323aa3aea251c5d90c823a84251865d096a583ca11464184ba132c06a97d52fae19747024601a2762baa2fcc27114e917be883806907ce06722ecc3871b5d160625d86590b5e53fa2bfc23b15d9092632b8248887f5044917415f84e6057a1c3c3ab087e323c1c3443f870e12c4a8a843e870f0e1c762445d8cc2397a1c3cebb07560e1c22e8433097620ec3e9887d1f0657ec138864b047609a4169457b84e2192c9bb445d9d8a3aa422e83868a9f4ccc57544f1a5b64d1cac2424984ee4dda0afc35d030e49643e987f7102a09240af44a5800a4bb222ec65d094611721c3c3871c1d128e23a8eba8937197413084698e22324221fc43f1d51117625a951f242910fe1c38ec51c1e09cc90a87d30fee2054758825306ba10fa053c187014d110e90a8e0e887f5384124c00f04910e968f5815a870f04b41d2920909960e1c84381751a6a10f4698826b21f23edc68d8d332d6a44ca21ec4b52e910e961d284b12a2a0e948df816d074a12c48fe83aa874b0eac885827121ba05d426580d51d6a3a8412b8433074910ee2d78eda88731c041b7442f8b4615ca1ffc8cb2cb50eae0968d3a841b1b4cbab412d9d8a04b425a84331e1636ba096c3ab2b6e04b2079c633041a11e4a7789bf067a03ca096cebb025a0eacb298dae87f31cd47ab43d1a5422f02096cebb1d8a0eac09683d10c9e3b621e8c0370c960a8425a847908660a0c32c8c6518ce318476d83c71c1e02c4a3295730b4220ec76988610206224c9dd43c784d20a3c56e422b894e43aa096c26905423aec01b96f908f212d4049887b10be4eec43f87bf0c66012402d8433006e57349db901729de177419e8109041607f411581d1101e1ed4b57812c87634b6c98587d287573aa41ce8ec4874721f425a9772873b197425a84332686024a1cdcfd52b990e5632c870921c109f632c8d9684f315941b585628163015425d887b10fe1f443df80b30162506c936827d04f2041c88a4393a95e3b121c3d209151634f2170c27526190b7e16f82e10f510dde02f8bd286db061c262927086d71afc8aa4343a15253e49c08bd71ece14ecbf04341806e112a19fc4ff29990cee77380d51c350cde3a88757147d0cd63288a768667017c2609289000649ca178c68d16410b961d4826e85b700541f28528859b00548c697f70e850b2e359851129990b160ce8bc0858312b42479370857b2ddc3d342a380da4e441388a5d08e10a6e243946883ef12b4241846b2f2611a20e0c48928d106f6080854f01f104ee1308f06810f1a740434139896a4f54a1f41338daa3b72075d76d1d75029e2d19810810f0cec36d88f92aa901fe71381671bfd00b602f8c9e804f00ec92d401d9e2e11d478840158762007400a84a5087e10f43a4878f0ef60af401385eb0c82029c19d80eb05c61af403f89351276335c1e4802d07f2339c34c86e90dee1ca448f88ff06ee23a448c9833027500b642588e9057a00b4053407f81d60af400a801d0f1e021c03f40eb803a00543bd893b014e009c2f582bd003a00543bd878f0e920f2407582c1059a1bbc49a891d19ae0e52075c0a70e9203ac48e981d057a0f24053833b004e17ac00e80150ef61e3c3a4893519ae247c394942725ba19d44728381116a24642f7839d038103ae15e83c9014e1d2448e833b06ea4b72053c01d002a1e2c49b407f8b02079c160402d86761d2436f4027803a00543bd878f004e24c2015c6cf26c1009606a8abc803b005400e849b01d6029c05283b3010e128c016843d004a00ac21d8921125204cc03f8c6d045e24dc3a487790d8e04e448e833305b6509c37b836b073a23947e489130b36246c7e78925255213c449389090a86233a09cc0eb026601fc00a849b003a0294053822f0ef224ec0438921076631b449b8749005a00ac01289290d7a4dfc151871f1212249437482c52ac101fe016802b003a009449480871242126c05380a5002a5b0449a877100fe486c09c891d26fe079c0448ff88273021c4908935002a007424d80a7014a0ecc0fb81390d6206f20fbc015003a126c05380a507660b341ba865d1e2d06f60438921002a10fc21c843d18e23b7c34c83750dee247a099c49b115a03ae00a80eb037a1ac40fb807f0f125b041658132827707d44974133887a00540de86b103ee01fc367843f05421e24b608a9b21621ddc49d8087124224d434c86e907921bdc48f8133123a0d24016802b003a0094494813b0e56240c3db88ff1016245416b83371eda0ffc1158913161a081435441bd805a00ac00e80251252021c49082a1002a10fc21c89370ede01fc09c891d05c61af444787a50bd224bc3c3869f0d0904e60438921126e0cec3b78015284e23c43db8f6d10a2244c48f836b121d04ce1ba88511e2e211c327954c81d7021c49081332d82243c00a8139076603ac76f8fe91e2d03ae4878139037a04cc07581a305360b3400a83b3123e1bdc1b58c1d0b06244c358892f078e224449b42cd802a247c49a839d0556246a14dc375059a04cc00a890f02720ecc38f86f1126a06f400a890f02720dd407581a3005a0074012802b125224ec09d891d2a824dfc0f388ff1206242448a880b0f6e0ce461d4139810e06f403f81332436005421f8439087a)) (q (ReplayFast.packedGroup 6 0x12428f439b804a0e6c24dc09908b6126c16983768937026422d872b096222b4376802508e611e46a8849b1a91147e8168e308737132c22d96b4848b168ca8194d284671ed44d44025804a56dc11940f3a0163432012c09908b60ddc11980250fda09a425a843301e608ec9048245297a3882122c4b5086620ec3e9887d1f063e3426c40f3886612d407987ed0a3e0e6c13484b50866016c122439ba97a3532122c035018e0e6c0b28245132d0e6e265883b0f7a21f403e84d90446192c9a5839a848b091490591348a3f52f47384233804a026422d8377046612d42198ee90dda1802169cfb7092661240f5881e857716c40964233896a10cc26b40258132116c0128376814f507c1e34025896a10cc33081a301e612d42199651004a1e2c54d857b04d2029c1198c730c96196415d4233846637fc62593291d350aee9a582d31c060a3c74f40a7896a00dc21980a705a2147ca56844910760aea2bdc4332ca21e2c73640258866012407984b50996009413494e323ee18cc2bd8831297a37d22bdc23b00be481c011915103f21b0460782d90af60b3a319d4bd1a3d009607984cb01aa18cc6f9865d2bf61fb443e8df521de1c4401285748c6710cc25a85f30fda1806a5e8ede8be7017c25a91cc85771f4c430887d057657ea21fc05f087d153e39091650842105478f41c58e423b7a079c09908b6011c079847306ee05840e281411812028a0e2c4730996116c7af96b481e7153c079809908b607141bb454f81e6026422d837728c612d42198ee909af1974b4141c5a8c6011c25a843329c652f478340f3838a132c07988310132116c1bb84d72f9e387226bc4b50cba1fb42a78e26838b132c079883100ea026422d837702c2585c0a08a89093e5f3c60481c50b4245740e7817507b24be43ea87d110c621ec9f395fb0bd6192cb518643052a40bc032917c838b132c0699811038a05d433796a322ba262c2a38553020e288c2f98a38838b058425a84cb09ae604443d81752496457454081c481e7026422d80f306ed042668e931881e75f3c0d184cb01aa03cc68a8e1d0cba4bd408440f382c2132c220845b092e18cc079866f2d462b6a079c0370c361fc463e8c7901e6192cb2a80b12ae6180477e47f18c36068c3c5c65d021118ce58d8d48873752f45704109896a136443d885f277618cc43f87bf10fa215401b944729de0424113839a8c033bfc0814461a0c247848eb856e81e700dc02d8479096a13649bb95cd276e03cc43d97f1302110ee21d888286ef04b430084610e561e2c3f8920906ee36323f9c66526d91fc62d884b51b7a1fc42ee94b08fe336f425a85b120f213fc57e478b8e5604b430084610996255c3c58be1235d1e2e6e793bf10f61f446de878b242a36323c5c4cb01a91cae3008461096a10cc0968d0326862c5a230c12d06ee12d4219812d0f16118490491f72b6e38c4ba294bd00fd1186adb82a10b62186c25a84cb2d6a125c99f887d10f621fc42a885f0f7e1184718872b1a29118613488ad2326421c147849f00a627b44ec8a1908c2090c2f589ff0c8619243328ca88f1704b42d884b50fe212c45fe847308f2207c2ee880b0f1652c43f98ede901752c46a447f384da4cba3f8c2830fe211cc23a87f3194a1ba471847f389965ad23f8cbfd02591f7ebf9920c8f6b15a430284aa8f371f7c93c46018c021e6a3d4c22322a11e6e0968377096a10ccb3b8e4e8c0312d4219812d0c0259dc6f64601825a132c30084b10f361ea406a880a8f5312d421984cb295e48246ae9343277d1e6e30084b1025a132c2d88b1710fa21ec43f885510be1efc40580d50f361ea2300c12d0fe618043da84b5086659dc6bc4601915a5a8c25a86010fe1202e25a84332cee3cda3f9c8ad2d4612d421980932daa21f487785b11b8e1fc4b3b8e9a8fe33efc25a84332cee3c723dac13124c91ea6150872a8f3f11cc987479ba95e03521f9c71b1e060fcc76f47978cb21c24a9a95168f271774535478b84b61e2a3c8c5b1307d180630095168f1b0a34958478b8e22012c258948508aa13fc2ee911125451e1e147820c8f0b1c743868a2e8efb13fc58e477ba842425a3bcc27525d91cae23a805b006e5ff4ad6807d1fa61122394c723050d1c6e1f788c48de7367c76f46ef85522cea374c03f2a5510ee41396dc825b04b476243ab89261cd487582870ad2159c94541ef892601140f74387afb6027a096c387025a0eac3778daf047612d437986e92a461f4c43e8f8325f209c40ba843b04563b4c2d19581112a371c758826716a108ae11590bc88773b6c32c843a8dd3192c33286e9271621f48308fd08de70eac1c3812d0dde36bc4808ed88ddf482470746eba17a3b4a374c64b0cca10ee25a843b09b5110e32c84428bb310cc41b44438b5e57b2096cea90bb204b422141ef8a26052483c809123ba07bc07f444384aa110c04f44a382ea09c48da44438f8a1f44221412d9d52176425184b5025a095469d86e91cbe46a43e28f7f16da441c1388b468dd3197412a851320f2177436fc09f0db71f3483f9690802b00547d346d7802a2f6a363c01523dd1aa600a8ac68a530054294411d802a0472350c0152b1d079600a81e48d3f0054b24463d802a18f234ec0151e351a6e00a86f28c63005431841f1802a07c2255c0150955038600a80e083b7) (ReplayFast.packedGroup 6 0x2f261b883bb2d0a05aa447c88f2831094e1298edf04aa370a129c25304b236da27ac6d10df61a6427c84f50ac1287650e8a1e977b0bdc1db4bbb8b9a280450c4bb3823a14ca5d8cdd915ef015c7924a3f96560f32508c067091a3f6a500caf715be16942d98eca8ee3019c57e848d15fe567a0a6c23d05ee10440a683568e972edc3a58bb8811f0c4c18a804300ce427c2508afd091a023a3afca010ebe1d9c3b68a3e8ebf28443af8a128ecb1d943b84baf806e00f401d8cf2974b2bfc520cb37154d050e8b781432e861dbc5204b7f9362269c3b4899e92bf01b44af94ba96ef00cca494b478b4a3caa59dc8d90dce07ea587cb0f1ea9187e30f89b0966b16942d78ef6845316c41144b21933640044d74b17941628ac3ad8a308eb31dac3ac8a40954f49f4553408fa562019c57e8043011e11ac0ef811d2d712a165428f1680330064b4e474b8e962eea570c99f135e1d5c4d94acf95c22b3c3b6875b14810e06157838113f12b3e51c875714792b1619b83831e3d280651d8a390ec6283a1bcca0114160de45174375959e2b141ba8ab8954329dc78b4a7b89f600ba3b8c76b0ee22ec2539c3e32d1529be5378acf14f60a9c5564a6f94de0aac1548a7294df29bc1588aa096232dfc5888bbd0eda2e9a588c7670eca1d7c5d24b0f9e7211ec6bd4337aba20cdcbb88a10830727340c189ca94430f9c1664a1d943a1d2c51040f181e226c2586c51501f92c0e59a96b7177a1d445d24afd8daa586257bd61b1ea92bb60a195d087370e6c7814ae1941e28443a98a1495bf16c48a549f3abc64e142ca8b96879b2e5c14a864487074d141e68379070627ca56dc14314792b1e6de8ac19dd2248470e43e387ce0f8c3224abd8d763f7a553d29308d52a5e2e48f6895171cd42e187a494ef29dc6a84a899bde35ecb298f3886fb5ebc1be8baf17921d7c5d94a7788f63c1a535d7c51bf122069698881187d29767dc853708e1289eb5a93c31aa9288e2d89620940b049c4ffc055250127b67a297c51d0d26fe2848e6c9377356c3908d289373064c39e859c93531214a3449778b625b9a4bac3e726e925ce0b195c092e3515470e496f828a4f2a493c4bb124d258e02a836c92bf18dc7d642f982c60be24abc055066125160c385a3269124ee58180ba927311ccab94937ac6a55ca49ac4b70b465692498c8732c6924be246846a925b0024938492980ce5fb2493c09b26d21f142399578924b0604bd049239c863d3c0c396868a6306342984921a0663bf248fc5a3227e534a48ec4b7097638e209ac04d05fa058c09a941688130a3420482d4923716949e14919829e4f2a48ad46f1b9507160e28df2922714246fd43a58982017c1d2450f8a1e15920afc25302bd243e2cc8ffd0b2d242691694a28e5719ccb9c872b0f89240e0c9912491f3059478b48f187ee16cc0d848ef804a3be21d2c179074923b604f87cd0f96209c40283f7056e48a40d8467d8d1e19f428b48e9818643d2473c5c520e11bf625781308d433c5c1f986fd1d4903a60ec804d012e09fcae581ff0d42039407481088bb305d4138822a804b009412e809f0f8a12d42ec4893828a224a071c25501c5235e2e1823291a709942d8880a919f3f1cba7480d901a3cc2462cee91167035470e484f85fa058ca0c4793a48e027a39dc263013e1f2c40d87cd20fe1e4c9e7451f8cba098c291449b88e611d428f43a38a1a114a1cec2551f390ddebdc8fac804b116c01281a306ed04e639d88d6812716ec015855f0dca4a82012c139004a0e741d18092873b0e74459813908f2213a1cec8b3073a126c22d812d004a23149958de691675de409c4093812617ce32c8dee82730e7422d812d004a233c09c4581a4061cec561413991a6017c459839d05422a6c24d845b025a12d44278581008608ec0a780890be6239c2de88e90cb24ddc09c8271094e50c4afd915310f6457c2c980b291d300946f748e7804a379a2f9c45b025a0e7411d98490be5160645988d3109e009421985811a0d213e1ce82a11536126c22d812d004a199421085c92436213c6f348d391660e7424d845b025a00944698025073a48246c648d399e24cac68048b3804a116c096839d1166233e23996f11a0522ce21984b518e9213e2de8665109d17ce0128dce873b00946de85f3073922462de873b21710e764488025073a36f2449c5132ae9224624d845b025a009426588911b1a03546028c07026e33ea448c025112236323c9c7932e2d224622d812d004a58fc68144f189fe157224dc0251bda116c09680251122224c6c692f509365c542784893886648244494891916617cc44848b3804a132c46280d51166373a462c0251b1922ce219963f1127126c23c9650912300946de488f80325172428c14f244d213e210873502061e9425386050c061b84b7191f2901f0a8454d975e901b08ac79c480b8e224c9a3f8c173134d1f562d786591701118e23186428f17582c798472b8fa23222342d3ed2be118ce95686848c031f1c40a8ade8b6b16c4af6457b8cb216d22b7c6590b522e02251c7c521150e2685a911e8167017c3e8885f0166128c97c433f8b5e501c43e83890ade177419f449b804a340a1cdc5a91dcd0096012839b093647dc13480490132116c239801b29c60dda24dc09908b60ddc1cd849b004a11cc23a8ee90be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8240cc6ed1e2e23e440c886b960235b2399cd6d1bc2456c3e287331ada051c6f0915b0f96206c3e6907f04c621ac78b87110aea185c27f85dd090a41ea435c5c9090a333466484191ed21fa45804469890221ac23486ed21e63c5c47c960c9683327c006952488d31204234886a9603606472144698dda3c5c47c848508d127fe61d869922521cbc34d8a3f0f4509e6b1688df04f125768588f6887ff130cc1e83fe90d7021c240823d10d63d52491d09b049921ae6b68de110d63cfc8ad87cb10361f143e887cd11a241fc1318ccd199212142e48d9f1e2e106449182712482390ca5d85eb2fbe3d4c3f48f68924737844499391124521ae14e915a8fd351a4a62852721611cceac08f3e847b1204043823d0e660b4c6f04733828e333409b86e98f3e390a36fcb41054e2d5a11ec48105a6124c02286df0a261ba4033823d0bca56bc250846b09f6572a11ec257008a12043748a1100ce124c043963f0dbe143428887e92b5e427c85793eb042a019c235852f047a1ccc43547e98926144c0f5895d19cd1ba624080872c7e378479f8e43097a176a2e9c05f0ba51b7e2408045230e41e42ee86e9010d174e64f8d888903120436f84b1012a021c3f4848523ce207ca4285111eaa33246668ecd1ada3a3c13c812713fe390a13cc06d28d252ec9f585350a76174c58082788fd31b7c0438f3f097a10cc76688772cfa1ff478b8c1f02ce5032374cf3f086612f498044818dbe021c24081471d9a33346648493296a3a7c37484ff0fd13a7e2589577090e3d7cad7809519cd39c6249881f1f6e07ac89644818dbe52d403a84410926207c7db8251090215440f580909beb060487347e99e7e36cc72146df810e37d436f8de104c63b346b6803322b61f343e287b10fa2435c721806d1f5a09c4125800f29191b7e6f08df5090e019c04386df028e3b34235851925e2390c664808e8dbf1b7c27f82631bea144c7388ed11cb646a49f987cb0b42206c2ba93cf0e0a3c5c8fa89df135a15443f44e718dbe13fc1318a85010d1b7e6fa8487008a115c2ee82630dbd37d60438de11e7e10cc13184bd0f2536ce02f92ba950b169c9be43b5876a2a1247cc25104c223e483e4da585620e3a399c5c9166e1a643998aa69b2f28045154d1d801a470267dc79f1bf528ce61f85da90d73794723879f898a176a399d0a30e65120650d89df14721204435879e8e671ccc3d2479fa7564e4c51981f513f1021e77e80871a3a33ec7a740879a3a3d3c0438d970dda3c64130865d004a3d146b98da51c9212ec02a8b1b0f3e0fc26d2c6ed1e3220669c888f304e205d440c4d9fae2e4f3c2ee96629b2f3d3c68e8025010e3d6c7a28de71ae6456c3e6907f147a12142e48de70cba01b457596911fa23c642ee8705083241ec9f587a69a3b3d3c0438d1d004a611c7a24d1d9e9e00940438f45008612348168a3d1bcd1cee32e873a99f73cc46b980d508f62c6c7244087810e3d3c79880d51981339e033846b19bb019c29d84fb03e25f82043c08709623d3c32e80251da63d1466e8d73090a479ca428a731d2a049c515854b131533769e98cc19c9229ccc1f40879bce3d3c0438cc099af104c2038ba499833cc406a803b07a7188472440879e9e0f4c7a78de7010e28f6724820b8976176a043cf4f04161974012828304c602f47ad8f451ae61214036939111e6456c7dc94692cd609c43e6863f2bc641fc4138a3d0dca3f4415b80871471082e7a7820b07a719747ac8ed307a6379a539c5b11da5082e7a780450416019c249865d05062bfc2358b370a4e47d4ab8938d0a8a14ec515957720f2280424f91a50e5e2cac3d2408f80ce124c235852f0a4e2cdc04785110a7644a4bf08a732d71023e2498b3715fe55dc83c849f011e29cc5534c8d84ee5132580c69b0a6a1e7437c84f509551fa61d387a687a712e4acd420b8cba00946eb82bb04c60e1a02ec2630ca209dc2638b01191a3e6c5cc8f7325de549c314820b299201741e987e8997b1f2c40d91049977088cb544caba5de32a63ed8a8c88b31c7c7e485e708b131d61f7826115d6231c41490d298e7098cb7782732dae37a2638c27504aa180487b4c6dabf24a9cb4c4c6ba76a1f2c40296b28e7f58b465d4653b05e1cfc37d84aa85c310c432a84c305c117e62fc93908c5b194c2d487250c5931763a29557031e5dda62dd2091dd130de23d906895b735d474b847b0e4125166c689451bcd2676bba8ada91df23bc778437b933626741bd8996983b14f46d949c39386316c61b8c1c98b7283c15389f09807379472382c91e5d2fae0128f4a957b16ecb7445258a4a300a48ec91d0eb228e43aa8a3c923b28c4516875314551a8e9918fca82531a8c09448918da22af2361c56911210dae36a836a810f1d5c043469f863a1b0a09bc69f026d190625a891c8597124c1654631812a12bc31886630c72190488340838066020a15fc03d057d2ac60268ab09347095c4d1412982522faa5cac5bb1729006e021801a91170cbc4454c5984ae5faa62ac4310cc1312e25c9676917f1d2445f45d78642175a361c3270d8530ee1948c3a987f247479e84c51c6d30ee19282950419307615489ea83431b1c0d04c0f8b7a04f40c681cc981311cc3cc4c0587ca441a1e0c2550781300e0c891b697fb04b47604bf7ab964aaa5edc5a31e89) (q (ReplayFast.packedGroup 6 0x70a254c087016612a4012838504c6009432e92e71e0a43cc00e8522895302cc25480870d7f4b9c5ab44a98cba38921c2d2e71b85070e9738f10825711aca7d8a7a81673d5405982d30166042c0598087308e3c5c92b8f2d1e7e10c472184c1297904560a785c3007e025451a8fc102c24324051c115014502ce059808702561afc6dc412b810e495c97384a901660a642de814f0af2068c03a812b06e610641c28d891bc6194413b81c2870b0a6448a83850ca2070e5c78b8914aa16dc19c88af274a1edc186412b8166021c92b829904de04ac0e18de2825704ac78b49159e82487c72246bf9df609749738eed0866495c70c943515190dee2198ce68257097c7a9809f0f9a41fcbc740b3810e16f43bd92e724ae04ac254873506f6106454591a10dc21c1435f879d079a0fe41f189b9050e15048c88915211625b43e28eed1c32130405949159b12375448a810292db422c3e5881b0aea1424790921f1c591e762538abd22511afe6568a5b1856487c605437b8256034c0b8837a89533c0c7a18de5243e391a1bdc26f1e2e04ac043837b1bca1c74530437b84de3c5c2de877b24ae1cd44b686050c060dec24f80450926114c9018fc9181609645a6437b8b7a495c39a896d094e2af430284a90d4609bc78b80d30ef612cc119841f0d7e44a4370879d16320dea4b6c3cd147e0f8c813418d831a16f43bd89f321461b9454546bf9e2e034c3418c9b0a2e1c7cc28412b810e4b9c92b812b1b3239a4741921f1bf504ae043829502563be214ac0410b7a4b9c0a7849323fa144c8068457093e1afc16583f9203904ae04380cd0b7a1dec973814f24ae25b439a812b0832058c81384030602064c89483cc8257021c92b92e712da12cc02085bd029e15e40d180751e2e09bc14a825b02550a562de877b029e495c4b897b7052a0c7418a8211238525c61c4911f036e12a4119496d98063d0a095ca8f148e04ac2db46bf80820d241a98f7a86030c045864481804a375a183c4bb19b5076e13b84c704aa180447087d303b509e68998d9c84530094792408f987a027a043c087011e1afc0168f031f9e009477884b10901021e0168e1d0d7e023c043802d04f20c1c7ea8485290a13fc754822912d90c1e35f8279011e00b40438ea51c320c1c7768e190b4e1214a4284ff12db15c4abc8894860f10cc18349578a322462498c03f25d1054e033848d0116054c48c8b79174a4e34293840712b91afe043802d04f21afc77c8ea90b4624c477488c503024d246a449319232146477488c5086212dc497c181262d2466033892e8d7f3fe435f48efa9665f9c44a46bf84f200b40438ea51dca3bb421880d51c320c1e0c084bd26364be213cc08f005a3c0c0438279060d11a6ab9887d21de10ba13cc04b11de1214a4280950962207c28882791df2168c2e48a9b0d7e11a478048678fa225c2183c087005a0c1c7748ef910ce10c4a40486788f63522183c02d011e3be4c238fd48217059448c408f805a36f418380871f9e00b40478fd50452042c2428ea910ce23cca3481750a3212dc4f388a325323522085c4b70216219c06a89311a81219e25b8d4912ae3872085c4b71d42314c6288d2f01aa00ec23d8c3702163812047c087005a3f3c183808e88d3193c4b6408f9536219c7ea8a9f045211a47e5808f2d453f2e25b8a1929aa395254fc0d51dd128662d584b71dba57b2433cfd51252219c8fa8229024239b475489251c39219e7ea892904523f8223fcedd27c5042e08595dc860f00b46de802d1ffa021c7e78fcb1ffe12142208f03083217240d183731536168c22d8f031456282c50c83071096219c23f80332d462a7c7b44fff805a3c0c2e48fcb0832021c7e78fdf0b463f867f08ee89ffb3f3c7fcc02d1fa93fa60128db69fcf18342b94fe1b05639b27efc14502c6073a7edd543018656ea7e5c02d1f96021a7eac0251de111be369846e9f973f2c77c4fd388f645127e7c02d1df12b1e2208ac69f973b7c6de825d1f8f168c4054f8584ba13147c2496d92da59627d3c82711a21f4402e4f9dac5a32627c6c5db1c553dceb5c87709edb04847b5c5ab124929ae535812c9eaf035468a4f0b804a38ea654c87b0fa2515261dc03b0c4101ce18f831d00e61a72206c3f1117a002cb6342a985d634b20edc0011f3504560a785c92472071c0e7840d2272470c0ed81152d71009e1548026805b021c61d802c847b1c7451d402d847a00b4796486b8aca3c2c2b146e9886232a48de402d810e00b406a886a805b08f4796802d01aa1ba404398471eae390a7b3c4311ecd3d5e2628ecd03023d5a7b3cca9306d00b60168f3e9eaf472cbc44f1b8fa602d2016c0d5010e00b47214f0b89e62eca673cca91ee51ba6673823d010e3cb406a86e91bc127fe26289568d7f1214a42881f0d7e143404a84b10bca27fa4abc03312ad3bfe0b589ac92c700cc4b14931a32a4d5c49887c49dbb001c3424ec1b07e38ea6cfc88329a508f611e8ce7810e30ee32e89330d09307eb8b8abb25452d5e0128dd8960360fc6c64aa78e0a3da247cd60f280d2066a3495091fe11cce0b190aa8903025c242805108aa114c2f3827888d3121ca5d80671fae023c2898f6720f10f8624285c923ce144c0a28aff093e15948bc86e5154d08f60438481047a11a47aa873310323cfc25e84330dda) (ReplayFast.packedGroup 6 0xeac0c9980d0299148e2918263097a10cc90f8dfb248e46a20a6d40f0dca0532385d21f1c810a5614a84d5ac7e0072169c71102810a5600e922309aa017400e864b0e160b4c76f8025052a36da385c01d09263b7c02e864b0e221c2c7db825119211c2e76f801d00ba192c6dc829584ba0a52291c1ef0039097e12f809f0f9a1f2c83f881b0a451a2e831978e8cbf1f6c40b4523ae2e5d949e744d5803a01148c3852309aa00741698b568a470074169805d0cde192c87984d5003a124c0a786710b9228dc0428d891baa017c32f8d990a460eac0ba97a48cbf144c83c85dd07e1135600e805d0ce2021404c8493029e172451b885103de019403190a326b90a5604f87cb10361f3483f93cf052a371a05bc4bb016e4d1c26a451f82ea4cea00ec01d1df200945da8ef0860f12e470f4137896e0c1a085c2751c9d028e13194a8803b028c28f801d00c20174042864b11b61fb45f490f30276042c92a866e8217583464240a39062007628f9847003a08a409b401d8a3e028c02e81370ce2192c08590f30cbe00f428493b7086252f400e465f804a3a1a051cfc1093e017433790130145147e28f88db026e08a406a851e8ba712eca698b5d10f5147e09b85d30a3e36140128dc925ce0a246e6451f826e174c012805d0c96147c715865f1bee422c3e392e710fa534c717465f804a462c715451f8ba604dc5da84bb0a3d174e2e98137176a2d5a303c263067e02722e9c137004a174c5da8e3a8ba730ec09b44a98b46392209bc1371e59028e02e8671007e02540428161014504de02e81370c961fb4c2390f30fda3c5c388843102810cfe3e68fa70f8904de09b80d51e5904de5da8de1026e3cfa08ac81b279d017608a82d300b904de90f8e4280bb04dc08a804500ba58fc19f9187004a19646db8e170b5e12eca6a81ef1ccd0cfe77c813780ba1c2408a9849026e017432d874914763f8c02291870cb628ec12b84932c7e053c25485bd0c820cfa09bc05d022a01143a4814f2c7e124c8c381ef3092174c7f18257095216f409b45d380ba196cba5413784ae04dc291cd891baa174c6ef4137826e33ec74644a98e92159428887170de22dcc807899c8737061c82893c9085d05a625d84b71b1504de24d91a909fe1f34a66907f0bba478208ac16900ba045409b87490fda1c7402e86590fda5d1c76f420b8fda082a08ac13700ba1fb408a8168847b1c24b77420b8e9222fc11e41158e921c7408a4137826e082c0b4805d0cb21d241cd8c5b1c290e6e6da84bb004a3b8c9738ee70736136c43e887b0f8e1f440cf809d000248ba105c1371b7a05a4462803b00ba009432c8ef125ce3bf42d4825d170104de09b84a91b9d04de0b4802504c612a402e865f041604dc973848d236238bc25b85a92b2e136a09bc749193238ac92b81371e463174af08f268417082c0b4451f804a3e32254c4a9106205a402e851f25ce379c2d48b008a3f12a4418816928de009458d8d86895305a4418805d00762d8421e92e7147910f6012820b1c750e162d49406842700ec56b41699df205a43f6821282d30e140b48263095201048c3843c8953017425480d524ae2d1c73c87091f4112a67168dfb1226126e3848ff3235110f6131805d0cb610f406a92571e423cac38495812eb510f6716803b2d9105a60b48d88880b196c3848140870b378402e865b0e1231ca109c05d0e92196c78b870b0479050641b88bd2ddd02ce4a486bb1021017602e82d30165045632e97bf147502ce08a805d0166611c5f54115810e495c059805d007e611c08a81410426042c1c28e2b087a38821c2c0251bf21c8471142499bfe1c848b284191c4d084e24d8e3a8283021c02e81150166611c0a09039004a3b8c733818d8e42459420c8ede828302cc043805d029e611c2e1803f24ae19740a0818d038609dc12489f100a65edc47a9206838700947a4418d816600940a7805d308e021c92b8473070a024413b89f12f6e23d20a0c0251636053cc23847327ea024410980630282181c64a41418b861dec86d90a303265ccc545405d838602cc043805d004a495c9738d870976495c9738d8704ae09cc8e6800b1a390176059805d0282021c012865d24ae01d40a792e70416309c71f8df90e76422c711818d0f8a106471e8f7f2812414449f87ef12c10a5627f856d222641e20c6d08b0b7a053c2498a3704c6495c39a8405083246843828715197a1e7424e8287172e54b40c691f280bb02cc043925725ce0174012829480bb021c97380b30282495c01284a90832376401282630a3e027c3e687c50f8e209c468887d1c761f44012865d2852148c6498c9700ba3c9a291c431281253f228fc2630cba4684236c70508d912a60128dd90cba098c202c171223505060a081c3810e02cc01292e71de105060e188930281100e208840506590f36aa18003125905060598141010e009492b92e7052b37741058e3e8283070c1e680870282170c0b184190392064c059802508064b9c1808dc9052a10c4a3796511bb50f3604392e70386021c0a085c302c610640e4819301660094201925706020a5471d84bb04c619740128955013e147c3e29409070b2efc79342958b86106490d92570e6a1e741e641c381660094254808703860e1401282610e22495c97382951b0e1a2c6ed41c38166009404384a90e76))) (q (ReplayFast.packedGroup 6 0x143424285bd216e473c038921708aa49c424e97088a1b0db47ac4243848608ac019802500aa12ec54d88110a1a17342e48f450b464f8c49592468b9b0094406450d897612142e68665084217247b48705090a014412e93e311c21f34138907f0c2e177483d84550a1a127c32286430bea22422e6c36d0b9a3d6a408c033004a12ec54d839b196e203412e88e10cca10845558735151609c432286b10f3920362e68f4a87370e542428b36848708acadb8243004a203432586591bb237bc21085c9153612147b48de70e0a20446e2889307363672408c5a300a212ec12d892b10724d4c83f84ff2806185a406cde71952534a121c055045656dc54d80251022203432c8242902316f4332842124360e546ec4243804a12ec40685af09b621f4121906115d63712121c89304863672406cddd18360e52121c4bb0b5e1c2426d887d10f641843fb87d10c2a510c12191348b03091c11595b70b02393a405c26510151fbe133970e8b0300946c685811c751f562d787ad8e12524a2c0c0331536121459b83951c9212dc2d189e9088657b432587051ca2108454b4395890a2bfc2de852b239e26e42fa813d0b023392115c3950456419c76c46eb8a5616ec2ad422b872a08ac833812c845756dc1ca822b09a2419c01980550976173472f8edb23ce097424f88e104e20db437545cd84ba1f52115c03500aa12ec268908b0b9a49c422187c502ea1f4482482711db608ac0c38ed289a3419c6d74395ab6e36348ca87cb10361f343d887c5006609741ca87ad02de243471384d129791eb67bf87ad2b6e099c4cb816b05fa274c7288e0f082e455c2d885711fda275a291c5231b8d1eb6adb80d3006a05ac3d68d8f1c2216c4be29493134e392c38485bb1ca51eb6adb80d3006a1eb40b580251b0e0aec5359493134e38e438485bb1c7d1eb6069816b121a363484584850f8a268412e83951ca220dc33284cf1dfd18ce24290b7103e17e68e78071242d0d9e2429485103e12c404a91cf0f6a5e5a123cd5b06ce091c54d86330c9e17e43f684b909965dbcbaf8f190b461eb40368f0515e610cca7f47ad8972132c05d8175233221ec55091488bf31fb432784b9099617e402a873b05021f4c9bb906115d62a82319c3670972091c31987ad0fde5dbc75647ef825a23cc0ba90f91cae41443fd88d105461ede036852f0a5624ea3d6c4cb295e16c425c864f1896530cb39892b10fa05d40bd90ef11e645ac79185bb1e511e2e79295f31e611cee02a828128851c2e25c95171d750d9e1b38d5a8a470d74c074367848e148c1b386339c62419c75d43678a460d9c3f684bb2ede3c1a1b3c7ed115a38842fc835d04b60d9cc078dc68bf35dbc71045d984b612ecb0641fdaa024e44bac96e5085a3ea40fe4523804a3c94a808f3689ab17247ef4247848e373c6ad852309a913463888dc709a237a2291c523004a00cc2ec95011e49176679385f91e11135631985d909aa356a291c0330a463c1a2ecc5d91a9a343c25d8af92c1917668ca87c50fa21f3483f80331e6e38c475d8f0709760154643825d24e209c41ca8fc70e223f440ba8a891e62192c1c445238c9e532a123c2470bb2148a26ac4d52329148e6ad85230c67419c71845d99b9e2a6c12385230c66356c25c935709965ad403685d88c67148c2d8802505fa01343198d551aba01b414780c102ea097404f87c50f963dfc402881b035e048437bc57122020562319c523004a3e7479b8f25051e3d8c7f884cb096646543e5881b012e16c40d182672c1615cc7988705032e4a843da840f1791148e6e785231d76356c133841525f60d6471884bb232a466c3e245239d76099cb1c841525f61bdc11483dd2721091e6e78523048e39f425c864f2e491766af9878a848f009412385d91cee39fc6fb8d210976553c019892702ea39ec221852b26763a022eccd5b1c6217362d88127226e0fa484587c710fa1f243df87c50fa200e402a84bb190e01e4a8b827123d1091e0d185b104ce05ac73e908b0f8a1f243e58f7f0fc2206c2e6828f218a05d401c80c100a609740639135128e2a0c12387ac8b9b00e46ae8127018e15cc89b80d90e0a5442291cdcf04ce2a6c2e684b90c66176429146339cae05ac12e91a9128e491a2ecc02504ce176473b825d0c9e523c48b86331cf5176601285d91e49173601282670b9a1c2c73b95011cfd1c2e385812d1d7a01b4147929721891c2e0128f9d266a009479385d9ad1e23ca2e6ce7d21161f1401c8f370b9a343c25d825d08864664a1d88e10bb2357a2e6d08b0f8a3dfc01285cd097612dc7158e2f04ba4144295839502ea4cec71a45cd9c62422c3e28f7f0fa200e402a8c8724e209c40ba924d08862032291c5230b9a24046fb45cda11613563e287d109a9148e4808d0e89ab484c71843ab8e0212aa14ac0c7007a21048d191df034e3f320a6c6710b9a365a02ec3ab003a0a54973814d00ba10f63768b5687572ed402e801d052a1bb40a68fe9003a58fc0a6805d052a1bb40128dd70512361a0a6cbb507562ed400e963f02990eae778802500b9053621e805d803a0a543768de1003a58fc02e83ab176a3bb202ec05d0cde0a5402e8671003a02140a683ab176a28cc71b43ab803a0a543768de11df2017433784d5052a0174338801d010a148c385814d8b8601140a78493146e) (q (ReplayFast.packedGroup 6 0x5f3c70785b121f20be471340b1814a12ec25a847b086205f4168845d006e11ec9f7956d188a312405842d1814a12ec01b84b508f609a43f682d1244209f6bb78e7482fb00dc23d84312f9e09a45f084bb18c23194058976f107609f426c8eb11db6192c20b817c902312ec01b847b10ae215443f974d1fa5203678c87211bf91f6670784d1a7de37fa25ac0a52ca602943ec8a9b101a1342222c4b508892036406847b086252046f3480d804a3764995828f2c5a5a6c7f896e50bee0f442958175006e11ec6d782790b62052c9e284ff012637bc13e913d22d5134640684d11b1920360528945004a1f64052847b08822a6c5d885bd0a56254c4dc880d09763632406c47b0862363460a813d297a20ecc208c550fa610546ce917302c65bca14fd7b7053d05f602a87bd0fa6506c0be94428fb30294b0f96531bd91f5621896508e1b33f44808d108dff0a04327958526ee5da443d43898976321c1c49172854751a4239975d0545176612e8de88a471cc43d1446fae4e4342060c6d508dd029606080a51a910f860288b59234a14dc22a40a5818202947ea42f984b6148a0dcc49d0155029605280c11dd1029606080a50bb21214ac394bb0372132c9c88637010e1d24183814c837317640dc848515fe51a4a5d958700da025c47984fb05f2012c40f802f03c63eda17cca9b2c5a05d4297851905f2100c1f0453d8ce218d4372954687c3132c9c886370c7e021c2d78acf0a7a2c5a17cc6ff1146161c77e41b9890a51a4297958700da24ec0368fad028a144c24294690a5e52ecac384cb2c5a2a6c9528637010e0f842d7830705f23b7c38681b88e774694a5f46ff9dbe1f1c87791951b76168c6e346758cde021c3a4814c83731c745dc81b9162918a681091308bb312143624247890a1152052c0c11c3a091c05285d9048d0e2613881750711176637685d91dbd02967db84b10096029413684b10b9b479c0b64247848e36f470e80330976015493881791d51091e12385cd232a219c3e245cd8af2360ca2a87d110f6534c183c4cb0c961964043427b89760c1a123ca9b07363bf2060c0c1048e09ea2c0d76f1aa111360128d6684f700946b24247848e56dc12380c1089a09ea2b5c7c70fee413223fcd73051e1604863444daa0211fa13dc24701822a6c23f8d792b0e1134265827b02fe33d2285c7c710fa1f1443985cd1ae91136a47962f272223cc18b81750a1615ac22685190c5234ac49a8d748c53523c47981752c5e142c2b59391062e113428c8271090a52ec2f5944d1196233445285871a020974981456b8a2615aa285d48f0a1635d46a984b72edd142e4798175291e142c0b8864f0c5217ec67c90c51a3d17ee38885fb0ae518a691c96268bf7227483f8aea8a174e44242850b2975096612c960c88ff56dc23f8d030bf634ec68a85b109762f4c0bc8001079a1834a4945fb8bf63452312c9871a7517ee25d8d3b04ba566223fca9b08fe340c68a85fb073635ca2fdc4bb0b46061c7b283cd112a3f9a23fca9b1a060e6c6b9843da9a621f43e3847e87370e6c21e427b92ee09ea2fcc5a31ae516263e882812a624ab21e4c179218909ee32784b92cb2001caf640c1848e56dc12380c104f616241e443ab8dfe0eaa2f8cfa92ec5162624294690a3252ec2f59587272223cc1388175289a232c46687c7114a161c8ca8de68ad758bc0a882f8889b01b404b946908e24e9c21697130d2615ac25580d1089a00ba285c485009e144c7d4845688f312142fc90b684f756dc13d43a3890a0e8a13dc27b079110f624290b70a5616f48e78b37002e01c490b85fb08aa1a3424e90290b2e064c3a08361027a428213dc4850c9e116c21e864f097200cc12e93e31bd219d43e687c50f8e1c3c38388d10f6221f4b4095d329a620dc0098437086a092c127884510de09ec47f88bb2a8217c4312443d9b1a12e439d82810fb21f44468887b0c52534c2f591cf1bcd0f26adb84cb15360f2421e817f025a3764baf84790866193cb6c8de6887b132c04c817f025a5d7c0128bdb00663e521e4c50b087a009471d84b90c9e04b41e49516887b009425c843d0885142e01289011c750f2643d87d10e7508ae2398be08183091c11580c10792142c40645218a7e24f2285d1952b0e3d643e3887d0f8a21cc2e643c9838603061159501048e0304121d5b716ad0306123822b048604b415d828f01820aec01987d5004a46543e5881b051e2a6c7a58cb71e8a199485e87351b8e15cc3ce8f110e0a1b8457440c1a32a00cc3e588050f8e21f440d87c510e61f5425b929d25a628644f484ff08e6192c3878837086a0f240ba80c1002e01ac2298457093e490a1e4c4b7004a3e240d781b10b0e162428581250792148444345818b4612dc3e287c710e621f449c881884872a6c1218581101b56dc6f64581812e00cc012873f0b0201b4a47939111e658ac1388175101a29d4862825d1e323f6c74b480d806612dc84893e28b0300942c08025006612dc2d1880b1e26099c8ca89e92bda1f14306978a8b9b12dc2d189368b0f12dc2d185868b035d7c7a342439536090cadb95011bb2305425a976f11364cd2221d76f1e21090e8c9806926564e74a80828f04861994bcd820d2421090e01980251e8a3d2c25b84428457091cadb822b0b02090c6f680510066009402a84bb1e92) (ReplayFast.packedGroup 6 0x132c19d9037067611cc2bc82db061e12ec041961500a647320dcc1b90426020c681865d061e12ec041803b0b6a34ea109c213061e0b6c151d83f010617e2109c2a3061e0b6c0128083042630ec67e421385b6020c22084cb067611cc59b8aff0b7a14ac7de94411a0626e40378213071604f48508b0e86770b6c58d830e8547020c1518d78861f020c26584b5061e020c220827b01e60b6c0dc833b1a2a09ac26595012326421c03496b5092e0674b23866517750cee18781b905b603cc13d8083054610c46ba8d3d096e43e4b2f8d2a861f132c041827b01e606e401282db08820c3c15d90f9144e348a187c08304f60a8c07981b9004a0c3ca8080831a290c3e6b38d17061e01b405d90f902ea44cc69541b9804a020c13d845d09960d6a041c083037211ec58d41b9810606e432e84cb0542035423d8e0f067642143ec8d8d0b6221f4b6190ef1b8e389a1cec7c722b506e623d8037010606e432e84cb054203541ce8dff0a1212a4835439d8106132c15080d503720e7404a865d006e11ec0a2804702c2133c17e884f2e2203f4014902109fe068483585a127f60f02267c65d1c92389c2d1847f84c243b21e0c5a30b5e39321cec47b010606e419d84cb05420354218816909ad06e61ce82a30996020c15080d5078206e426582a101aa3c2a0dcc5bd08f614ac4a989b9186630bc09e81b91bfe4f0c89985af02ea4cec72841b9986626e432e803708f6058408484ff295a41ac42d85af20fe3944b4a91f30372389a1e0c4cb05420354727439d8996020c15080d51b1a0cee32e803708f645dc8ad42a387821bfc23982a30782009413b833b0cae11fc25c84310ba6358c546919f0fb617aca2180531f710cee151839d0676133c23984cd057660fa267c39d0dfe0cee15182a10996035419d439d85460f04012847f073a12e421886ff08e616f4266883b19565c1446581751a9e2e640b28729015513367de91cf00a617ac7cd92b719190f0626582a30542035423f8d148547193c23f82db0546189419dc47f0c3610c419d8d0a85470b6c21882a3189604b2151c7b705450e761e084cf0996133415080d519e20e7467a86570972564ca8b44cf899a10c401d94a328121f12266c02507820e74265827b08ba04b40bf870c878312e4265808313060a8432b80d5078236321cec2db073a340c4bf84cb096b0a847ab439d9306132c15080d5073a36320d6d1b3035911fe041847b0862536a1cec47b09720e7222ec0831a060294041845d08fe0f3c9d9447f81060b6c69d845d04f6020c25a847f014a020c28593b4896b132c0bf445d84f6020c052845d08e6522c2188d031a2a2d7c9da445d80ae340a1e7c4bb079d0b6e07987ed05b50f3e25b8d1286b733f481b805685bf60b48e240f381060b7c13d80a508620d6c22e83cf05be09ec04180a5088203ca22ecd0b1a6212eca5e40f394ee03ca1add00b06b6540415d82f886b70d6c1e7c5b105f10d6e69e84b92edd0cf6a0a80568677312c68b40f39a622f84079430f88e6522c6b342df8106354404180a504f60b6c16f825b0b02133c26690ec85bf1104be789ba85b70294041827b01ba340a16ac5a3129909ee0418d48841319bc04340a7a5b224ea041c083014e029475484cb08825bec25d88c48107020c05380a508820cec23d830725e5020e04180a7014a09ec7ea85bd004a15e40d1803708f610c42658a9b0a56254c4dc82d50976015416d8f030ce216bc3bd946528f64d2443e887b10fe041c42a87d105be1efc2239443283613fc10483cf067a0bcc187813d0abe23645ce42db897610c499d8175263645ca16ac4cb116509ee012827b2c3e3bca13dc4cb01aa09ec01b847b05b60d6cb5193b70a120b521adc52b0996035413d85bd006e11ec0b081452d4613649db887b09fe1f4407e855f22e623640ba859d0f02072216dc4cb086259442cf4083814e020c0528dbd0996035423d8ea906b63872041c0a70996020c78182db166a029422093b90677132c25d84b706750b6e0538dbd014e020c78180a508f648cc2d78e6d0b7a0b6c0b189a685b73c0c3c28ede838b106426a4083814e029401281c501063bc20e2c4cb01aa2b1a041c0a5014e11ec2e1808308323f7c0e2852b05b64cec0ba90c51cd90b6e23d923305ab587c73741c5a2ca3652041c0a50996029c06a8083006e11ec0e28171102226fc223408381a6029426580a701aa11ec5a48e1d1b7a31f463c808284930a2c9cd41fd80aa10c49b940b18da20b6a053c025096a02c40528431153607f4a808249115a127c0538f450c961a12124d501004a11ec995812d05764fbc74390f905f23c420fec4b501620254052847b049207f422e90f90092587c20482d488bb029425a80b1049207f404a847b0092587c0128409025a3d1c4408f12881301b447987b7127611c421686c683fb12d405880a5153607f216ac025025a4fbc74441fd809209a4b0f802503fa3d22124c4b50162029423d843115365d7c12490f9082a52043ea91651d2d092654d80a5096a02c4baf847b08625f3ca4084311e32594456d417d8cca108454582072696102416a86e50422303c1af40b1816212d4052847b02fa09243ec847b0fda20342d193c31bfd092605284b5016205f423d87d908f61fb42de824905a25efc87242d18a9e380a0bec0b1096a)))) (q (q (ReplayFast.packedGroup 6 0x20c052802503b237648ad87c710fa1974a698f4500662b5c7a585bb0f9a41fc6598cb70542132c3378f490676532c9ff977b04e23c4438282bb08321e8c0c887a70e721b945e040f3841603cc1238083014a456c3e3887d0f8a1f4401981290cba2b5ca6983d3090a2cdc1ca8085185e0e24675420b8996020c052865d01e6082a123c0f30252076404180a51826363402a839b193e379a079c25f0106029432e80f304c6456c3e687c720fe21f430994cf0bba014412340f384be076404180a50cba561c2428de7297612dc2d191490bd621f4441887b11a221cc40c8271289a37b431b80f284bf0da40288473070251a4293852f2b0e2bfca628083014a456c3e3887d0066237ca5d962d0252197415084cb15ae097ca698f5b010e3c642e490a30c6e14f49984381810602941b480330542132c337958715ae021a1b4c473297617ac0ec8083014a197415084cb2b0e379c25b85a329a621f4441887b20c22344439881904e251346f68637010e084e12b91d2825304a410981d90106029423d842f10fa1f1c8ad8b1b1b19084e0ec8083014a4e4413888f302ea04a432e82131b5e10f4ac38ed28427014404180a50cba421410988830446209cb65421383b2020c052865d0b62421443e88850f8e43bc8308815100e46546e38f891b8a367412b969104960bf48c0412980a20a0c0ec8083014a1974265812903b2020c0528213006636bc3c88d8c8427076404180a504260da43108dae86d3020c3c880a48427076404180a50cba36347078263013a16c4bed420b854219bc14c8212825311cc150806d2c5a23cc9c89469297659ac10e811b2bc6543413882a1041627241fe8fc520ee0d2c4fc898b1472283c8018129070253a46d7420b80ee262c1a68355068e283c51c89f9055a400c4ef8b5306d226b20ecc083004a0764792820b097607640128479015a076404180a5070b009415d8ec08417076404180a5004a19742658e3b04161bb487984428417076404180a5004a197426582bb041643cc1c28f108417020c052802503b2082c12b84cb17fa32cc65b84b1009619741368fbf1d0e27b40938015160a11cc84283bf10fa088c230873b1e960e8e2b38abc83b3020c05281d900aa12ec8e641d983b20e8c0418e30874707641d1846f01060294105882108f6117458d8c33185e1c4423483951c9111ee0418c19014911be1d181d90106029432e8473103e1774237847b00a6003402a923107361a14724447b83b211cc40f85dd074611bc04180a50cba5a4483f888307e230bc1cd94d31c910fc604180a50cba0fc2237c083014a1974707805507e312ec1f843a383b220841d1842f10fa418422e8083014a1974575445d8106029458d8e26885f020c052865d21090e8e04180a51042076432e8473103e17741d1964d1c9231d478c43a3841611cc59b81a305060d9a0f2d4d11e6107660f28083014a19740ec948f27223cc413894d310fa1a1440a983883b3079404180a50cba3aec2d881d908fe3c1a0ecc08303ca3aec2d8806d014a009432e82a1099609b412b81d9074639f409383bf08e61e2ca3486850a42256a1dfd46b21090e8e136816705fa2a54547867115021e3c1df41d9810602940f28ebb04ae088c11281d91cfa049c2d88083194601b405280250cba031cbe2878b210a21f4441888521de02043fb8827100e15cc6969051035a05dc44541d984da59d40b382fd03b2233c0fd41e580da48c4258804b2c5a082c04a81e528c65f8c7db8317090a0e8c40f80d1085d079603684b1009602540f2848523ce207ca34816d09f641f4217c1e3005d0796258806d041602547df848503ca207ca3484fb03e107962588fbf04da01b4918804b2c5a025404180a50cba0a842659587090a0e8c40f9485298a51a4a5d873b0bce4fac29785350a7613ec34d912b09ea079438083b726b23fc49d4842f010d082e1058083004a3c94105802508ba12e423784798dda110a237c083014a00942658bfd09721974a8b887d1106418440a88d1078111760e1820b8416117423d8083014a1974718805504ee174c9bb8f3108e6133222ec20b0996020c05282a10cde012c258848508aa11e4043813708ba1bb42d7846f070a3c6222ec46f08b9082e2658083014a0a8433781b908f6132c04180a505421974105870b10fa220c830881511a212e404180a50cba00941e042db80da020c05280250542132caf9878b05b6021a105d48f0416021a23dc0831e6d11bea4284ff0106029432e891e88bb04dca4284ff103e177404180a51f6e094422e8f932a6622f43e891bd0b62383222ec083014a197476a85b12fa510be56f874a87835a44b7786a50ef2596c0e9830e870b020c052865d280e21f48779061183d0d6e03b89788677098c237915b0f9a41fc9ff86a511a2209c012865d289a0ad4112830f8b9e531a16dc4b90c5a0e12151c083014a136cbbd827b8976345a109c9f1021709cc08541b9809601b404b84851ebe04aa079c93327d9020e041821305b625dc187983f01e606e4151808308820b6c6b982131a760c3c23984cb2d6a55e444a965d1a52059c25d887b2a2e060413d826b015a066c217860d14b10b6e1518213061e020c22084cb2d6a57cc69d805317a50a8e1878b1b01e609ec10981b9010634ec9f790f91a51084e16d830f0546) (q (ReplayFast.packedGroup 6 0x132c003808300ba04b403384870462097493f919d0132019c243903f037205cc0f589968463132c003808300ba04b4033848708d64b9c18381c30996001c02e812d25ce36b480d82448387025440f94851ebe3372041c00701b2132c22781c3048608c44ac8267047648246198e0f04ba00940418e3b0cb2121c57f97e104be3942118c2430386001c265844f0542036403a84bb0476099c129848700ce2bfc23580c124465f842a2825d04be14fc13d85b10f2e4c9c5b58b2d0e1e08c213dcedb271616bc993425f800e19943c68b5084a7001c0e184bb04ba25640968cb9013d091e9738e0c8487070c0039209048609749118253048e389a129c1c3000e090c243806708d6488c12e8519048e3ac497897ee848f001c7e388d32095090e0039209004a38ec25d80250885070e00381c32e5e4824121806725ce246442881690a3236bc6c68de7030253d42c3800d2489070e0e18007191e001c0e192091b8a001c5ab92e71b5e36344778de68387001c0229187048504a6bb78f1e81e70b2c37340d9804a04a406c84cb000e03cc904805d025a3bcc09b8e711bb504de32e8263010504a6012824709720364265800701e6482402e812d0252094c09b80070252132c02e82bb025a36dc0e18dc284a7001c73880f2848f009406c80f3000e091c90481290972132c02e82bb025a136c43e94570b69091e07980d9104212e426580072412017415d8db70cae5dec43e888320c2205446884410781070e21d977a826f094cacc41298cae3bc2079c0d901e604b400384cb12b20172079c0f30b62036401281291de660fc71e4129804a036471d864f130d03ce07980d9038503ce32795b701b2009407984b90b62136c43d87d116ae16d400095c681e709ec6c340d981b2488c00340d9814a0364183812881b303cc05280d91db204dc12e809f0f8a3d64bf38e4e826f001c12f8dec81b303cc05280d9054604dc2d189011c1904de12e824681b3001c052848700ce03cc12f927f03721774090823b0c9e04dca0094c310fa21ec830861101b236b42c48d8081b31c1c387864f2802530c44188d12d022214403887d010221ec0038fd71bce5f9c76e8bf91afe4ab421b8011086a06cc06c87b910560c22151c64f04f70974041425f890e207c6749484848f001ca9985dd23ea06e6033848723a1020e2d880828253132c33a40f3a7a6001a052d2e7000d020e0038045070d001e003808301e6356a003c0f3004a35940dc80f3000e097c13d82a3079d001e24281b9096e03cc00380a5079e01b4b0a40a5ab0e0a8a003c485037212dc0038083014a04a413180f30cba0a842658247079e34e403694bb272223b431b8086848f42dc00b8083014a04a4131865d070d06e607980251aca091c12f827b054606e409442a381060294094826301e60e6c85b8bcf04e6014c90e944284f716840038485166e03cc1418a2312ee1cd485b852b239e259c00b8ac30bea1274b96425f8b42001c2428b3715fe020c052812904c603cc32e82a10996561ca3494bb12ee589c2978749010e021431b863521463fc484486e508da1e820dcc083014a03cc32e85db087a344a003c0f30546001c25c827a800f0a8c04180a50252009413180f3000e2f7c5f1844d1a220cfc04f40078546097c16d81b9000e020c05280f30542132cb138749041106e624280f3010602940dc839a85b7097c24282a3000e04a404180a504c603cc32e8977099a5664685425f800e03cc04180a50542132c5fa82db1a7a0e6c12f42db81060294ace812885470a8c0948083014a098c04f87cd0f621f14c1d9408854703cc04180a5004a359c00382a10996561c12fcd750b520822003c0f3000e091c25c84b72c52561c6ba400781060294094826301e61974151887d0f8e027400396591a2e12ec04180a504c603cc32e82a310fa1f1ca2b809c848f020c05288f9025107662cd859d0ace091a094c129004a03cc6b2412983b203cc094825f1a0233c404182890149097e07983cf0106029432e825f090a207c2ee820a84bf03cc68a420b84e61034b4841d9825203cc0ec8cf101060294c1f80f3025207645e585b1073633d20ecc1d9090a3ef440f80530bba0fc20ecc63301e62f3c5e88366837313345e74129890a03cc04180a50cba51a409494c517de340c258881f290a17741b59691002a41fc6cf8d72825303cc0dc8d0281e7020c01280f31e4a020c05281d90252456c3e287d101e638c402a820b245e3cc2105c083014a04a48ad87c50fa207640798e3127d205d464382771e6e00cc131865d2d2e132c295933b15ae2c3a0ecc1d901060294094803304c603cc32e82a10996082c79884b716c2588c043847312bd082e0ec806d01060294094915b0f8e21f43e688270066098c079865d27225b94af986370c7618fc26e8ad71bd2168479c87051e1d076604180a501e60a84265866f1e6e04a40198083014a098c07982db199d04a607981d90106373a079c083014a082c019812901e600943108e3a848f15a41f0420b83b203cc5ab41298106029407981d9004a37648ad87c710fa00cc6598cb70cba2b5ca698f4b1e8a16ec094873504161b0c0c890b926760a1c2b383e08417020c052915b0f8e21f43e5881b0f9a41fc13180f303b2009432e84cb17fa0aecada89a709fe05ac02794048253) (ReplayFast.packedGroup 6 0x3cb21b4c0071d6d0cee0038c9c8613001c7464307800e3a4216dc0071a490b560038d9885a3001c74942cf800e310a15ec0071cb50aee0038e688547001c7a8429f800e3bda14ac0071da10a360038ef88513001c6b64283800e3d3a13dc0071d99097e0038f5484a7001c6664247800e3d02118c0071e7908ae0038e828453001c6b041e5800e3cfa0ecc0071ba906860038eec82fb001c6574169800e3d0a0a7c0071ae104de0038d36825b001c6a24129800e372a075c0071b7103060038de0814b001c7214083800e30a2032c6691d5d018e003805d1d4900fe006802580224a2200ec5bd278d006e33281370842127446b4007803600740318007099620c401f802500ce4b9c246927f029237fc84587cb103659747244025804a018c00384cb106200fc71d401d800e006c031801d099620c401f8e0e803b020c00384cb01ba0072031c065000e018c32e808303b24b9c052801b27ba018a052c7c710fa0792032c22900c7020c00384cb00c6482454f4063810638c401fc01b0976176c00d8007099600fc033806300ba3aa4973848d12523bf493f8f6d1cd9018e003803f0036018c11d812918fe001c033805708e63ee42fa80dd24fe11ac0898aff14b600ec25d80eb0242030411d8043014a4f8c3e3887d0af61dc49d6853f025a136c32580651d3a24947ad412d8b5629ca094c007047600fc63f801b000e296c01f80630076037402b847301d6019c93f812112023a6c9738f6b1eb103ae003806724fe030411d804325ce04fc76989011db211ac57f877116f23ee49d6853f04ba15bc76d80b78cca019620e8cdf0f49018e003823b007e006c032806318fe001c0338083091a49fc0908e7d0346020c07589251e61019601f80831d7643ec0034063800e4b9c01fcfd5000e006c11d803f03b2015c06e8063025a11cc01280071e8a06042d5924f00a63f5c93f8e8702425e82031c25d003500fe0038a5b000e08ec021801b004a12ec265803f025a076401d805708e6513cb56825d27c623847a487c704e221f42bd8f4b0cca1fcc2eb8bc4807f009404180dd1e49006e094806300ca02dc00d8307007e534443e84b72d4d04a60318065016e00fc2658007003601744188ea90512383a01fc01b0996001c02e883119823bf200dc007099620c401f91f702fa06840a7816900fe04a487c822b003504a60d091f702d201fc0be8129029d05a60be81a1029e16ac4a84129800e2bc4094414f829e05a20d0c17d096e608a0bec007004a2bc47a241699d6243e472f414f85aa383a01fc007007e538c0a784b72f9e006c239982318ee39d20a9c43123b6468a0a7c007007e538c78c97cf00363a542398720816f001c26580651062018c05b82a100ba379c6c6857d1b5d02de0038a5b1b7a001c021823b016e192c32785f31bda2d5c03389190ee212349d6840b0e6e49fc29f87a4816f018c0328007099620c411d80b71bce05a45ab8daf18fe16ac26d95951b3902de003823b0086132c032883100c6053c8cb801f004602dc32785f31bda46ec8d5828d034102de00396f108e6019421896d900c6001c021918709010196031800702a605f403289310462091c2d580b6848f001c49884cb0542017404182891c1108c62658007054201740418e2f01d660fa032c4cb000e0a8402e865d010604b40128f2329a221f43fb80651e0a5b0c9688e768453001c04184cb0542017475d415380c605f40038a5b010600941148153060e3b9c7508ee329a224c443d97e71c29054e1148025000e00fc04192090462192c32786591e6e3cc46528f251d7638c479c88ef02a63c1a118c007241208a40418ebb130e38c2114c007007e020c265801d29c6611c90486411e0e5d24792417d8106373a05bc0831521006e8fb8269003501962d8865d08fd018e265800700c608c406a92e71faa132c003805d0709018e1148231000e4b9c456849f23ee09a411d82a114b6482405b97cf21f2052409682bb0036465c2bf84730046019403185dd2cde2f840be864b0c9e2d54727417d8bf6111471140b7800e4b9c90480b7025a04a40be84751c7505f6003920909a104a61348007047600945f084730f323a1c2ee8244816f001c13488ad047600fc1508a5b2412020ca718237029e16f490384732192008c029806522a2454c0fc8b6522be535c16786c1073e05d4b0e864b04e20a7c2f4817d224602dc16885af160502de25d80b70b5e04a2122c5090529090e1f282868463001c97381d884531afc00341d9810608a20e1c531065904de2108b9481b31c1415e4083800e070c9e981d9046204dc0ec82310cba001c0e184cb0106017406c843d048d08c600381c300ce121c265808300ba3a7c235851901b236042d892e7125205a46c595bf1afd076604180d91c39070e00381c30996020c02e812d026e08c20e1c00716ae39c401280d91c7506e614381d881b306e406c8243000e42bc2fa8067090e030423584cb01060174141804524fe467408996b925ce149c9c68545060e05348588407057906e6121800700ce121c23581c3048606e426580070106017402285b112524e343f8424384621e440dc4231804a020c77841b98996001c041805d05060364022812d090e019c23580c1215e17d40dc927f233a044cb5c92e70a4e4e342a28307029a1cdc20395468373))) (q (q (ReplayFast.packedGroup 6 0x373c257948729da604c9b89529045e17cc7718b711e5117cea7681a3290e54a421985b51dce2dc479a45b58b3e549478185af912a45aa245c06702a60dac24585af01320dac333849502321dd42778e571d7e168438485b51f4116be245849502321abc6d3448b8916199c5348f2500be16bc73d85db8302097404745af99163cc2245c60b0cce372421984c1092a29a43ba8dcd1ba64b04a2c415380ce054c2d7848b0bb617cc743461184ba493a2edc5db0232397a2edc05708e6199c2ed93b50eea29a43e58e8b0c5a3a122edc03b0982017c3338a6906623a52245c5af02a6019c24586110232168a245c06702a616bc308848b092a176c33ac6632935176e84587cb1036176c32ed7851e95176e2ed8f028a9f1424900448b82a6019c2d7861121161f143e8805f0f96206c24a854f0b72122c28492df05923c0a231c5b908c625a22a7c05f191602642a78efc88c7127424f84628a7b14f477e461180ae11cc33384ef0b4260aa2d7c5af085d176e28492de8b5f054c03385af03ca422c3e287d11f0609cc14645af82a6019c06e853f84f62d8c0f2415380ce054c2ed853f0b5e12bca4394ed092a0464c099371045e39b472f94ed290e54a45b8859f1d3116be0a980670a7e176c30884af092a04649b884eb0c963aa42d7843109824e2c0a046118a1253b412884af092a604c9b884eb0c9618442cf90451eb518467818709214e4b7a29fc1191b5e176c308864b0cc6376429f8dbc8c23176c08c8a690cb91596372856488c7017c26087d110be4be47c1817504e2118a2edc5db0c1604646d745db8c1636743338a691bb259e46f345b78232368a29fc27304ae504c1fb8dee82a7054c03381e5051a123602f84c1239907ee327828c82a70304217806703ca09a40fd84c102a507ee11d85dd181208ec2ee915103f6465c175850902423cea23dc1812cfd067e0bc847a816f1314497843c80cf02dc33a848d00ce356c2448d492bea1f143e8819f0b723ef4029848b1a52098c284849b1af5122e33181ec833f17e46a440678cea026405b8067033e4b9c24592e70c21122e773925d1cc9019e2468675016e4b9c34580670bb6131474a4067abea1f2c40d90a90a5e046497394f90bea019c57e848b008602b428485b70a7e5e1466c8f5b1ee61714331937119be127c51f8aa70ae91a2e97389208ceb02dc24686751a0612bc3428d4909124dc4345852b0b7225a48e786350b3a05d469d857f1af51a2e69d859f208a35da343d1cf170e502a342c4af0b8e529a33ad2e7292a046432ecdbd1bce16b62cf8dae891b02dc144805d25ce123229fd57923891236146827b0b3e0a0a05bc0b70cce1224ab580b72b9e356c32e80b72b9e02645d78d290912573c33385091a764f8c90087c50f9635ccb0a87d1103616e402992df03da35ea05bc65d05124b9c0338afd0476010c1508a9b091a4eb45bc891914221dc457f94f724fe14bc29f8121016e0a0c13d825f030209742d684dc8cbb1974ae7865fa972340a32ecaf10511148e38985228cb337bc79c92331d39195e1c88f1e88734c8c21c84aa8c9f192c32d80868c834364b77463f9e061c247b7463b8cce297a319c017004225cc93e459b86ba166a316c81b28b1189602e839483db07b42734621a43e3c0a306c60d1a8118463cf8f308c1b1e7c6ac4607806e015403e839d0f7917eeb7a91208bf31e7c6b945f3a43e39b22ebc4c12edd174e0b193bc8b9f058c3f741038cc61cd42df81028b6f3aa42d182552bea176c24587cd0f8a131483f87b10fa23b4c8e992eb1db6002c29d45b584ba369a2d8c66722e116bea4a8ec48b5734e426285db1a5d16a67518ec31cb2095492e45a39d8a487c754458782f215ac2c34589854e271a119c6630b7e08ca2b3c2a10acd02d61398181098a02d43e9881525d6004c13985888b3f09cc0c084c5016a472c3e9459b84e64c74aea4589898a22349b94587900623c22bfd16b112e23c22bec823056915ee176882f0e5915be4de89b5056226da2b3c26f04ae275a2a7cf450a7b487c6f3453baefa07b624f86630b7e1cd489096cf03d914c61fb87092d1114963358e6a8a430e5433583088a175dfc46144598d3611621d2c35d0749040e081904f094e219432f859a89f7030c55844f5806649ca26ecffb013d136e90f838688cf088c48840058502119c12e80051f0e027a26cd0330505135e0bc95910ae1135641d87d32681134602e83888153059413580a8899f1a2c8de447d88fa00e4690402d8c96196c01644cdaf1e1c4467644cba43625721f0c6d507c11326b1687e887ff19441ff445980a21162016c2a1005912ee2b3852489730c5434f44b78d3a2fda074c68701d10afe28482be896b1a6c38b44a980be01546914481aede370a23fc433098e4ec223ecd4117b22f74303447b830e0e7a23cc0dd06d50ed613280a0800f001c1da4475800e1a82237c0072c2111b600384c888d7001c5f34469800e3d4a230c007199111760038f16889b001c6f14445800e3b3a221c00719fd10f60038daa8877001c6f2442f800e3a3a206c00719a9102e0038cd2880f001c66243fd800e317a1f8c0070b6d0f4e003847c879f001c77243c1800e3bea1dfc0071bbd0e7e0038eca872b001c6b54389800e355a1c3c0071e410e160038f2a8703001c797436b800e) (ReplayFast.packedGroup 6 0x3c6402a8efd0b3705e42cd453b88c6018c29d85ad895e3efc033453b80ce5b0c14190d70fa643bca59845c89e352e40cf828288c7118c6d744a3a2d637ba231cde700c6067e26290d72d4e1f4a031c063033e118c69d80ad0336118c03384a30b3e35ca251d4b90862351c25184d791de3b7a251c5a72972059cbe885c50b69118e25794b9092a521ca7693712a5202b4033819b095e3efca5c84631d523164769446387e605e44db419f80c6067c2318d0119ea167c67b446388c616dc2d68dac88c7379c0bc80670292125421885a7098a16d498b84d70b8a1464278419f80c6340c33c806680c7019c05684630946018c09b8395025a06046fa845d0336059c4c94063833e10c429d8063073e131412b8273239647043e988f68a770a0c29d88ef08b914ee0cf80670292011c21881670b4e131443b87fd09ae432c0ac44a38512019c494806721f2117425185d70461128e03390f9304a1172231c443077e131421e8431050b20ec0c084c50fa6228c97c89e712ae076213ec4730fc508f6257955c80cf08f473e846300ce09f4251823d06d60a14305908b0f8a1f443e6907f00aa097479284890a763ba48e98f388c17422c3e283d50c96198c12e8a250c410a161b585bd0c76199c277849f2a5e11cc1424463894608f41b585b90cc208f41b584631d76019c13e823d00aa48d4239860a88c709f40338035047a128c1b5809b0f96206c3e287d100aa199c1ea8f25091214ec75d916b1e710f563458463094e0f5213ec62f00ce128c11e85bd0c6a09f42d886850c8319042608f248c8301548e68ee88c5f019c251823d00ea02b431a836b095e18bc75d905b1e4918d611e8dce894708f473e823d1e623df403342859e4a492c251427d86d608f631a82850c8217040d1823d00ce00dc02a827d01ba196474384890a562cdc57f89b91cda528c62387c50f9604f43e8881b19ca14ec27f91ad1d39196601b84c108ee39b4a518263188a3124395427d9b3a1a1474384c11b3a253c13e46418c6a08f414280670b72190434386590cc23a1a32cc69d0132040c7368e5f2f0a196234ec47309de397c73686632f0a3a72343c0570d3a199c2398477276a25a474387cb093a14ac40d8d6f22d63a72320c2850c6a08f40338075015a1a1c257862f1d0e16e42d880ad0c82040c7368e5f208a3a72343c23d1b39190603a84771b3a3a1c257862e8c6b10bc11ec23d0c6a037414286410b72019c02a80750a12422c930923309161f142ee84730fa214ec343852b1f7a2bfc59b89b9002e008c037837f065a04f45988563069207fa343cef109363d2a31ac64100ce08f414285b900aa01d40568509211648cc3e287cb08e611dc3e8881b0a7618d476292df1e951986244852b0d0d08f6320828500ce16e4330823d091214ac7de8aff166e1a144dc8c130d3d08f62dc86a12442216c42c907f10361afc25785b12fd245d432586c1091608f47a546c18a1246b478146bf8916376235ac66709dd1a8623984772f623762330c2850c8216e40338075015a198424486358a56473c317849d281518be2448fbd00de007c8e785f5166e14ac2dc81050f6a021431a862f0b3a2b4482b869902aa157435a85628cc31984966848b1d891986284847308ee3b146ec8127095e16c4bbe8ef10a623d2a320c28500ce190429589530cc216f44dc86a12442216440d8509226615d40ba87092676097a350c5bd0a5611cc59b8fbd08c21a7e09e927d0aba158c5988b6506924a1a330c509275e09ea320c067091607922fcc2570c823eca245c4772442214c260883c850b17e474a85f9050a019c01b8055098a122c19886610d3b037472f448b89160154330cc9f1cd9122e24586670b8e13b42578d9c891710c4a5c848a8cbf476c224448b898a122c6c945f9850a17e432f8509246611cc3308efd093619d47ad4661a1161f147bf80dd24f63b4a24dc2630935197e2fc828500ce197c3308de7095e171c34284e908e6488442987d11dfa48547a246619bce12bc7698509024e4b3423993711dfa3d6c298c5b30a61197e03382850bf2197c33385c709da12bc6f3465f9bce1abc23992cd1da517e6819828500ce17e4a5c8509095e131401b865f21aa171c274847324421c8442c885510362c7478f81652289197e02a8c9f140a3aa22fcc28500ce17e402a863f993e36f22fcc5f90cce131421885c709de11cc33045f9940a36ba142c285085d1236262848ba636435a142c283098a10c40c3920482a701549b9406782a6356c0a98067091a0a141648d64850b054c0338d6509160a1424681531a52422c3e28d490be7199c2f98056850b12340a985f90509153ebc28d76850b12340a98067050a348c6a18d6301ba153c69a448d82a6019c6b281531a521234245869d0cbe054c6a485b90d3e040c12b8d7b1f764882246c15300ce359424681531a511236245869d0cbe054c246803d095e351c28486a11a5e171c838869f0c7d1a862848db28d3f12bc884469d82a6340a32fc48b02a6197a345c5b927aa17ce23984628917054c144435f8e6a19943228b9706be1074372890487ab11cc925415380ce054c24585f307aa0daa2f9c5f306d61254305c60b1dc65e1433a8f288c17017c3058ee904c6027c3e287d10a765e14310460b80be487c7328c8b1dcd17ce1b584950346)) (q (ReplayFast.packedGroup 6 0x2bfc59b806300aa05e49da98050f8a1f2c3e8881b22d602bc7ad82710b8a4dc424f86450c861cdc39785f5174a4a14b5286e50a1e1a62031c431276a1f14a928d72803f006c1198067003e11cc02b93b50f8a0a347bf826305125ce4090827b013256e427f84fb1869007e119801b013200ec0138067166e2bfc25982d3019a473c7de85f50042005c00f802300a61ed417c93b50f920dfc3df86990a2a1f9c18182e902423f14080806302a619c403d81ff29ba0e9c5878fe50d661d7a17cc0cd00760a8402b890701361a643e5851510360ba4587916b04f50ba637086ea85a7136400d42c99336400c4d74233804e24a403341ed99ae132a096cea92af23bf2013c12d1e4a006c096802703da487c3338ee88403447478f41fd80be0db4001843e83db0dac096c0270c96006c09681ed0cc600ec0b08f4a83db04b40f241c988ee34ec6bd97851a9104b6013812d0036192c333866305923c0c01d81618e1217620a7d78524ee3d6a096c01b025a11e4164828c825b053c00d406380c604b20a9c71d08ea10a450985670de502ae8ca8d5a804f009c0558f24827700cc48440ab8036487c0558ee9004f02ac00d80670276054c01381610b8e068c6b28ef100aa456c13187cd0f8a1f243e5907f10861f447bf87bf103607240f694252e72285c27f95ff01923c4417987111b4a38920f6c05508e607b4b9e87092d2647820e4cef11aca456c3e28b411e8905861648c7d18f2352423b92991fe9054e00d802702a63b146b28ef102c201548ad826311ce1f14927849d093e1f447a285fb21d5009e00d84972d6a286c0f28289051a181c1318026827702ac09d815f8232017209dc01b015604ec0a98a6902bd0586762865d1de1057e8198f4482a709740a9944507aa1f120a9c03b0b46017c2608099066214f209dc0ab0036079490f828c8157006c05580dd1e4a02ac09d81530b8e13b424f84ef08e6019c0a28f61003603740af8d5b14fe43420a9c479003504ee00d80ab023211e2055c01b0156054c0b0813b218e1f141ea8f248277006cb5a813b070e0e242dd803323f6413a0b0c153015629a41b541538156006c02b81532d6a16e40b08ec508e600ec9f187c50fa209746b2805503da5e0c7a541618be65d9a0a9c01b015629a429f414f807649cc13d40ab8036053c0a980aa82bf026457c40ab803602ac75d8f310bb6006a0a9c057007610c40a993e30f8a54947a2415380be11dc69d86111ae5053e033801b0cf2053c1b48333070d053e02393b28277125cb5a805714362f541c040ab9d6a3c8c4ff8d5480c704dcbc2814e808f02b42608c3e803702ac03180470b8e019c0a2801b0cc604ec244852b19ca473c7de8563171614547fb88d9250d04ee023806700c6546409d804700ce018c08c95191a06373caff84ff086200dc6ec8477088e214c081c4c1106d006e00d8067009a02ac03180470b8e0464a8c81450ef6040c244852b19ca2bfc8e78fbd1372158c28a8ff706fe18cc1b083531e99040e0338063008e02aca8c8dcf2a32040c09dcdd909825dbc6e2401b8156011c33384a30035040e08c95192bfe13fc6818dd9006e11dc0fe8446803702ac03180470b8e1dec0339519028a18ec2778103094211cc00d871d0d465efc09d90fd1b8504ee2608135aede19da055c06300ce02ac02381192a32340c02a863f1bcd02d60a2884f05d2008409a82fd02c60c042e3811909122cdc7dc8aff1fee100c44781c920da0902055c063008e171c333952f00ce05147b095191b8a175c6eb84c50901011e0318047016a0304055845d00ba0a241ae976f09820a340f290f1263e14ac28f825e8157019c0a28161060216f405680ab04da5c44427849d093e00a448181111fee4094bcc410385422a6c0b18415026a1fbc0e481932421011e03180b50206011c1c284d130320f3a023c04708ba10c402e87110276054c14f864f06ba17e2023c0670862011c02e814504da0bf4b8895ff109e088c27f8029040217740af834110a65494141415f825a193c4d1413b872a04b4262864f05a5040e03180b500ba0efc0759819088502d603380632f9e0302031c0631d7602d417c8103094e018c05685ad095e025411984390e3a10a41f98a13117e195a05ac10305f2018c25385ad016a3ae4750806302be3ab205ac5ad09ae04ec05a8f3089af135c773453b895e3efa253c0631b9d0be603181032972373a081c36b00c7018c08184a705f113c60bc853a894f025427884af015a019c2dc8fbf087208cc214871d094e166c1c88eb08b371c6c88e90451e3d129e379859b1d5108ce3318735094e08ca2cdc71d08523c0c1f991028a7709cca1744f189e2019cb61845d00aa0a342cd827a894f2e6c87584a7147d13c603384f1095e3efcc098d491a76604c257853b09124dac8e7977d04e618dc1f9842913d514ee6b284c10b0113c614480672d864b9c22e85d703c90be603180c11b5e128c17c8dd8894716e433042f98862414a0cccd6f033243aa081c103297209eca5c84a308ba09a4278866505f216cc12f44f18d4611741ae825b13a9128e87c8066833f5dbc22e410380c6067c0608daf0cce4dac3338dd908ee0f540818895094507f61ea8852833f018c060866714d2340a031c063033e07f4769446380aa327c754419f88c6018c278853b033e) (ReplayFast.packedGroup 6 0x1ccbfa8047019a117413280b5025e0424868412f8bae08a2039c0470036000c05780b5019a1174132807302131f343d897610f890336066801b000602bc023810908c20e6a084c033016f02dc0f240cd8006006c44980af016a011c23582db073600e405b8228816b01742278a62815f011c12e8283030e13141e6804680e746a486882da808f011c060801b012a12c43da882108ba11641b7839080cf26b41d98a3a808f019c060801b104211740398749010e192c388825b19221214023976e80e7208422e86710e3a07ec3888a3a80cf006cadb80c080bf456c84582ba80631c247774027890a0792001c01b004e600413d80030062098c04f87cd0f8a1ec41398fdd0495000e018805f00ce009c00d81a102f2431415d800323ce4f7c781405f8062487c033828c8063009c00d980104f602d4018801b237e12c441085cd00e500c602f80ad00ce02d4013801b01d6076485b852b02f201bc2bf80310876479c24e8d6e80e70254013801b09621ed4056804b00e646fc410845d02da02bc3ef40b5804e4b9c0f2805f80be02d205bc43309824ec2033c01b004e02dc13d80670036009c05680cd013205bc05b890b08ba1c444d8871d08b2127424f8108819b009c03380cd066605e400d80b70542134c2b587d3025e16ec1d187350cca105c3bd87a30e2a42c43ce835f217a14b4a158271285e08a2097c003003602dc12f40cd804e019c00d80b7015a4b9c0668179218a08ac8fe849d093e000c0b4810999860662001c5b30e1245aca49889500063eba066c33300cf006c01380b700ce09ec05bc4ad091e199c4b4406780360a8426980270182025425887b500ce575c28980cd23ce11742588b59015f0e940be40678036323c15084d3004e29e403382cf06ce02da033c01b00ce11cc24280ae80cf006c0338b3706cd019e00d866b00cd02de254822b016b10cc26084d4815f4ad4033d05b045100c622182d502d6049c4bc899320ae0552013c0670036009c16097a3091e00c40578e5d1dae00e400d84ad09d216843d640af8062019c00d80272f4602dc056819b0036009cbd18067013202bc0b58187128200c409b81fd0b5100c600d802700ce02bc16097a3006202d42d9814f21164fcc3e584ff100a2f5c0978108829f161c735403180ce02bc00d80270582123c26289ff240213fc5eb877300620cc404d805f0f8a1f2cabc8805283a11ec6b4413797ae4e04bd18cdd123102be033801b004e0b04bd1848f095a55a433384e70b4202bc05b8e5d1dae00e43d640b7898a061c7b291ed0f8a422c68d40af804e006c256848f0cce139c2d0956900ce026416097a3015a066c0b580af016a02dc8ca87cb100a206c0bc8573189a2992097c1791f1102de1e48d26816b0f2474c40af80364804bf384ff0f8a1dcc018809a80cf019c05780b71da6006c01397a3016a0b040978d3f1efa398a097c0270036123c40f85dd28b2227483f8ea904ae478205bc0670036009c16097a31b5a364c6d880c720aa1fe47bf87d7112a515467a877d17ad02be033801b004e123c3578dae80cf006c01382c12f46123c03380b7016a02bc0848525208a19ac74c41099a4e35dc6a385b307ee05e43fa9050815f006c01397a3016a0b0424780ae816f009c00d97a3015a066c0bc88a880cf006c25695690cce1abc27385a100ce366c5498d00816b12b40989486815f521427f8181253a4aec44a889f00aa017cabc88071ad223c4a0e40678b4e0604bf38801112a06bca2c8da1024e341a013c27b0506009c0c084c504ba0f32013c01b004e030425891e7008e29e40cf4027804e019c13d801b015e1214a4284ff00ea1484a2a92c30fa502be13d807500361484502848d086608aa033c2d5087a28141df40278036009c2428067088604dc1ca948509fe4a7444a8f7f08dd019e00d8e9f123214641df843d29ea003405b4027804e0e5416d97a70451009e00d8027296a13fc03382bd17fa5e9c1cf406780ce4aec00492ae80cf0c2482d8230804f07642198047077e0a1421e401f84ba1e4a00dc0270036128c05a401b815e3cc400d896300ce007c05a85c7004e122435a801b1e2a02bc30640b586d602be01380af0946006c0338027003e02bc05a85bd0a5626e44a992e7028a026406e804d06fe0a34afa87c904a6215c0968473201256e494d85dd09fe088ca2f810901ca0bec0e1412da5ce01341bf852b0b7a0514bc691cf1f7a158c1b085151fee18cc372826f167502d69738288815f006c09695f50f8a3dfc3e687b100ce009c00f82d3015a02bc05a8f8f1e3102d624485c70d6a02d2057c0af303204b600d8027003e0b4c05684890b8e1ad456040af80ce006c013801f05a602bc78a8d72815f3c5424485c70d6a02bc8198d46815f520cafa401f804e007c05784a306d502be00f8f310036009c00f80af025a1224c028eba825b0da44ff8384815f006c119801f004e019c06983891a66356424481810b4e48049789579100222540d881af00c708d419c86a7025d007e013801f0946007c013801b00c602bc09684631da504b602a84890cea4ed43e287d1029e04b2057c01f004e1224119801b00c619d42d580270912006c9da87c52af2153c6a34063803e006c01d8233004e019c03180af00aa0db476940af807610c47c28d3880c70a8448386670912))))) (q (q (q (ReplayFast.packedGroup 6 0x560417c88951b5e1774b9b84510efa37ba17cc0b70002560445e8daf2c065cdc6f741a1800206846f342db895a609a0d0c1a1112a02dc247929d05a713fc15dc0510ee50a8e960916a846f4afc8de41fd8caa59820edc0011bcd067e08c80011b5d04d6449845c816f076c05b84c7026a1fb40cf413584f6003405b41238862048a012d2ad2f75003609a800d098e009409ac4c709aa2a3400487fd1869048e9608122807f09dc263803f0269063623b8448826b05e441d8f1a8207018c08181da80c704d4081828d2f9e018c081842e80c7018c09a8907020616f4284803d03fa11743908473046e063481b9029093a22b20c6c063031a131c2188175240907f60638165082a072c0e78175024245820c6c103016d04d6081800308d204d43748062826b040c150815f0511040e0318003023204d4a8c8685031a040c0fe837b1d0d07f6a8c8e9a82070634bd884730206488442987d1237a122c7a44103886207f491088530546040c6b342a3898e31520fed5191a510636bd884732fd207f415194b9031a19b2151d519297239ba0fec4c72f6211cca8c8c55297239b209ac003026a07f40f787d304b2131cb53806284b300040018dec826b000c0008ded0006064c09a82298002376209ac4c700c607f4220800108ee31546ce8c6f0269064e2de84890a5654bc5c390290b2e064c11441fd823202d60008d0280c7018cc0080b483df00047c840b580c6000405a80c1096222b405b8821051a133c22e41db8002030205ac063016a0a22031c063027700046e7406386d60464342806329723ba2031cd5b05421902018c489239d001604f8f7927fd0006002800300c63d2400080b703fa16e401884890a56473c59b952f170e0214663859707ce0d84847856302963a6a038c52b03ed018e03184f500e1018e0318071800235e2031c071016e00c40318f3680e33b6406e813b1db200c474d800103fa02dc2448fbd00e2473c2dc852b028a158c90b8b37088202648499077025b14ac0a285632f1a3ef40378071025a4a1c0c980f726de236209dc13b14ce037416d413b9e92076c09d8f4883b7338464083308003000c0ed8469000208ec26381db03de31fc12c8fd907622ff212cc1490476173c12c845c83df076c018842e83b7046424a8003006200140ed92e7125242a474b98071cc1076e002811900063d241998ed8835f4b549eb401b815a042c82f400184ba006c59e8000803706bc000803b0882006c7a489091e0106be49480010882006c01881af12fe110400d82f8835f00147374001800a0002047cebb07ee3ce2000c0030002023c151805d25ce11141998246811f000c000808f1e663bac973921f1e4d023e001803100c75e8c74d40018af200c4001800100ba018c0478369057a09542229607092605240298091005a119a047c0630002000c018808f06de0c1a047c063000207bc49484da80c7000401882bb03de0f3a000c00300ea00c408c808f06da06041b397a31dd648042d381af03420004400889529ea4a0403181b0811f0464047833f02325e8c0ed82d2811f15e412a81fd011e000c0189201013e13fc3e28bd7034239fa047c36f2f46125400182550302027c04787c52af23c9a1b7c277306e1f4c3fb881504aa092c007929486db3954bd18ea086cf00c4732859117ad0d7e46a8056867f00c472f4339af46356a0fec00503fa000c01980550a190cc6019809b0f921efc3e287d10062130480b833319125af217cc0311d3506be0d7809a8063000c1e48030845312248e78b37010a19a411440318062001476c42e9807248aa16dc0031d8d0b4e00d8ebc850b580c76d4281892a1dd2132c4ad091e25a2119c4ad084d06be3e281a18fa20a0499240fb8c9a458a018c0310006099423440b7800611a2018c0b7000603ec01881af21161f143e881a124823d620d0c273006303ec00182651eb20684119973704ca000c01c80311eb908ce13281c281f7600414284c7016e00e407d926f209103ee1198003015a03ea142c23300065f2479b42338b8e0684132823309dd099605b934d211508ce001823301ba3c02119c2a10466000c1398f008467192c05b80392116142491987c90fc2098ca74807724f108a645883608387000c78041af816e095402a8f811f350686247801b218600e42448f2508fe3cda05bc1a1035e0a241b59223007202da0d0c1af0342000c08c8d5d091e070c00181a10232352c08c8228834306bc0698119046611f424781a0846704640d781c3091e356a0d0c0d3035e11f412e81a1098e00e405090830f9a1f242ee88d10fc21f0cb4084ff2b860cfc6a442298072528c3e2800304522d046ba42298072528c3e287d1000606bc6ae8bf5073648546b341c3ae6e070c0d785c71af6356ca2c84ad112a529cac08d6483fb000c6bc41c39ae606bca8284ad1ab506be06e81c31a9225fc0d741c38386057a0ecc5dd155207e20e1c23b150e471a0d7c1af0882006c08c8468835f110400d8d78834319446a44199891e25920c3d78f214a371a0b4c3b51f3e371a0a9c3930889053e4a5839e826f194415b95550c5504be04f80af0f99033641c80af84ea194483f88270f623e4c15a8f970bba2e0a039c6512f1e5994b6e401384aa00cc26192492946004c9124047824e14c2001c01b00065f2400d80af0006) (q (ReplayFast.packedGroup 6 0xed2231c46308ce11ae1e097850799119e24d83892cba0a6a231c387253a0c3a22cc7cb103603ecb2e80ce88af12b40ae445182da47da0d3d4912539001e14480a510620dac0038e710181001e0d38289014a20c41b580070a2610ba0d3c289000e422c3e487e10f96206c01c84ff24f215c40d390c4889f0fdc12f417dac5a05f2226c7e3085d111696292788887095c057443f8b4e4b440bd912e884f6054575424b8cb6176203fc263013e1f343d8824b03a241fcb4894e90bba32ea000c00100fd10560008b748807000423643e38002345a0c4c00103110f760008c2487ab000461143cd8002380a1e4c0011bf90f060008df0876b00046f943b1800238f21d2c0011c510e6e0008c32872700046fc4391800234321c4c0011c250e1e0008e0486ff0004704437b800237da1b7c0011bfd0db60008e0086d3000470843678002389a1b0c0011c410cfe0008e06866b000471a4333800238ca198c0011c290c8e0008e38861f000470d43058002383216ec0011a250b2e0008e2e8537000472642858002385a13bc0011c5509ce0008e3a84b3000470541f1800238fa0f1c0011a11077e0008e4e832b000468a415d800238c20a3c0011a3104fe0008c30823b000461040838002020a089c001185902260008c2e80371c440ae4007800e0294418836a800f0294904805d00c2025c02280072ff251f42588fb72a2a078c0f5808901c205b2003c0a524120a340608263013e1f3483f90790bba5a4483c85e7014a0304904805d04f60a34bc2825f04a6044caa5864b0c9e001c3ce801a822f095c075401b8e920fe404340078226006c0229577090e127424f84570bce0294b1684870536552c022920900ba3dcc29383132d160f641f383df07c6469438186710f1213243c7826f02de403418280068227029473890790bba044c0529209051a03049ee826305b9044e0529209089a0f049ee81470db503ce0f2979108d1006e052954b00c2482404b801b0cde124c09f86cd022615742b080f30e9216ec043401b814a006c0ca811d03bd044e089811706560c8c18b804508ae07c4a0741df892604fc2968560823b0c5c165852d2676407200dc13f00360c5c02280a500c2482404b907909260b2c366901d03be1d2408e80870f2a157200dc259093a0294aa5809706560c8c18b804520f2124c09f801b174a1584a0781df1765096602291d8849f1c041ee42378cb60a32114c9cb055a2782052c0010149082e0bf8246840305440e681c7082205c207cc021002e03e20f7c5010a0e1ee20e1c02121e9068685296ee833f02f414787f32a022b8c85e4181aa8605dc93141798ff61fe43d887cb157e093a001c035000505960008e5082470004bc88837086238aa002c2630009040e0008d8c81f7000470740cf8002392205bc0011c3900760c88a5f0b825414af5985516ce0a5c1de8543003902b66e7803f88ee376200dc0cf09f900362dc866d22e1000e09380da80030004006803e8003040c0e18001102a1fdc01f817902b2003c00192ec8003000401f87d309e1000e1508003003500060018d79016e03ec2e280ad00060a8414c803f0002604c13989ef0b4e3d6207dc0ad00060a8414c80fb000202dca4382a1007e068ca769529095e09cc4f595150e3503ee001803f208a35f205ac2a103461c7421483f316e20802031c5690df212aa02ac04b292d00fe00080b500c600fc02a8d73098a048c00080b70d0a171c0018d791aca09dc219930b2e0a1f4c4658d51285a03ec0b28175289235ea091c1031a91015600080b7016a0154a5c8001016e1a14a8c806300063bc47368f011dfa10cc26092ad112a048c4a78ede824712bc38881230aea3ba427f93cc80ab02d40c080550002018c0018c9f1eb1060600080b7098e0cd48de86510fa61f6c8308fc304a22bd411b8615044a1c3c641837b061d04ee69d8ec508ee3aea05ac19f020602d4263803f016e00042578181009611542ee813b1d51067e08180b5007e02dc24781819d7634ec3748ea8820702dca5c8000807f02dc08c84950002525401f85dd103e040c21884331d69040e00080b70232604c0818ed3092a53b41288119095e4ab445e81812936192ca8a86150e223ac20c0d4ed04a24ab445e97531db5040e05b8119016b000c76c403f800202dc08c84953026525400184af007e1714274403f800202dca7682511db200fc2198ec316163b2201fced3255a22f41424001816e02d401f93810bba000c0818281000237b46de84c702771944105403f807e04ea081c19f007e02dc05a8003000237b46e7834303dd00fe0c081030342000c0008dbd007e37b20d0c003000237b42638001016e02d41408431054637ba0c0c431016a000c05b8001098a067c0c081a1050237b46f7924527ad06860cf8003000206842cf8dbe8343067c0008f671b79067e05b819f016b00040d080b500aa09642638dcf19061f6cae34103800236bc0818de6834300040018ded016e60040d041ef800237646f781dbaf2216ba0d0c4c7016e123c25680010342076c0f782db2f9236c432687250b4a0be4439887529d616120f7c4c7000250e411481ef239a36da0f7c229000250e4001930b0fa607bc0008f9b19ed07be98587d303dd08a60ed81a104510be644a88bd2c062c1c58e4229816e123c25680010452) (ReplayFast.packedGroup 6 0x5ac2094c70926c50016032880f0ce20014407828c800b071c23481c7032216f42ce90b90ad20a1c40784bb02e201941f080050fda6154af580d50e3a0ef41c08c1d06f900162de90b90ad206442ce84bb050e05c41f0880f00ca035409483810e1200120b8ca9b05420c6c14b40658322170cb8e8097049e0e749a79855260e57ac01080170112527485181cb095242e4a9680b122320a5c7da80650cd239cc0b844a98a862e1a14bd5eb032261540e38296873b12a41ce824f038e144429584f30322170cb8e846103721cc439c83e1234a1a6424f96f7259217fc18a8bc0873b093c28c81910b865c740e39257095212ec295880f051211840dc873116b24694258907b08e60794234961310c203041ce828c8953203c262447d886211f2252c13d212911f625f9248849f203c9a785c30322167439c81c72a1e57aa0e3c1c709664cac12781c72f92495c1448117095203ac7818033046e5b22127c1c70322170c39a971d094e06e20e3c4c7098212749a78023002e008499592570322449c2e084ed09d257acb8e864b010a2d9c2a184730a6e09c412797e3039a071c2088f7704a22c8c2ee847d094a11ec76f44a5ad2222f47d19821049911f623e84a5006e43a2252d6e10c3222f44608fa310ae129422444c1a69e005c01081912c76130426385c122da45c404497e302a2071e0e381cd2e3610446d444c18b7a06442cc85370982131e99584c581aa0daa260c19122da4b3a25ac6b10e2d045e12e81168967129c36181910b7a5c7425d804b2fc64d3c0a88023234a4042254c5bd094e064492b82890182095cb8e915b0f9a41fc8e9825f0e6a06e2253c08908c111fea5397c30a6a1f0a20ac4b9273a199c14786050c061d0c1f5c5fd0c8d0f8e00083e287ab2a146b943a5882248ea1c6c2570a16474a1c5c2630b4e027c49585ec863f0c9c0348376863b065cb1843118e82065c60242f9af220be2171c09f1f3e08d2165cad32be902260fe85b901120214276408983fa02141328a9901120c7418882cb0542090404281fd04ca12bc18d831f2fba304c1c58ca11966121c623804d2d750b2e53681fd83fa0b2c171838d074a125463197850cea33aa1d2c2cb05c61a5c18e83110542090434186950bd20e3466c8ca118c609542d393f11406311a1c6c0850b8e1c642e382e3010a54bc66c8cb3194212f49d942e3810a0b8c11e8c1285c7304c16582a103fa0214348868306360c448b884af09d6239c2a9874308561c5c1be8cea859707f434a831d09a631ec48383d5051e4e442fe8c7b03fa134c48383d5051e0214348831b22b2191c24f88e70e8507f654d831d05420c6c14b808503fa0224885831d06220a8412086950d060b8c27684ad1f5a17a494341fd8d2e0c6c348874719b207f42e28cea83fb171c0fe8a9b18d20b8462b41fd953217142e3808506360c4415083f7085607f465382cb18d6305a165c4af18822b3a11fc4ad047d09de093913683b3123c0ae413f9f1e0d9a089c2632b4206541b78113027e09cc8ad9251028a19cc3e687c50f9250942ee85e10bbe088c113822510863dfc3df84ff0ada1404a2f90172bfe0bac1b3838f071a03241f5883483270a840c98065082a5cda0c9c2a10b42064c33386b509da12bc20a41938b42064c08184af09d202a623982a12f920764054951900020e94390836c8327129c2d2847f2f920374165819304ed11fe25397c901ba0ccc12e847e894f5f2406e833483c746a40f144a18232065220ac10302cf11cc247841480bb059c02e448d88d2004c141448b8462169c5fe448788ee48ca0a7c14f0b4e054a240d63d22b511feba9979111790e563128167072911f638e86f321fa3b7a23dc35d084d11e6c2a9107077a072a166c3e50599029e0538fac867f4d9c602874683b352e41984167a4120292095c3cd087e0a6a04ac36f24420572038c02303b2454202ac0a500030cfc0b38071000206540ae8037095e3efc13680490ca2015430d809508f2091463685092b1a4b2c3f185dd0fca1f743f08473104e3dfc44c90510aea06a4307827305721ea40954479895e3efc1b74071867e015403897ab253a22547bf975480e3033c328861b2b1201c42ee8273086612fc980433fa97202da0b3c05500e60d9a02ac4af00aa059c23c9519067e52e41da83312bee1c8223cc055061d0cfe4a7836682cf015418781670dda0d9a187d4b9070d059e3888fb704a2059c30a864b11b9059e6e088bc80ab059c25780552a2a0d9a02ad78f099a22f427f85092f22057402a827282cf0dbca8c80fa800311d41348167014a0004248881f0bba521427f847504a20c3c76f871119da185a187c0a50002124423a8251023211e407d416784da11d2000c47504da059c218847d014a604c08c847504a2525418784c300020e1cb82833e861f0c3c1918f19097e5c0a000c47d014a52542d38001030e59ec142400188fe0294000948682cf11fc23e80a5290e52541bd816708f511fe05298130232525406784c308fe09dc1bf84332cd111fe05281193026033c16f80fa88fb09a423a447b84ee0d841988433097e5c1223cc81f0bba521427f861b095e0a847c98eb311864b1c0674475a9da0292237c6bb096911b6349949888d71a04b6944678cd243fa008c01125590c1618294590711118e231850908d6))) (q (q (ReplayFast.packedGroup 6 0xfec280884d26fa22ac1f841078106077c32880c7020602cc8ad82630f9a41fc30988d1104e00cc6f488fd116e09d408340db83be031c08180b304c61944712915b0f9a1ec4ae98827006637a438487070e1e1ee442380da820f194409b82b7056a12fc1cb40db84ea4e647cb8c712a4e0f0c00781d303020fea041c1df018e040c05980330986036c8ad82630ca237a43e687c50f9e1c3c383907f11a24ab464186132d0210dc21a85dd114e020c0cc811c81b702cc0ef80c70206465408180db016e029408387c50986048c09683350b8a19a422b8104825b18b43e541078f96206c3e297912f46041c1c982db2f920f348b583c0820f123c3e287cb10365e4416981030af256ac2b8819304b20b6c18240db8986032664187cf2329031e02a81de8167065406482892f4602cc096825d00ca02843e687c50f623dfc7c78d508167032405995ff018e34ec09680c9051202cc02682fd01b6041c3e293e32f460192083c1691a76169c09680c9051202cc0838f7f2b024a546a180c32f8e2ac46ad81213005036e2d393dd0f8a1f2c7bf88051871032614480c91ab612b4059848f00a2114a064cd29025a00ec12e80a10f8a3dfc0648d6516da23ca064c0c901b504361d297e281b756046b940c7819235ca059c10702ee02cc68284ff021a036c69d80c91a02169c1448103018e356c2b8889d112a2344439848f0392560467e41c98986269440c85eb04e257220bbc10d09fe032406d8d3b04c60f5206dc289018e5f246ad40c7816635e427f80c9018e047c6b940c7820e05dc5d780c91a0233cc26180c705be34ea063c289011213fc2e38107179a040c2188837018e481424c87dd01b605d43848121293a341a0bbc4ff021a032408381771a02130c2668cf9039234ec0b18107086213fc24c870912de341a0e4c0c9020e3404218802482ef043432884ff019200ec131811f2996028478c87cd009a02be17e80ae819b095c066411f898610c401d8c83255a12643e788530142183c22540b389fe04b414480b30582356c12e80e38cc6526c23994248167065409684ff019205a40598d3b04ba038c5428d4681c704b412e80b31a7613fcbc280c9150a3d6a059d7c9025a01945f981690166038c0bb40b3825a5f24032939d01125f8c1d28411016619f41b8811f02ef02843e6907f02d235248e98d7a823f09445de40c9820e340c12e80051a76001c0bb833902d235240bb80c9032a047c0028d3b000e5f7404480d30c3615e40b495f50f9a1f143d88f7f17da2fc45f98d65039250943d786ab0bbe5e142808d7b0e6a19d47c78d5122ae0bf41b281ef114220ac47288fd05ea1b643938ba10a821b949528fb0839300142398675039105de08681771ab634a40028d3b2bea1f2c40d87c90fc21f147bf82be82ef032408680051a76001c16097851af504360b48d48819305a46a48d790192231c3e793dc81932fc45f68651000a34ec2bc86150c261a9404f87cd0f8a1f2c46887b11efe31c404a93991f2e0d941b183f707ea002c00781d503a608b40f18809116a1ee441994c90a3a05dc064810c83c731c41f683f504ea0954313809f0f9a1f143d88f7f2a923e5caa0800f11fe05640bb87aa830b119c25c8667051e13b4883957d0b1e2b920b4c1071a06065414481692a0206146bc8d730986078cac58d5b00ca537a0f1c1851ae6065414481692a0235e433481e31af60d7c6ad41e3a72212b40fb848308fe1d320b4c21f03c6065414481071a062fbc6bc8bf31aca05a4333828f1a762b74133967d1aa1087e0c28d7283c706146b981e31aca0a242478289095a13ac17c86691af5078e1448d5b025a015c46a84730eea35ea0e3c4171ed10616002812d1a76001c0f181c71ab6015c239818483c704b40028d3b000e192c33481c704ba0194b648d7a838f001469d9801000d06461d58370831312fc1514169851e441ca808667012e001406e8d5b095a435451084150c89051e90882d8825b041c6814113941654a44d34107820e3524a5c8288820f044c14480490b1a3f0c12884af2a2a041c69d812d1aa2051c0b48f5b2cfa35a20b4c107071a34ea0a3c5c509da192cb338d72825b0a247e18251095e54542dc91710c9611ec6a84113820e34ec14484af05420f8ca8a8fc311ce0e4438d82510e3a10a4bdf81470cb616ccb338ba70b720b72083c2890d0a12bca8a80051aca35cc25e8580815317148c2409584aa09d40c84005800a071a018c26302ba00c442e87cf22b6078a018c095032a11dc1394005800a090a00ec45709cd0016002818902ba001400e81072a32040c8ad87c910ae00cc03a803104e611dc8e4811309fe05a4aff8366806300141cd8145003a0224a8c818901521704295803109125e347de85630a2a087c83b8ff70259041e0c48005034615e4121824f018e0a1c081915b04c62d3c46487c907961f840ae850930560ba424d81070ffe0fc2143c189003a0014bd897e9000211cc0ae81df012a1424331885902ca206c8d6424f800a0dba121c01d000a12820e3c005015202da0c4d801003902a600e85c1000a062408197b10b6202a20c4c01d2f92001406e815c820f041c0c441918c0215f2032c03b0066356a00ec0a5000b203c00295eb0b8201940e38191052e090c00e4005838e0644002880f30aa459caf541718862) (ReplayFast.packedGroup 6 0x482453380b282335ad402b410b82fe11a2083c00104d2591c0a34103800205f4a578787081503ee0be94af0815033e4d0835b1329031e000920901663d2c79c8a671bdd02de000920900ae02ac79280afac7a3cda052c001241202ccb168ca5196e299c60a409f8356267a04bc32d083a1b9490c4095a4220b5a041cde71da63cc47a2968d1d2901be26181af221d01962579015000a1bf202ac00109720a3c8c9866700aa0b5c00b80231fde2c8a02ac001051e199c321404793162614158897a80635f7400040258ce63aac80b401d812e000200dc26305cd000601280a50002059400d81032972546405b80fb0e1216cc1fb801d0e3a10a45d385b9019e066c0bd8b24803b009429d80a4803700040b28709004a0294bd1815d0076006c12580b6803700040b28709004a0294bd1815d007603746f580fa800302942e280252f46022400082a129720a043348103016601bc00d80dd01f6059c041919509461f2c067881b296608d41b38705038d006e05280252f460572000c0a50036040c00084af0b8a41c40ef401b814a006c24a802500821714bd180310662098c04f87cd20fe0074199978f015e0d8200ec0a50cc60072018c03b014a006c24a8025029202dc04d82630f9a209c33a949b0122192c111810b0569006e05285c5004a5e8c059806f00ca198c01886752a5e11cc0ec80fb016e09cc04d826324d656e43e687c90ce6177427f88430f7e088c80b812128be0bac17e801b06cd00c601881c5004900c605991950f9a1ec43e28f7f027d0096012800501f6011c0598031014a29a40124047806200941b780a504ca05740238103095e09f44b44047814a09940ae968d26d609ca018c36f004a001407d80a5006201bc33380b7006202cc093803100de0294331864b02ca1c2499b803da5ee5bba018c36f004a0294018981325ce040c052866303be09748d487c52f2209ca018c03106de009409b800501f605940ae85b30a1215dc44f87cf014a604c84581028063009411980a4804b00940ae803d0206025402384310076015401880b3018e142405284950cea0464012811d020e118c24d88952b020a1208ec0a5092a199c27785a12bf22254ac08272818f0e4c25e93b080630094023803d0206031c06e8075006202da02ac03d0206011c1e4832300aa121c0594055814a04641e4812b007b011c04a80cf06de02942578509007a0154239922125c6216412c881b21aa2c740f840558a12029425786af26e20a140f887090cb6068458e403d814a12bc21884bd007a125402a92c12bf100f625e8509007a02cc8e4883d10a5011e0528489012a009402386af02060574067836f0a1256ac06e80fa808f011c08180a509120254012817702ba031c067836f0a12171c9f985a51dea059438287110cc63da466b8366808f02942448095004a12bca4a868526e202cc0ae80b706de03ec0b28509008d02560678025012a0dbc0ae811d02060294037805708e60464140804304763e2c048812100e209449f885a50b4e0e2208ed4b9014902560678025014a02541bd836d098600049d98102812b01bc03a80a50232125408f83dd023a0ccc198837f0b4e0004081809504c60b8c8d485c5150a1c3c38387c50a064ab4bc8843712d621a41e9411f80de029424a8119023e040c257949500aa57e444a982d086255fc1d8411f8a12047c5e383688257040c22c93b4804b033c0e48025014a04ac0378343076204b40008102825b09641c980a500de2f5c27f95aa8257072401280a5025602cc5eb84ff025a0e4c12c95ab032504b60528bd709fe5254081812d05820652095c1c902d20294160812b00a2525c27f8195025904ae08180a50906521427f86af058204ac58e889d0e1241fcb8680a5076a59b4187412b82560e220b4c1c9004a02941c98259091e0b0409381f102d2040ca4286af09fe14c4142416983e2169c01a87ac804b02942478025058205a427f84bd086606040e4812d02061abc1c38f0325824b7a096c0a5091e02940969569070e56ac1da412d814a12b4059812d006616840d393f307810726be480a4832b06541e695ab07110656bc2849b0781060605282c10301064e05281032b12123c23a89432f6506060b284bd08661012012c02502d101562d084e8804b13fc0128103014a01bc08c84bd086601541b492c1253900960528025023201ba012c4ff030210cc2d3802527e60db20c0c4bd08660f0401c93b082ef07f40524169814a123c15d41378e120592096c4e90149048e24285f7148204f42b2410787120a6c1e68bc70669031e07d80cf178e0dba04ad7850669020e1398a6702b901be04a80b7014a02cc06381030106025409180cf020e05942df812d000a299c0b3827309ce3ef4295849d00de243a096c1670039048e063810304ba077c32687090166031c8708102820f059433480b681b7234483f8613298e189a04ac1df0ca2031c08182630166456c3e6907f0c261ec446880db012a17443bc40db8d921b2c13a8626812b077c06381030ca231c406381030166456c0ef82630ca21f343d8907f0c26177406d81a30542040c13a8f97012a0a644e8899903a2088c13796a9009a05aa06dc0db03be1944063810304c602cc8ad87cd20fe184c3d88827006637a4384870f1c4a020c9cc83c3020e21e413a95270bc6)) (q (ReplayFast.packedGroup 6 0x5764be18541297502ae00082a115360154b17939100da17c4238409780021174037939104e2000490480b314fa0062037c001241202cc00c803300af03cc9fc4055812e09ec0558055012e0a0c00080ab241202cc00c803301361f2c40d88050f8a3dfc3e687b100aa0a3c04b82a1153602640bd92d12c020d6402b836b00de4e5cac0845d0456099c4d484851fe214bc09f816b26b213241dd406f8002025c055805706d6014490480b3003200cc0bd809b0f9620143e28f7f0f9a1ec4289939708ba0bf42d38c3880af000490480b3003200cc04d87c51efe4b4404b842f04ba000400c805708e6025c2209209016600cc04d87c51efe58041ac817b0f9a1ec402a828f00de03ec7f8946908ba14bc17e826726b20edc38282e28157025c0858018812f0074000801901324824059817f012e02ac256823f230a123c05497a32b06194c5a2816b135626cc057862313320b0c067810f0a965ffc49d40af8002482405980190066026c3e28f492b023d6204fc9a7013e25e2055c09702fe02ac04b817f0cd21dd40be8473016e0062055c0ab0f96206c0578f3128b23ce2057c019015e04747a240af80320474a2c8f4a8157000400c9209276a02aa04bd8010002006404b836b067a000400c809706d6015404c811f02a5025e0008097003216e4bee84ef08e62bdc0008055241202cc00c8033018e02bc04d4103af223cda063c11d0031025e000801902065f7404b811d0002015408197dd012e3aec21986691e6e062479c40979e4a19a400c8099018e3b14bc080968207000402a801901320dac08e805708e6522c000812b02a5025e9da801880ab000404b866500aa006490480b304f6097c38485b316ed03ee0ab8018812f0004147805502060a8454d84b9063a0f440cf91072a02482409c809701f6180c0a785fd05ae55f4323834f081e519c08c414f86a20d4c81a957d0c8e04662ca961d0ac6480c24b40fb803a12ac2c9814e812f00048c98023002e0a3ca8084b9093e45647f7823916460b5a037c0010032482408c836a80ab199c02a4019803203ecbe480192972006407d811b012e19a46f7806f003203ec04a8271000a373c2188ded2e56379a037c0192972000400c80fb0236025c04a8005220e05d40b387091bce01bc6f6411b8492000204bc01901f65574000801901f60a8454d84b9095e025c60a920e812f006407d85c70236006425780fb012a025c0c0411baa5e006204bc0fb0032171c0008019095e03ec04b84ef08e602ec0ba83a504f2373a04bc0fb0836025c0a8800100320b5c05c85c70399025e00080fb00320c6425c82a11536106c18b84af012a00141a985c7012e1d144ce8dee812b00041508a9b0cce0a3c1069193273a5f8c034841b012903ee000801902fe0594044811b01f612e402a8de7260e0c742dc84ed21920cb4a4481819b8a37b4ba88dd880ab00048c98069051e08340bf8089097205f40c2831d07a2127c908805482ff00043db81c0829f05fc000411b800200642bc814f00da23cc49d811b038105fe1478644829f15e40bf818104e2053a0c0c0010bde3eb20bfc0010af2059407d84b902fa17fc6f6814f04e23eb48838069033a4d64b2383df05ae079c1338dc502de07741ba414f81f6376407d81650af205f46f68daf029e000426180fb0032059411f9209016610ccbc88dcf10a600dc94f92e50c1e06320a7c001003202240b2857902fa053c07d84b902ea441c05d828b00d205ec6008db10b8a025a0bec00109720a3c8c9910700d22b9a0bbc60307d5053e3a48579029d05a66f395811bb10596000801902ca5f7407d81670032199c6d78ded03b637620b3c0190cd237ba0b2c0190cce19a40a7c0fb1bce36bc6f68def098605ecac8945881f752e400c4093a66a000200cc0190182192c0b38165000222b424f80fb012643e4adb836b241202cc0bb817d02a6053c636816882fb00042188665210e28040ba8be506120af411582d1097a0a8a07dc0010da61b4407d828f0c9105de000831d260e43e4adb836b097209a41508a9b24220cb4af382f70bba453c8c98153048a05a618394af0455024e00084b900920a8454d806d2c5a54049c8809326120b0c17b8ce32dc90596325816482cf1fb40b2c45d020f096c23d401980020a8454d92090166030400c80052b6e09a43f697cf02ca041c0be840d059e101c19d84771235041e00084b904d2591c90783170836041a0b2c0010972591c2108207269608e490741158e220d7440e88c7113e185c55d85748033045400c8093803a0004a808092822b000400c810305422a6c90480b32b6e0f1c1b5881302a6053c41e8c6d112a371c22e90f9085d024e02484088033000408182a115364c1c18e84b9065a059400c845d21f209ac20795db05b20d141a8811500da23cc3db92d70cfe1a342368371012657f208ac00106d648240598153206e113200cc0010972040c1508a9b063a4c1c196920901660dccadb826908a2484417d836b2c82006487a85dd09fe0d0408a885882cb000408182a115360f1a0aec2c50001051e4798000827f280409f8f89052a51641cf413f85a25164184410b8132042a09bcb110eca04dc3b48761175504de3b28bad0ede2f0a07dc0fb000104b601981a68257082c000411f800205fc08e82468217042c000411d8002) (ReplayFast.packedGroup 6 0x1740598033000a00b46f4405181aa0daa024c259047d00362e287a08003000400682850c963f0c85f88e703b601d40249515014e044c147805100aa041c7584055816a09cc1bc8a1513fa284c3a7981a80a3000400682851f8642fc47381db017a01d40249515014e044c147805103ce07145624051814e00042dc800d09ca3f0c85f88e703b601d4024951502260a3c0ef8019015201542ab805080ab01d402a40a983b601d4076805582364e2c09d8a1e801b3f0c85f800111ce076c03a80492a2a029c089828f22e24f6c2dc8553012a0df411d8edb0e360412000c0751f860124a8a80a7022642fc054800d012a076c0d7800122e24f6c010854708e615542a980ff06fa07d411d8edb0e360152054cfc3009254540ef82510b8a45c405485dd026245c4128864b08f63c4478e84bf08664bfa054c5c522e213a402481df00ea3f0ca8a80a702260a3c12890bf0112006407280a9026203dc2a680c701ba2ffc146815302ea0e0c7838f111e3a09d421889ce81cb02bc0a78295045a09ac1948315018e039412540a98b8a13a48b8864b015e01d47e180492a2a029c089828f03be094485f80890032008403590f502ae02a406380ed00560cb406e877f0a820464098819908f63ac20ccc1991e323c1c7888f1d097a10c40bd931483330fbc1bc8a130ada2822098c64b08f6090208cc20d0b39044e0ea8fc90e3a160c38f88e70d7a031c055815703860a52082d81b13f902d61398f1f142a284c3a78112815354540248fc304b205f412d88e7018d029e09890be80ab450450986091419014604a8ac4803312b40cc8055016604640d180191f6e46fc0f5848f230a02a4a42854b03b6545408d401980a2006408e4051af46046425680512a2a02a405a40518332014400c81190bba12b40538dd90906081ca4b853509fe00c40828de70c964a748529690814f006408c805501663674093803500a212b4219848f08a613fc2988def26e237b425f844480335e8c00c9801014d006608c81932f0a0062053c4ad00a2123c22984ff023201540598127091e046402a80b30132068c0cc85dd095a04b40d38531003601bc9b88f588033123c02a80b30332177400d84ad1d3a4dc474d40018032029c0004191867e000200ec01d03210a661888000852f006417241138032044a14ac01906ee0002149c9a500010a4600c847900010436086800080c70074031400d8032003208bc019022d082600c820882bf00640af405f8032017a0fdc01903f50a3e00e8438835b06b4000414d80320532146c0190c510a2e00e865285131cfc0004287803a21aa043c019010d0a163188000846f006411b4281ad16000213fc01d096d09f649d800081d303a4000427380320fca058c01d016107060e0800084df006480c426b803244c200ac015000109a600c8f9884cf007436b426580322ea212dc01917f5096636e8000849f0074354424b803a14a2124c0191569091eac38000848b52740004243b0aa0002120c0191dbd08fe00c911684770064781423980325ef211ad7e30001043e0878000846752ec000422dacd60002115d3070001087e13f8000841b4a84000420b803a572a103d469000107f600c86c500010356000801901a907deb16800083e3483c00041ef9fe200020f1c01d0c79077e2c6800083bb4e4400041db803254a20ecc6f50001075ea62800083ab007434d41d3a73a000205ec0bd000107268bc8000817f02fc00041c7a11200020e2c01920ed06be00c866c80d701ac000406980d200020d3c0191df9067e00c8ea683370064338419780320f3a0cac01d0955038600e80e083270064736418f803219ba0c5c019053d06261498000830b0a4400040b9817200020c0c019084505f600c842882f300642154177803210920b6c0191dd1059e00c828c82cb0064137415b80323bc20abc019048101860308000805f00740174153a20e000205dc0bb0001053e7d68000827f065c000413983160002095c18f000103ae00c80ea823f00646d1411d803236f2036c06d0001046e00c83f3130a281c03b89c4823312b4bd484ad023246fca8a97a302d9046608c8dae80ab124402a4119803212b4bd48ea9095a5ea412a823f0c9602a424794b70332177476d8b091da5042e00c8ea881f7007423740f380024b242ff806b1f5902de0008019016d037600086dd2c961e841f39106818f000400c81ff250e075c1bb40b78f6645441bb40af8002006418f40ab800201ac1088fac814b0f5c1ed81771655025e00c8315064210aa04ac01d0002288416691068127006412a8f0280df37bc7ad812d1db50156000804500c212b45eb84e90a96022a00cc05504ba006202ac001012e015400c80dd00de025425c97c90b8e046c1508a9b241202cc019809901421f1479b80a50986483c0499198812f015400c80dd00de5f240028f30812705d4475406f80020154037908702ea464c01080190126037412e809711920cec22e8733059d024e000805500de421c0ba9193002e00849ce82a1153602f490480b3003200ccbf1813d0126094405585d301421f147bf9051085d02ae000809304a201bc843817508ba000490480b3003200cc86080a0812701bc02a82a11536024a04bc35d02f2056a037c00100aa01bc1508a9b012e4e44b178151083602ac11c97632912)))) (q (q (ReplayFast.packedGroup 6 0x5c146f783ff1b8a17ac0058293007d002e08e8113001e110420c80d50b963f7c00e90d10f9a209c0068105284a004c00589f501ae0adc13a8e9a803b45946ce4013888203542e584191fbe00340828373023a068c3a4811321a250943e687c90f7e004c4fb89d3001604849e583b30ada27ea005c7c90f7e1f343d8803700f6405c0058f971e91004e2f0832f05de20ac41688b510924e241fd830d06160f14179901701b63d22006c00f000a0144082815f0226004c07985c706e610c40d1811d05ee0bfc016800d002e07cc0a780bb045a0a541388175040a012c4ec827921a21f343e289db138227744138227003a275c15b84192e022b2c32887591eb9007608e82b113be06bc2708749003a27541e183fb1096213445c88ab10e24ab41f8401388ee02b47a480131e890036028815f05ee00b417f81050b8e02bc0078005023a009c0d7800d016e17742358b650bd2012c29980d108e611dc2ae820b1d0e0484038400d8b8e1064013815f05ee00b417f810501e602240578005075e0eb41cc8291039e05d40408f75170e0034367877f0a8a15440e3870300d609fc06180ab2a8602b2055c5c7154500362e3808909ee003405886d10276071a040c4e10ab200340c886f901d1009e0af82f7005a04142e3800509de11cc01384190096177405b83af075a14143d3404b806e4944224816910a5009e17f82f70226001406e901d004e17740fa925116e637ba016c0ab0165009e05b83a1075a2b6200ac2fd0049003e00080d506d6000400786ed0059003e000827b0002001c0ce800f0262070c00a843f0505005606a836b09620054003803508c2094c12383a3160a07945ac847300b613fc3cd9268801f000400381b9033a00040038167023a003c0e28468801f11a4003822301aa0dac098804b02ce19440c78473004e49a43de87c10102205441387792dba003c0e8845d04da0aa40fc4027800e016c013418f82ce194411180d506d61d24258804b08aa52142ee85e50412063c12984610392208c0aa96dd07d2117413681970a96148c90141c9a57a059a0e2c2750ca20ad44118825102a1efc4448778814b02941ec82808387001c0dcc1270261067600080d503460dac0b391bf1f6e076c227819b141e08dc12f410786ba1c4410184268003041c2578089000201840c281a7017608b4a5b832b0339041e257950708e608f432586851f82253c0028019020e3c647838f111cea12f462a411d823a095c0b3411d823a09447e1411d84ba04720d3c06103160614021815701750236030818b030a010c14a82110119047612b811c833f08541a980b28333077431b8292832f294452782b11495012600289790092267a066c4bf0199064e3e0923e81ef013407b80b703c2031a0c5c061029d055e0468b8501150556328827504ae0ada03ac07502a902ce03a81568117022c059408d811a02ca048c0910165061624a80b282db124c0594149829202ca0afc15f0165011602280b2808301040594043808602ca030c061016504be12a812e809f013c00f415b863212920acc1d703d901c600b8070821b043400f405580aa059a052c3210149023e04780a880bf007c02f406380c60a2a0a6d06f003d05063bb8cca827701ac110408b80c2022a046c061011904d600283948263007c217412d803e0c2208fc01f05a9046e00f82bc82330f6c08bc34b02f104562578000822702fc0b381dd02260a4c244863709de171c0bf4113817e059c082c48903f903de02680b703fe0bf40b240eb8baa17a2074c6fb0329032e01080cb04f9018e03182988193162c2c781e302a502fe0b380c9095e02fca8c80008193047406480bf817e064a064c0e9019200140d340c982b612f406480a881d3056c08580a9232a1f243df90172d7a11dc93595b909fe048411185dd232a1f2c40d87cd1086517c17582fd04820974388838f0356371a072c29d23290376770955702a502fe05480dd01ca056c23b80be81cb03740ad80d302ce02a424392cb023e01940cf40dd800a069c0b380dd095e57dc054872122ca246c120841904750376054815b090e047205fc0a92442216440d965d021502a60b6801902cd015e0ba8146809f072489083f90e6a06140749808803f007c06a836b009e07ec12381e4809f007c0f2804f01aa091c1b5404f809e035402b836b03ba05343a48209010e18dc2428232809f035402b836b009e02a400f8bfd0462122c0039195025a202c3e287cb09fe11747bf880505fa30e202bc00503f6015c028811708f604d205ac2fd077102a602b80c0814f001c13d409d80da0274216802e813b01b452e405d82ce017405980050919015e06a805706d5007e028801f00af12c47df802d88ba59c408a401f818200b413d80070066116c02b8167005a09ec00380330132045c04e87c51efe02f4219978504be029c14184bd003d029e06a836b0a26094c23087350b7606e40ba820d11d20562016c0d506d600b43a480050866116ca318893010e117432580a701d61c4405f8140814f01740598033000a00b43a480870c96224ca65845c805b035400280a9014e1c2405a802d04ae065a05ac00508661c240168197070a196c25e8128805b0014219845b28c6224c07580bf005a0502053c25d014d02a60cd8086814f017405980050e120154ad3818a80ab) (q (ReplayFast.packedGroup 6 0xbc9428069030501060c28040807f0244032803900b200d404480190e92018c04586d1012a037406b8743034e1a3c33e803f0ebe13840cc84e328ed00fe0ed8269007e00bc1a680cf0912137cbcf408b80c6019401c80590e920cdc0ed8a7080d301dc051899080c7019400780590e920344031816b0115018e08b8749006a016406886cf0122019401c8063001e022406e80bd01ae0cb40b58069021a053c05d81f303c2093a08bc3490e920164068809100ca018c007816b021b1d241dc8feb011503461a7803e812301940078059006a1d242dc80d501a2269c01f834f0c3d019601c8063006a0ea41d980650b72267c4d3875d0ede26cc0a089ae80cb018c01c83b3075201643a480c900ca4b843a480350192024427184e102860154067810f06aa01d2048c03500c2061405d822d15c24d6c02a809080cb07543a4803900c60ea406484b507662b82031c7490e3a00d43a4806301ee12bc032809481ef059401c40d1806a16e45bf40638e9201640be800f02e6022a02cc039006a1d242e3805900c601ce38e80eb016d018e02c80350b8e001401c8749001e01cc06483b300c626cc3ae89a680c700d404485c7039e072c0958acd0d9e04f4035814f04e21564277864b02a20004054815f15aa0344031407380b200d42e3800f000a02243a4807315da04dc04a80dd01e613840cc8151040206ec2b14073806a006400080590b8e00e400280890e9202dc06e80f303a60d4c371834904721d0c34685e9250e053c31c806680b300d400085c7000a00e4044874900b203dc20883a901e603c4367823500e503ce00286d101e503de02c80390e9200d412c85c702ee1c741a780f101d7001404a84af02c9016601a80050002006402c85a51e61016601a85c7000a06dc05d8023037e1d2412c8039074e05dc1a78147002e0a1c18b871d058e0064075855f0cfa2a9402c40eb8e9200d412c8265003214cc27c86810d1e2a9448e84e1032a03ac94340f3846a0372074c00f02c9038e32d811281b70ebc1d9822b01121b4437882990e2e02f439e86bb0d720cb407e83511591035e1f3818902a50326aa2897502a502de05b8a1514261d3c50540b7816e290c3b48a30816f1d443ae8a2e811726cc4cf8751136101060a480410115018e01a8001000a022400c8c071b9a08d43928dd080ab02243678353005a069a01cc03500c6279401c89d70eb61d443ae875713be278c4ed89e1231e155c27280548073018c4f28039006a1d2401f802f069a0d3c02a89e10ea61d544ef84e513b5018e01a874900c600f601e809480c700e401a874900c6277c27080b713ae046401f834d00a902de01a806313be138c4ed876f0ed202da031c06313ae1db43b380b793c205044f14063807200d43a48249023200fc1a689e100aa1dac26f89da80ab25f44e089d900ee024201ec06301921cf427682670c72164c0a94039806a022400c8749000a0004054803913ca1b447f580dd03a608d49ba89e3117e10441db89d7068a0d243b1822880731c8c05b85c7006b003c0b38709006a047c131978500aa046a01ac1670cb6003c01a803d087a00e40b0403d8e12059c32d85b3000e0fdc093803d036500d638481670cb6003c002811d006a16947d080d6806b001409a83bf006a176206bc167077e196c0d0910e81ab00140b54067941e019c3b48a2a81a300cc7d240c386320c940bc40b793b627943aa875d0e9e27844eb8c0d13c502c678c80311e2102be091812b050102ae0078dae81470dcc01f834f07420ea44c6898111c6263a040c25300323292039c01913663ce479887251e6d01c606080578032373a025c211016500fe12c8178805f096408b402b805a0d44786401ba75206bc23685648003000401f80890b8e057c089915b04c61f3483f801b0bba012c0178057028a084c03880e309fe57fc0158165046a0bec7d54071800200fc025802f00ae0224677810d29ca3c7a02bc15f0226456c3e6907f04c6171c02b80710a12568424d84732e7a06642774071a3a63a7202bc15f0226456c3e28263000a19d407184890a123a1cac08e948097057c089915b0f9a41fc3e282630b8e00ec00284310ca2532c956975302e23c647ad84191fbe3d1474a8057119100be0af8001007e044c8ad87c504c6012c74d802f09fe57fc0ec8f1c805f171c0a2804d02be044c8ad87c910ae1f147bf803b088e472423984ef051202240d78f49048a01b4a7d817516b600ba025c15f090e04147a4401b82be000401f811304c6171c044973500361ebc051847309fe13bc099864b250615b44ed8a2903d6271c03b898902a2051411a8e9a807f068c006815e804f0004006c01d022600646d780270c360034005c61b006e0474328800b21d1009e013810503325712013cdd91bda305405e81d30b8e11dc01b8431011208d408e8de72b0212f4429886d004e111c4318def09fe4eec28c815a804f196c094401d803a00146d7402584460484668401d800a00c476284772dd60014089825524a21774a1284ff2bea1f243df8ec5202e3644012812104460bf455881652081004e12c841f03e1002e0078441001a004c6ec805b001636bc6f685dd006e044c3f180731b3a371402682fd01ee110c0c94013820a0352006c47303fa02b2005c113001e37b432880d5086200146f382e10986) (ReplayFast.packedGroup 6 0x294402580ed1695019e00883ef176e2e3c02582a5173e079c5b4406380c6079c0328aad054a2a52032c2af05562a0a031c01107de018c1558a9d00962aba031cb131572012e00b8b1e808f012c020402f80aa000c02087eb017e0fa42e2921b0112004403187a5005e0f9402e81ab00ca01a405c8067008d01a600881a907d215ba033c0e1042e4a12032c3e915b100be008800300821fac05f85c522e20fa4017403b87660192017ca6f00ca0ecc01782ad007501960d1816e80c7000c02087eb017e00442e283e900c5015600180410fd602fc02a804b07d217143d3801100c701740d5949b0ab2011a02ec9c7056228aa02ccaad01c2295202ac18b005a0fa43f5818b138602fa01dc2a5055e2cca013c1c10a4e1714044866302b1000e00185c50022000c013800f0076006402a8d9d024e1f8c23980ad0cea081c0a380311bda14640ba96ff1bcd015600780110346000c013811300760064afa87c50f921f2c7bf87bf0fc2206c02a805901060afc00883e91d0e405c09080d5013d01665e380e51d0d0156001806d052612240ee821d0cea0a5201dc1130032373c73e812704c600ec7928147006205d479885a709b900ee08980191b9e39f499c84730cea120479b402b811200642e28185034e19ec34485170265009e00181850cea0232001c003001e005600b8dee8013005c74e4003802e0054008823b004e3d6c9da87cb10361f243f087c51efe0fb41f783f5012600ac74e801704764ed43e487e10f7e00ecad985092e6a049cb46800301be002406286ad00f20bbc112882b106600c465f402b857e005c0448c4f034d009e00a8011002e2f1c74e4015803200440d1808e802300540138011002e000400c8f38802300540af801507d200ac0a68015000a009c00c800107d2172c015805500b205d40b180a904aa46543e2805d2a8600240088f37004e00540008055232a1f243df80a90056058c12a80990cc65c840b2847313be0ac450b405d8152041c78c4059828a0732015c015004e000402a83e90b96006401581cd02ea02a4131956e8057009c00c8015000201548ca87c90f7e1f140198121005606d40a380bb00a601ec23997211e4a198c081402b804e00542e580590056265202cc055002a009c00080a9121a00cc00c800507d2088c1568ad90142198c3e28f37255a3cc202ac00f00a9015e00b8f388037051c09c806d045a07742e58089003200142448293038254bc33a821d1746149c09e86e52472006c23280f501ce027202ac027002a000402b4027804e010e00780c0804f009c00a8131000a0a0c00b908b000a021c0cd83e900a2021401ec03d0f8a56040f2403d8b9201b40fb8485046602bc27f93eb01b23bd2013c05d002b09ec05580191d7600f402184730912042c12a92510bba509427f80272dd651143e487bf002a3b12021c10b007a00fe00b803f1db219d476d403f84aa51143e28099003a10c49568ed2807b061403080bb031602240218c6702ad009e085827b004e171401a4027802e009c76d4035802e3b6a013c03500323aec0139171003a3b4c6d7825521a21f14ac0952f1d89009e32586631d62009c13080191d7a5e3c46387cf21a202aa013c0372996009a01ac035007a02640b280411d6200d401e809904c2568a01ec00f180202240d340359d62098401a8039801e10f201ac11b021246a2017c02f0dbe0ac4377402f965e2c9c1558b2880470b2cb5e402186420c4c0594017823a00d43a48039005e00f4010900f002d008604480eb082203ca00bc03d0e9200d4017803f028a005c0b183011596171c0784017807a00e43a4803504b2099401785c7007e05140008005003205dc1a780f1036e051c05d8021002e008c07f82870a6e086c798403d807e00bc01a85c700721d247ef8072805f015401a802f007e00e4044874900b2076c12c80970186403c068928501fa151c01a874914e200f4270821880b3015401a802f007e00e43a4806300b21c741d9804d037a032c2dc81430a9a156407e4063805e00d43a4803f0082003c0318553016e00f4270803901ee038c0334055805e00e43a488d900aa5544031c0350e921d7c19b84e1007901561d0817c805f003c01f80390e9200bc068806300ca032c02a810f0aae154405b822f2aa2040400b827c80ab00fc01a8041005e1d24068806300ca00e402a8069016e152446c803f01961ada034c22f019d019601f8039006a1d242dc80b7170e08bcaa885970a72151407e40638e9200d4017803f008200e402c80630b722e1c07b805500ca01a42a2813f0b3101a602a86cf0112006494280bd0e820bc417e804d018d01963848a1f131e01dc4e640638d9e022400c80cb01ba02f406b92850e862ac42a4853909de2e2c1788639043e053a017c035007e00e40448749005e1b4402c80630196025406e80bd01ae4a143a181650d1e0bf40bf941903b61d7c27186390ac610040a94063805e1b4401f8039006a02243a485b901ee018c0ed8259012e0e8494280f90ac6165405d4063807e1d2401a802f01ee16e4277803900b23dc405a80630b2a158c077855a80c7090c137815280b3032406d871c805f00d401f80390e9200bc02c8143159e16e4117955109c6032c07d804d020101661d4817c805f00d401f8041007202243a48a1d066e09640be80970186))) (q (q (ReplayFast.packedGroup 6 0x9e7a4801f8ca2019a00dc48700323a6a001c00f002e01d400e87e31b3a000c28c801b0862005c6ec8ded097e5c7cb09401b80060134000803700b201b439a85430a6e150408e8ab1120a2bbc01480a50e0a0a5c41f85dd164604440c040038026000c6b7849d00c9000e00b80bf086237646f684bf10ee20a40014019802e11f405f40178226005c00c8035000200f200cc00f003207dc00d8daf007e010a00bc01f0062006440187c722b643bc007802d002a009c00b94b31b8900b600f88030f8e456c016401f823a00bc00f802d803200b400a81af00dd00b600c8031002e01cc2f5802d07fe37b2016c05300c1005e00b8de70026014c02f401f805e00b48ad87cd006241fc413801f006601ac03b827103de05d402b85a700a23d64a12856d27fd00be016804122b61f340188827006609c40f7817500ae169c0178016808300b4018800f00fe599c6f3402d8c9600b4020803c805b00c4328802d1eb2011e2d3817b00ad00b6031864b003201bc018802d0082005a016c5a7008e015c0ba81ef04e201ec388807f22b649443e68077005901fe00c8015004e371203dc5a7303d018e325801900de00c43048041002a0b8c00b40418032018a017c01900d900b6413802c8023004401740078082001a013c027000d00ae01580068037006c003403f807e001a000c001000d00360068006803b00740034079894e069c00340038006055203ac0110159005e00b8f5a80e70a4c003406fa7b6001a036c675000d01ae00181ac80d3129c3ce4067800631c2032d071000d018ea4d800680c3609c00340318062001a02fc4e9000d017625390b080b3198c0034057800606c202ac003071d014e257800680a30044798404b80223c92024c0111cf9011e00181b2808b004479b404380223aea01ec01100ad00ee00b8cee80730044783403380060ada016c0030565007e00182b88033122400340138b8a001a008c019000f005c00f8011000a00b401980070072003c009843a8073070c019c02d0022001401c402d802200140538011000a09ec0dc801f0022001404c802d002705ac009402d802e097a009c003133e00441158005003e01244bc841300e9004600780c10006004c008827b02620a0c2d382768027005c10480bd010e01440cd808504a6004c00b811d04120044043819b010a010c8688131007a0a0a008c01700a201840438085029e02ec022800702be05b41fe81568007005c001825f005a00440d18003001e007c0b5402d802e000c0078033010e00ec01687950f061e3c00b80030022059c007800707da0fd44868979306a26cc4d8812711ca047c09688fb00be17b49c7403b8022000c003816707de007c0d1810f00ea1b941a382c88067005c0088003000e059c1f7801f03460fa411585bb02d6027c03a83470dca2c82016c01107d2027a012d4450f92215c3df803308ee405c33991c9004a4942010c0171e95002e0198023031a405c01291c88007002c0088003004200b41398017047601048ad87cb100a1f147bf8f4b002e0bf402696c30082068c0188f5b00de169c27f8c38805b005c005823b00060104010915b0f96206c3e487bf0f8a3dfc3e687b10066004413983e900b6013417e803b00f20ac4153802c8077000c008827305fa013409081ab034a1bda016c2630bb201fc4914021802e000c008800b04e65b0c6f7400b805a09c4008800300820084331811307de192c2e283e90016456c01d8f1d0716012a01dc04104c6456c3e6804d0f6241fc12696ef00fe0d6438280b48017004400180210cc6010408980190346011c6f681051b9e02b4005402d8022000c02080210cc6044c1f785c50032068c016814f03ba014c023803b00aa373c6f680ad086200dc26192fd00f50156008803322b61f243df8079054e169c4f74047822a010201dc0410226011c0188041003200ec6e78ded1bb210c480b84bf25f900ee02080190066026c3e487bf00763cdc80b8f48807700ec025c019016205c478340479e32379c7ac803b809a0bf4097402f898600cc04d87c50f9e5e446418f24805b00bc00881ab000601042e289ef005a1622017c12100060fa4372802f05f60d5a017c6e5000601041a28113000600440d585c501a60fbc0234021800601043f580bf005e0ac415785c507d2008437287a7029600441f7917101a601544c6804b148a00ec0cb404b868a012c4c0405580220fbc00180d3035601741a28047945a012c4fb402f800600840a580110b8a262c0d58a2a8043000c02087eb017e0fa42e2921b22e2022400881a300aa00bc02380630f4a067c01080b300d60c9c107815d0af2019402c82a500d2019c0d58b6920622bea033c0110346019c52440698a8a15642cb849d09cd019e070816f0766294202cc011171e06ac02c406580220fb41f783f501a60abc1558067035601a4036806501c22932036c2ab00220fb41f783f501a6079c03682ed153a0384529406d802e20ac47d86510e5901a655980e114ad019e00b8b93167e2e340f3861d0af62dea031c003005e011c02a801100821fac05f83ef0b8a45c4069877700c6019c15782ab00d22e4459f804b03ce2dea034c00301a600440d5803b1686293402580ed1671019e00180d300c600441f7917100ce06ac01d8069054a07a452a804b01da2df2034c0d316de) (ReplayFast.packedGroup 4 0x4ce47c78223009200e4027860300d201743708aee8007005c05f915b0f8a0004025958100a100060018011002e003c0008dd9001e000401b843108ee379c25e865f097a11dc02d8431001e003441d886108be146ca5280370f7a01f42d38c110c3617840058ab70e0e527a005c4ff0bba003c25e8431044620dc00692cb1b3a1eec44a9017296604849898dc48003005c05f915b04c61f343e287c910861efc42b8001090e560474a800b05d60bf40148f188003005c05f915b0f9620140008ec5008e3d12008c003002e004c00c8f4500223d2200cc01901ca3d62009c0030862005c05f80130036003c0068de72596169c6ce8187009a371417e80cc8037003c6f64013801e005c6ec4003802e02fc001915b0f92215c3df87c51efe1f343d88099003a098c2bc80370036186c03684730fc61124a1285e10bbe14040138023202e089411381250026312493191568027000c00b80bf0af2006c30d806d22b61f2442b803708e611242f085df04c6509428080270046088c02c80130ef61efc005830300d2013a013c017017e456c3e28f7f0f9a1ec41318037086232d465893b108065afc8ab401b8006006c00b80bf22b61f2442b87bf0f9a210c13180270032002c17582fd1e3a00a63888054804f005c01380be8037005c05f80030036)) (q (ReplayFast.packedGroup 2 0x121c004400b800200f2002c017017e000c1318001000a5efc38e80e913c5001617e8017017e000c13180010042009401e4003801e0054000c00f000600040384003802e02fc0008003003e0112001c001002e02fc025805b00060014021808122b61f243df87c51efe1f343d8805900da1cd41d18473142e) (ReplayFast.packedGroup 0 0x400180070055000e000803b00f1000600b80030016001400080210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45101 : (runProg 6 (evenMask 217) (s45101,get4 s45101 0) p45101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h14 h21 h38 h46 h52 h54 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s45101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z934 82),(R (R Z4842 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1632,Z6044,Z1632,Z1632⟩,⟨Z2646,Z7051,Z2646,Z2646⟩⟩,⟨⟨(R Z167 u8 8),Z3692,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1164 21),(R Z5087 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6487,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2933 121),Z7256,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨Z1352,(R Z5177 u14 14),Z1352,Z1352⟩,⟨(R u46 Z2122 46),Z6726,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3150 121),(R (R Z7683 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z733,(R (R Z4738 u8 8) u72 72),Z733,Z733⟩,⟨Z1511,Z5519,Z1511,Z1511⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z4867 u8 8) u72 72),Z985,Z985⟩,⟨Z1652,Z6129,Z1652,Z1652⟩,⟨Z2815,Z7118,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3750,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1201,(R Z5104 u14 14),Z1201,Z1201⟩,⟨(R u101 Z1893 101),(R (R Z6554 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2949 57),Z7424,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,(R (R Z4008 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1387 91),Z5215,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2194 u44 44),Z6754,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7733,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4758 u8 8) u14 14) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1537,Z5651,Z1537,Z1537⟩,⟨Z2435,Z6916,Z2435,Z2435⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u116 116),(R (R Z4902 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1712,Z6202,Z1712,Z1712⟩,⟨(R Z2853 u103 103),Z7147,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z3813,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1232,(R Z5131 u14 14),Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z6600,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2981 121),Z7453,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z602,(R Z4122 u14 14),Z602,Z602⟩,⟨(R u27 Z1404 27),Z5427,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z6819,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3259,Z7774,Z3259,Z3259⟩⟩,⟨⟨Z819,(R (R Z4784 u8 8) u72 72),Z819,Z819⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨Z2470,Z6982,Z2470,Z2470⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 Z1110 54),(R Z5066 u14 14),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1788,(R (R Z6333 u52 52) u116 116),Z1788,Z1788⟩,⟨(R Z2884 u52 52),Z7200,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z486,Z3840,Z486,Z486⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5156 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2049,(R (R Z6693 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u108 Z3090 108),Z7642,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z708,Z4539,Z708,Z708⟩,⟨(R u13 Z1457 13),Z5471,(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨(R u108 Z2273 108),Z6848,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3276⟩,⟨⟨(R u82 Z914 82),(R (R Z4810 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1592 91),Z5994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u54 Z2558 54),(R (R Z7012 u52 52) u116 116),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R (R Z4850 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z6066,Z1640,Z1640⟩,⟨(R u54 Z2764 54),Z7072,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R Z188 u72 72),Z3708,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1181,(R Z5091 u14 14),Z1181,Z1181⟩,⟨(R u108 Z1849 108),Z6500,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2937 121),Z7263,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3976 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),(R Z5182 u14 14),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2135 46),Z6731,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u54 (R u46 Z3172 46) 54),Z7695,(R u54 (R u46 Z3172 46) 54),(R u54 (R u46 Z3172 46) 54)⟩⟩,⟨⟨Z749,(R (R Z4744 u8 8) u72 72),Z749,Z749⟩,⟨(R Z1521 u14 14),Z5538,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2406 u45 45),Z6893,(R Z2406 u45 45),(R Z2406 u45 45)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1010 u18 18),(R (R Z4883 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1656,Z6137,Z1656,Z1656⟩,⟨(R Z2829 u53 53),Z7126,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R Z297 u72 72),Z3757,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1208,(R Z5109 u14 14),Z1208,Z1208⟩,⟨(R u101 Z1903 101),Z6566,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2953 57),(R (R Z7430 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z582,(R (R Z4022 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1391 91),Z5316,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2200 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3233,Z7740,Z3233,Z3233⟩⟩,⟨⟨Z787,(R (R (R Z4762 u8 8) u14 14) u72 72),Z787,Z787⟩,⟨Z1541,Z5737,Z1541,Z1541⟩,⟨Z2443,Z6937,Z2443,Z2443⟩,Z3317⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3615,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4917 u14 14),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1735 u38 38),(R (R Z6219 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2858 u103 103),(R (R Z7163 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3818,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1240,(R Z5136 u14 14),Z1240,Z1240⟩,⟨Z1983,(R (R Z6614 u52 52) u116 116),Z1983,Z1983⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7460,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4134 u14 14),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3264,(R (R Z7792 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z826,(R (R Z4795 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1560 27),Z5872,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2480 108),Z6992,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1133 82),(R Z5071 u14 14),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1812 u103 103),Z6342,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2905,Z7230,Z2905,Z2905⟩⟩,⟨⟨Z495,Z3860,Z495,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5162 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z6697 u52 52) u116 116),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z3105,(R (R Z7648 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z718 u77 77),Z4552,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5490,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u101 Z2316 101),Z6855,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280⟩,⟨⟨(R u82 Z921 82),(R (R Z4814 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R (R Z2588 u116 116) u118 118),Z7029,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),(R (R Z4856 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,(R (R Z6085 u52 52) u116 116),Z1644,Z1644⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7080,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z192 u72 72),Z3722,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,(R Z5096 u14 14),Z1193,Z1193⟩,⟨Z1857,Z6528,Z1857,Z1857⟩,⟨(R u121 Z2941 121),Z7270,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3983 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),(R Z5186 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z6739,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u54 (R u46 Z3178 46) 54),(R (R Z7701 u52 52) u116 116),(R u54 (R u46 Z3178 46) 54),(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨Z759,(R (R Z4750 u8 8) u72 72),Z759,Z759⟩,⟨Z1527,Z5569,Z1527,Z1527⟩,⟨Z2421,Z6900,Z2421,Z2421⟩,Z3305⟩⟩,⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z4888 u8 8) u72 72),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6155 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2834,(R (R Z7133 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3776,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1219,(R Z5113 u14 14),Z1219,Z1219⟩,⟨(R u101 Z1938 101),(R (R Z6585 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2973 121),(R (R Z7440 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4032 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z5327,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2214,Z6782,Z2214,Z2214⟩,⟨Z3240,(R (R Z7759 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R (R Z4766 u8 8) u14 14) u72 72),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1545,Z5750,Z1545,Z1545⟩,⟨(R u46 Z2450 46),Z6945,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3326⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3620,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1095,Z4962,Z1095,Z1095⟩,⟨Z1759,Z6301,Z1759,Z1759⟩,⟨(R u54 Z2863 54),(R (R Z7169 u52 52) u116 116),(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R Z455 u77 77),Z3824,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1249,(R Z5145 u14 14),Z1249,Z1249⟩,⟨Z2019,Z6623,Z2019,Z2019⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7467,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4156 u14 14),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1428 91),Z5444,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R (R Z6835 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3268,Z7810,Z3268,Z3268⟩⟩,⟨⟨Z830,(R (R Z4799 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1571 27),Z5960,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2497 57),Z6999,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z5076 u14 14),Z1148,Z1148⟩,⟨(R Z1817 u103 103),Z6454,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2911 u116 116) u118 118),Z7238,(R (R Z2911 u116 116) u118 118),(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨Z1330,(R Z5168 u14 14),Z1330,Z1330⟩,⟨(R u57 Z2067 57),Z6713,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),(R (R Z7656 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4664,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R (R Z1499 u77 77) u85 85),Z5504,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),Z6862,(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,Z3284⟩,⟨⟨(R u82 Z925 82),(R (R Z4822 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1621,(R (R Z6015 u52 52) u116 116),Z1621,Z1621⟩,⟨(R Z2618 u52 52),Z7038,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R (R Z4861 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z6098,Z1648,Z1648⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7110,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z247,Z3745,Z247,Z247⟩,⟨(R Z1197 u85 85),(R Z5100 u14 14),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),Z6536,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53)⟩,⟨(R u121 Z2945 121),Z7286,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3992 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),(R Z5190 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,Z6747,Z2170,Z2170⟩,⟨(R Z3206 u118 118),(R (R Z7723 u52 52) u116 116),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z771 u77 77),(R (R (R Z4754 u8 8) u14 14) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1531,Z5581,Z1531,Z1531⟩,⟨(R Z2430 u103 103),Z6909,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1026 82),(R (R Z4898 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6188,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2841,Z7140,Z2841,Z2841⟩⟩,⟨⟨Z343,Z3787,Z343,Z343⟩,⟨(R Z1227 u8 8),(R Z5123 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1961 37),Z6594,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2977 121),Z7448,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4044 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),Z5418,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),Z6788,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3247,(R (R Z7765 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z807,(R (R Z4776 u8 8) u72 72),Z807,Z807⟩,⟨Z1549,Z5848,Z1549,Z1549⟩,⟨(R u108 Z2466 108),Z6974,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1103 21),(R Z5058 u14 14),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1763,Z6312,Z1763,Z1763⟩,⟨(R u54 Z2873 54),Z7193,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R Z480 u14 14),Z3833,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1253 u72 72),(R Z5150 u14 14),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6674 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7484 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R Z4180 u14 14),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z6843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3272,(R (R Z7844 u52 52) u116 116),Z3272,Z3272⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4803 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1585 91),Z5989,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R (R Z7005 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3388⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3682,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1160 21),(R Z5081 u14 14),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1825,(R (R Z6477 u52 52) u116 116),Z1825,Z1825⟩,⟨(R u57 Z2929 57),Z7249,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1345,(R Z5172 u14 14),Z1345,Z1345⟩,⟨(R u121 Z2102 121),Z6720,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3142 121),(R (R Z7663 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u13 Z726 13),(R (R (R Z4733 u8 8) u14 14) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1504,Z5510,Z1504,Z1504⟩,⟨Z2382,(R (R Z6879 u52 52) u116 116),Z2382,Z2382⟩,Z3292⟩,⟨⟨(R u82 Z930 82),(R (R Z4834 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1628,Z6029,Z1628,Z1628⟩,⟨(R Z2641 u116 116),Z7044,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z935 82),(R (R Z4845 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1634,Z6058,Z1634,Z1634⟩,⟨(R u101 Z2738 101),Z7052,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z176,Z3694,Z176,Z176⟩,⟨Z1167,(R Z5088 u14 14),Z1167,Z1167⟩,⟨Z1845,Z6494,Z1845,Z1845⟩,⟨(R u121 Z2934 121),Z7257,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨(R u82 Z1353 82),(R Z5179 u14 14),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u46 Z2124 46),(R (R Z6727 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨Z3155,(R (R Z7684 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z737 13),(R (R Z4739 u8 8) u72 72),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1513,Z5521,Z1513,Z1513⟩,⟨Z2402,Z6889,Z2402,Z2402⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4872 u8 8) u72 72),Z989,Z989⟩,⟨Z1653,Z6130,Z1653,Z1653⟩,⟨Z2824,Z7119,Z2824,Z2824⟩⟩,⟨⟨(R Z294 u72 72),Z3752,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1202,(R Z5105 u14 14),Z1202,Z1202⟩,⟨(R u101 Z1898 101),(R (R Z6555 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7425,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z567,(R (R Z4012 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2195 u44 44),Z6755,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨Z777,(R (R (R Z4759 u8 8) u14 14) u72 72),Z777,Z777⟩,⟨Z1538,Z5734,Z1538,Z1538⟩,⟨(R u46 Z2437 46),Z6934,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3314⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3603,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1044 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1726,Z6204,Z1726,Z1726⟩,⟨(R Z2855 u103 103),(R (R Z7148 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1234,(R Z5132 u14 14),Z1234,Z1234⟩,⟨(R u37 Z1972 37),Z6610,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2982 121),Z7456,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z603,(R Z4126 u14 14),Z603,Z603⟩,⟨(R u91 Z1421 91),Z5428,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z6820,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3260,Z7775,Z3260,Z3260⟩⟩,⟨⟨Z822,(R (R Z4785 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1554 27),Z5869,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z6983,Z2471,Z2471⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u54 Z1111 54),(R Z5067 u14 14),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1791,(R (R Z6334 u52 52) u116 116),Z1791,Z1791⟩,⟨Z2893,Z7201,Z2893,Z2893⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5158 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2051,(R (R Z6694 u52 52) u116 116),Z2051,Z2051⟩,⟨(R u108 Z3094 108),Z7643,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z709,Z4540,Z709,Z709⟩,⟨(R u21 (R u13 Z1461 13) 21),Z5472,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u108 Z2274 108),Z6851,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3277⟩,⟨⟨(R u82 Z916 82),(R (R Z4811 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1596 91),Z5995,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7014,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3510,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R (R Z4852 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z6070,Z1641,Z1641⟩,⟨(R u54 Z2766 54),Z7073,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,(R Z5092 u14 14),Z1182,Z1182⟩,⟨Z1851,(R (R Z6518 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u121 Z2938 121),Z7264,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z3978 u8 8) u14 14) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1371 27),(R Z5183 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2141 u44 44),Z6733,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u54 Z3173 54),Z7696,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z755,(R (R Z4747 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1524 u14 14),Z5540,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2411,Z6896,Z2411,Z2411⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R (R Z4885 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1657,Z6138,Z1657,Z1657⟩,⟨(R Z2830 u53 53),Z7128,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z298,Z3762,Z298,Z298⟩,⟨Z1210,(R Z5110 u14 14),Z1210,Z1210⟩,⟨(R (R u101 Z1904 101) u103 103),Z6568,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2954 57),Z7432,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4023 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1392 91),Z5317,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2201 108),Z6762,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3234,Z7743,Z3234,Z3234⟩⟩,⟨⟨Z796,(R (R (R Z4763 u8 8) u14 14) u72 72),Z796,Z796⟩,⟨Z1542,Z5747,Z1542,Z1542⟩,⟨Z2444,Z6938,Z2444,Z2444⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4937,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R Z1737 u38 38),(R (R Z6220 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2859,Z7165,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,(R Z5137 u14 14),Z1242,Z1242⟩,⟨Z2011,(R (R Z6615 u52 52) u116 116),Z2011,Z2011⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7463,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4136 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1425 91),Z5439,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),Z6827,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3265,(R (R Z7793 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4796 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),Z5954,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2481,Z6993,Z2481,Z2481⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R Z5072 u14 14),Z1135,Z1135⟩,⟨(R Z1813 u103 103),Z6348,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7233,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,⟨Z1307,(R Z5163 u14 14),Z1307,Z1307⟩,⟨(R (R Z2060 u72 72) u103 103),(R (R Z6698 u52 52) u116 116),(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u57 Z3106 57),Z7650,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4563,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R Z1495 u85 85),Z5491,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2325 u77 77) u110 110),Z6858,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3281⟩,⟨⟨(R u82 Z922 82),(R (R Z4815 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1608,Z6012,Z1608,Z1608⟩,⟨Z2594,Z7030,Z2594,Z2594⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),(R (R Z4857 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,(R (R Z6086 u52 52) u116 116),Z1645,Z1645⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7081,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z193 u72 72),Z3724,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,(R Z5097 u14 14),Z1194,Z1194⟩,⟨(R u108 Z1859 108),Z6533,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2942 121),Z7271,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3984 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),(R Z5187 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),Z6743,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3188,Z7703,Z3188,Z3188⟩⟩,⟨⟨Z760,(R (R (R Z4751 u8 8) u14 14) u72 72),Z760,Z760⟩,⟨Z1528,Z5571,Z1528,Z1528⟩,⟨Z2424,Z6902,Z2424,Z2424⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1016 82),(R (R Z4890 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6156 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2836,Z7135,Z2836,Z2836⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3780,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),(R Z5114 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z1957 u110 110) u118 118),(R (R Z6586 u52 52) u116 116),(R (R Z1957 u110 110) u118 118),(R (R Z1957 u110 110) u118 118)⟩,⟨(R u121 Z2974 121),Z7442,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4035 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1397 27),Z5336,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z6783,Z2222,Z2222⟩,⟨Z3241,Z7761,Z3241,Z3241⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z4767 u8 8) u14 14) u72 72),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1546,Z5751,Z1546,Z1546⟩,⟨(R u46 Z2451 46),Z6971,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u21 Z1097 21),Z4966,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1760,Z6303,Z1760,Z1760⟩,⟨Z2867,Z7172,Z2867,Z2867⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R Z1250 u72 72),(R Z5146 u14 14),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2028,Z6624,Z2028,Z2028⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7479 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4172 u14 14),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),Z5452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),Z6837,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3269,(R (R Z7813 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1572 27),Z5962,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7000,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,⟨(R u21 Z1151 21),(R Z5077 u14 14),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,⟨(R u57 Z2916 57),Z7239,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨(R Z1331 u18 18),(R Z5169 u14 14),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2093 121),Z6714,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3136 121),Z7658,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z723 u110 110),Z4672,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1500,Z5505,Z1500,Z1500⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R (R Z6874 u52 52) u116 116),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,Z3286⟩,⟨⟨(R u82 Z926 82),(R (R Z4826 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1622,(R (R Z6016 u52 52) u116 116),Z1622,Z1622⟩,⟨(R Z2619 u52 52),Z7041,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R Z4864 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z6100,Z1649,Z1649⟩,⟨Z2806,Z7113,Z2806,Z2806⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3746,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1198 u85 85),(R Z5101 u14 14),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1890 101),Z6538,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2946,(R (R Z7288 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3996 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R Z5191 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2181,Z6749,Z2181,Z2181⟩,⟨(R Z3207 u110 110),Z7725,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z772 u77 77),(R (R (R Z4755 u8 8) u14 14) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1534,Z5584,Z1534,Z1534⟩,⟨(R Z2432 u103 103),Z6912,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1027 82),(R (R Z4899 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6194,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2845,(R (R Z7141 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3789,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1228,(R Z5127 u14 14),Z1228,Z1228⟩,⟨(R u37 Z1962 37),Z6596,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2978 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z596,(R (R Z4048 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1401 27),Z5420,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),(R (R Z6789 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3251,Z7768,Z3251,Z3251⟩⟩,⟨⟨Z809,(R (R Z4777 u8 8) u72 72),Z809,Z809⟩,⟨Z1550,Z5849,Z1550,Z1550⟩,⟨(R u108 Z2467 108),Z6977,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u54 (R u21 Z1104 21) 54),(R Z5061 u14 14),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1765,Z6314,Z1765,Z1765⟩,⟨(R u54 Z2874 54),Z7194,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R Z481 u14 14),Z3835,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5153 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6675 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z3074 u52 52),(R (R Z7485 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),Z4343,(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45)⟩,⟨(R u21 Z1449 21),Z5468,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2270 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3273,(R (R Z7845 u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4806 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1586 91),Z5990,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z7007,Z2537,Z2537⟩,Z3390⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3689,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1161 21),(R Z5084 u14 14),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1831,(R (R Z6478 u52 52) u116 116),Z1831,Z1831⟩,⟨(R u121 Z2930 121),Z7252,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨(R u82 Z1347 82),(R Z5174 u14 14),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2106 121),Z6721,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3143 121),Z7665,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4735 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1505,Z5514,Z1505,Z1505⟩,⟨Z2388,(R (R Z6880 u52 52) u116 116),Z2388,Z2388⟩,Z3293⟩,⟨⟨(R u82 Z931 82),(R (R Z4836 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1629,Z6030,Z1629,Z1629⟩,⟨(R Z2642 u116 116),Z7045,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,(R (R Z4847 u8 8) u72 72),Z936,Z936⟩,⟨Z1635,Z6062,Z1635,Z1635⟩,⟨(R u101 Z2740 101),Z7070,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z177,Z3696,Z177,Z177⟩,⟨Z1173,(R Z5089 u14 14),Z1173,Z1173⟩,⟨(R u108 Z1846 108),Z6496,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2935 121),Z7260,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z515 27),Z3888,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1356,(R Z5180 u14 14),Z1356,Z1356⟩,⟨Z2126,Z6729,Z2126,Z2126⟩,⟨Z3158,Z7688,Z3158,Z3158⟩⟩,⟨⟨(R u13 Z738 13),(R (R Z4740 u8 8) u72 72),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1515,Z5529,Z1515,Z1515⟩,⟨(R Z2403 u45 45),Z6891,(R Z2403 u45 45),(R Z2403 u45 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R (R Z4876 u8 8) u72 72),Z995,Z995⟩,⟨Z1654,Z6131,Z1654,Z1654⟩,⟨(R Z2827 u53 53),Z7123,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R Z295 u72 72),Z3754,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,(R Z5106 u14 14),Z1203,Z1203⟩,⟨(R u101 Z1899 101),(R (R Z6556 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2951 57),Z7426,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z570,(R (R Z4016 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1389 91),Z5266,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2197 108),Z6756,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3219,(R (R Z7737 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z783,(R (R (R Z4760 u8 8) u14 14) u72 72),Z783,Z783⟩,⟨Z1539,Z5735,Z1539,Z1539⟩,⟨(R u46 Z2438 46),Z6935,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1047 21),(R Z4905 u14 14),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z1733 u38 38),(R (R Z6217 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2856 u103 103),Z7150,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1236,(R Z5134 u14 14),Z1236,Z1236⟩,⟨(R u37 Z1973 37),Z6612,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2998,(R (R Z7457 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z604 108),(R Z4128 u14 14),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1422 91),Z5430,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z6821,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3262,(R (R Z7787 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4788 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5870,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2478 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 Z1115 54),(R Z5069 u14 14),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1799,(R (R Z6335 u52 52) u116 116),Z1799,Z1799⟩,⟨Z2894,Z7228,Z2894,Z2894⟩⟩,⟨⟨Z491,Z3858,Z491,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5159 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2054,(R (R Z6695 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u108 Z3097 108),Z7644,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z711,Z4544,Z711,Z711⟩,⟨(R u21 (R u13 Z1467 13) 21),Z5481,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u108 Z2275 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3278⟩,⟨⟨(R u82 Z918 82),(R (R Z4812 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1597 91),Z5996,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2577 82),Z7015,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3512,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),(R (R Z4853 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z6082,Z1642,Z1642⟩,⟨(R u54 Z2768 54),Z7077,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R Z190 u72 72),Z3719,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1183,(R Z5093 u14 14),Z1183,Z1183⟩,⟨(R u108 Z1853 108),(R (R Z6520 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2939 121),Z7267,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z534,(R (R (R Z3979 u8 8) u14 14) u72 72),Z534,Z534⟩,⟨(R u27 Z1372 27),(R Z5184 u14 14),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2145 108),Z6737,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u46 Z3174 46),Z7697,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z757,(R (R Z4748 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1525 u14 14),Z5567,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2415,(R (R Z6897 u52 52) u116 116),Z2415,Z2415⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4886 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1658,(R (R Z6153 u52 52) u116 116),Z1658,Z1658⟩,⟨Z2831,Z7129,Z2831,Z2831⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1212,(R Z5111 u14 14),Z1212,Z1212⟩,⟨(R u101 Z1932 101),Z6570,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2955 57),Z7434,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4024 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),Z5320,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2203 108),Z6763,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3236,(R (R Z7744 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R (R Z4764 u8 8) u14 14) u72 72),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1543,Z5748,Z1543,Z1543⟩,⟨Z2445,Z6941,Z2445,Z2445⟩,Z3321⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3618,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4952,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨Z1751,Z6226,Z1751,Z1751⟩,⟨(R u54 Z2861 54),Z7166,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3822,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1245,(R Z5141 u14 14),Z1245,Z1245⟩,⟨Z2016,(R (R Z6616 u52 52) u116 116),Z2016,Z2016⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7464 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z608,(R Z4152 u14 14),Z608,Z608⟩,⟨(R u91 Z1426 91),Z5441,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),Z6829,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3266,Z7796,Z3266,Z3266⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4797 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z5956,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u110 110),Z6996,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1138 82),(R Z5073 u14 14),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1814 u103 103),Z6450,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2907 u116 116) u118 118),(R (R Z7234 u52 52) u116 116),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z497,Z3862,Z497,Z497⟩,⟨(R Z1328 u18 18),(R Z5164 u14 14),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R (R Z2061 u72 72) u103 103),(R (R Z6699 u52 52) u116 116),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u57 Z3112 57),Z7652,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4659,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R Z1496 u77 77),Z5493,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u46 Z2341 46),(R (R Z6859 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3282⟩,⟨⟨(R u82 Z923 82),(R (R Z4816 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1614,(R (R Z6013 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2613,(R (R Z7032 u52 52) u116 116),Z2613,Z2613⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z971 91),(R (R Z4858 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R (R Z6088 u52 52) u116 116),Z1646,Z1646⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7108,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3742,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),(R Z5098 u14 14),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z1862 108),Z6534,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2943 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3988 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),(R Z5188 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3197,Z7704,Z3197,Z3197⟩⟩,⟨⟨Z768,(R (R (R Z4752 u8 8) u14 14) u72 72),Z768,Z768⟩,⟨Z1529,Z5578,Z1529,Z1529⟩,⟨Z2427,Z6905,Z2427,Z2427⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1018 82),(R (R Z4894 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6162,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2837,Z7136,Z2837,Z2837⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3784,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),(R Z5115 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1959 37),(R (R Z6587 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2975 121),Z7444,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z592,(R (R Z4036 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1398 27),Z5337,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),Z6784,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3245,Z7762,Z3245,Z3245⟩⟩,⟨⟨Z804,(R (R Z4768 u8 8) u72 72),Z804,Z804⟩,⟨Z1547,Z5752,Z1547,Z1547⟩,⟨Z2455,Z6972,Z2455,Z2455⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1098 21),Z4975,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1761,Z6304,Z1761,Z1761⟩,⟨Z2868,Z7190,Z2868,Z2868⟩⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,⟨(R Z1251 u72 72),(R Z5147 u14 14),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2032 u38 38),Z6628,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7481,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z612,(R Z4175 u14 14),Z612,Z612⟩,⟨(R u91 Z1430 91),Z5454,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),Z6839,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3270,(R (R Z7814 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1580 91),Z5970,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z7001,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3385⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R u21 Z1152 21),(R Z5078 u14 14),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1819,Z6474,Z1819,Z1819⟩,⟨(R u57 Z2923 57),(R (R Z7244 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨(R Z1332 u18 18),(R Z5170 u14 14),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u121 Z2096 121),Z6716,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3137 121),Z7659,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨Z1501,Z5507,Z1501,Z1501⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6876,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,Z3288⟩,⟨⟨(R u82 Z927 82),(R (R Z4827 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1623,Z6022,Z1623,Z1623⟩,⟨Z2632,Z7042,Z2632,Z2632⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R Z4865 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z6110,Z1650,Z1650⟩,⟨Z2811,(R (R Z7114 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3747,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1199,(R Z5102 u14 14),Z1199,Z1199⟩,⟨(R u101 Z1891 101),Z6540,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2947 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4000 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),(R Z5192 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2185,Z6752,Z2185,Z2185⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7728 u52 52) u116 116),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R Z773 u77 77),(R (R (R Z4756 u8 8) u14 14) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1535,Z5625,Z1535,Z1535⟩,⟨(R Z2433 u103 103),(R (R Z6913 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1029 82),(R (R Z4900 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6198,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2847,Z7143,Z2847,Z2847⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,(R Z5128 u14 14),Z1229,Z1229⟩,⟨(R u37 Z1969 37),Z6598,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4063,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),Z5421,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z6791,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3257,Z7771,Z3257,Z3257⟩⟩,⟨⟨Z813,(R (R Z4780 u8 8) u72 72),Z813,Z813⟩,⟨Z1551,Z5850,Z1551,Z1551⟩,⟨(R u108 Z2468 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u54 (R u21 Z1105 21) 54),(R Z5064 u14 14),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1773,Z6318,Z1773,Z1773⟩,⟨(R u54 Z2875 54),Z7197,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R Z484 u14 14),Z3837,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5154 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6676 u52 52) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7638,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),Z4354,(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z5469,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2271 108),Z6846,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3274,(R (R Z7851 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4808 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1590 91),Z5991,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z7008,Z2541,Z2541⟩,Z3412⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3690,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1162 21),(R Z5085 u14 14),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1840 u44 44),(R (R Z6479 u52 52) u116 116),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z508,Z3882,Z508,Z508⟩,⟨(R u82 Z1350 82),(R Z5175 u14 14),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,⟨(R u121 Z3144 121),(R (R Z7678 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z729,(R (R Z4736 u8 8) u72 72),Z729,Z729⟩,⟨Z1507,Z5517,Z1507,Z1507⟩,⟨Z2389,Z6883,Z2389,Z2389⟩,Z3294⟩,⟨⟨(R u82 Z932 82),(R (R Z4838 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1630,Z6034,Z1630,Z1630⟩,⟨(R Z2644 u116 116),Z7048,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z938 27),(R (R Z4849 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1636,Z6064,Z1636,Z1636⟩,⟨(R (R Z2748 u85 85) u118 118),Z7071,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z187,Z3707,Z187,Z187⟩,⟨Z1180,(R Z5090 u14 14),Z1180,Z1180⟩,⟨Z1848,Z6498,Z1848,Z1848⟩,⟨(R u121 Z2936 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3975 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),(R Z5181 u14 14),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2134 46),Z6730,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u54 (R u46 Z3166 46) 54),(R (R Z7693 u52 52) u116 116),(R u54 (R u46 Z3166 46) 54),(R u54 (R u46 Z3166 46) 54)⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4741 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨(R Z2404 u45 45),Z6892,(R Z2404 u45 45),(R Z2404 u45 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R (R Z4882 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1655,Z6134,Z1655,Z1655⟩,⟨(R Z2828 u53 53),(R (R Z7124 u52 52) u116 116),(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨(R Z296 u72 72),Z3756,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1206,(R Z5108 u14 14),Z1206,Z1206⟩,⟨(R u101 Z1901 101),Z6562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2952 57),Z7429,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z576,(R (R Z4020 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1390 91),Z5313,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2198 108),Z6759,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3232,Z7739,Z3232,Z3232⟩⟩,⟨⟨Z784,(R (R (R Z4761 u8 8) u14 14) u72 72),Z784,Z784⟩,⟨Z1540,Z5736,Z1540,Z1540⟩,⟨(R u46 Z2439 46),Z6936,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1053 21),(R Z4906 u14 14),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1734 u38 38),(R (R Z6218 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2857 u103 103),Z7151,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3817,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1238,(R Z5135 u14 14),Z1238,Z1238⟩,⟨(R u37 Z1974 37),(R (R Z6613 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7459,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z605,(R Z4131 u14 14),Z605,Z605⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z6824,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3263,Z7789,Z3263,Z3263⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4792 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),Z5871,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2479 108),Z6991,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1132 82),(R Z5070 u14 14),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1811,(R (R Z6336 u52 52) u116 116),Z1811,Z1811⟩,⟨Z2895,Z7229,Z2895,Z2895⟩⟩,⟨⟨Z492,Z3859,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5161 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2058 u103 103),(R (R Z6696 u52 52) u116 116),(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R Z3100 u116 116),Z7647,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z714,Z4548,Z714,Z714⟩,⟨Z1477,Z5487,Z1477,Z1477⟩,⟨(R u101 Z2313 101),Z6854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3279⟩,⟨⟨(R u82 Z920 82),(R (R Z4813 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1598 91),Z5998,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2587 82),(R (R Z7027 u52 52) u116 116),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3514,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),(R (R Z4855 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z6084,Z1643,Z1643⟩,⟨(R u54 Z2771 54),(R (R Z7078 u52 52) u116 116),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z191,Z3721,Z191,Z191⟩,⟨Z1184,(R Z5095 u14 14),Z1184,Z1184⟩,⟨(R u108 Z1855 108),Z6526,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2940 121),(R (R Z7268 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z3980 u8 8) u14 14) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z5185 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2147 108),Z6738,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u54 (R u46 Z3175 46) 54),Z7700,(R u54 (R u46 Z3175 46) 54),(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨Z758,(R (R Z4749 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1526 u14 14),Z5568,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2418,Z6899,Z2418,Z2418⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1014 u52 52),(R (R Z4887 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1659,(R (R Z6154 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2833,Z7132,Z2833,Z2833⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3764,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1216,(R Z5112 u14 14),Z1216,Z1216⟩,⟨(R u101 Z1935 101),Z6572,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2956 57),Z7435,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4028 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z5323,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2205 108),Z6781,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3239,Z7747,Z3239,Z3239⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z4765 u8 8) u14 14) u72 72),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1544,Z5749,Z1544,Z1544⟩,⟨(R u46 Z2449 46),(R (R Z6942 u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4955,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1756,Z6232,Z1756,Z1756⟩,⟨(R u54 Z2862 54),(R (R Z7168 u52 52) u116 116),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1248 u72 72),(R Z5144 u14 14),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2017,Z6621,Z2017,Z2017⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7466,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4154 u14 14),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1427 91),Z5443,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),Z6830,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3267,(R (R Z7808 u52 52) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4798 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),Z5958,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),(R (R Z6997 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5074 u14 14),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1815,Z6452,Z1815,Z1815⟩,⟨(R (R Z2908 u116 116) u118 118),Z7236,(R (R Z2908 u116 116) u118 118),(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨Z498,Z3863,Z498,Z498⟩,⟨(R Z1329 u18 18),(R Z5165 u14 14),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z6700 u52 52) u116 116),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u57 Z3118 57),Z7655,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4660,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5503,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6861,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3283⟩,⟨⟨(R u82 Z924 82),(R (R Z4819 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1620,(R (R Z6014 u52 52) u116 116),Z1620,Z1620⟩,⟨(R Z2616 u52 52),(R (R Z7033 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z4859 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z6094,Z1647,Z1647⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7109,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3743,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u85 85),(R Z5099 u14 14),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1867 u116 116),Z6535,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2944 121),Z7285,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3991 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),(R Z5189 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2168 u110 110),Z6746,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7708 u52 52) u116 116),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z770,(R (R (R Z4753 u8 8) u14 14) u72 72),Z770,Z770⟩,⟨Z1530,Z5579,Z1530,Z1530⟩,⟨(R Z2429 u103 103),Z6908,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4896 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6166,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2839,Z7137,Z2839,Z2839⟩⟩,⟨⟨(R Z326 u5 5),Z3786,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1225 u8 8),(R Z5116 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1960 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2976 121),Z7445,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z593,(R (R Z4040 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1399 27),Z5338,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z6785,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3246,(R (R Z7764 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z806,(R (R Z4773 u8 8) u72 72),Z806,Z806⟩,⟨Z1548,Z5847,Z1548,Z1548⟩,⟨(R Z2460 u44 44),Z6973,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z4978,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1762,Z6310,Z1762,Z1762⟩,⟨Z2869,Z7192,Z2869,Z2869⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R Z1252 u72 72),(R Z5148 u14 14),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6673 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z3052,Z7482,Z3052,Z3052⟩⟩,⟨⟨(R (R u13 (R Z639 u5 5) 13) u14 14),(R Z4178 u14 14),(R (R u13 (R Z639 u5 5) 13) u14 14),(R (R u13 (R Z639 u5 5) 13) u14 14)⟩,⟨Z1446,Z5460,Z1446,Z1446⟩,⟨(R u108 Z2268 108),Z6840,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3271,Z7817,Z3271,Z3271⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4802 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1584 91),Z5986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z7004,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3386⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,⟨Z1158,(R Z5079 u14 14),Z1158,Z1158⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,⟨(R u57 Z2924 57),Z7248,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,⟨(R u82 Z1344 82),(R Z5171 u14 14),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2100 121),Z6719,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3138 121),Z7662,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u13 Z725 13),Z4728,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1502,Z5509,Z1502,Z1502⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6877,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,Z3291⟩,⟨⟨(R u82 Z929 82),(R (R Z4831 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1626,Z6026,Z1626,Z1626⟩,⟨Z2639,Z7043,Z2639,Z2639⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),(R (R Z4866 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,Z6126,Z1651,Z1651⟩,⟨Z2813,Z7116,Z2813,Z2813⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3749,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1200 u85 85),(R Z5103 u14 14),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1892 101),Z6550,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2948 57),Z7292,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z560,(R (R Z4004 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1385 91),Z5214,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2193 u44 44),Z6753,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z7729 u52 52) u116 116),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R Z774 u77 77),(R (R (R Z4757 u8 8) u14 14) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1536,Z5634,Z1536,Z1536⟩,⟨(R Z2434 u103 103),Z6915,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3599,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z4901 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6200,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2850,Z7144,Z2850,Z2850⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3811,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1231,(R Z5129 u14 14),Z1231,Z1231⟩,⟨(R u37 Z1970 37),Z6599,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2980 121),Z7452,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4107,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),Z5424,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z6792,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3258,(R (R Z7772 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z815,(R (R Z4783 u8 8) u72 72),Z815,Z815⟩,⟨Z1552,Z5851,Z1552,Z1552⟩,⟨Z2469,Z6980,Z2469,Z2469⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1109,(R Z5065 u14 14),Z1109,Z1109⟩,⟨Z1787,Z6320,Z1787,Z1787⟩,⟨Z2879,(R (R Z7198 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨(R Z485 u14 14),Z3839,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5155 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2048,Z6688,Z2048,Z2048⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7639 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4528,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u21 Z1456 21),Z5470,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2272 108),Z6847,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3275⟩,⟨⟨(R u82 Z913 82),(R (R Z4809 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1591 91),Z5993,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 Z2547 54),Z7011,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3413⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3691,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1163 21),(R Z5086 u14 14),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6480 u52 52) u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2932 121),Z7255,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨(R u82 Z1351 82),(R Z5176 u14 14),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2117,Z6723,Z2117,Z2117⟩,⟨(R u121 Z3149 121),Z7680,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z732,(R (R Z4737 u8 8) u72 72),Z732,Z732⟩,⟨Z1509,Z5518,Z1509,Z1509⟩,⟨Z2392,Z6884,Z2392,Z2392⟩,Z3295⟩,⟨⟨(R u82 Z933 82),(R (R Z4839 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1631,Z6042,Z1631,Z1631⟩,⟨(R Z2645 u116 116),(R (R Z7049 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45101 ok45101)
