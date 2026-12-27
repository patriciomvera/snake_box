import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 1135043458626453624) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 90165322604580) (lf 14966972559) (lf 14966972559)) (node (lf 62129856946257) (lf 846766893926006820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 352267) (lf 3309933) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 1117009266290393172) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 129750358917200) (lf 16711950549) (lf 16711950549)) (node (lf 2040055) (lf 13153894442) (lf 2040055) (lf 2040055))) (node (node (lf 10404224882845061103626) (lf 136349911810059) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 138001394393243) (lf 123159664312364) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 8117414146134136815628) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 8781713131959281877052) (lf 2089087) (lf 2089087))) (node (node (lf 55528357437477) (lf 123158390063162) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575993) (lf 1117024664016584816) (lf 8657575993) (lf 8657575993)) (node (lf 8255283307) (lf 999877188910710798) (lf 8255283307) (lf 8255283307)) (lf 3211529))) (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 783718704608559144) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 120952453488682) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 8781442902787499622436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13892968591) (lf 3424633) (lf 13892968591) (lf 13892968591)) (node (lf 417831) (lf 1144050655263965304) (lf 417831) (lf 417831)) (node (lf 6376104027) (lf 17180917811) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 14764703786) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 109964250382376) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 1080987067549089838) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778806307) (lf 990868890010124300) (lf 6778806307) (lf 6778806307)) (node (lf 9408965512754617893054) (lf 130855037943876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682161262724) (lf 1135014321366990912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 792710503654096908) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 738675006653104154) (lf 68726792478765) (lf 68726792478765)) (lf 3391763))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410598) (lf 125354795368492) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810645) (lf 1071953475719815216) (lf 1810645) (lf 1810645)) (node (lf 2056403) (lf 108862657576996) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 837761893560320040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 8707556834106585333772) (lf 14698569883) (lf 14698569883)) (node (lf 70926889607277) (lf 8117459201921619902512) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52228882915351) (lf 107215269134380) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135012671898730652) (lf 1144024268998164538) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13134604257418382426180) (lf 6051225688587089690638) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304359002353) (lf 140750776959046) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486285992611741450374) (lf 1080980466318344203) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 16577036300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138554573168874) (lf 792718202181648410) (lf 138554573168874) (lf 138554573168874)) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 11879702697) (lf 1026922980091658298) (lf 11879702697) (lf 11879702697)) (node (lf 14967038151) (lf 135802974240838) (lf 14967038151) (lf 14967038151)) (node (lf 7852433461) (lf 140748495257636) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838675991) (lf 13087506476) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 837768490630152236) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 76971182997516) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 140749300564016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362330137) (lf 1080971124630487086) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 1144030867007455316) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 9529802766) (lf 1892455) (lf 1892455)) (node (lf 141303419248833) (lf 122060555403356) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 90068884478223274941366282) (lf 138553499082876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876635) (lf 792718204798894106) (lf 876635) (lf 876635)) (node (lf 13503584177088541573166) (lf 990876586591518746) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309873)))) (node (node (node (node (lf 90119) (lf 3309885) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 8855193843688383250456) (lf 33538124849165) (lf 33538124849165)) (node (lf 22549495889) (lf 12013830180) (lf 22549495889) (lf 22549495889)) (node (lf 62129856716849) (lf 990882084149346340) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136882) (lf 131956428996720) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852185) (lf 130849870561360) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 108857020432426) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 138551552606332) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 139653010145324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265145767599913156766) (lf 7305793435686459179020) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 69826438225983) (lf 999906875724660804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88255274378863047984037892) (lf 1144021520219095098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744829) (lf 1144050659827368056) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 120955809267726) (lf 7449960491) (lf 7449960491)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 1035920283741765672) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 2023466) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 103365099356196) (lf 958547) (lf 958547))) (node (node (lf 11812323468) (lf 3187075) (lf 11812323468) (lf 11812323468)) (node (lf 1515687) (lf 123155905871902) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 7305550241306580729868) (lf 6376087635) (lf 6376087635)) (node (lf 8255135803) (lf 1071978764487606314) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832607389) (lf 123158389915688) (lf 14832607389) (lf 14832607389)) (node (lf 11658900736126696718380) (lf 8855274923874838855732) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 15772475619) (lf 1071933684510752780) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 999907975236288582) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3154452519) (lf 15034024131) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 891789700019830796) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 882790193923702810) (lf 68726792429613) (lf 68726792429613)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 138548935098412) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 16577429564) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 999889283538616356) (lf 1728691) (lf 1728691))) (node (node (lf 12147990681) (lf 13423370251) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 1134999473395957800) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 6936714439023520940044) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 990888681219424304) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87421577519247) (lf 15033983020) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 123158725656640) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 693632413309550606) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 1062970465587003472) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3288670245) (lf 123159665205334) (lf 3288670245) (lf 3288670245)) (node (lf 1468220762288046086) (lf 1071933685114978316) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 62129856929895) (lf 8781442897289941483546) (lf 62129856929895) (lf 62129856929895)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 12953460905) (lf 1144016570403504186) (lf 12953460905) (lf 12953460905)) (node (lf 118211661586583) (lf 1112511167039520838) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 96762392346666) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 102265051504698) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1144013269854748716) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 1062926485121482764) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 108864268189756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 19327877144) (lf 878304193998700596) (lf 19327877144) (lf 19327877144)) (node (lf 12819226783) (lf 136354475868280) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 96766553096206) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 9482770504547611443392) (lf 129757271130206) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 26941055131685) (lf 1035953271707844708) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925327) (lf 999883785980239898) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 1071941381092147226) (lf 140203907735727) (lf 140203907735727)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 1080987066072694808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 1062939679999754276) (lf 6107603027) (lf 6107603027)) (node (lf 70926083956785) (lf 1071946878649974820) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 1080989265364385892) (lf 16443187381) (lf 16443187381)) (node (lf 16711753881) (lf 16577691740) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623416) (lf 1071965570347876394) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8043492070650799079562) (lf 109964250300446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 1135043453861691436) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371950412022486253726) (lf 107761535320076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887647) (lf 1153029265336959044) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436579) (lf 123158188351552) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 9372081028500401651824) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 8707863079980758712334) (lf 16846266603) (lf 16846266603)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 1144006674798854184) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1531287651155091524) (lf 1112496871911751728) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056437) (lf 882795692287361060) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 9371783745845017919518) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 9445372553860781031436) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 1071986461069115434) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080595991) (lf 1080971124227833896) (lf 2080595991) (lf 2080595991)) (node (lf 103916399665309) (lf 9298023803242437673012) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 8707854071681992327180) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 1153030364848586822) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11745435815) (lf 131954818703472) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 135799081926668) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 999883785980166170) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211553))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1080959578550435886) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 999906881429028932) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 1153011673150914596) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295670941) (lf 123158389784600) (lf 14295670941) (lf 14295670941)) (node (lf 8120705081) (lf 1008911880922071080) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846287716436) (lf 8117306059743079727116) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658419804) (lf 1071953475720052784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592731) (lf 131954482479148) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 1135030264285593664) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 7231862345302922264590) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751857) (lf 1062971565098647632) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 101716705222821) (lf 125359359549540) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 846775145766289422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856897071) (lf 103364428267546) (lf 62129856897071) (lf 62129856897071)) (lf 3326251))) (node (node (node (lf 2751668231) (lf 3408231) (lf 2751668231) (lf 2751668231)) (node (lf 1080969475564880040) (lf 116561655595092) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711868629) (lf 120954265763920) (lf 16711868629) (lf 16711868629)) (node (lf 16443547861) (lf 882808885621522474) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 13423050891) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638710399019) (lf 109964048203820) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909938719) (lf 7305703363693911605260) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104664395965) (lf 120958896275516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87650737709102135901454371) (lf 123158390014004) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1581121) (lf 1144046260170244208) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 8781496933888400261134) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 130857722298476) (lf 3252619) (lf 3252619))) (node (node (lf 33538124898341) (lf 1080990367493259366) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925339) (lf 1153006175592538138) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017742) (lf 8707863086577828479002) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 61026184060971) (lf 123155906789406) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430150867) (lf 103366105989162) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 792723699739787300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671480967) (lf 3539315) (lf 10671480967) (lf 10671480967)) (node (lf 16443154597) (lf 1117024659453182064) (lf 16443154597) (lf 16443154597)) (node (lf 1117010369560772760) (lf 15838666860) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153058410315284664) (lf 129749620490282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361549) (lf 107213658357800) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 9150422825756193669166) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821469) (lf 8117459182130410602508) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 122058944790596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810740302977712260) (lf 1035935129564659776) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1153027620231151792) (lf 135805658841139) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1941613) (lf 140747018862606) (lf 1941613) (lf 1941613)) (lf 3244303))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 13423050796) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 990888683031461936) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 8707745998485074772004) (lf 2056439) (lf 2056439))) (node (node (lf 1237139) (lf 3359103) (lf 1237139) (lf 1237139)) (node (lf 2023615) (lf 1144037461258649630) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 693631313797922828) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 882802289357127728) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080563215) (lf 107214061027372) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472885) (lf 1008911882130030650) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 129751768203276) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238421467248) (lf 8781650087062056714310) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 15503515811) (lf 139651399532611) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 1112511163147206668) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639781) (lf 1153006175592464410) (lf 139104127639781) (lf 139104127639781)) (lf 3195173))) (node (node (node (lf 319495) (lf 3293533) (lf 319495) (lf 319495)) (node (lf 11216124826914795126824) (lf 864793393506025530) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104419007622332438) (lf 13154312260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 9445723847825856102436) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250788484) (lf 107212988186654) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526453) (lf 1080987067146436648) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 792710503452721164) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768237) (lf 122057602613296) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999886538786652302) (lf 878307492130979886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 1062975421309026468) (lf 90169483231246) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304224555201) (lf 17180917840) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101166882300070) (lf 131956429316208) (lf 101166882300070) (lf 101166882300070)) (node (lf 13490512069) (lf 9530433550) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324271) (lf 9445615755937240875034) (lf 69826438324271) (lf 69826438324271)) (lf 3440943))) (node (node (node (lf 145138219417604) (lf 3178861) (lf 145138219417604) (lf 145138219417604)) (node (lf 417827) (lf 131954818383984) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 974928) (lf 15101255833) (lf 15101255833)) (node (lf 991351) (lf 1062952873400696874) (lf 991351) (lf 991351))) (node (node (lf 1253527) (lf 117660831678550) (lf 1253527) (lf 1253527)) (node (lf 67623924883483) (lf 1135012667535654956) (lf 67623924883483) (lf 67623924883483)) (node (lf 12913288357382577635358) (lf 8707655913298387664908) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 9445872513900345000124) (lf 8707863105269526151228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 1080987070233444438) (lf 4362575921) (lf 4362575921)) (node (lf 9076870067985174806694) (lf 108861181181966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 59927477723179) (lf 1117024657037197323) (lf 59927477723179) (lf 59927477723179)) (node (lf 14966972615) (lf 1112485875990003748) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 140747824168986) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 1144050657881211000) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714383) (lf 90167940087844) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946225) (lf 882795691481841700) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155211) (lf 3342701) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 1135023664799907924) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 135805524607056) (lf 15101239449) (lf 15101239449)) (node (lf 2089207) (lf 1062957271447273514) (lf 2089207) (lf 2089207))) (node (node (lf 10404368998033136959498) (lf 136349911965816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855787295844221082) (lf 131956428636204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612319) (lf 103363488743436) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023726687) (lf 8117459212916736180292) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528894308389) (lf 1080971125435793466) (lf 55528894308389) (lf 55528894308389)) (node (lf 8657575985) (lf 1135039062526099568) (lf 8657575985) (lf 8657575985)) (node (lf 7315742763) (lf 9530114062) (lf 7315742763) (lf 7315742763)) (lf 3227913))) (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 34637770743823) (lf 837761900137103400) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 120954265763882) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 7231970443788607258660) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123072213014) (lf 1144052854287220860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869907) (lf 1153057310265835630) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 1153042459476590634) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 954870334661230632) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658630518499585720364) (lf 1144037462332391470) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 7181492323) (lf 999876089399083020) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 140750642741316) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682362613892) (lf 1144021520621748288) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 581699) (lf 846753699786547212) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 90170288537626) (lf 68727060930661) (lf 68727060930661)) (lf 3522835))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 126454307012652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416773) (lf 1112519961656279088) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8707755005684329529380) (lf 2056371) (lf 2056371))) (node (node (lf 10537345171) (lf 3506559) (lf 10537345171) (lf 10537345171)) (node (lf 1515577) (lf 864783491727196200) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 8781343810401557757964) (lf 16846119067) (lf 16846119067)) (node (lf 68727732019293) (lf 8191246178216592326704) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915343) (lf 13422133259) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135011022429913244) (lf 1080987068354396218) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13134604257418382426148) (lf 693632410759413774) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002337) (lf 8781713137456840015942) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1384489) (lf 1080980471888609364) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 1062926485121556492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 8117360110635189665818) (lf 138554371817700) (lf 138554371817700)) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3342687) (lf 4764917767) (lf 4764917767)) (node (lf 12953460911) (lf 1080966175620202554) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 990900775847247923) (lf 14967038103) (lf 14967038103)) (node (lf 16980582645) (lf 9445795905419894161444) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659603) (lf 95667981738030) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 864790088797028396) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 990868890009813004) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719085) (lf 107764756545596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 158333969612824) (lf 1116999921649516590) (lf 158333969612824) (lf 158333969612824)) (node (lf 12819325103) (lf 1144031966519083094) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 1062927584633110542) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482770506747171700960) (lf 129757136912476) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 90068884532267570048622602) (lf 139653010145291) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1486246157188874250) (lf 882803943590625306) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 13503584177088541540398) (lf 999883785980477466) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 109961363685400) (lf 59927477723173) (lf 59927477723173)) (node (lf 22549495889) (lf 11006828580) (lf 22549495889) (lf 22549495889)) (node (lf 70926084186193) (lf 999889283538305060) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 147335430619140) (lf 3342703) (lf 147335430619140) (lf 147335430619140)) (node (lf 103916265447589) (lf 136354475507832) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950537) (lf 135805658841168) (lf 16711950537) (lf 16711950537)) (node (lf 1693423836756623476) (lf 990900775847247914) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 102815008776339) (lf 139651064234110) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998078618) (lf 1117024657037197356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194654) (lf 882782498147827724) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 13153992772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88255274414894044026257412) (lf 109964250579008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744817) (lf 1144052858850623612) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255266859) (lf 8781641049076476379150) (lf 8255266859) (lf 8255266859)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3260747) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 1080956280015552552) (lf 61027123585039) (lf 61027123585039)) (node (lf 1531274456545771588) (lf 129749620252714) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007715) (lf 8707709969688055742500) (lf 1007715) (lf 1007715))) (node (node (lf 11812323468) (lf 3219847) (lf 11812323468) (lf 11812323468)) (node (lf 1515671) (lf 1080950779504066590) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 639588118269378572) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 15838576682) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 1026927928699289640) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 9150422829054728552500) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 1152998479011381260) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 13288210502) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912548903) (lf 125357748936804) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 76971183071244) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 891797393312661530) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 139648446742572) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804037) (lf 1062952873400696883) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 11006509092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474329) (lf 878294296514854936) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 900822191330246696) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716436) (lf 7231862344203410636812) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70926889361469) (lf 999895880608383024) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076311) (lf 125357412614188) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 1144024269400817728) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 8191048001141289992206) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358904033) (lf 1071977664975962192) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3825541157) (lf 1080981571400237142) (lf 3825541157) (lf 3825541157)) (node (lf 1468229558381068294) (lf 693632411363393550) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 69826572574827) (lf 7231970438291049119770) (lf 69826572574827) (lf 69826572574827)) (lf 3195179))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607913) (lf 123158188490816) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 16577511494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 990888681219162154) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 107214867234874) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 864793387331960876) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232471708) (lf 1071933684510441484) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 8707755018878469062716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 878307492533633076) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 139653010751614) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 7231970431693979353102) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 130856782774366) (lf 3162371) (lf 3162371))) (node (node (lf 33538393350187) (lf 1117018065000661092) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695883) (lf 10335182874) (lf 1695883) (lf 1695883)) (node (lf 140203773485287) (lf 1153006175592775706) (lf 140203773485287) (lf 140203773485287)) (lf 3506485)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 86871887937566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107619411) (lf 1071946878650048548) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242032) (lf 1153011673150603300) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1215988393071165446) (lf 3391859) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12685058213) (lf 1135032460892930148) (lf 12685058213) (lf 12685058213)) (node (lf 1117015867253227720) (lf 14898937907) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018101) (lf 120952453726250) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618172539944263818) (lf 123158389833758) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 1144050653250650156) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 8707745985290935238668) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 120959433146436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229469349) (lf 123158187761728) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305118384) (lf 9372081032898448162936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943843) (lf 8781650056275731136526) (lf 16040943843) (lf 16040943843)) (lf 3326221))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 95667980976172) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 1112497971423395888) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8117450188125295378468) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 1466519) (lf 1008911880250982430) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 6936669403027247153164) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 1153051255569743914) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595983) (lf 1116999921246863400) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021045) (lf 1144024268595511348) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 9445723834631716569100) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590849) (lf 120959567364166) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766215) (lf 136352865214584) (lf 11342766215) (lf 11342766215)) (node (lf 1459212463387459588) (lf 990868890009886732) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314358828) (lf 10335109146) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 62125695672361) (lf 1116988375569465390) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1112511166905303108) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 120957285662756) (lf 8121131093) (lf 8121131093))) (node (node (lf 810733705035399300) (lf 1026927927625547800) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825541145) (lf 1144024267790204968) (lf 3825541145) (lf 3825541145)) (node (lf 191323345494100) (lf 90169349013516) (lf 191323345494100) (lf 191323345494100)) (node (lf 114852675792889672658419772) (lf 8191345257408394657840) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 136352529055788) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 1144037463540351040) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 738668409583337486) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224751841) (lf 1071978764487606352) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 828759099802173604) (lf 126458871177318) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486430125394151096454) (lf 882803942785318926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574767) (lf 8707709964190497603610) (lf 69826572574767) (lf 69826572574767)) (lf 3457325))) (node (node (node (lf 145137145528324) (lf 3457383) (lf 145137145528324) (lf 145137145528324)) (node (lf 1466419) (lf 117661167222870) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 135804450734160) (lf 14430150809) (lf 14430150809)) (node (lf 16443547829) (lf 891816085010481194) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 13423370396) (lf 1253401) (lf 1253401)) (node (lf 33539064422427) (lf 123158187737132) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364418591) (lf 792710505600253964) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104127525053) (lf 8707854098070271393852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 1144052857240010876) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846502) (lf 882783597659455502) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293443) (lf 140753327095916) (lf 3293443) (lf 3293443))) (node (node (lf 24741897609229) (lf 1117019164512288870) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794187) (lf 1153006175593095194) (lf 1794187) (lf 1794187)) (node (lf 9372026984762366017710) (lf 8781650062872800903194) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 61027123601455) (lf 1080950782457413662) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 135802302988330) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 8117360116132747804708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1135039057962696816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253129368) (lf 16577822828) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 130849266335786) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 878297596123529256) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977645) (lf 8855301942174068244526) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 8191246158425383026700) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106302) (lf 8707863109667572662340) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026919682362613922) (lf 1080969471201927232) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1153027620231119024) (lf 140754065293363) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68727060930667) (lf 9445795893325266255886) (lf 68727060930667) (lf 68727060930667)) (lf 3260687))) (node (node (node (lf 106501) (lf 3342673) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 116558702215212) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 11811577904) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 891802891542118436) (lf 2023651) (lf 2023651))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 1368215) (lf 9372026940224896368670) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 8117261023746805940236) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 8191237171017337569328) (lf 16846119099) (lf 16846119099))) (node (node (lf 4228112399) (lf 107214463729708) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472861) (lf 8855301948771138011194) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328745918501) (lf 130851279847436) (lf 64328745918501) (lf 64328745918501)) (node (lf 14167680482238421401664) (lf 9445732873716808532038) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 11745419399) (lf 139651400097918) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276696404162) (lf 9395658764) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104396091621) (lf 6936768489915630878746) (lf 139104396091621) (lf 139104396091621)) (lf 3227941))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 11216124835161333678124) (lf 109963646304314) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248573974) (lf 16577495108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 122056797306916) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519223940) (lf 92369446854696) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622761) (lf 1144037461929738280) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 846753699786473484) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 8781650074967428808752) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552459926) (lf 109964250431534) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 9298276011418640646208) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 882783596853936142) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141303956250849) (lf 1071986461069115472) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 101166882300068) (lf 136354475827320) (lf 101166882300068) (lf 101166882300068)) (node (lf 13490503876) (lf 16577052686) (lf 13490503876) (lf 13490503876)) (node (lf 69826438291503) (lf 891797393983979546) (lf 69826438291503) (lf 69826438291503)) (lf 3457327))) (node (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 417811) (lf 136352864895096) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 2023504) (lf 14430052505) (lf 14430052505)) (node (lf 1040503) (lf 1071960072789655594) (lf 1040503) (lf 1040503))) (node (node (lf 1515673) (lf 15033983132) (lf 1515673) (lf 1515673)) (node (lf 94905178124558541550665770) (lf 1144019866924613676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576329145188302878) (lf 8781442889593360089100) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528088969251) (lf 1144021519816441908) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862567473) (lf 9150621006130030886998) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 8707754993589701623822) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 59926403964941) (lf 1117024662070427760) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 846766893926080548) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8781713113267584204826) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 1144052856904466556) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549495889) (lf 990890335318802468) (lf 22549495889) (lf 22549495889)) (node (lf 70926084202577) (lf 891802890870800420) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 123159664885846) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 130849266335795) (lf 16711852233) (lf 16711852233)) (node (lf 2023655) (lf 1071964470836232234) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426501148682) (lf 136349911810115) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126004373065261234) (lf 136354475212844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 8707709956493916209164) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726655) (lf 108864805060676) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 55528894341157) (lf 1116999922454822970) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241712) (lf 1144046261780856944) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960547) (lf 1071934784022380558) (lf 7449960547) (lf 7449960547)) (lf 3260681))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 61027123585067) (lf 109962438344744) (lf 61027123585067) (lf 61027123585067)) (node (lf 51132995625029) (lf 135804450734122) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541424) (lf 7305757420083579682852) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879440525) (lf 3473785) (lf 11879440525) (lf 11879440525)) (node (lf 1515699) (lf 837756396002181150) (lf 1515699) (lf 1515699)) (node (lf 8255152219) (lf 6493893502061884063756) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 14898937898) (lf 8523833435) (lf 8523833435))) (node (node (lf 12684861581) (lf 963877533915988008) (lf 12684861581) (lf 12684861581)) (node (lf 11658900736126696767532) (lf 9372026949020989390894) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15504023779) (lf 9395896332) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 9445795923012080205892) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368103) (lf 116561655914580) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 846753703746043916) (lf 680003) (lf 680003)) (node (lf 62129722662957) (lf 792718200034115610) (lf 62129722662957) (lf 62129722662957)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 131951865233452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1745093) (lf 1112497972228702268) (lf 1745093) (lf 1745093)) (node (lf 1859795) (lf 8781541981979301953572) (lf 1859795) (lf 1859795))) (node (node (lf 12147957907) (lf 3211649) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 109962437427240) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 738667307521572876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727731888189) (lf 108863462883376) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52228882882575) (lf 13423370284) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671898681500) (lf 1144037463137697850) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 13134604253569890156580) (lf 6936669404126758780942) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304359002305) (lf 999920069864292432) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2751782949) (lf 1117009268907638868) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1062926485860220940) (lf 1630279) (lf 1630279)) (node (lf 138554573168868) (lf 8191147086930162090010) (lf 138554573168868) (lf 138554573168868)) (lf 3424553))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 1116994972639232058) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430036119) (lf 990900777659367494) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 882802288551657514) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 107214061928494) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 109963242799148) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 999876089398771724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 8781532987974186729532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 19327598616) (lf 1135014320159031342) (lf 19327598616) (lf 19327598616)) (node (lf 12819325087) (lf 125359359590500) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 792711605111881742) (lf 61029808136231) (lf 61029808136231)) (node (lf 9482770506747171700928) (lf 130856648556636) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 90068884532266470469812234) (lf 139653010145347) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695939) (lf 84667764465690) (lf 1695939) (lf 1695939)) (node (lf 140203907735783) (lf 10335420442) (lf 140203907735783) (lf 140203907735783)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 9150395792063801491480) (lf 59926403915789) (lf 59926403915789)) (node (lf 22549495889) (lf 16577232932) (lf 22549495889) (lf 22549495889)) (node (lf 70926084186161) (lf 11006197796) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1206988890263601156) (lf 3457393) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12685090997) (lf 138553498763388) (lf 12685090997) (lf 12685090997)) (node (lf 15101141145) (lf 14764703795) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 13288128554) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120407194820755) (lf 86865915248670) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 1135039055815114796) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 8117450174931155845132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 1062957271447371844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063587) (lf 954870336271843392) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 9298276037806919712880) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 9445723835731228196878) (lf 16040960235) (lf 16040960235)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 1116985077034582056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1531287651155091538) (lf 129750358917162) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 811091) (lf 8781496945983028166692) (lf 811091) (lf 811091))) (node (node (lf 1441934) (lf 3375485) (lf 1441934) (lf 1441934)) (node (lf 2023609) (lf 1134993975837818910) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 78074720927756) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 15972810794) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 1080956277062172683) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 9297996781644673400884) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772442787) (lf 8191345237617185357836) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 1062958370958999622) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912598055) (lf 126457260564582) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 98415686582284) (lf 1859779) (lf 1859779)) (node (lf 13429734148749317144620) (lf 84667764391962) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326235))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 109962840997934) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 1062952874139287612) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 1062939679261327396) (lf 2007157) (lf 2007157))) (node (node (lf 12147957893) (lf 878300893584719896) (lf 12147957893) (lf 12147957893)) (node (lf 4362543145) (lf 1008908582387138600) (lf 4362543145) (lf 4362543145)) (node (lf 191321265094740) (lf 7305649320498383061004) (lf 191321265094740) (lf 191321265094740)) (node (lf 68727329366109) (lf 11811815472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031887) (lf 126456924258348) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 1080987068757049408) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 84671925010446) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358904001) (lf 1153042459476590672) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10920724719606218145828) (lf 1117010368419266646) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 806229005224329230) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929839) (lf 7305757414586021543962) (lf 62129856929839) (lf 62129856929839)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 1080969474155085888) (lf 16174686377) (lf 16174686377)) (node (lf 15101255893) (lf 1112519963132674118) (lf 15101255893) (lf 15101255893)) (node (lf 16980549845) (lf 11811553322) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 105563586388032) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 1135009369000722476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 1152998479011069964) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8781541995173441486908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2885984291) (lf 109964250480692) (lf 2885984291) (lf 2885984291)) (node (lf 17114325151) (lf 1144039663100477540) (lf 17114325151) (lf 17114325151)) (node (lf 127008828350631) (lf 8117414147233648443406) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195139) (lf 140752387571806) (lf 3195139) (lf 3195139))) (node (node (lf 26941055131661) (lf 1135032463510175844) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794243) (lf 10335739930) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 8191345245313766752282) (lf 140203773485231) (lf 140203773485231)) (lf 3522869)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 837756402578964510) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 96760446189610) (lf 5839151123) (lf 5839151123)) (node (lf 13577380161132323012656) (lf 7231916400593078714404) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1215997189164187654) (lf 3473779) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 1117019161895043174) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008923978503880856) (lf 16577708126) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114361) (lf 122052099571754) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 1026927928028200990) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 1144052852273938476) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 8781532961585907662860) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204578824415) (lf 8707854102468317904964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130181) (lf 123158390112320) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545776) (lf 135802974158899) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 129751902421006) (lf 16846282987) (lf 16846282987)) (lf 3162383))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 131403519221927) (lf 102265050841132) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 135801497845808) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 8191237164420267802660) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 3473789) (lf 5570256915) (lf 5570256915)) (node (lf 1564839) (lf 8855301933377975222302) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 7231817308207136849932) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 103365904662576) (lf 17114816731) (lf 17114816731))) (node (node (lf 4228112411) (lf 1135014319756378152) (lf 4228112411) (lf 4228112411)) (node (lf 139100906021021) (lf 1080987067951743028) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520101) (lf 122055186694156) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525313) (lf 9445723866517553774662) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503532199) (lf 138551888470140) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 990868891822161932) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873125) (lf 1062934181702877210) (lf 132507057873125) (lf 132507057873125)) (lf 3326241))) (node (node (node (lf 122887) (lf 3195229) (lf 122887) (lf 122887)) (node (lf 62126769446957) (lf 1135002774078980142) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 13153894451) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131061) (lf 8707854084876131860516) (lf 8121131061) (lf 8121131061))) (node (node (lf 954848893111255172) (lf 1080971123154092056) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639529) (lf 8855392010868080934952) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 8707601870102859120652) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 120958090969136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592719) (lf 138551552344108) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9150666030031676768320) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 8117306060842591354894) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224751809) (lf 15838576720) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 828759099802173604) (lf 131956428636171) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466154191170060422) (lf 990890333842407438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324327) (lf 882790194729222170) (lf 69826438324327) (lf 69826438324327)) (lf 3359023))) (node (node (node (lf 145138219270148) (lf 3506535) (lf 145138219270148) (lf 145138219270148)) (node (lf 434227) (lf 15034024092) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 655411) (lf 15101255881) (lf 15101255881)) (node (lf 16443416757) (lf 990895278289027114) (lf 16443416757) (lf 16443416757))) (node (node (lf 204823) (lf 116558702665812) (lf 204823) (lf 204823)) (node (lf 67624059232283) (lf 1080969471201902636) (lf 67624059232283) (lf 67624059232283)) (node (lf 1576329145188302934) (lf 8117360102938608271372) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 9445872513900345131228) (lf 8781641074365243818044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15235063971) (lf 1080971125033140276) (lf 15235063971) (lf 15235063971)) (node (lf 8657575999) (lf 1080987070099226708) (lf 8657575999) (lf 8657575999)) (node (lf 1108012517094375590) (lf 107761669537806) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 140753461313646) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964965) (lf 1135033563021803622) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925259) (lf 90163376373796) (lf 1925259) (lf 1925259)) (node (lf 8855513644349823500462) (lf 129752707727386) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 1144001177240715294) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 5369126954) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 96768029491236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11745353871) (lf 3375481) (lf 11745353871) (lf 11745353871)) (node (lf 466995) (lf 1144046257217454192) (lf 466995) (lf 466995)) (node (lf 1117015867118911640) (lf 15972810803) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 140746078945322) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 878300894658461736) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 123158725509166) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 108861046964236) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8781650085962545086532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026913085091496068) (lf 1080971125838446656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620096901296) (lf 738667308125552652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 68726792478821) (lf 738675004102967322) (lf 68726792478821) (lf 68726792478821)) (lf 3293455))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 131404458745999) (lf 117658213859372) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 12013928496) (lf 14832804037) (lf 14832804037)) (node (lf 2023603) (lf 8117459195324550135844) (lf 2023603) (lf 2023603))) (node (node (lf 1728659) (lf 3408255) (lf 1728659) (lf 1728659)) (node (lf 2023591) (lf 9372080983420424912926) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 8191048000041778364428) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 107763951239216) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6375596047) (lf 102263909990444) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971869) (lf 9298023806540972556346) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 140746884644876) (lf 59930162274341) (lf 59930162274341)) (node (lf 14167680482238152966208) (lf 129755660517446) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 15503581351) (lf 123159530987604) (lf 15503581351) (lf 15503581351)) (node (lf 954873085387358340) (lf 12013633548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1135039063399416036) (lf 7231916395095520575514) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333661736) (lf 954865386053599290) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967038163) (lf 1112519962998456388) (lf 14967038163) (lf 14967038163)) (node (lf 7852564565) (lf 129753378816036) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087519273092) (lf 107213659275304) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 8855464068462118993960) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 882782497342308364) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 129754184122416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581552459918) (lf 123158389964846) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 9372062987713613070400) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 78070694625294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141303956250817) (lf 1153051255569743952) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 32438747504683) (lf 138553498501131) (lf 32438747504683) (lf 32438747504683)) (node (lf 745539) (lf 98416625795098) (lf 745539) (lf 745539)) (node (lf 13503584177088541573222) (lf 108861986488346) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3178801))) (node (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 1482931) (lf 138551888150652) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 129749620490291) (lf 16711868569) (lf 16711868569)) (node (lf 974951) (lf 107757508788266) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 126456924700774) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 15034023980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576329145188270110) (lf 7231970430594467725324) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 9335178535360133824700) (lf 130854501072956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078370853) (lf 878307492936286266) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575997) (lf 9372026971011221946454) (lf 8657575997) (lf 8657575997)) (node (lf 7449976939) (lf 8781541969884674048014) (lf 7449976939) (lf 7449976939)) (lf 3383707)) (node (node (lf 33538393350181) (lf 1135039060579942512) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893165199) (lf 846775147242684452) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 9445795899922336022554) (lf 1974385) (lf 1974385)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (node (lf 59926672416781) (lf 123155772538904) (lf 59926672416781) (lf 59926672416781)) (node (lf 2752593) (lf 11006271524) (lf 2752593) (lf 2752593)) (node (lf 70926084202545) (lf 90165322530852) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 125359359230052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295834777) (lf 130853897093200) (lf 14295834777) (lf 14295834777)) (node (lf 2023639) (lf 1153029265336860714) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426299748362) (lf 136352529350776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227824150620029082) (lf 138553498501164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194702) (lf 8781496932788888633356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 69827243663455) (lf 990899676335702084) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421873) (lf 1135043460572610680) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255299691) (lf 8191345238716696985614) (lf 8255299691) (lf 8255299691)) (lf 3326217))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 123156577878056) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045637) (lf 417834) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525040) (lf 8117414159328276348964) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1163404) (lf 3539321) (lf 1163404) (lf 1163404)) (node (lf 1564857) (lf 109961766338590) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 7231763265011608305676) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 1062971565098647594) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345229) (lf 123156577148968) (lf 14832345229) (lf 14832345229)) (node (lf 11658900734477227950124) (lf 7084387492795500675124) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15772459235) (lf 1062926485121794060) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 990900775847329862) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 2751782947) (lf 117661167542358) (lf 2751782947) (lf 2751782947)) (node (lf 1614019) (lf 891789696731340812) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 846761396367867930) (lf 68727060930605) (lf 68727060930605)) (lf 3195163))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 136349911810092) (lf 1450033) (lf 1450033)) (node (lf 2007253) (lf 990895284127760444) (lf 2007253) (lf 2007253)) (node (lf 1859763) (lf 990882084149657636) (lf 1859763) (lf 1859763))) (node (node (lf 12147990675) (lf 3309953) (lf 12147990675) (lf 12147990675)) (node (lf 3825639465) (lf 1026913080728453160) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 8781541988576371720240) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52231030431759) (lf 116561319460908) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 9372026955618059157562) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 7231817309306648477710) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969569) (lf 14764703824) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 3288670247) (lf 1135023667417153620) (lf 3288670247) (lf 3288670247)) (node (lf 1468229559387742274) (lf 1071933684510515212) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999)) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 1135009371148746810) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 1112510067527876678) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114389) (lf 891809487940616234) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 107214464581684) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1135006070465789996) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520860) (lf 9395585036) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 8117459208518689669180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 19327877150) (lf 1144021519413788718) (lf 19327877150) (lf 19327877150)) (node (lf 17114325179) (lf 131956429357168) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 8117360104038119899150) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506747171569856) (lf 140752253354076) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 90068884532267569981440010) (lf 139653010710654) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794255) (lf 990890334647713818) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 1062934181703188506) (lf 132507192058031) (lf 132507192058031)) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 59927477723149) (lf 1144024266716463128) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 1062939679261089828) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 1062939679261016100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771370446980) (lf 3482023) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416622757) (lf 139653010391166) (lf 12416622757) (lf 12416622757)) (node (lf 16711950489) (lf 14764925020) (lf 16711950489) (lf 16711950489)) (node (lf 1693419988264583224) (lf 1062958370958917674) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6862900449933387776138) (lf 878307491057238046) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 1144046255204073516) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 8191237151226128269324) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457101795695841518534718) (lf 1071964470836330564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905424130211) (lf 963877535526600768) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728433) (lf 9372063014101892137072) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726115) (lf 122055320911886) (lf 15906726115) (lf 15906726115)) (lf 3260685))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 1134999475544096808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531287650685304900) (lf 140754065293354) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 111830139851395718072385586) (lf 7305793448880598712356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1441932) (lf 3391869) (lf 1441932) (lf 1441932)) (node (lf 1564851) (lf 1144001175226777630) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 8781289767206029213708) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 17180917802) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 1080956277062393896) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 1008911881727377460) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 120955675049996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 1071965570347958342) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11342766243) (lf 131954818023435) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 76973800554508) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 990876586591207450) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178785))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 62126769446959) (lf 123156980531246) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1071960072789655603) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1071946878650286116) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295670937) (lf 109964250251288) (lf 14295670937) (lf 14295670937)) (node (lf 4362543129) (lf 900825489865179176) (lf 4362543129) (lf 4362543129)) (node (lf 191323345494106) (lf 738667310071709708) (lf 191323345494106) (lf 191323345494106)) (node (lf 68726792364093) (lf 1062946276331094064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076303) (lf 131948912074796) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1117015865776078912) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 9445426598155821203470) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 14898937936) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 97318121824421) (lf 1135024766928781398) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 98415820488718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826572574823) (lf 8117414153830718210074) (lf 69826572574823) (lf 69826572574823)) (lf 3309867))) (node (node (node (lf 891803995751956615) (lf 3359079) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16174817457) (lf 1144019868938387520) (lf 16174817457) (lf 16174817457)) (node (lf 14430150857) (lf 120958292295760) (lf 14430150857) (lf 14430150857)) (node (lf 16980549813) (lf 1062946276330831914) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 107215269888064) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 1144016568389681196) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 7231916387398939181068) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527037) (lf 12617121852) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2886000675) (lf 954870335466537012) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 1144040762612105318) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 103363622961166) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 8781713150650979549278) (lf 3227907) (lf 3227907))) (node (node (lf 59926672416811) (lf 1144039662764933220) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925315) (lf 1071941381091909658) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 120956614574106) (lf 140203773255855) (lf 140203773255855)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 109961767256094) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586579) (lf 103358119960618) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363565) (lf 7305703376888051138596) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1215997190170861578) (lf 3506547) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16443220149) (lf 1135033560404557926) (lf 16443220149) (lf 16443220149)) (node (lf 1117015867253227672) (lf 15838576691) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018041) (lf 655402) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618172539877081226) (lf 1116999920575774750) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 6862999539014284247086) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 891789697402585100) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 9445723865418042146884) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436549) (lf 1026927930309902400) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 16576544819) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1126030764565946594) (lf 130851414065166) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211535))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 105563585773612) (lf 105015240155279) (lf 105015240155279)) (node (lf 1745107) (lf 990888681219186736) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 107763145932836) (lf 2007219) (lf 2007219))) (node (node (lf 10109185075051814371347) (lf 3539325) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564823) (lf 1080987066475347998) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 7305604284502109274124) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 8781496952580097933360) (lf 17114816699) (lf 17114816699))) (node (node (lf 6375596059) (lf 1144021519011135528) (lf 6375596059) (lf 6375596059)) (node (lf 106115557138589) (lf 1144037462735044660) (lf 106115557138589) (lf 106115557138589)) (node (lf 55531981545509) (lf 8781650055176219508748) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926621089857) (lf 122059079008326) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419427) (lf 139651399532555) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 999876089398845452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 1071941381091835930) (lf 139104396091627) (lf 139104396091627)) (lf 3457315))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 1080962877085319220) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672278) (lf 13154803780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 8781641061171104284708) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087519273106) (lf 1116999920173121560) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120639513) (lf 8855401018067335692328) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 8781388846397831544844) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852565098911132447113276) (lf 8781641067768174051376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 139651063988268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 9298239982621621616704) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 8191093037137563779086) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224686305) (lf 15972810832) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 96768366002340) (lf 131956428636227) (lf 96768366002340) (lf 96768366002340)) (node (lf 8486466157489704943750) (lf 9529876494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833839) (lf 107762474844186) (lf 61030076833839) (lf 61030076833839)) (lf 3408175))) (node (node (node (lf 145138219417606) (lf 3539303) (lf 145138219417606) (lf 145138219417606)) (node (lf 483379) (lf 125357748617316) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 1466448) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 12616957994) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 466969) (lf 116561320050772) (lf 466969) (lf 466969)) (node (lf 34638576050203) (lf 1116998268757737516) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422495262) (lf 96766418878476) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 9445872513900345131196) (lf 122058407919676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1017911383462019235) (lf 1116999922052169780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362575929) (lf 9298239993616737894484) (lf 4362575929) (lf 4362575929)) (node (lf 1108016365720617126) (lf 9445615749340171108366) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326211)) (node (node (lf 33538124898317) (lf 1144040762276560998) (lf 33538124898317) (lf 33538124898317)) (node (lf 1053962173398139018) (lf 98417296883748) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 9372026984762365821102) (lf 130852219371546) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 92369446076456) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569875) (lf 16576544810) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541484) (lf 8707655926492527198244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892837519) (lf 3408249) (lf 13892837519) (lf 13892837519)) (node (lf 516147) (lf 1135043456009207928) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 16577839214) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 999920069864292394) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386186381) (lf 878307491728326696) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 1144024268192858158) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 129755526299716) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526037914533249156) (lf 1116999922857476160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 738667312688955404) (lf 1597507) (lf 1597507)) (node (lf 59930565189677) (lf 7231862351899992031258) (lf 59930565189677) (lf 59930565189677)) (lf 3326223))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 855780697969049742) (lf 15033663532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443482325) (lf 11812134960) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 8191246171619522560036) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 810740295393443880) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 84671790792716) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 8781532981377116962864) (lf 2072701) (lf 2072701))) (node (node (lf 6375858207) (lf 107214866432044) (lf 6375858207) (lf 6375858207)) (node (lf 1135012671898730676) (lf 123158725607482) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 64328208785445) (lf 9445795892225754628108) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304359002361) (lf 130855172161606) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 1026930679425286276) (lf 9396215820) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957302051044) (lf 7305703371390492999706) (lf 131957302051044) (lf 131957302051044)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3211615) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 123157785837626) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134471) (lf 108863664291910) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 130852890460196) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 10470121516) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 891789696731267084) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 130853695766576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581552427150) (lf 1026927929101942830) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820014244) (lf 990869989521440782) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141303956119745) (lf 1153052355081388112) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 90067113590792198824411146) (lf 138553498501187) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876611) (lf 792718200235491354) (lf 876611) (lf 876611)) (node (lf 13503521126143666995246) (lf 9445624763136495632410) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3211569))) (node (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 139651399778430) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 129754385449040) (lf 15101239497) (lf 15101239497)) (node (lf 974935) (lf 999906875724562474) (lf 974935) (lf 974935))) (node (node (lf 50031738707987) (lf 131954482839664) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 125357748158508) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 7305757406889440149516) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 140750105870396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 24741763391493) (lf 109964250529850) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362543153) (lf 1080990369439416422) (lf 4362543153) (lf 4362543153)) (node (lf 7315742819) (lf 990869989521752078) (lf 7315742819) (lf 7315742819)) (lf 3178761)) (node (node (lf 26941055082509) (lf 1144046259834699888) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 882803944261713956) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202605) (lf 792723697592254500) (lf 70926084202605) (lf 70926084202605)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p29121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e45587a6a1a300c406c50cf85c20e4a866c8a10d15401e0b48855a00e2152865c09d0bed43263c0878b91561e2a863c3ab07ed43161d38051077d41fe1c18efe910f021c83f430784fe0c1a42bc857110e2062861c6b50e3942ae36785aea0e300ec83847c9a1561f22860c713047a17da85fc69701f6125a6c6c6c90d9e363285ec0f3050a036285dc37904b542e63678f64a167006485944198832192a81ec5132079224e449862ea16f011c08c80bb01b542d6013819ca167009c0cc50b185e63a5a857c4cd10f7422c419407990f622ac419407780f2000403b50ad874e138c2248439215142ae45488129097228c425430584fe0c123d2c7a511521eba844c71121111ed640587b4a1530fdc853c5950b26192a852c37902cd428e14782c0a14303cc06a509f8e2217da84ec6b10609426e1fb9099875a192a84bc2f30649201e4558806a12b0c943e488a91009424e14780d88f27202c3c95091887a1392847c38302cd1ece44387b2a11b1f2445487dca11722ac42a50898a2e1432843c4b30a19421625987110a2a1432841c08701763f6a840c247015d41fe05d84bf022141f601d808ca0f7072483cc40d04ba41de3f08838a0eb1a1c3418510a0e71a1c34185068c8f0ac43238572a0e3022c3c4878b115222ac3d287810206002c03a506f887e1a5424b506d807601d23d4c8870f5141ae30d85f6a0d311842835067847e17ea7c4cf890119419622280d4a0c70a0c14080369f133e242d750618392061a3f0c8610fc1417e41d8406a077010c81d505d80560074047505b809e112c1de488183563dda287c8611101142e28783e70a1541661f483f10a113fce34183671fe51c76341871ca0af1a7433d87270ba61c2a3cac79511521dfa417c82f07c5415640a8832a0a70234828c40720271e4c405883a8f07226c3c148b9a02622e2827c8ab10f541360be8dfea097021c042835f01de055a824c6670d31411e1b0874d0735411623c851085fb09dc17e5043917622e2820c4ad0286040a15bc2b7073540fe81c808c902b22ac40a503ba076022a81ec44109c940ee1d990398f26202c40e50379046226c3cc503590ba22a4418480f901e204445b47e791461f9a3fdc8bb0ff51a4633c8690a0670394423503185b60762817c26d01551f960da85748ef31de43f28288a05b039420784589fdf1a047f7502b88c21422814c4330c953fee1708ffaa04f190437c50258d020ba47f7502386d617d2810c361072d407e15a82a703b14076170836104d60e5234cc68105d21a627cdc6810d31211e33c86531f0a1a3c80988468fdb07341518f9b0f811dee3bd87ec851309d4144501b898e146a80cc6830d561c6241fc8b1107d405e19b901584de0e627fbc6851fed404e45d889c8f8f223c3e3480d901a228645188a0a02309bc1cd500f8cd61be2181c08704fe0c0a37bc6ab0ded40363e3888f1149402e7fa889e82bb110406d415982b20adc0ae50098f16401e45587b0a00b19ac2dd8555200718fc37a50018cde1be27ffc66f0d561be27fec77b101d3fee1b0839a86070d6c1814ff9909a21ce447887291231a0433482df0d311df63be88910c5d3fde29285749feb22c43f24ff38d6e1c723f7c77d0fde0a8a7f8c80d0f8b228c3e2486f917621ba7d1cfa31f093fbe3318698911b223c44646438c860b027f6c0850106029a70fc27f1c3d39be13f86830d6e192a14dc27d053533e667c8e6f041a336267cc1f303ea33e27bfc35103ba1a8c17dc27705f5387e35b8f7e998f387c66381fb1bfd3fae0428fe9810602aa7f3c18103993f9643788bb0f813f8e0fd85830b5d3f8645d88469fbf1aac38d4fdd82e607027edc4b902211bfe13f83050c720b0237dc6ff0c621bea7ecc27f0d620c227ebc66b0dfa18fc2ab4b8f84fe0c0a2afc66d0df9156634281b90a5615ca1cec5590c66157a1ccc39d054e0e625c6cb53170a1cdc5c44b5596aa2e343948b8e9fab19c42aa4fd385ce07621c5c39107160b027e8c46107a121f643e88179136205a7e7c2b50729116e33f845a9f9b012c1df4fcb84623f2615187d911461fca1e9c3a907a51f6e44787da83b70a0c0758f8083af075c15481da9f8f06f4292857283c302040f04fc591521f223b8c08d0f1a1dc440b83b49f870b641cb4fc18f1e3efe44388569f7b0e8429e83b49f770e8429e804507691f3e2c687cf006a007c0bb85750aa217c41e185bd0d6a19b420d864a8f9f06e40db85f48eeb1dd43e74fb98b1a0fda7dbc04507420ed40c58fb590361ef643087bc9f6712ec32547cb91561f2a7d8c21d01293ebe04a8f8b9f161f2a7d6c4bf07ed023603d808c9f5701147d4c1c900b601d27d3c5890432078204ac07d01293e9622b8fa38c5e21247d0c8b11125207e454881e9f3f160c2d64f9d85461f8c7cdc8bb0fdd3e663e488a90f113e5e03080949f070db43558f829f2b020404a4f938f123e4645487949f1f22a43d24f8d8f4e3e2e45587969f13220443087908f77226c3dd4f87869209dc0ee831105f53e1620784569f071a0c28087430e393e0634281b505813dfe1b3830a860f0d9c35b8306832b100c051418f831e065401b4f7d837a15e27bdc51d0a853de61628275030a0c6c1434b7b8cfa19fc5bd4b1986920d2c58c4f778a3a159a345c6790d15283616282cf1419) (ReplayFast.packedGroup 6 0x46d621691b39086209a8c6c115029a46328d8c40f0a3a10b48d7c54310d221027f2c1ab1fca22028d6c40f08ae10b48d5c83f109146a645d8510a34f1fe4428845710ca128c26651a5894e04cc88d8102a34703ec07c82c0a2ff0ea48bf51a182ca467e3d9879a9eef04747bb519d80da0b028cdc1330125466609e8092a32f1174210519580c204cc7c9c0931f26022a8c9c57d0ba216b28c8c227012d1136376844d09d1463e2c68fad810e3eb28c6c81109d1462e274811523130d944085187a2c6192a8c2c5512281460e02a8072a2f745ec045511989d214c488c4f95842e3e523b9c7750ee50bde17b82f903454606024808ea2ff1634879517d81a619d406a517ba0720ed28bcc59122ef163c3255175879608542b085f4a2e71afc26551078b1205b48835171a1ae192c2c883f6a2df16243fa516d8fea217a8b5c3a707ed45a622f8420a2cf070c03a5065809e41928b2c45f22c702f421050c58aa2431206ec3cb206e3e5a06bc0dd003a035a8b0c1ff039241f4864906ca2b7153c2a4915a8773151c2a683b921ae13a42dcc5b907ed457e260864aa18f1bb436e90d7218e192a8aec04d033a00c406a515ba1ae139c27286dd205145660a18092a2af0efc1de83f70a8e153420d84bd0c95455637385bca2a71dac8a751519f8a453e3c4808ca29b01442a883c28e430d9c35b8720a29714942b951498a8621a4412473f8e7e1be28a3c2271f4d45161f485bea28711141e151418b1a44fe30c85bea27b1ea41f1513b8b22163c221c4350886192a89cc4a7020d44de25084cca26b2074899c793011544c63c4808aa25f1194078512d83020ed2878c16b21e144ae2a685c30cda0f0a894c78b0115449e33686f8a24b170c27083c2a2470f647e651218e22141a88fc0eb01da00da88ecf910125446e3d4879b0125446635f85b0a1d7012c875511782da07827d6c3ff1f5944563388556a2271b1c30685aea22311841e7510f8f9601f42c182170fea00540f0510da1ee0ed2885c1e10fa220ba7d8c0551f6144264308870a20f089c0f05105846e0c12881c4a1105d44061fe8069042a028a87fc173006d43f62538104a1f7013c1e150f58b5e438e1f084cea1c3152c2a9864aa0af3e3c2539057020543063d188bea13b108c26650859f1e129c083905780261fc2820c0bb022140ee01d808aa05b013c8754fd180aa024a7d3c05501293e161fe806901453dde05d80d4918f143445dc6b706ce0c1210ec21d1f2d22c60a18895115f002c04948ab8062034a454c03b21c11f3e1f387ce914701ec81d477180861dc244dc3a121c5226620190c0912f19fc816489580fe4102440c67d1101224e1fc8fd083bf02040ef41e581020792447c67d1eed15a633e85688acf19f42b343b387420eca0f3c08103cd078e04081e290d702047d343b787420eda1d8c3a107610ed61d083b488ab19fc22a44578cfe115a432c67f1f091a3633c868c8d1f19e434744598cfe1162386c67b0e191c3e33d870e8e1719ec385410180fe0402083c07f020d041603f8104878f0e8c1e343cb87460f2a081c07f0205025e03e8096850f09d4143409380fa024a1e4c3a30791022e03d808a902309fc84e480b87fe421205bc811016d200e40888028f47228c3d1477790161dda3e8c80b0fa11efe40587be8f5b202c3d6479f90161e7a3fac8ab0fe9005e45580168f7322ac3dc484f90ca213a421c865108505c6447817090d3223c43547d3911e1f4a430c8b111251db6458876c90bb22c4457482d916221a23fec8b10ff91f5645d87d490572184463480990c220223b7c89b0edd208e44d88228fe322a43f8476b91521daa414c8a910b918be44c862e904f225c3174825912a18ba1f1c82b07c51fde41483e28feb209c1f147f3905a0f8a3f8c82507c50a8e3fb82a28f6f1fd415147a38fe60a8a3d0c7f1054505c63db8170816f1e8c05b476d8f4202da00bc76d002d1dde3bb80168ee71dcc00b476f8ede005a3b5c76b002d3e5e03e8f96a03b0d5c82b47e58d0a1f927efc6831fbd1d363a6901c9fb7021c7ed4fc78d0a3f1a089c0870225043e043810e822b021c08a4117810e045a1ebc3a907ad0f3e1d483ce832b02140ca40a3810a028a38cc6830e3128361688a0c861709fc185430984fe0c22390c6830e411c6e341871a8223021c088442187561082047c083011d0ef61d383bc8e3f1a0c38f45758d0a15d27bec6851ef915e634285788ae31a142b84f798cbe3de22b9c6850ae515de342857687ab0ea41ea43d187520f42297c3ad0a5d0eee1d383ba87870e9c1e143c1874e0f021dfc3a7077d05de140817688d71a1c2354647874e43d231ec63d0c8d416e1d3905a8ea31d448124b7b8cf22dea7e6c3a71f9943e62b781c0a1ef20543c050f580a211242a983c2a1e70fec1fb50d7896e435a878c531033943be1d483d920b540ae1fc902aa1db08cc7ee488990c22222875c3a7087a0f0a874c7030bc1439e201823b0be94396026819ca1c7010c106853d0ee1438683680730fdb0b4c3f64fe59fca073286fc87d0b591e1e4058786a1bb08340fd8e00a1b71b3c2674fa180b641b23b4c5170ed1068e151862f1f421fc20cdc1a3003e066a86cc1490581435e25a864aa15300cc06090a8a0df41bc32550d58eea1eaa869c89d0d151fe615188110ff1)) (q (ReplayFast.packedGroup 6 0xbcc1f187f30f521dd4083801125654d1617786bf06854d0e1bc825ca683128486d533f83de183c2c1933d881601e42d6533b807e0eca99cc0430765142640f8f9100c2215c049844f0a114cde936888ea66b0fc42db84e8a667016c1e553319f3a4a3a997c4cf226744cc42d489387520f644495031833a06840da9030a4170ea44494629896648fa218d20b03c910ae218862908554cb60728864a33b01ac8ce52b1a562022a995c12124bd4ca625983f90a0d4c9e02583c2a64b0154441c88300e54c8e018801f01b1434602690d103414c860e6900da01a1a3a98fc16923861ec298ec40f08594c6e1af930ea63320dc203531786be056c1558396a62b184420650f3875243ca3cac0551fa21e5497a53138a3a068a988c06907fa0f42987c2e3072d4c361ec83baa61718242045309809a0364018819ea60f050c7e8530584120232981c6f30de21552980c12901ad4bfe329868ca5fb14041b6871ea5f735646ba853d1b294476095808e95db438402883c295c7083c5714aeb80aa447403a4ae795ce3aac1078e7695cf07ec0fb8efa82bb09f4141815c95c707dc1048e0e95c32b8457c8ae7061e2bb2570cae115d60c5c5714ae186260c7457052f988d60f6c249510d807e443497a52f79af2050c6ee52f5807e01ca979c04301194bc601f803d17fd4bbe37584eaa5db20c420552eb8a7a3442458cf8f1f2222c2974c617250d45ee021917aa5cf15ac1eb52e58f521e3c04652e387e20f9c970c6850d0617ea96fccd30a7a34e296ed055081147c632a91f0a5b71fec456503f808640fc1d952d987e20f9c96bc6850d0617c296ac05500e94b4e03583d29f1b0134069477187421dc244acf8d1129486602680d701aa09f490c52d188d60f3424e52cf8afa1fc2835c71120d513f6097844f09f914260978508a59b22bc08152cb894e040a964c6c7099d4b1e36792c5894e133a961c4a10fe94b0670691fb810247ea95fc47107a14af603083caa54f4a9c04652bb840e41f295cc70309f5215e03083c889a3215c26852b78766215c26652b5851a034a959c58303c94ac63c5883308194abe02d83c8a55b010c04552ab9f22476a954c121011d4a9e0fd8e0ca54b022c66952a391220662950c1b103a94a7e25f8112a53b00dc83181b705811abe35686af07ed475e02791d6a5370d5c38552998432078a94bc6ab0e861bd294ac6a705f94a4e19b8396a5231a74385528f8cb20b3c18e82888e831d041b585e91fbd4a362f2871ea517183c20452898812492404a52878b1a1702942c6ab0e3949ae25084ce9f7b1e343c588171f7a49ac1da528389660ffc1fb52818c32100c2fa527fa466102293ed231080d49ee2109176a47f146491f5109a212159a93cc6bf09c549de2bd86bf0b8149d613d8016a4e7207c3c191fc90f31fc443c85aea4e30fa4937d0590a0e0db438d526d82de06b40f0526b80b61e04410807300ea0f2c7f2c2d31fc949a63c191fea4cf442444051fd80b612848fe52658f8e1fa28f2d1e52081498e28e80f70f8707343e18542a4c30fc42df525f8972139292ec1cd1ef61f0e41687c2a4b7011c093808ea4b310cc21f9178a4af12fc92ac1192081494e828903aa2430ffc890511da23a1dfa928c4a70999493e3c581fb20f945de2e285bf0d5a45da8a9c07b03e605b48a9524d8ede1e32224c5910b1e112421c864aa17b3bbc1ed90bd00963ad40528d6f011e04646e8924b826649169228406a4931e7c41d52478fe220c2922c8311f223f42441c783106a101a3dfc7bf1105490e3c3883aa483005c913c76d0f4142f61ed804f07b6489c22283c30a623bec6818ee91cee154403d83a300b600ec71481f302da02343c887890f1a1ef43b58783031602c485e8072a47f1b9c271523d8aa2066a91dc811022d48e62a883c3246f44ec2df523582da0622919c823106948c6809808aa45f21ec26952279dde340c913803b20a548b64198406a457404c0465229894e1fd2913cd0303f639da912c00d23f11f2602287c91f79488e25f815ea44320541d9521f8b1a17da90ec14f110d486e025808ea43302e41605217876a206c40e87bd0f0e062490ac00d00e9484e89e8106a38308548e05211860a1ae41fb520f8d7e170a7dacfb50311483601b80c70341482e1a88fcaa4131e1c03a52078a4a192a902c4bd09764772901c5830fe148060308092a3ff00fc1d991ff00e547f625284a3007e0f2403980e123f947fe21190a0a3fb0ecc1da83c90796109c28e8fa4a07b12cc093903ca3f7160c3fa51d7888a475a8fcc58303de07828fbc58303c147d608a9189022147ce1d98857226d47c6165868ca3df089c7cb51ed896611848f583f70a520f5a8f5c4610ae60f5a8f4c82910a517ae25984610a260f5c2f58506a3cf1adc1b3871aa3cb0d9408a51e390ba1b4a8f0c4c3098247728efc5950b26110a8eec5470a9a192a8edc1331fa1476621e91d787b20ef28eac1b90a5605da8e9c51309c5426e36e9179213547463358556887710ec8bc51cf82a6055416051cd884644da8e5c11d239302ec08a51c787ee045435c8304a38b1e048e1c78b2075470609780a2a37f02c400880db050a062a8dec191006d46ee09b84ad0205424e07d9092a37316240f051b780ca019c160518d829a4362258c0bb231a4102257c4af0962) (ReplayFast.packedGroup 6 0x324c04f823103a2073c1349025053e0db4193429f838617143748273053e0a842df83d70b1e15ca193c14d02aa2fbc5f88be90a361c0c5c642a18d0e03bc160429f825e09cc0218be5172a43620edc3a100f608ec60e858d080608ec2fb8231053e076c13891510b8a066c3a28bfa83b71634201823b0bee0db404c9281010a09cc13b827503a23e040ed8149171e45040c98969031d0a7e2c68403047617dc1b68b9717324e42118c231053b3274021808b0f221e2c3ba8833080e3002118c327074201ec60e8c170b1a100c19385f72502171c12393d5053a0a8414f827704ea0ebc1b685bf0a4a156c318866b0cca19cc1828b2b162e2ca459693a704621f6c4524c17864e0e8403d8c17183b4f4c0ca4c178b1a100c19385f706da2e5c5cc928697370cfc084834497331ba49424b97825e053c5f2432784ee09e410a823b064e32745cb8531184e16240f387cd180e1eec60e4b9780861714374808b0f221e2c3ba883318023284205432780860c9a5cacb9717322e545cd8c138c0a0dca5fdc09d04e22fd616c938e864f2fec9f4808d064e1e4460993e117e92fee13b82790086313c60b8bfb0b1207cc9f24c85a4a632127f8c19b067209c25f2c27b04ee010c04587890f163e3c4198101080e2f9252cc29d05420a7c13b8a6314d2288c52c81cd0e5e3fc41c24c1d83e64f3a600cc01183a07cc9f954038c0a102a649c27b04ee010c04587891f1e04048dd812f0146100464951518a6245ea642c043183a3bbc8a88c84a80319ac2ad53ff98ea4ffc650c60519414ffe02193eea0ab0ed45ebd055080d1ef69ea8bd6864f010c0458791101209dc13a82090f7a0c9c29893ed8d7e17128a8d3ed03ee45429fec29303353ed60228fb4a2a701048a9510f83de443a842c07f2109415e03f9056868340641a053ad8cae4eb28b7c08122dd47ae1fc91ea8bd70fe42f55061807a4182805c2cb20154d862539360a74f1cc49d343df802a0f7a86ec20f21b94a4e16c9292a50308ec94040b784f602da0b8c27902e11db613d876ca72b0d3c9ca539386a64e4a973c3fb25cd4a561a99294a32f12ec8cb50dfa1be0ed29fdc40102aa0dac051539f86724e7a9fcc04b07794fde3328698a7eb0fa42e053f384ee09e49f8c58903c94fbe9f18408a7db16249ef53eb897243ca9f4c1f704122fd29f3c58927cb02347cc81e4a7c741541da53e18b121dd49ef47bd808608243de808ca7bf09dc13c81f703c94f7616c839aa7b71bcc9e347bd8f221ef49e753d9894213da9ebc6b90b2d176625085cd0bb2102c81a84faa7ab0e8403e805524994ad607d92b4a7a7014c926513984f609dc89c524d84f609e4021924d2559408e81185f0a7a302ec9b78036a6bb01349ae53cf84f209d4020818aa79b0e844514777874201f413d827900aa00fc20487771075420e08e9082a0c309e413a9060a797016c97a53c98de64f1c0ad91d38966474a9e3c4b9024613a2912c8a10ffd3e564188f9110661f2c10b92251f294f160628036a78713541fb50a38bde428a9e0c05523314efe1fb9099875642628c5c127017612e48c59254a77b04648ffc0bb23fd4eee267857b241d4ee608c921c904b20944348544831300340c453b780d2224a9dac3a30bf14ece280871ca287013c8a15319899a3efc98c4fb59f6a0ed2904c1c900aa00f49048074a6d704f4250936aa76302ec08b53a1808e023a904c77f1f223e528f8d209103917e625087f08be717e41f485f2a0174e8480591f0a42701fc1798589242543fe05d810e8bdf0ea403690fe86831c7c7f98361068117b62f685ef07ed4ebe0d685d1111d4eb618f85a90da54eae32882d50d194ea616a8690a19b433445953a78c9e1a329d2c1a903994e8e32d8288901f203c36953a18caa0a1a9cfc2d9273b19bc14d539b841a07ec7035399810e4e2a9cbc36b0e3d4e56394870d8d3a1c32825cfc51f1e078c0ef83e10022041a283c6dd26b10fae043808502b20fcc1f5904b0eb21d1428353938d4e1c328e2c03b00aa471403a53918c324a1a9c7c35f072d0b7e16f866905354e361fa85c080f301e42d747c18f8201743f7538b86c62e3a9c4c6f30b814e1e0fd808ca6d74dac27b48638f3e218a9c2c259059a096a9c1c1fd21754e060959180a6ff05b4435537d8de2192a9bdc069006d4de60fe9342a6ef192c85383ad25054d9e1f785faa533053405d91c686ff162494c437380b64d9a02cc03d039210344198839106a1ee43f0878304ba4d0c03a837f06e6003402b8059030e06243d0865f0ef14d5e034883926ae22241f085dca2230fe4888537588c24ca29b9c07f05e61624842537190f6133a923d2470809017602e8139012542d600c90b48f3b1e7444485e0a6df009c2ac83d291171f44445536d8a4a15c29b5c8630f3e024a9b4c05526cf10249b2d24300e91eae253813302090f7e1ee801307be4d8417987ab26c71dd40f2536185e6041a9afc13302ce1ebc7c88096a6bb0a4c0cc535b823648729acc54f0a92192a9abc3fd107220c4444882909f613d4097844f01460f5c10a85610bc54d5638085e2a6a706ac2b4c51d0ad14d4609e8aeaa69f04ec7e8534d880601a42b583d2a6971804205534983da02329a3c57d0b0e45228bac58d2506430c1fb47a980c23e4440f917501290f8e03f858303f2))) (q (q (ReplayFast.packedGroup 6 0x20cc41d88150f6a4cec211903d189630b48c58ea5289236ca616c8330c1e30b2625c60f1cee30b682780810b0630ac3fa86bf093e517a615c58303de16ba12dd47124b651eca1e947d1066205499d842310761ed441c87e11062012412d8c2b185a0de4a2e83791d4e5124a3a8db4985b0e847798ef91cf2309e0408c2698573c047b78379289251d46fd425ba8fa00fc4198815076a4cec32e883b0f6a20d43c18831103e20e43f0804904b6100401f8815076a14c40bc8c4b06f251746168c2b04363a3c626c0692061312e0bc83a118963bcc73c8c4d0102162410d87f51dd6127c253943b1ba5096e0bc8f0106f24294097825b03d63ac212dc25b28d608547c28f42a8fb00fc4198815076a14c499d8423106a1e0c649503188c20f5c2ac9030a8f74c2c7b8547386f25172a0cc219283151c692d947328e2101aa3cc423261151de22e9120a8e3184401f81790b8e20c440f88350f0620cc40a83b526761974a35842310761ed40248f7328e23bec1bc8b9928ee3da25ccc7110a2e2e62a39d473081950e6a1c90a4a8e751cc41988152676108c41d87b5009251c47b48efb06f251dea248df528eb046405d90a102d151ce4198815267600fc1da842328e61c8c1c1947507321bec77d8f630c4e1b2c5ab54758a625112a39c833102a4cec01f83b50cba20ec3da88350f0620c440f85c702f251c4a358f730e22145c77d8b999e7a11845cc850aa8e320cca37c815267600fc1da853128db108ca2253e7888214649f384e48bd70ea42f5546b80b64ccc03a9469838e5152a33c1252301514603f9450a8cb0bbc192546380d211841eb5461881e46ce8d9931ca1eb081436790f4a8bf049c274544580925112a2ec21903d6096a2f5c5eb250551160928293270b036c01881a0a39304648e4526d8c1e5112436c57d102a4cec3e5904f0c1e0e8404081ef04324fcc8fc81e3280e1fd42d7938504b649b400686a3069219f420892f510c203d43d047079a062fa465f421b807e4c2c4198815076a0ecc32e88350f0620c440f8839111218249e59333255e158c2b2854301ee03d4207886710da1fe49a38fe10efa086c2f0870708ad516e01f840906e620cc41881c7102a207c1d983b526664abc32e888f263a51664218874a8af1974a2acf7b111e21bc43347c98f92511aa29c7010bf5514625392cea89f14f47da53e98a7a387283bcdc71db23ad49f48e6c8ed31c443b44fa3881241dc12c44ef82360452031c3cb078e17740048063259e1a942778fa2a89b15f464e544b8e021d9285dc2052175512609b90a4a88f160c0fa9116a88b4b747dd54438afa437aa20c6011dbd0f8e25383e2a87f182c770543d8c123dc2a1dc085029e02ec08b8f850bde0d8e1b18240a83307aca0c54078b12501a3b3c5050ecd50e612d9101825e4402a1bc031033150d61499300a8670554a18c23d1f0950be042811d210602ec06d90a382920534851528187fa4a02a16c20521553e7e0f78f9e90f308642f046038afa180c43c51bf8f4e1ee48df91baa8570a4c19f518b88824e048c5542987c63bbaa13c119009245f47c680d5051e10dc8c6864b098649529f2d3e50a321b6c37290292655509611e81550329508e9da885326813f768c6809d1fb9508603f84a7283f102c9678830a0af102c82b8830a83b02fc08b541b897213a227bc137095a13daa0cc37905e6096c82587dca82f0bf4a0ac7fd0f41504e05d811901a9504605d811b1f19503e09084b902254f96090851927c9327603f8c9ca81b12fc9d8540b9072102aa04c1230225501e10c85dea80b0d7c1c953ff823243fa9f4c4ad07c521569a0885521491bc69f284e50de2435a9f3d3e50dca435a9f2c4e709d610fc86b4b1789722c5a8e5c4b9239546f61be8166832f065c8de53e183a20a3c0cd516780a6459c85a53d583ee082470353d3a76204b29e7cfc101194d267238f4b21b23a4a99ac14f032a009408b529987e21702940c6850d0e01a41eb522b8b8a4cd42e14e7b80860bcc9f34e2d9cf638b40fb8e10a37318147b34e7b841207cc73d515f8de617128a8d22b081143de2808505092d03e6032815308c602e407c80f0a1b305b48dc4ff18b7a0fc42714ca19c9607cc74b4c9d895a1fc2649c29321a2066c07981c300ed32165f48de4989f09b40cd4c27894216243f8496983a225a260ec4a70942378a60bc4ad026e04121a1c27d04fe0d0a5fdc28304fe0452075c0eb01ce3e325f7c04d033606840e180311f1a036c079842300ee43dc99d4be98176046c026829301b52f96261915e973304bc8524b97a5ba0eca0edc1db16552e561f885c2965702240574b29a0264d2258bc0852106047494c47bd9f7e49aa0edc1db0f790a763e8883a83b7076c30c829d19092966010803503310a760ed861d0c3209b414e853127fe32724b4c28b03350a769fe829c88670fa42e1429f8ce60a6a139c6310c7e156a118c0eb0841076e11881db190908c68a88273061a0a7c0ed823102f2091c2e2819b08661b7c374833d06660ce411b871b14b109ce14f81db04620e8403d826127a610cc7c281c3010a09cc02180a319260f941f48beb031e170406086df0dd22e549ac4433874201ec9268053228a028a14fc1db190a454414f4327886613a214fc09d046217147f885c50dd21bcc04e81db0132) (ReplayFast.packedGroup 6 0x509a705c81f18de31cc79383cb0fe2158424f9041231a019c7ee4dd386f23d1c803934090ab3bbc09b8dd310aa3a4a6e9ceef07420f8c7a341639dde011c01f8441024e462c7a78de506f204dc256816301e6035405881031f1e1ebc8524dbfa6823d1a0b1c13700e6058c00587b10f4e46ea6ddc163016242823c3c78727723792626c3a1103e47f43f847879eaa1e1c40ccc4d1c951e1e7aa8dbb1b7e206c40c881d10123efc3c38dd31dde08141bc86cf21620c926e9c4a7213a30326dfc03f1d4e129c1d094291d2d36ee81e8f469b6b0494149935d00623e32633c57d0fe9313601f8fbb0a7a08040e4881d1f6a1e1c90a4827904e213c9964c2d884e10947d24c0d8526049402480d701b603cc018807703864d72301c6cf0c052f861b0871e97bf01cc03a80f303864c2212dc43704b52e66220943490db0134a174059815e01646068b9900b230344368bdf009200fc1d08407106620c492d908b102a4cec1da84230a622f846168c4b8232023a616c57d288a30b4a288dc5268236ea616ced3193a370a5f0ced71db64d04a228eb697bf40f4203803f080201244198815076a14c429c85331dbe31349dc883107422f7c73594511b492f7e4198815267620c41d091fb189651446df8bdf17c230b2625cc37187212bc6e1486d80b230344368b99807e4fa482a486d80b230344368b9907423b6476a8e6d184b101c25091fb10652e6602c8c0d10da2e649408069074202149c083a90092418c83b8eb518960484a1f8ee10732189c1be8a6c9733171c6128407106620547dd8b991c2d30962e3817924b6101c1d0883317323b0c7338ec1094247ea5ccc03f106620541da88350f0620c440f805b26664f2c7f2807490db303402c886d184a2e62631c2150be5309601f840308c24fa41da8817106a309438885170a1644841f8840d0bfa432a612d3e9076a205c41a943f08192e6681e84070b8e20cc5cc88151f7637fa372c6db0dca4dda436cc0d00b2309404280690bd601241d4906325020e8476a8e6d080e20cc436881523f60a3c99d84a7084642dc6e34c25981a01646124c2d874220cc4188835102a49cc8fd4c25a07a171c2038e6d173320cc27683a123f62e6476084a7277236fa5ccc583007e20cc40a83b5267620d43c18831103e1f2c5cc92af26664f2c2d280e1183721947fc933698231ae41844c0f8aca498a606c0591db911c627184710ec521b603484032866118407c82c1109b15bc1eb46c385e6305a22ac0bb02b5096e05e919682e3049c272405980b2326c9368c0d00b2326c307925b081a183c940803f106620e441a908b209e20543f088890f064cec1da84230cba14c4299817121ea096c436845484b74a040b888332116413c30790f5007e20541da85312676108c12d8455a88a306a12dd28118c505c66338c0f1849016612d925b00b2183c0b8840d24da00fc419881526760ed432e8533109a422c827860f21ea3834212904f0c1e0e84040858303de30ac96191130d86396c1e284611816301c7148e61104e049428b884f08aa2a12426d26d1ca505c612d80590c1e103412d925b00b205c401f8833102a0ed4299933b0cba20d43c1883911121f84827908b106249b4426886d1c0a171c936860f00b6382487a804707423804608812523fd2136419926d0742213471f8e3d094247ec702484d906649b430783a11732516c0e3c4a1258105c602c803f106620541da85332676197441a8783107222243f0926d185a21b4702883310721f8444488350f0600fc40a83b50a664cec32e886d0b8e13b4418881f24da183c1d783a100b60dcc9e592af038e03d420791ad10ca5084426884902e21db43b783db0c4226ba616c4ed24da183c7208b99807e20cc40a83b5267620d43c18831103e0dcc9e592af2666086e07a88651ff2220202cc407007e20cc41a883b0f7220543c187b52676086c72e81c900ee01d4079800d001601645cc87a70f72108c7b48eab03d2061c14290b7237637d25ccceab03924cec211803f03d2061c1428611078a50f47b980d71732049477d40598f723aac0f490611932016210dc8350f06086c7d58f3c9823382c708944d1b39303e01f8833102a0ed4299933b0cba20d43c1883911121f84307886d28b5086e01f8833102a0ed499d865d106a1e0c418881f181e3044721821b28d5096e12d860f185a496c2068dd31066422c827946f0c1e36d2753c3b50a6251b499d4e8f8c1e08149a14dd38c1e1034307803f0b0607bc86f85330a7220cc41c88350fc222243c1886d0c1e00fc2c181ef21be14c441988152676108ca22904f185642e477e4c6582ea14ba616c25b0c1e1034616860f1066422c827947d18ca36d673b90f51d4104fe09f84fa98cb00fc4198815076a14c499d842310761ed441c87e1209e30b42e3860f00920e8404280810b0607bc6158c63075201a48318c651b6a4b0c3678ef69b6b01241d4808500d2418c3078ef11ec242eca2482151bde3e1405d90a3216d319603486bf08061184a1983d725ce15bc63291130d9e3bfc28b912101f212ec25e82c10c960a3c34b867698cb3bc436480f91ece0b0428b90be98c7183c419904f1856160c040803f102a0ed4299933b0cba0e843fa84c90d421044a2d8c6318ca46d2616c60f185a1032625d3eb0b264f92616d3810742)) (q (ReplayFast.packedGroup 6 0x3c2c8c981e1014a333aa42c2f327e1464e78580a503c23eec409881f23264ccaa41c4a72591464ea418fbb1036143c0f0853d23265212192c6c90649526616a81cca92f1b3c2695495984e214c93550c186ee4302a49c1f31d3552469b98830a91f162466f530580824c12a44c20d29115236688820d1c6d522e49d8183129552260fa8cdca7e305b49f8548783ea48d286ac1f92835040686a8100a00f401c7dd54858f923382a41c1f519c150061d683ef0b8250042df548199be07c467f547f99c207c4777463b8c7605daa2cd4591c1a07dc71450278c6a409aa3ec687092d51ee26c85c2a78f1bcc9e3847f244151e614f939d0b894f6641493d8a8eb20e444485dca6fb110491f52218de64282370c6e126f943769cd92208c8718e43214e2ba1ba38aaa38cc271d554e161499384a61304a49844bef85262fba9c2c04d270951be080810500220f840f2432586fa0c92911d223022938ae5718e2aa8db12cc815546b83a2073c16048af826622bc9655385876a0ecc29884232709517e2208f8ca8b70cb408b545983e6082473b544d9dfa181477f54459dde07dc74b5443876a0ecc298842324554f569ea8eeea87f4a740dd82c0848b0aa4122543d82f6069a8c5c133231509161538244a30f113427486dd230d041e083801103c939ee0b68e7aa57b1b2c9354365a396420c1b292bc9a9304dc6a4543b82960b0295ed15f257914861f884e8834f069c29087c2a86b476c9a79226a7fb08240fb8e0c9cf31b2c2694e2b9c5607cc73c527ba4c249ea9f4c13325954c261d088a322f6108c29890bea57b20442e252219c9a07cc74c51ff9cba07cc75551b58de6170a8c4ce4703e63a4a56dcad915b61cbc56850bf8de648aa818c13d2401318e2b08c629c7b0d842fb4235846a38f275bc2831d6d404e097810e9f7b046c8204e3d84720b02649c40720264ab260dc061257a215c8f7805d2332306a44dd0832396462483b44a984fa38f20f0d25323fe40c46c184a91eae08ec021889b0ee214c4725808d0f1a1e0c74b858303c21e247c787910eea40fc2118c7518f2091c6498eef217e37948da8f851f7a3caa8dac0bb1eae226c7258c7b18ee091c7de8ef91e5643b48c650bfa8360bcc1aa8131256600340b788a88953010c44d87710a6202343c687832062360c74b857d03c2085440b8789207e14cc29c8c7518f201ec1d090bf1bca12a47c290831e5631347a344a998ea31e40a784a91e9d42fe046878918ea31e48da41e1811a1e343c187910eea392c63a8c79048e078c0f0800d02de41b403981c301ea4ff445482f11ddd40c6021808d0f1a205c3c187891f221e44404903f08461dc4298889b1c9631d463d8c7918ee091c0448055217e48847de919920da3d5c0798f2b1e9e070c98483fb08c2096c81893fd050a0a6477790a727d23d6430d87110a2e17c42fb9121265206f411c84bf025a48628ffd25323fd43b603481cf0ade43b2a17c089014d50a628b912097332e64079910ca36b01ec25792ce895301ec2fc87f11cd612a48da5427a012022a818c28f01f640c2a0dc2f3256600440805411a38620ca9f4c6c906fa0ca29f2c60b08194dde25f851720554d1e26283f6a673309c8a753358a624ff2990c2d526411e1e29e8786a5df14f473047bda0fa1ef43c752dd8bfe3d62936c5ff1ead498e34185f2803f00c400f80da89970f842655221a0fa43248c150bfa17e41f290ac833209e444a901c1fb041a38328ffc1fb1d2d42fe02a87890f1a3e443c18093012a42fc039518b85e643f2894c5ef0581444e2be86010b5d437e2119220a19708e438985f2a17f037c1aa822911513ef60218fbca0970bcc825914e846303bc11850bb89c640a621f9028a17304dc84750a38cf619f42ee50a18972048c273509385265042258c11d097212c283bc11d283541863009442a063010c1da93390a6251e2803c60125b93fe6179904a9fbb12fc99a4fb5825213aa7d2c11d24393e3609492ee895f129c2574841908203dc3e381cc9edf32746f24455817211527a1c35b065e2042780c2f103453be602690929de712ac3be4eeba31a3e12769c3ad02ea00da75bc27d01b13a9e29e8e4a9cd7161c25587f09c8719ac2ae4e3f85160bb271ec2d90581383e23d83d69c17010c8944dd383fe07b4707437f85e60dfa6dfc57d0bbd36ee211933a98df0a3c06b4603840a01fc253860290fb1a1c341850a8b67081436785b290b302049014855a3f6339a10dc05b043520663c18faa843700fc10d80748f4b4c74a2c888084374abc1e5821b279516162c2934682c70d741ca405980b202bc0b18ecc8f0f0ed443e85b08f0b04bc84142f58d861e94a2441639eaa20643c38f55007e519c77781630f021e148458807102a1ecc1d9842310aa36fc42c40b5a376305c17a80b5236921661bc82051e8a1b3c19483251d2a0a1417990b71bc5215601f88150766108c3d38eef06f2011c093918b1e9e379409b8dbb2375058e3c38f5528ce3bbc1bc8205007e058c7a788551ba603cc6378e9326821b3c8f98859084620241948285216e36b2637c8551dde0e84040858318de12849a087f110a531be2c18081008e00fc1d08c7318de378405d811901aa3e34211828f0766204c71e8f2700b601d40e18e0a9c7b02ec0238085075201a42f7803702ea) (ReplayFast.packedGroup 6 0x1e3432e881f0f064ccc8368c0f00e502d60318ce103c23a62031c0a5016a162412380b700c616640d181a7192634ba0d3c081007e016c1d18407034e20cc418883502da205400b881f0f0609ec999867d1899068e01f81290de62f5ca214063810216240d180631926162404083a3053a101c4198831106a413c3fa8783102a207c999867d0b12020499d84c920c2444c0fa8b9d23f90a7666890071a61018e0408589034600fc123927d17ae131c01f933b076a108c14e806319aa06046098d3f0a323e32031c65d0b12020401f83a303ea18049a58533173e2e741b98833107220c441a87f511121e0c2088063279610b42b28840853b4cec01f83b50cba131c2c4808107461a8466a8bc3178a05b47798537198212bc8b7910b104220cc99985d10811068e229829d034634ba14ec05b245a205414e445382f200fc12381a7080e18044198373102a070c99a83b48347016c0948bef0a622e6205bc0b50b1202041d783a308a61db43b781e1016e068c81d81db18e21e243c68c0324f11dbe1d780b508a61db401f81290ede1bcca21881d0f263284046476d8eda333a3b7c03f075e016c3b781e1293a39323b7d1931a4d114e02d8d25207640e414ec293007e0ed41d9853108462f7c86492ac83470e8c6938c7d19024c2481d40b5814a02d205bc8231c8d02d612380b51966068c6498589010202dc6808ba3174a528420340b7975a16642c48081016e101c0d38833106220d40f887cb102a207c9b9878327e64ccc33e876e816f0e8c6688bb5176607c42298cbb016e34b40a7829d2819114e0f88589010200fc89e40b782da1624040803f00b60e8c82a84070a7e14dc4198831102a1fd400b881f1cd64cec20892af0c5e114c05b41a38b12020402d83a30efe4f5483e924d0f121e3440f87f10f06205c999867d23fa068c723477f8efe333a659c0b51966324c0bc85890102091c5d685991a5e069e01f805b0746101c4198831106a205440f878326760ed499993cb00ea109c33e80f7189a069c93a4bad8b1202045d68d051a022e8c5d294a126952eb62c4808107462eb42038833106220d482788150fea1e0c99d84c9290a41825d6cbad1a6141865e18bc5189932ce0bc85890102016c1d18d2503c2493445192ad22f61e243c6865d103e1e0c40b9333255e19f42b18c4d20c102d665980b4a27b0bcc9f887cd0eea205c3f9933b293e0ed2779d1cb053b0bbc14e4cb3807e49f46818bbd096202146598ef321371004259851320e6426a779c58901020e8c65f82f3227a34d2659c4c7096234e4040803f07464d2c5d6883317462e94659881518ce4cec8d983b4975b07e435040b5898e1624040803f00b60e8c5d680b5249a228c956917b0f121e3432e881f0fe21e0c99992af082201cc33e8563263a03d441e8ef3235902d61d78ccf232602d25d6d4a302f2131c1d18bad11464ab48bd87890cba207c99992af0ac641868d7931c975b4184777858901020e8c0428d2717622eb465c82f3227a348c200909b8966110412d91d30dda426a258c441096144f6256913d182d52961d78822a36714e429984aea0c3110444d46a18b12020401f83a30c0241849a585390a6620cc41c8831209e1f2c40a8c671112207c88993f32676428c95786a1082246caa51c1e11a4904fe1d1808102da45bc00b84a704f604faa50c833106220d440a87831899485630086cf242a1012a4fc53f0a6e12ba14ed3f1053a101aa42c1f9222551fe4118e30a693053c051526f87d2144c22e926ea6131e243c69279903e1fc43c1881723f912ae255845680c7207c300857d0746018a939c833106220d43f8881524e5462630e8baea07f03048cb4f018c8e01441e185310a9616ac86b9278975f14643738ff124b216f25d5c2610145208e052876c8fef07c4a42476d9e16464c984903f1a4904fe20a876d10921e8422b8709094204fa3bfceef1a420e8c670947f010216248c4877f10261fdc25382f3105e1f449f847f7975e2eac3b7c045076610941da85370a7e05b42c4808100b60e8c039807501ee03d40e2876f0f9a1fdc9f884a51e011dbe1d984250b12020402d83a310461dbc8fe876d221608943d0518999c21624040947f1dde34841d18fc5184e1fc49b993f11a46127c65c82ef029e4f4c90e40e381c630b281fd4a118e3076c03d805b008a0e8c638903b0f121e348bd88a3103e20a43c188170a7e14dc2129333255e01cc03a867d293d31c60ed81a398e201ec02d80450746171c74991890b1205b481f808d0f221e243c68775103e1fc43b58783102e4d249f89333255e10440718073076a089411086a90ac603dc29f81a2a94301ec02d8045074631f46408f49207645ec45187890f1a14fc29b8425103e20a43c1881726664abc0398075293f31348fe85d501ea05ec2c38c2d0ed618bc05b813709f54c267859193016a527c9848d24a93f016c0228d27293b01ec1d190dd1d3202342c4816d0f221e243ba876b0fe24fc407f82ef2396379a05ac4c7293a3bbc2638d2500b601141d1807b03b6228c956917b0f121e3429f85371f1e207c3c19333255e01cc03a867d01695276777805b008a0e8c63e8c811a4e4c1403d87890f1a228c8bd8f8f103e1e0c29f8537255e01cc03a80b5881e4c7407a817b108a46b43b580b5016d526e0a7940ca327)))) (q (q (q (ReplayFast.packedGroup 6 0x2baa0e9c2a5056201bc1238ba503a62eb40928bb317ee07ac5fe4bb383fa07a460c4bad923207240928247055e0a941c98bfd06f225025cfc2b1054a0a0413e8049173d2e96024806f048e2e8e15882a5050209f45cf499b80de091c15882a5050209f4025899b173f07640cc4b9d848e02b25ccc60f06e5266e4cd8053181201bc0e4803d15d74d942034aa580960aca548c7732565266e04183a70096418a411c44527f1166e845807d094e102c3fa859b099d1bc60998fd11f2220c43cb908b00aa01f425391a50816133c009859b0fe90d0e094834280df208c03780a685670a0413e8551034101be411827f050601bc5e7924b17ba491408c901280df208c03786f1008e023c159925b02322f9a159c6f1008e023c01f82af05020acc13f827d01fa055c92d812517aa311c09982f315d62a940e181f103323012378d3a1007e046437884a7256e108c9258047024a3adc5e880f3080e20cc41a87a70f064d8400592f48de300fc5e68407264a011c41980f3102a36ec75b406f80de2f4c922827f050604bc099813d17c61bc462848ab9152024a037c2b10566012c04183a720c6475c03748a99f2220c420348418b8a1afc2674823987a02949298bbc8e0f08ec201858d0c3217d2378c4bf022d14ce09184b917f512be09583438de60d0a22ac1f72671069e8bb86ed0b8902de05b81a700c61bc205bc533016e069c2cc85c708aa208c03483fd08c20f5c2b08cbf095e34ba299c533034d115603483fd0c0215f4230851307ae4ca420485610e0251d205bc1a70b8e14cc22a857d269620c469a8841115220cc40a908b01fa344499d80b71a5e108c9a08706908334d49a5883110662054827857d08822104454c8a909de32d2454c57d0742327465f4841a502472c13f886d1152210405bc599007e02da454d1130d7e41da451ce0f07a512be300857d20ae5084257812f02c23e142b282631335208e9ad814f281a208c7c2863f22092106a448cca834f018c0d38f2a88ab013c03483fd0752021422a48258f124ab2277cf8f193a004c8dd430181760c0427741a7834e3492411c3fd0752021425f814f281a4f5c1fb476f85e639f20d3c0690ede224c0d3476f80d20ff41d485c7010a1dbc0278455888a0f641e083d326de452c7e38037056a11547c2477f87fa0f64034804f075202149e8476f8ede00ec045878900f615f47a38f4f1e160e842fc476f8ede00ec2be808b0f123e3c4118441250215f42cc85c7023a472c3bf827f0e4214644368f4f0c3e0e7454e8a910e063a9c788476f8076022c3b7851925b9208e7a78f6f0742004c8dd8dd48eff4a0408e91cb09d609fc35f886d27363e223b7c7890afa1dbc6f28f4f1e160e8464e476f88821db608e925e8de314cc68e456584ce3e12299d411269512be300934b107220ec3da888902ca44046df44a38efa20f421744538a5215ca1dcc6730c950a761b68f84834f0784785413fa3464c8a05ac7f52459018e052806280e715f42574063816a494c14e80b500b6018c8a18551034e334c01e8bbf1a5e101c4198831106a207c414878326664abc03a80730aca072c07a813f19cd069e1e291430a9a151c2a8804f00b6091c042905b0896334c01e8bbd1782435c9be8d3d280620d441d87830f6a01cc0798f77197e05741dc8d35217a04dc8de415d810a426a031c29d016a018c1d1815d080e20cc418908b209e207c999867d0ac634e45dd8d2f28a232fc0d38d030236487469a8c2719cd069e300857d0d9e485426785ab09a6082c25184a50cba20920aec4531a72339c027812902ba40b4298853319a62f040d34453a05a14c41e2905b0896091c85e845319d215f4300934b095e20cc105904f177a2f0466985ab1e021b2428c8d3c88a734e42c484528d4302ec09645338b1218040fa933c895f180499e44538c0207e499e442d83e2445a14ec0b500c603fe9298d10816b3a5c031805b0746091c04280810b1203fc14e947f1a4a00ec05a8c7b082a392c0f98f47011a1e443c491530eea1fc405893f1093e129c17784ef1bc9105609486f306860ee205aceef27aa02d21dcc3a702521bcc82d844b205a0ee4178c3e709d10a7678581a38aa2450a07fc06303460a74a3f8d2521ba3d5401d85890102016c1d193870f221e2428787750fe2127c17880ff184e129c7a7935b1bc903fe24f80811c8e05b49f8876b05de02c407f84ef1bc10bc6094844b223240b214ecd25053a3d5401d858901020e8c9c387890fe20bc47a38445094e3212178cf07184e129c784935b1ba90a7601d829d270e3c3463f8c83034d0a76094878d0f0600ec149804d00b63e8403981c301e622ac9ae41a7852604a482d844b205a035c2a5848d0de1068e77781a31a4a091c0fb80b5a0fa1e443ba8c0103ee41f43c687830f12207c3c887750076020402d83a3016a4abc1e58fa100e605b486c93f10cfe15940e580f50ed608941798415244d068e0bc8eef048e349405ac58900b600ec0fb907d0f221e243c68775103e1e0c9ef933300e619f42b280f51152089417881e280c7029401f80b524fa018c67340b7a5be0ed205ac03f075e016c1d18247016a1db40f088a3255a45ec3c4878d0cba207c3c1933320da01cc2b2856301ee52943e140b580c600fc02d83a3048e05e405a859919c2228c956917b0f12) (ReplayFast.packedGroup 6 0x3ec61ad8fb120822e3a7d8c3e707da3ec285ec35b06092a1650c8a8509e62a3a84fc63106091bfe0b986fea13b065c14f41b3819a4f120d7c1b3035d090e0d8809d0485426e35387fb20862ecc10c929a8faf1ff43eb508d8bd20902844c59507ed41de02a936aa0e31e7c9e04171889605c27cacf952515166e09991a50126004c3cb8f911062166a0d7c1af006d41b6328868ca0d71acc38c50638b064d8a5fec62908464f32229c3f911260f645fe806d08a64442830c3a1184d416e3658ee09f933f241164fb9810a100c7dc5051a45e101a81cc4df06761bea815d1e3113d404e00081c91da9402629e8f129d5f3a041798dd6979f388c6cf82f31c051916322863f09891e1e845904f179d14b6022878682ef00d40bb86450c7e14b49a346158b9e1c2c30a888d118137e66fc82f31d5d400e0c180009fcf04949d04fb1971e0c1405d84c31a091efea4387bf1f3d041e083885a9f5312fc92a91c902a22f4c9084f8d8dca101a454c8a924013e2e36e85b70dda4efa463c4bf281a3ef44634f6f8b1a0ffc8b54f11902a49a2780c8b110493bce25f902a9107016c4414eb7a14e2ed2753c43f23a5398611e81949c571a8c36992db05f933e60d482491fcd331e7b992ef1e45303e3978b8a964f0c8418c8b26960333e46634aa996022aa42798b08965b0c4418f831b16592d565ad8b55181e2d62664cefb1c5633240fa8cda9cbf018472ec4072492466272dcbdf2331394e01e8fa89c9707240004e419dc638de29e800096b71c045ad4c078e5a301a0e9c08703a50ace02882b29c530e9ca004e1d8c1649b2707c3a31939383630794409ba7021c9f54dbf8232486a6ddc3a322dd368e0f4937e8a5f15242974d59817647925d9c353176534fe16a93a69a0b021c8e342f784ee0bda674c3f923d9335603f907099a701349064cc18d660fda5fdd009255908765fd821c99773e445e847d1897e053c3e84cb584b6438206ec0610e220ffc2fb85f1042a158406e4cb380fa3e443f8800f233132861d192ce990b0ffc83546e590661b944184c83807a072403a452f82ea15ac2974c818812490c8c14c7f807e1e0c40b912d25a92e660e48b9898fb17c481190c2840f081c6e94c718bd20dae1b5871a988f19ac801855c983307fc1038e549827303c5aa8b93981e2e4a5adcb5b16aa303c6094b5b8e561cbc3938b5a84870da41214b938e6a2e4a607c7370e5a303a609c72b0e4a2d5a607c7331721301e3928b508b3b097c1708162876f010c89a83b680030004725430189860c02266c1212435071e09e84a1099a214c42d8fbf1f221ed441b809702ce093c20540018002396c20388330b3a39740e38da3095a301c71b91d71c820e8c96041c78b3a3974203883321161e2c60c8cd3181e486c71b83a1188e00040e38e5a981f000472d8121023e394c9a08e28981714c49934c079cba0e84960459d880e20cc3c58c0f080e20d43c188311066205484580011cb6301c6058c131c6e0e8401f83b5076619746238425008e49ac2ce8c9d2586368c00493bc988f496c7294c13880e20ec3da88311f22000472d804b182638746238e53223a38a490d81212892368a623c4071066422c0008e5b094242740008e5b09420ebc203883321164fe41ec8e4118a238a462384cc98a3049490d4c478002396c25084071066422c26786590d7e20c440f92af08a24ccc6038c0b257a1b14730842f107a1df42b192e91cbd30f699385bd084645ca609c0011cb602949e08d58975f10f46098bae983300ec9534c138a9a151c86b923e981f40ec6694c09825e495a2abc091014d149e2938556980b14942214c03848e2caa600c5310b892ff61d380190046455a000ce4b20a200025ead3d3253d22be0318e4080032f545fe8bd50072023c6008e53000a00046018da3234a35640528e1d115e04947144c0397aa00e46254c0197aa496c5fec03b19a52f565ea8e530116496c6694bd5a54a4e840928bd51c512fee3048bdf9f224bb25eace4b008e023c08c8da3115e3874052924b1ab122be72588af1ab248b45ef8bd4915f04cc85287b10f5e1b963d38f91115d11c63f8913088bb145425991210e221174372847097ef053c2864bef897612f41f883ff0e22185c97485bf0be21b8c9034be78a2e0e625f1c60f081620cc845904f21e91ba637492e897bf129c03f88152116301c6058069112638dc1d0933b007e0ed42128427099e16743fa4bdd814a01622cec51f0b3a1a7c8a44bd589da392c6038c0b1c822f54203807f094e0e8c3fa8831103e4ccc29192af106a1e0c40a908b099e133434f840f0cb21df441e842f007e086c1da4bd59c82129c1d1916f1c192f4e08f91808a5706e4295857497a304cc9004bcfa1c616c25e6c67d0a3a499a157c2b9055e45da5e2cbc5169e1cbc5c44bc58e6e1cac5a94bc3809a0a4c0d0452f8b1e14ba5dec485257d2ed61d3928297671a9c17d4bad8dce4ba23e8c3ff2111041e3d687d1020d2e9693f933295d701a41fe83d290d73e2c86c4007a616182441991510f96001c43540d78882035a4cdc3ff213d0a0e98592491f610a06042828105060ea49bd42b18b1a4a0a037d08d04b1014e03780532101074e13f8283021e2fec04c83ed20c5014e5d280471812266c5d2806f01060a04141808f03a600dc02992f10392)) (q (ReplayFast.packedGroup 6 0x3e042e78a42944328bc5518f8106a61a9c38585cf152d23d645690430ff60314186833906560cdc1e084830e461d843a78a15144228c447a835325221bfc2e78a28944322b4821827d05ba0314186833906560cdc1e084830e460e243b0874f142a3e045108a9515420d4c2e79290944322cc4508a178c9e1a2a50aca3514c6299c5348a5d14ca169c34e8847219a1b4a47aca3111ea288217dc1dd06a20bea47ac1dd17651d2644e93a88783123c1e044c186c21c721e0c0c5066e124453a42f19c9e524c694420d86c21d241cd40cf819e083406283370981083617880c50526083447a833706720f0450a8d391a7a1b1c5494a15871e33dc69c8001040229021e0c0cd018a0a4c50b83c1041a23d450a8ccb25d6344a50ac8f5041a031414992de85e30314066820d05e223d419b8a15011e34c250aca7914e60314149820d05e223d451d8bdd095233440228a7119ea28540e48ac694e30e3c6998d210c164fba51dca73018a0a4c50b82f111ea0cdc07980ad071e2bfc5388a3b15fd29e650b80cd07820bc47894a73942e03341e080c50526083417888f5066e023c5394a779e2a40247194a739a62343429e8cd092072c04100890294731d843134a27913a1fec5d944a984d2075a106ca17018a083419b8a38841b022447a80c5019a0a4c51391ff041a07ec2548206944f0224134820689530e1c0008aa9185212a250bca17091a289a51dc03d041a07d46718ea3014a3a4c51d8d5e94e3395472c8e0903f6334490d80a51c66391c6aa803f1477182c6404a27818a0a4c1348337147e2a1c5138a258302000250bc0c5066e033404780ae942b3064698820119a1240e0f78cc491fb0fcc1f6803689d70d7494e4207840e2c02178d25b015e031419c833711ea13ac24182f1091a0cac8e5925b0a2604541c380a704de098c051806714f212a2275c0c5066e0ce406784ea91eb031419c85c504de2392478d0450a3523967f380ae85370fbc2e140c585ba031414d82b50725237647888f3006d236e1f293668ba7174c94d429b85360314057484d83ba39da423c6530cb22a7a35cc2d525fd142e04880ac853703141cc82dd018a076442680cf01920d7c35c8a61018a211c14d850b08f629d214dc2dd019e032490d918105360b7c31a80ad1f0a4be2423c48d08f21d7c5388a7f14f6289450b884714e521f602c80ac909b0b7406283928d73031416e835d072504c60fb904a822b0d7c0ad40c584de0312085c06d07f62132062c2dd018a03249cf80cf053e43ec2608115021604c4a3c94591992438496f86b8826304c424680c9147d0c0e3988a8c818b04c406281b387520e9c1ed40c583664c6c1af811502b6042c06280c9213e1004098808510fa11ec06782dd0606427464a41b384c6033c12380c902f223d409884c110fa09a446e847b091a1a2446d81b302e6240c5308fb1150a142c69a81f71d4921f613490b504c604c423d848d0192130443e82b506be0d84542850b04de029c7c28ff70be6238e79b80631ed521f60678247019205e447a8903021604c424680c509820454471853110fa2b9c8bd914d21c121f6681887d00ce285246ec8dd11ee239432986ff264206ac47e4903943e28ec53b8a3291cb239446e8a7711ed23d60648131091a124454548e38132427a46dc8f51206236c53b88e2822b045406484c1819a023a08ac0870262042c06782dd018a032487f91cb022a4c6c84f83e707da1304261847b060609f41ed90fb0ce60a7c57685510dfa29f2181c27d250201a418183d6992b43ec1ed4aa982e60672181c303071504c67f6813094ef06a4a4c82d50ca6403250accad197e2854673487d94c212a4343887d185232545e081f7155104c61378130855f13cc9964131826219cc15780c904d200045128a77030228e2157c2990263032409882af0216098c92d8a5b1472293457390f4855f0b7409880c501920a6c067827d1f9248ac93086e709ca4c3c23c8421055d3f262a48fc9261e0ae486b90dd22b53f269f386e70a32070634086830ec504c60e08130908f0b5407284f3108d04c616e80c90536460416e8f9b04d24c3c1ae8361068e042c064931b21fe0dc407990e321ca091c1b881311bde3bc41798ea0826343940b487b121161e9c098931f197d04c689c813115322a8439392c4826319e48828a2b148a294450d81a905aa077409981311f91441639892c4a1eb077467350e594c629943958a68a1c74c7c69e41c185ba032414d8371038203cc98f91811781070616e80c9053609f41c581730382019c47981b2942b0bcc0998a1483830b7414d80c9038143867718e811a223abc0fb8a34a1bb11e48c3509f86be043a7d8c50b150a3bda530c68306c212a237fc35d0d0a06f4254410f82ae488c08746b99526298418c8a40860706e4181410b85ba0d6c085909f05350c0e0df81b282170d6c16e80c9060a190c08580670383460405341bb8c023d92085c1bb06060b741ad83050c860e4c0648fb1171e042c06685ef04fa18e4a3586b90c7e22ec98786ff0366070486e861b26da439286ec3e50bee15c2864c5170ec506ee16e835b060a190c318827d072618e4a3586b90c7e204437f83030376099487281b319370e9c624c5c10aa929f66488bc1193643246244a7994f229f451c85a71935432610786cf1491) (ReplayFast.packedGroup 6 0x474a533d06119cd29960de8ff70be10f4600c801d08be10841f383d094bf12ec9ac4a5da052465a529cb0316121cac5824a51a822500a527c905077d15de2ba85770a521c5c1ff85f689c313848934a4385c209ac823462b830216a432b93ab114a227c434885d0a8618ac9d6480d85a241b44068a4c941f1ac437e496592ca1ccc4b149b9897e10045fb49b781ce0db4280815b1fe6472c28d469f8ca61a3a066c0cd0d3e15123aac65b02fa0a1c9328a428d3f1d7c5b542c98eaa151212fc73504ae0e12066c6691666199c5b0866316e61a4c34a825f05922d2c066830d062e2d041ad8396859319a4599825f141e199c5b082750cca2db43318b7302c24a3c3f187eb0ef63f84421869e84bf123c5b540cd84be2c7c3348b3304ea19945b68b730cb2283c16482890fc61fac3bd8fe11086033434fc69f08ee2daa34fca0f0cb226dc4dc8b630cfe103c0708865263a1a7c2508a31a2da13ea066cfe10cd22ccc16482750c6628c45b78b6b08ee2d8c33f8897019a0f140d2857484bf22441ae82e50a8a19945278ad304be0e6a527cb6d1666070c0c1819b000108462c18210949b0d2c1c24a4982fa402a523d3f70b89290e12493a49483199c2a2445b8cfe0a8c427845a947b46dc0514a3b85924e8a51acf9d274528c633e81ad019928be0228b96837b17c40de85f6945b15442df4a2b8a5615d41d6803690c7218c27d4a178dca102a481cebd042e3a02103c207120634e250aca17142928a62c6840325ae426486b8fb8887707dc6d6417f8de64e2421d817e944f2e045c187331699288e3438685079d28865c48b8b0e662d4a50fc2ab054e057a50dc2a7055604240ad4a17942e2be43928af6942f1cb43948b10942b2c5457d87331625284e379817e920b48147b7490187de22cc2e048f587b62512461c8b3053522de36c86e3213122d6245898a91671b7c37790988b570f842d5421184220962456c03f242d175e09590be8437207c99980551f22025403e803f189a4cec1da85d7043521ae0238c4a908f047c90d482f8a624fba126c1a9049a073234fc6570d3e147c317482da1161fd493b84ce9007128492347dfa3f639da3eac4bf02211f4e25093188e93089c04a83d310d5113605d8119008e3c4221dc3f1089a10ea1e9c05518fe1e6404a406d80da15bc1e9470da15e1012037c06f1b451bfe2c181f921551b5e2c6861927111ae6367932e8b6b09d41a68f9d0a5915161728f9a8a5b196c18e828686b30cf48004337866e2fd2157c4f306b20abc386884f1185149e83590190b8111268c08551229a112427085c28a43108c605450581aa0364149812c895315f4417447183f205b429e85831f7614b47db881b062e418a1e0c51720d10e265ad8c1316bd0d1e28e830390e220b42a2421380a631da108c7df0f96445a067c50506da03bc38e864108d503361aa80df0fdd031606288e5019a0dc4079931e819b031419c832b066e0f0406780cd042209bc109421184c60e3c047821119d9094e327932084272a2c1818a88842328fc52f81dd149d064e2da852682831af484c40cf819e05040c984a882ff14849c4414182fe0b740a088a082ff031419b817f091a29320bfc3890282120c1e080c5066e0cac19c82dd061a05fc1cd834706c2084c1248a2d145e288c51882110c9e426c86942139dc2084454f8a65145a07747bf81a910021f6c285822c842308445178725146108461088a6715062a8c0ee8847144e1bfa108c64f0e4a29a437f92251efd05fe1868247070e09bc129817f153e299c5418a2f108e06a4108889d0dfd08460ee83510ff61f5417d8bb3045e1a6c3a48aa282ff169c35c8a81120a24045328a2d108e1a8c1a881dd1efe06a440088030fb61f4c45b822f0422084c36b85cd02fe132423846b98e6222b45118f7f25b61ae2456c8ad1a7d094e54c8a9b1456094c37f88ad8c9e2274452889f0ff6223442e8f7f14c61cc42d38a150da6184c34d87498b8e1c6a1c4c1410782031419b832b06720c3416e8a47149228d450f867905aa2284519874904de2914510838911391d264508a33143e28d45248a4707360d8452587251dc2426c3a448a186ba098c1cd4389a08609dc80e83510352292c3f78479071228f40728a1284cb0d74132839a8dff0b5434746a786be40421c4c3610a021c74180811484a7194c3278b768283031418683370e460e3c1c4876106720cac1e084830e9e28541298a99148a2a7454d86a30282227450b414186a619e413b87fb20860bec94a93930e16294407e84ed0b8e04541208a1b034a06c40a08a2b05aa1fba129c0c5061a0ce419583370782120c39187610e9e28541298a471492292c32786a306a61a9c44e90430e1640742e78a330dfe290a353c68b148d094e12980c5061a0ce419583370782120c39187610e9e285435c8a9f15062a8c42390d30d4e0d4c3fd904305f61c2c52a85cf0dfe2a5a35cc6a30b4e1b4c423864f1501094e062830d06720cac19b83c109061c8c3b0874f142a22cc45688b511421fec44688f514421ae43518d3f05f6294c37f82528d730314391848307820cdc19c8a9f0d722a0a129c2531a7e169c54a8aa10b9e184a510ca471a7e292247ac8ad208609f416e80c5061a0ce419583370782120c39183890ec21d3c50a8a2111ea292c50f83532522))) (q (q (ReplayFast.packedGroup 6 0x2ac481808f023e4d7c6eb4961940624c410583a71e42181c1298e81043218944b04a039236094c1ae824105520e6a4ccc95d049225224c1c9db13ce1c944f0495992a61c944ab494d875a0ea42f38f7c8edf3bbc3b78dd49263094c1d38ebc923f522c0be818112e5236e4f0872913cd1b9637289e08e9b280c3948a008b3b0db47ef439584161b94399872925fa280a0b1c253074e3af462b8c5b041616740b188b31dc60e541bd894082c7167414d816306434fdc56341638416094c1d38ebd02c61d3414d82a918ae0eac58882db0706267c4b589410e4a0c844d18ee3067e1adc4ac474d87062682372c73313b518de12983a71d7a0e0c105459d82c60b8416c8253074e3af401a80211232066400081e91d01058e31b8253074e3af462b8c5b04161b944598ee306f6058c1ca891912822534569859d0e9a3c8449c85db12ad0e561d38c5718b622cc77182531d7a07ac74041638416094c1d38ebd18ae316c4598ee306f6058c4ce86111e15058e1d38ee304a63af410583ef07da0f940198163072a17d41af835b1e42045c3038eaf13051b961f785c10c6e1b9446d8a8b1237094c1d38ebd04160e0c0d9898a91b7094c31248c38d7a4d6446146e58c6e094c1d38ebd041600a41f28383123e0e6c823826506be236c48d80a3163d18de129820b075a0ea42b085710fca15d415482b5133224d431b85e516820e6c3724637841624c431b8731126526662b08253074e3af462b8c5b041622cc4cc8ee306f61b924ccc3ad07521a142ba88b305523f3a372c3ad07521b944cc4b41926a1ca449b4b138d061aac84c452d858a14b2569c59d0e9a236a545c3ef07ca290c17082650bf529c64d989b50e4a26ea4acc1d703b20ab49ac490192ca2562129c90104da240453885bb04a6082c1d38ac704de3b8c5458ad316262504399895496270eb41d58b41130e268418d872d12f22c4c5024b41875a0eac190831f0e4a25ac4be89a3162719cc7374ad395a6254a588cb1312692b4e500831f133d2b1e1d683a7006a008495186650ab529c64808b1104a60e9c01a802107523b8c7908f0504da099c0318b1f033a3a0449c81f1000124064b383ef120216fa4b3c3a718ad24061f785c11c5227dc12983ab26b224044b349f7874e316a4b3ce2912ce27c601a802114e126269fb819892cf0fbc1058b110b821ac41d483ad0ae2094c1f683a700662b4c4f88ac713ee2d044c48ee31e420c5475785d1121625ec08b896706d24a4a4fbc9f30e5627da5a0c3a71667173c79049f184162c4456983ef0b821ac41d483ad0ae20e9c4fd89f113fe260c396899d1666098c4b04b3383ba176c7424b1f9e423a041138d749623094c10583ef074e0f941d4861925ae2c4462b8b1f16662994480902115412cce1f7913e963f0e9c62b825307ca0fbc30c92d7075a0ea415485750be22c7c48085be963f0fbc2e04b1187ca0fbc30c92d711220a9431b82e90d2a0eb41d383ab14b2156c8bb463787de3fbc7cd86650b790a9615286371f3524061f783ad005e0f9486386ab201d094e1d38c5b1202094c1368b1e93eb2c444fa4b1f87de084c45985c3074e0eb42ad867307520f6c4a2892112da2c160be800084a70fbc48082131166170c30c803500422c14951817907520eb42b8824704a52c4e48f873312652c464f987331331094e1d383a907b624844d989ad136a06ac1294b0584160e9c1d493f704d62c061ed8aff931626cc39989b492030e9c62b890095ef1aac5634aa1954227f44fd873313392b9e3558ac713fe1cb44fd4ad392ae25443958952958f2b1c397873714052b1e4d1872b133d2a8655089a10e62267a550c7370e6a280254dd3cf099d082e1058d3d24a63d62541c13d1f2523d63d387cb21a91e66179946e8dcb1f9448f4377a85e34f2105c20b1eb1086e3cb8f110f31082e1d3802115063b8404780a5041635dc08c924b1bb1082e01f8bd715063b8410583a90b320fbc1d683a7076a0ecc298865d228216fc136826f1fce15c41ed8eff128a262c49089ad06ee06040d5925c84172a0c77083a7014a082c8c0821b024e046447a421b95363bfc5418ee10416460405283a915423d9c5638119080e20d43c18833102a422c41886e51bfa377c5f88bf32682086a563cd9b1b1a101c08c88331a9e422c9624aa184162a7e09391809537519c105c02104162a66092808e91eb3c946bb8f170de23762105ceff11ea2a6410581f11d652a6673181f91c2523d61d483a711e92a5623a851095172a2c188831312a92a2e4a0831913412a0e12383a715063f9c77f839906f225040f58e8695072a0c1238a8b0c4d2a4e34282b9057a1a0c8334a8b848e3f9c77f839906f223bc5498a830bfa1024419908b048e3f9c1cc8eff06f225040f58a8b0d7e046475192c51b712a4e54182471fce0e6477f837900a60fb401783e5128207ac5458c2f1f152a2e2fe83ef1516170a546c021011d2a2e2988a87807e4fba541ca831fce091c77f839906f22672541c60f1ee61824541824700a60e9c1d489011dfe0e641bc83db13152a0e1f783e525ae328a540c66b0aa929fe2008085097a422253ec20503f239a215bc2ab056d29ee21e930c94f3183c725837294eb021c25c917e94e715446888531007e41546924a71a7ee4a8a534c03f20a9141e220825b0a0e) (ReplayFast.packedGroup 6 0x9341d685550cd62362126c24d04a600d401081a0849b058c14d84db049a0a5421488d88537094c4488035004226240d04253849a136c14d825302520b7a129c29b052a093426d825302c6082c1d38021067e1ccc39684291542281478f89550cda259412586370e72447409088bb04da261c49a887f179d10a610584df067a10a219fc29b052a093426d81630416137419f84df085319bc37b842889bb0e9c095863712a50cfe1058163074e3c7c50086c91c46254c0fa8e708537058c1d384e7053614b478f833f140216a44a9433f8536139c298852d09b6093410582950dca137433b8253075a0eac399872d12f228147378987061e0cfc1d38e23030a2552296c20b052a0a6c26d824d09be10a434184e7075a0eac10986e102c60e9c78f820b06fa3902214c9e70e5a276a14dc24d09b60a6c26f866308521a6449444298536136c12684df09ce14c414a83a70852247c5ff44298cc61a041d683a707561b8484c86b112e2060c711830f13010a6e27385310a5a25e414d865f052a093426384db0b3e13744e38477139e103c21488450ef63de44aa459f87da4124271452d8a5a082c0b183a71e3e1b2427385a9049a136c49d83a7030604a4711452d89ce195c14a820b0e6a093426384db0a5a25d44ec847709ba272c4e1840f085221143bd928f091e2352296c4e70cae0a54105824d098e136c0b183a71e3e1b042cf891d125209d426e84771246249433f840f085220f4422877d0ef614d4296459f82c61fa2273c295049a136c0b1820b09ce19542cf89d10deb122c4d54655874e0e744f6873313d5139e1d683a709be390c4e8429582c60e9c14a839d049a136c12989970caa139c4d0465582c60e9c78f82530de90a561298295132e058c1d3865513423c7c37ac5a91281195612684db04a6139e26f8994852b058c1d683a7052a2a041298163041626841d38f1f0d923b8a14ac4db049a048c1298163075a0e9c2738655052a155232ac9a1041600d4010833f03324fdc4cf87251c3e268a273c3ad074e4c0a126c4db04a6058c10583a7006a008412684e713421bec19e865503320684335900527ee1bd457b899c8cab094c27389a102c61bec4a0833d12d60e9c6238637132e047c0c28654849b0934273c16304160e9c78f86c7074e3c4a126c4db04a6058c10583a7006a008427388e70df60cf41268741034219ac8028ae70de91d060b1820b074e00a41f288c50c6e254c39687371292255c4a88f830e82028c81748c582c6049437d47e984da189a32ac3a71c72380c6cf81ef0caa3852126c8e709b6058c37d8035067a0c34273820b074e00840cc8c47049a18dc08f87e9006a00840cc83a7123a24ac0c288c51c711fa61d38251123e38546cf8655814a38c49258d50849b254c49d891905a21cb439b8655123e255c4a882870e821fa449c87c70499239e27388d98416094c466c3a707522c0243fc3ad074e05f40c0897913da19cc2ae47399cca07d470a466d82c617a413386228b3f0eb41d3873889cf00d401084e713e222440d044e789ce255426d8163075a0e9c336859f0e7319942ae466d874e1ce416f459f89ce27b44aa84db02c6082c1d389790636061471c88c51c45139e26d816304160e9c01a80210df6198c37a86b1067a19b40d084e70b3e252c39cc1250c6d167e397833d006a0084331866d03420e9c39c897112ea24ec2478f1f0ea218dc2cf88cd123a047c48f8d9f1c6638c40b090568e731cbc19e80350042198c33681a1061a0e9c162865f0e7223144a8893f0ea2246448f8e331c060a1c2c187e30b5e1fec43f92951f7e4b12462c3a7075218dc0c2811f1c5e367c7198e03094e07bc9648e1510a602947c88bd11aa11ce61d38f1e89cf136c0b186fb067a00d401086630cda068437a86ab074e255c4bd84e713de169448d466d875a0e9c2aa44e78cc6058c37a86ab09b61bec19e897b12ae00d4344820b074e008439c89ff118a3c7c3a8908b254624dca46817d023e367c9628e3289b7136c48384e71122239a273c8fb004200cc14280d309b6123c48344db89b6094c477816304160b44399872d121223ec48592971f0619b446c88f70a3613b427f903311f1136e12988ef04160fb41d683a7075600a41f2803309ce136c483872d0e6e23ec48588ff0d061d047c186ab0426028c08888d90dc24264183866f11d6239c1878dcb026635aa26dc8fb04a623bc27380210066136c24780d489cf082c1f684e7121213a43998481120d25864fd89ff0e4a27f24acc3391f8524c61ae8e3c9237061471c49038232046c08e8397271e0d6c9e948e18a023fca31bd48d1e3d094e129901502c6082c1d386371e3e182c7854637874e0ea41ed89b0853724d44f6900312f1094e1d381631e3e094c1d38021011e344447081fb1d01094e1b8832d074e058c78f820b1e160e9c740858301020fb41cf80210066182c205883310761fd43da8167025e045c6eb924f094e344488e8f1282c7082c1f783a704a6058c0e189311236316c62b896105360d7431b88b307360b9416c85c114b217a40008e8103d225644aa463784a60e6448d429b9236094c1cc83a718ae316c4598961126218dc0b181c307de0eb401a802100520f941d4890301460d7c1cd82a905b215d42fd819913320a6c13985010981240e1d380211aea)) (q (ReplayFast.packedGroup 6 0x612152c1eb06fd0a8e552844885370c7c59341418e5e0502143c043076909d616b869e84d7144ca364265808e504a121c2610485094e3ac9038849b198c164406d87f601b2066c6bf0199092e13d943484934b643e742418c025082116c4b5064d08362f58ce883ab0244a1741a58c8249ba0cfc1fb283506160289238828317f45c940e583ee39ea06ac3a318cd03360d980cd1366082c06a87311361035607280d50282290c4dd4141819a03940a08185126609bc327904707320b0c17182d9061a232c48e868f113e3fd451d418593660b541379047073206144a282d9061a256c3aa896c830b411c1548361211905060668a71041503360c280e505ca0354066839706c20b12066c1850916039406a80cd061a03941728361041a09a40cf8a8d252622840a0419f81ca0c34172820d04d20394172818509020fb401483e51142029c05185010a3613a419b8141928a256c490814112d906164d48491090a06144488970830b0a14010803301b10506163875481cb032c4ca80e5019622d2072c0cb133e082c06a89a3028225ac32d82cb132a03947f9897d062e2bfc23a851b131e131c23f898d05124c7442187ea81cb032c105899f132a05044b582cb0cb609d406a89a309da13fc280898f121e03940c2897d062e2bfc0d28865033d0696065899f05961de4424419f88fe26320c2c0e50196267c33c820b154203544d183ad07561adc73791e718e2171c2f2890113ea0d540d687b7054621cc427888f10ca265c338898c82832244466820a81ab032c105870101aa06144b081410e4a267c0cf820b0e4a09bc0d28399065a241a0d2c20b0e4a261413782b712ee0c5c1a9865b04ea1a7433d83ab0752254c0ea896306ba253413289f305520b0c17082e3034a090449988d70fc6171c0d590430e1e1fbc27680e108d627320eac20b0e4a254c4c2826f12ee0c5c1a9865b0d3a0fb41d6803307523dfc0ee87ff0ffa1f9c45e81a507360d7c48b811703aa1f9454589f30bb61c3c09b8db683ab254c4bb8035004224cc0cc82492099069616182e1050e05f4499419f81aa032c10581410e4a267c380818512c2405c1058725120d050610580d50e0206144b080cb1342067c80b820b01aa1c040c28961019626840cf82d9130606940a083ed07ca13a428d84750d4e14420d2c20b01aa1c04538414181aa032c4d0820b0e0206144b0826f0e02084c06589a1033e19d49ee83ef07da0ae41ad8140833f032c4d0820b01aa1c040c2896103aa067c0d241d592f224d40ea817d12a9075652c8000834b032c4d0820b01aa1c040c2896104260fbc1f683ab05c209ac0ea862707360e6415c835b1185067e15a82a92021061639587271401035619080d513a20c8437a40d5804200cc06a8491090a069206ac19f045a035452089bc81ab084c0cf870109020354240896f049606144a3424b80420c8401a81a1000108b611689a881ab1a041f783ed004200cc247866921321af41ad929301a908b621180210066123c0d2c89101b1067e38080cb041622d414d40cb84160dc406587010e520a6c0cf824c8197032c10583711199032e06589e1033f122c4da40cf833e400a065c20b0196033c0d288db04a631c43188699059d069606780cb09020c840d2848b129a26ec23b8c710c621a6c35b848f0d3224844d289ab119e269c4bf89ad059a06ac32c80e10cfe103c13b83492625069610587350459033e06581a5019e120412582a5058b122c4dd42a584161cd423b88e125fa0a9434d848b0642171c4d88921134a26ac4d3897f0bca19642078277179a26b2125c48b13760a943188698819f082c1d683a911b62574067834b139219fc16788910d321f944b8866713a609d416289bd035a26a424888d101c24cc20d2c0cb034a2574489824b059f0b3c19089d0859f14c44948035004222440cf900312e1092e1a583ad0752224434c87e512e2199c4e98275058a26f433e81ad1352124416788d0834b032c1d683a9091606941908481049622443f2848f05be256c48889ad12da233c33e81ad058a061406f85b485bf26fc4af891513d225cc469834b0cfa06b413a82c5059f4a3c06f8f9c84970694065848b11220c7c490895b12da0b343aa422d891626c20d2c0cb0916251208fc3ad075226b43f289208197082c399837100520f944838aa10dca09340658917059e06944c286b71fe60d9c63884ff0e36240405189cd0bca03944fa81ad12a60dc412683670d6e2a8439988bb06160cc408f8977058a16d40be902f16210696065820b0e661a8c189838104160b7c3728371049a0b3c0d2820b06e22a841338624834b0b7c13b8917069a0dc41d683a91202254c0ee824b05f61ffc40087db045a06940d6857913e908b63d1813904590b7e48b834d049a0dc455085c70bca17a44fa8901035a254c0ee824b05f61f5c11742cf84162a841d683a90cfa19fc4fa89cd0bca15e427f82b50e3d032e105824d0dca0dc4550836d072a140494685e913ea24040d6836d0a02082c39988e1130a0c4c13b83950bd22c641d480cf251a2dec4e680cb136e082c39989c50cb206b413b88d7059e03843d0883f20364c72065c0cb01a2235c506897701c228d2152c36d27650a6e46d8994852b198c1528b1284a7278439a89d8849b1d34399872d1409058e0b183a70536) (ReplayFast.packedGroup 6 0x3143854033806a269401789b30ca626c401481630e461a2c45288690a32145c46483ef074e0e7c4da80330b7a26ac2d185411e1a3c6c78a851f094202d2019c02107de0eb464d402f805e26a41628032805f26c4121802900420e9c58989bb005e0c2c59989ac806700a40b18753136a26c41f783a704a1008601481630d2626cc326802902c61c8c345889f107e229443489b10c9a00d44d28029004200cc217862d081e269c12a89b5135211e406c86731356168c2a042558c9a00a433589ab0a8216944a242518b7a26ac2d18f1e806b111c12182510052058c1d390991352120428b84831366233c12a80351e31095616b802902c61c8c1d683ab0d561d3c73789b5131625fc32783130d1a227c4798ff501a24e8c4b640359352120c467848113660b5c23689a70052058c12889b10486426434d8723137600d4279892112224ea444e90430ba6256c062809d0e1602b41a782631315094e01483a71e15094601489f6849f26c401483ef074e0f94342868325ae26b44dd85cf18b9090e01489668417101c91983ca83633cf46ca8f691cbe3d5208fc03f190103be168868d11724e52074c1251add033e2039061106100a60d98028819b0ab415c839a8197193c168902b0d1900a601489a8818b0eb41d485c70b9e3df44d6402981de26c406780cd136600a44dd872b041600d416882d70596262c467896d0eb2120c06289b5134a03a407389a7055e244201ac9b3136226ec395820b006a262c134875905c226d4327869d0d1a227444f904310ba40744ad835d07260c3436985a7128900d64d989b113761cac10583ad07560dc43b28691114e3ff401a830d019625fc13f86b1048625b4337864b05722042065c311128900d61a7872b070a09544a2402981de26c406780cd136600d401080290066047c39187430e9e26d44c5864f05a21a3444e88a70ff63ff40d880cb05560a9c16d82e712da233c18e81611222237428082cf02b625fc07e86a306920bf20d8c24704c225144ad831f1499032e07789b1019e03344d9811f0e9e262c1f783ad07ca0ea406587e51fa626b40d885f512b6093c2e88ede819703344d980ef1362033c08f874f13160b443a18723019626944da864f13620fbc1d683a70d1a2274452886f10d209444d585c11fa909461d483ad0fca26b42d193af1ef6256c0bc92a08197233c4c5842302c212640658910823f082c39b898b04d23fea066c11f13761d1c06682951369047e06782e9023e26d43a98fee823f03bc1f7870113621afc16289ab0b7a168c12840cf81de26c449080cf1366047c4da80cd0e461d7c3a3898b13760b3412b869d069e0c2c4d685cf035618549488407117e230441987c5111a20540e68fbb0c25047e06789b301de26c43a9820b052a26ec397824d1315033e49080ef136200d4010811f1356094c4da825f04161cdc395898b13760d844ac80cf12d9097e4d887230e864eac4dd830b113a0b7c4d64253935603bc4d883ef0d7e033439885a30b7a09443a7898b0c562512128c9b113760c2c01789ad0b9e3dc208fc11f01de26c410580cd0e5626d44dd866b04262c4a08fc0ef1362248408f898b0eb21d3c4da89bb1a7e2274821901d12b6098c07783ef015a170402c411f8e46248416a80ef13620eb41d582570426047c4da866b0e8626ec1a78691114e3ff41c28251116e192c36d830d0cd6283c4a2831112fd09464d883ef07ca1a1496b8c9f0b9e26b2121c31b1289047e1b887230d1226c435f8d3f05921d944538ffd04be25fc35b827d12da0c74524894481df03bc490811f13660b5412887230ec21d5c3a5898b136a26ec1a7864f0d1a2274452889f114e21bc82188690f8e21747fe93952522090c4d5834b067d090e2e3869d1366193c391892105aa17f4464839f0486094c4d6851d0bb64d4c2ea86210b321b443698543276a200c3ee93831d99094e2e383ad075215c2128c0ef023e26cc06689b504a624844d580350042067451289448487099c4ad8cf91289047e4908213075a0eac340875b091e11dc06688cf134e26d416980e10cfe198c589864b13761a6c358897f04ee0d4c08f898b0486099c4ad8945035250547c34243819a26d43408213075a0eac331864b0d6225fc31388b3128a09441888eb4823f00841378399015e0cec04740ef81de26cc3ad8751019a26d2077c3ad07521f94136821301de03344da82531356047c4c582e107322a2c1cd8623057222ca08fc651019a26d4105821305a21cb434789bb113e2c4c7fa866f12da3de44a240ef8386047c39187610eae1d2c4c589b513760b44327869d069e1a3444e9043272a1c2c07785c712b6090c48884f3134e11e40b088ce8697094c4da80cd0ec2262c1288944867f0e14193c31f1289094e10987570cd616ec193820b162626ec396898b04de094c8c080ae86631a04a3e432d8d56198c39f4327875a0e9c2dd855c86433f84432430b875a0ea4017857085f738b466b81f119d50b7e43785cf110100be1f78021005e00a41f28033075206f451585f084fb0eb41d5827d07710b3e2808a1a85931a043418764858f016478640ef8bb64a6a065c0cb07560ea4077846b0a2e1d9a065c0cb019a2682162c3ef075a0e9c3328c4884bf0b341a4831304bd0ade1a483130709069625a81a485670fc493841858566))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d48458f91103e1e0c99992af00ea19f40e2848f243603a403e934f1cba094c8d340e98746365c074886b1a9a01fc2538309105a18746cc448f9aea492c4358dd6890f014c1d78407008a0f6c4198831106a20543c183b50766108c298881f0746016c4418075255e03cc0c0818302f6113c4a18ae50ed6126433480b10d02224430e927a890735447c6886b1b3d11260708d2f014a112223cc3ff06fe10a2224c407082f36244188f9117a221ac6f743e786f241fa070c0e107ce000420b8fe7089111ae9219314889302b400084490096020c2c6805308060e7c24f846b08f2185c96b84071066422c61e854714ca092435a91dd083e00dc04dc0671fee026c2fa4479880e20cc41a908b0f06133c729905b1d6911ae00090131daa3bc4750803d1ca607f43c087b9246a14c48a1444987ee3af2218d19f237910a61ff92d71f660d4a20cc6bf20a10f9e070800107ce105e1fb8cf687cf00041d183e7082e3b7c61d8c3f1d7a101c01e88331062220c845881f01e64ccc9578563088a09946e384a70546494426785870cb2103c251441780020fde20392431ca50f9e0008f651daa18240378ea081c7133c24f84a706a60ffc9358d4a81c3038405780e31fce171c00083e71daa3ad461d8c3f080e016c4198831106a082c8458815103e1e0c1da83b323fa01d429f8425099e1b145e643e78002101c40c883485bb099485b82dd2739038e022800081c300fc2cc80e1080e20cc4188835102a207c3c183b50766109c1f383ed080e20cc40a83b308460ed441a87831062207c1d1805b11064ccc7d5807501e603d407185c9054633dc1328dc681c7101c41a87831f5620c440f933301c633ea1f6c05b11064ccc03a80f70a3a06aca2a86090f850f9e0708001080e20cc40a83b3076a20d43c18373174a220c7d580f301ea038c5d2867d080e20c440f88350f0620cc40a8cfb174247f46dd8cd881c7101c418881f0cfa060441a87831f5614dc2128427084620cc40a908b1fce099475a83e701c6418473640e39062207c95788330f960e8c1f693f301c50fbe8308da487db30546d28c2d0b0e0a8a1f3c67d18822f348fe86c5099d0a8e03f922881c3038476a86091ec9038620488350f060f9c7f38409106a1e0c1f383ed081220d43c18b9708464f2c07080f304c903869f78537081220d43c18831103e2e5c32e83a31f564abc9e58c39186e3b5c6e180e100fe0a8c8d643ed881220e43f08e571c36389c1bc945d1c110f9e67a8fab19a10f9630c86df250d0f8e1bf84c48043008453f43b9804216e21d8c02127850eb6010911e87570084a1f43a9804213aa1d3c0211f5106be01081ae874b008484e439f80423ee21cbc021231d0ac601082b0832f00840cb439580422c5a1c2c02122e10e06010917486ff0084357436780424a0a1afc0211a090d6e0108cd2841b0084106435580423eb20c7c021031d0d4e01083f6806f008401b42118402084216fd40711120b7a1a7c4bf28b61f521a6c21502610d2e93091f4869307c4883433f89a20ec2193c89522b10c868f7924926950c761bd8af28637163430b80dc8617129c03f9159105a1e5a184d4030d964dc2181d11b21f90ba621187d285cf1aec18442e187be0f8a16fc83926150b6e2b090e681c705b4040803d00b60e8c4198831102a36ec00b881f076a0ecc25292af0a6e038a03cc0790811024e02d84b310161454890812f089e024c81b92ae85af1a1493142d598020ed2168d237264d0b2e010805b106220d43d482cb0f060f9c1ff85ed0d5601d40e182710e8a1302167cfcd08fe4c9a166c74525090b2e02d8f91103e0254631933285930e8c2048ba527de2e5c1b98833106220d428e8539110247ec40f878310e221d420892af2796218442780e109550b168e78a3c855f14741819336854739aca304295824e486a13fd3ef28ae2e5a13ec16d03ea160c2189446844b1f2c82781f521b24fc46dd86ff044a1aa4a0b427b87464d2c2be927284f310249f78b97174a20c441a865d0a3a207c3c18543255e4f2c43380e1064108be02a807d007a4da46408409251207140e588331062413c3e58f910126037c1aa87a10f461f64117816d03ea160c95985af0b5a1a8c32b853510c20e9400b841723f509de1138faf220d097e31a84c484471274121849a843f015441888351f221e0c04a809325aa460c111821f01be1fb212bc021230245342a882a3010601442c68f6f14fe170c5f7844306b205d40d0406f843207240f4806e84ab008405d804f006d094e13c827b0ed504d609981351f9509460a18f92849f29ac0b08a06848719c420c41bf80c24694002919483734f6c44d41b3a462500a0b1c737101903be01081b9037e00da06dc0212186330438e40cb82b628f2062ce4b1d7900d606d848701a500a662d9358804306cc1298035004217f401481630e4623244d487570eb61d2c3b089b5136626ec4c5864f0d3a0d3c168868d113a410c38583270c9e00a40b1872305a21a3444f885d073e032c36a84a1283d00d64d48021005200d40b140b5a576344201ac7570eb61d2c3b0802902c61c8c4dd89b51366262c32780ee80670494057402f80762a0a010c9a9006a269401789b30ca626c4010824f0052058c391868b0486227484c90430d3600cc58986b1137625fc2e9835312b6) (ReplayFast.packedGroup 6 0x20c47c89201025e18042be88391112428c03e883301aa127c030859b24aa375c5f5827a84f3018413c8df71152397409788871ed509d67b283211d4103a61d18d971b1235d45ec8241080e20cc41888352116205440f878300b64cec97a842301e630341328bcb1a8a47f486d40e38126000c0748d3b195a038c20340e980a603a413a827f1b2a3e346fa82d18232460213fc551229a108c3e9905120be101c35f879f1062170c5ca8433103e09fc1688061115647bc42b812f1d4a113c167905885a32f6c89d427f9ed6365c167850884eb03a47b18f650aa2324402980ad082e0b44a01861d1ecd03a613a827f036205e48c083ed080e02b472f80e9106509fe13a8d891cbe3d8213ccd971f1a04646fb427589da05e409d848e82d71714371917682af29cc8a1400382d6024c0ab80031a76018c69a84a119ee4c2c4198dbb19cd05ae04981571a5e000e13c827f02d602941d785990746101c418881f255e0dcc300857d093611444018003110618844d789d5091611fc4fc89c104ea194c44f883f085d126e0528ed917c6314477b4373880e20cc84583732682519c77e4373814a3b645f194671ded05ae2cc83a3080e20cc418908b0f9613a4300857d00c6126c0b59341184e4b0c001888306e603cc0e18db51ce105ae75d8be31dee05ac73f44e9880e20d43c18831103e20cc40a859902f20e8c1528f1d094247ec74242a589d2016213fc27f04f20e8c2038831054a068ca388f68854b068c7b8427f84f209fc0bc83a3080e20cc41882a507da309c275853114d23a02275d181035a04646d943ed82763c62152c3a309363c6c6138e8284ff05e415284071062207c99988350f0620cc8458179226e49ac32c8f21007e06ac1f68a68835700fc1b981ab04fd0a9609d8f1c84f313ac13c80a5054909e613c84eb82f23d8c09c81a31e250afe9ad91a882af024c0ab8d2f0746101c41988390fc234ec0318cf719ce18242c494730546340c9ad8cbe84f316647b2849b1e2505ae99f84490a6205ac5e1415782ae029470684091066422c8278279054a450c29884a528ce4ee415f44a58d9e16ac86d42bf87463bf41208dd0854b38347b28ed50afa519c8a18ef10a62081499e4279814a16645ee8f130b322f741d19467277209e41208dcb17c636f213ccebf17c63b92105c1eb1df5055e0ab820b080e20cc3e581a3014a3dc476e946727723bec6fa82a51d55082e20080851e423c4c20388331d0236ec25383a71bad06b684582a3094e4eea0abc4ed02f204ee20388350f0620c440f8833102a00fc09c827926760ed421383ec81c30afc15c815720e9024e070849d035a13ac2cc800100b6129467b820b195a04ec72e860b1a6a024c69e420b8002082c01e8d11087a0e8c201823b09fe34d42038883106203cc40f88292666013c7bb8561197e140609b84ad193a13ec2bd945289ff021421e91d3176a164c8e8902c89d7082c029800109d634e45e08d11195a163401e84ff1a6a04f481893510f36072467b87b30c324e245d78d03237a34f227fcfed056113ae69c8bc11a220e7c25a84b723ba40b2274c2470831139e1908ce6835b12742ab849d000232b469d806319ce06b467b44dd8f4e1f2ca3744db8b1a4552268ce5d1e3112ae8df8780841700042e3820a84f300fc13c44a5807a2e62251c24710f9011600080450a7a415224ed25b01c1126e0318058892b3af478c8e811dc60bd46eb44918c1207249bc43e787ce3b841be8eb488d7020c259840106a5070628c86e70c3a4a642e081c108af49642714413875e14642038883106620c40798815103e4cec9578423089e0f6c24a420b898e082a1fbc46b1905082e01e805b0416101c4198831106a205440f878320aa4cec95780750a7e1e92112c6ed1d4d06b6304806e8273016c01f8407041620cc4188815103e4cec1da83c90cba46c2070c0e1044a04e400040798c161b1c03c413b88261022070c0e1027606b40008cad177e0e8c02d840707ee00f44198831106a33dc44187cb103e1e0c03180f701ea4ccc03a81ab090e339a112c0e1027634ba0d6c0e11a7204ee000813b027200041d1805b080e0fdc01e8833106220d4441881f0f0603dc07a933300ea19f40e281ad092209043008457074602041298224892319f43e58457090f0204129827c88af39b40528d60835b36540528edc827700047b1813b1b12104c203413b9ec6000401e8a79014a3b5209cc40710623e447cb881f266606b433e92af106a1e0c419908b248a04e409d80611cba01f41d1803d25aa094c0e591a685af08ec16b43c78cfa19fc1e3435f823202ec6ac835e8827018472e803d00fa0e8c41888351f22207c12987831f2e01749a79333255e4b5433e81ad03961fe443b885108ae18b42098ca10acd112610c91f88833016c01f8883266601d47f283b481c720c47c8841881c3112407080e30907016c2038831103e4ccc2b084831a76163430c8707195a39743d483ff1a69120e20388311f22018c6568419a3de339a165c4230831038e24391410a6200042418619250e19ac35f8053014a1634041840701c600f416588330a8e422c23c926b1b1d120e203804527c5038e30c92870d7e02942c68083080e20cc8458483007a0b2c43580e2890f000424380a50746016c203803d110620cc418883501ee)) (q (ReplayFast.packedGroup 6 0x6bc12b85310b8616fc7ec8617202a2b2c1888ace835f392c76640c3808e3f9c777808f023216342018085174610cc2e185bf06fe185c270900121a2066c06181af1fa5120e73e81eb1d7110ce298803f076a204c7c7843303d63a5a219cdc1186a39a41ca86c31d95104e7258cf686ab000c667835519e50f1e0018d24872b0e7c0108a5e86e7096c9ac435583d23382152c0031b05095e01f91f10769087690d8403010a01445528551229a16348958a2d22d6170c20d861706fe1be41ac8bd303360684262817304ae0ab40ec41ab856a3fdc811415f83d6338a09dcd651aba07ac7774003a4a6000a09cc3ab147903be225889a81db3af402c8d6881c303bc2bc400783da001a049c09309660ffc0708506812716341aa80e68007000c0768093054a139a08eca5d0c9503b607682a51a720a9424140ed8126000c048821c80070a946568003054a03b40318d3a81db0a94057409386e6000e152813b054a024c00180ed027234e46568403023a34d4203883119ce160c21e8e0f197e2fa41ca411d80a6024c00182a51782047409cc2a51a2204e40af860b00060a941e284131a79057e0af813981da000c263809302f20a9409c8d1282bf1024418881f078e171c1528bbb1a2206ac673411d8c8e021412d8eb681db024c15280ed012229cc8a080aa81db16340018093054a29cc8a0849b01da17f42de811d194a1844658411d94e6450424d858d236a0e641f3808508060e7c1d884d914d503b60498003054a29cc8a0849b0b1a46d41f380ed195a34d408e813702ce1ecc41b840c823b0e7c25c8cbe81db12cc1cf8cac81cf163404384b9023a420c05d8353073e35640af80ed01ce03ac849819723ea10ca264c58d0c2e17c2198c5170662125c34b91ce894b431423f914c882700fc209449d810a0ac469a449b8c2e136a21cc4392299123e10f8ce6843b123c152821d1959123e1528cf6836316440d844798b1e3192228c58910f110664148500882f47741dd4093878a494c049422f8c1608ba20acefd193e10521f6cd990c0a365a1d3c701243d0dce1528d3a864f1c5c2fb432189424dc4205431b810205b454842cb8b1a51ec1cf42c980c20c9a15fc4dd0f2d0abe0488b9c854b0a94093918101120f1424e42a58112000e1e2800284ff31bc90c427b8636038c37c42758d9e132ca1640e387fe038a0d8c4bd06a5055e200934881d34d6ca4d84bf029e46a2014c36d243d000e0498003005203a409dc061080e49149258e5d106204bc65f8d35103e0ffc25f92af089e144406e940c81d306c404980030052171c0bc83a3195a100c20388331062207c957844f01d234440ab8d39027633dc11d8ce70102160c8fd92c30546127c69a8cbf029e0afc7ee413b880e171c0bc813b19cd03a620388350f0620c440f8833102a03a42cc82a48363024c00180291a5d03767de88ba8053037401481b104ea101c2c180610b360e8c419883121161f2c8fd8f91103e127c900812f04f61b3c0fc949718361e1a13dd25528ce374213ac0dd005206c4030859b1b66491472e812f24ae3a920d8c0dd005206c41d18275014a486c6b084070b0620cc15181191a9909d612385c702f2101c4198831106a205440f8783014a10646ba41b181ba00a420388330b8e0e8c0d880810b060a8c96182751ad2371c9dc8ed884eb05e409d41b19cda2f8ca338e768277183c1d1883323f6160c8278f9f185607bc36684c91062207c41988150f964ccc99d82ae81bb00a409d81b100c2014c72e918119223d8413a85fd0c163d9c06e8595196a450a13ac40910623e4408c8bd11bdd06c60bc8c8d191e3c4c0d882471d4200fc10f840683633b543078f9500c2397420488311f223a7c5e89201181236ba0d5c03f059104ee014813b01060e8c0298d891922100c0528ea11daa183c2048833209e47ec7cf849f0a620d4c8ef9326827700a42cc8d8917ba3c4a014c029035604ec7c682751bea01840418e5d1ed20ffc1d3413b805206ac048813b036222a47c6812f24ae37d209dc0290b1a0184048808302f2014c0568e5d0276450430c93911e32153c2a4847884f312fca1441ab9ec6018472e8f61072e37bc09988a881c712f42ca83528053014c07180290356365413ac58d0aa2453416585c2835700a402980e30b8e05e46ba80e9880e20d43c18831103e20cc40a805b083200fc99d9333076a01d421394688053014c0718029014a06ac7558edd1932325c1d18407106620c441d881f0f6a4ccc95794671df642940f5837902d203a4079844504ca37d20d5c58d073e4534516849f084617f4386402980a6038c1ed80a5080e20cc84582750b1a0e7c24f84cf0d7e170c2e092e91fce17f4203839f1062207c2e3817900a640541f38b492666146c0d58021097600a213ac0591e3d03a6403908b0546494409b90970a46162c2078659104d038e6c480e30806020c7b18c910b1a0e7c8c08551229a095c2e18a2d08360dfc30b84c517a61382071c17902723c4a001c0930006038c0748cad09ce34ea074c0e904f2018413d859b04fe18049a588331062422c8278f9123de36cc5e982751ced09fe1688df684f703a413c8f650c020b446f78bdf17a109e61d18d971b121804120840b1a9a20cc5e9908b209e35bc13ac4a50a42525a074c0e900c209d42cd82792696) (ReplayFast.packedGroup 6 0x7fc03a80530702104c01e858d19ee061c0fe8bad1a0634f48da8611105d061e01e88ad0a62126c69e8611080a2e5c1fb8833107220d4211800d0f721f843c1818704ba01dc142837b01e64c04681411d841207fc03a80a90dae186453a80531a6a32fc6818ce7056204740f882f3273224f2104c1ff093a01d20ffc3c700ea00bc219820903fe0e7c21441ff807a12d425b80531e0a31ac76291dd03fe09448a84209807a0822219c03d04123b140ff877122a214c4128c61104a1082636b820920a510a67628d7900aa45821e3c075078e02ba20fd1dd14f50f1e02983a7870250ba08ec2b100560fec2c692d7243e17d438a856b044a04721c0c3fb0b1a186496b80850e0e15ac86385c080eb01d400043558c320fec1aa436780aa397204ecd89010a0fec2c68f1322d6127c203903501390d5611d839f1f0a140c90f4307894202748e1885e80eb0c1c03a4323894e335203acd2f064612841aa8075080e20c441480af013b186411d809d1f090c8e1aa8075007a02bc940808507f6014c2c6861904761c1c2fb8f850ade15ac69a87150a06473c0a7916b197e344425392b70846094e12d80fb21ee1a543254183889e13d203ac3671a22094c6568055007a34d49258407248a4c9465f8833106a04bc0b084bf100e20543c18c7f281a3ef41da807505de340c0c1832284a70d9c6888407106232b41d0803d00fa01540a38253177e05121b3d1d706a9008e44983d90032008c527435583560c1e020927c859300bc163d42f1a39051e0a19244828b0e8401e805500fa101c9228833106a05140a388150f064cec1da92d5084a072c0e2817b24810abe0178f2a854b1ec43d787a71f224b320bbc2730b860dfc0bb427b943e4e3a128c49b1e8107a60f48e171c4a07ac70241e984a239cc0f48eb484a307c40fe8e66841308246668e2503ee3812104c209290105de0bb84c5083a042a104c1f3041239ca0d5c02f1a39039e2c683ff17de0d4a04dc37f2001024e2e29261247500be152827b0c32000c1e2858d0126026c65580850476100c90f802f175a0e040d591408137000c13d80930c3216340179389175a3bbc6958fed06ce348c1be8355027a1ebc0b3409384f618642c682af0126000c13d809b042618640179141272215242a786dd1452360a049c27b01ce024404d8213005e024c8a040e780063bbc13d809b230a00bc0738003083e1e5c3c587a7255a37541288f08813709ec30c858d01360abe9c4802e8137026c01740db8c3208ec0a783ff097e487c45d93b08137000c692809b010e163425c839f06ce000c9ea8d8301b61e2483e40db80c2000c7c891991e9d026e001809b1bc9032e03082c6813700bc04d83c70b1a0d9c042827b0c32000c10983c527aa10cc00180cb0f1232ec6c140cba5e602340208e3081370f1c1e2827b0426000c77786190b1a4f5404d82af0476100c383839f01b64b5c90f8307074e136406585bc855f354c6c08d5d00824b94361409b80060b2404d8e4881b7186411d8403243e0e7c042858d055e126c2de80db09ae0db41e1801903290e9e77783db2162296a164c2c9116200148a7427b84f60a9692d802e84f72cac1e342518d8639f20dfc1f71cd103760718428813b100c097809d074e13ea017c003005e3d1a04dc041232900be00183c50136018406e821304f6068c01782a50c3210cc1288041037d09466d08e4900760942152c1a3035e4712017c39703460184001802f00822a0c7a7402f805e392213dc0dd0426026c0308003078a0a9430c827b086634946f28f4f1fce050c77790b1060510ce8a1858d07fe4b5c532871504b6477213dc00310d6349206ec27b054a026c00180dd1e1506fe6f282511e9d0376021861900c2000c0df92ad1bca3e4c3c4812f027a3e447a78f9707fe12fca06821501ba487a13dc2a50136000c7858d2501063f9c8a0939110d614c4335827b083e1e5c40a803f0769107e030800323322f446f1435580c2000c7c887a923320ffc69142a5854a000c76642c782660c0a04dc2a500060f1404d82131d9a360c8a182af8c32100c11d858d25ae1c1c04289050186032e0d58ff705760aa4065409b8b32026c15280031d9a360c78587070ac24ab43c4881f26650a9615785991806026a139c273049105de2628177083e00da12fcfe7224d092632284c50c6a156a105c0bd01761312103c087017600da0e9c37f04be1be204dc09b0549030e04391e106a5026e04d80031ea9026e0618207078e3f9c1cf8047058e16342018003078a075c0d7820b22860cb430b92d714ca1c4404d811903a5026e1e284030b1a29941cf86b50a8e011c2628649017a092404d88fc865b0e641f38ac28417000c16383c507b6082a163c58d080602141e2804d078e3f9c1cf81a317460f6c16392d70b7e4a1c2a7854914ca0dfc37c864b065a1d0c20d841d09250b1e30b901507ce2bc213fc03f23e5095e02680d90d4209fa0e9c1d323c1082e0eb81af1589030e06182a5040f000c0528d248187030c00182570416081c90d81251df63b3c0fe8e4c8417095c00182c728ce3b3c1058e98858f095c0018d2684af000c0d183551fce3bbc09d8e6903e2386209dc1eb03fa381a061c0c3000632ac7f3813a8187000c1638003078a16341e380471fce023c08c8eef07b6016c24180c303ae))) (q (q (ReplayFast.packedGroup 6 0x1342f7807501a2032414c828f17ca46741d285c5012605dc15091630c961b64448851b092d01d601a812d017201d405380870042084c1fd858d0c324b5c02680bb0052051c29885ef230a08ec06d8f8504e2463417182570846034c6858f071e12039e81d8fc1226d034e8bd8d2104fe348a05cc021006a04b4043804d017617bc01483fb0b1a186496b821327c2024c8c680a6805318641fd8239014e00a47c2409d84e208ec053403587f6163430c92d7042600d415a82a70472029c7c2918d013900d601080751dde0fec2c6861925ae084c29780b901fa00d4073828f171e46740cb938d11d2237c18888ed12b21d141f581bd01e100d6010804d04260fec2c6861925ae02e40698035049301b48d140fd8042084c1fd858d0c324b5c05c80fd013a029a11ac43726b106465e28b8d17021cb45a6418d8c3208e490f87131ffd02e60268025006202e4a358199051e0b0411a90f881e30b048ce8465234603c20c3c4610a2103e607c8ae105362cc418a8b3c82ef02ec9f0943b012505065ad838916aa05043988b5c828f07448ce818e81fb0d2c2e240eb8c3208e407540f986e22cb4570407580ea029a075d21f06c209c2073c0bb010e0a641478be51ab247d48ce81970b8901d603a812d013b08ec7c2861907f6487c1b6802121da02142c692d70426027438a82c506e64f8204ec04d06da056c1d680eb032206342e282cd04e101d601090ed07f6163430c92d7042608ec7c2918d03a209c41c8921f06da4c3c0a48a61029e066c1b8812f230a095c211807501ce008487683fb0b1a186496b821304763e148c681d1243e05241388a61033614c40488a690139039e1838a7280eb01d440e933b1e3101d63da8166804301d401082ae80eb01d47f380211dde01d407380fd035e075c2c68dd3010645fc17380f91c32381c6d0813b05e62b0207cc07501ce008477780fd035e075c5d6832d027603e207ec213030d039e0738fe700e903e60f88e6881cf03e407380ac81f3475c03a802101ce31dc94081af03ae020c8bf83fb028e038ca1980fd0976518c1f383990ade15ac567864b079a03e20a3c02118ee05da073c0751fce01d4109808307f64e441bf914122fe039c0a38248804301d492d802084a311bc1eb4209880e20cc3d386c2830f020c8bf83fb0562163430c939125ae2eb4863856b18f90086010800082ef01a403a808322fe0fec2c68047030e05da010c0751fce00820ffc53114d1008603a80530412039c0ff8021005e0942073c58d01060ffc1a980e30c324b5c073420983fe082405642519d8a3a349048d78841300bc0108f33005e00840ff8ee9028e00bc0ac820903e23a32104c6191af23cdc97b8ddd00aa2434185414790d601d20a2c147028907fe12881ff00ea0e7c104839705ce00bc01080a503ae3b140e48075072e014c041802f18d63774746890505e60b3c5664251804200bc774420980ea008401782091dd202947628ddd1d1a0bd479b420983fe00bc0108075014a07a4201858d04a207241298f3306f2100c029858d20f217f496b82091e6d094e03a840300a600bc2c68ee71dee3114104425180a630cc7608ec30413030c174932683ff008403a802f014a07a40eb83db1d8a072456240fd8c2e03f207cc44701f20b0434a829101f6125c5f382ec83a701a4575847507ad061e08c820881cf039c12840218042061a062c3d9262100868eb82530c2e07fc03a808322fe075c94083fb00a60e640629433004212eca31856f0ad6179c162864b052203ec34a82ec818b094c30b8075010645fc06283fb0b1a09cc0e985c284a701d4041917f018a014c2c68253010645fc139926084a7008407e82518b7e403c94c40fd80ea020c1fd858d0e2213242b580dd0dc616f433290c8818b07fc0568075018a0fec029858d2502030c89140c583fe03f40eb861700ea020c8bf84bf04a20312104d28100d20fec1048be5269a4b9c23d846f04c9031628d8399018a0f9c568425181fa17f401e882f00ea020c8bf80fd0c2e130c5ca912705b9082626184bf0416011c8be88fd23aa228a0c3c1ff015903f61fd858d25ae01d4041917f097e03f40ff849f00a616fc94c85310cd61afc5f285250bea08541298209030e09441e98d6d03fa359a129c069269a4b9c23782dc84a322b47259013187e30ec6b481451db107fe03a808322fe014c1fd858d0c324b5c94c837f0b7e19ac37c80e7014a1afc0ff82090493131420d827307b24fe2104c58d25ae014c0618be50a4a17d410a8d7500aa02543cb908b1e3249ac78941ff80a6020c1fd858d0c324b5c8bf929906fe16fc33586f901ce0ebc124858d0c3216fc298803d076a204c7c8805301060fec96b917f253219ac052849f17ca14942fa8215030e3e9c6c441878d7e0cfc21182dc80eb01d401781871e5506ae5f2917e830f01d40c391d71e15061e03a8d25030e02bc10983a6830f01d469280af00ea029c30c83fb0476487c03481950e0e15ac2b7858d25ae3d1c81d878f1f7e084c30c917b279a14c421181431e9e1c5412991ce82874fb4935407580ea000208ec13d237901d603a81ff035501d60c380a9030e047403a81ff0dae29d465f8cad1a06339c0a1930705e607c415f418780ea07fc0c39281073e12dc25a8053083e34420c3c11d03fe061c1b38cac830f) (ReplayFast.packedGroup 6 0x14c46838ceb04120d94661427fa4b600843028d3a84e7496c68a425fa4a61c8c010851b04e6097c13f8299061a0a6c3818b8504161c7c3908be10e324064148429b9fce33ea14cc39907ce2d3213fc723053209fa147c723051e3afc381852717090a3e391828f05331c0c5c2820b0e3e1c845f0871920320df4148c37506da2d0c34d817705222ada147c0a51a29097e391828f04bd0a4609b816105fa000c50887ff08fa12244258b79112e2dd2147c703048509ce391851b24a600843028273010a0a3c76b8cfb1fce3ad41cc83e70d962d4480c81910cc61be41bf83fd00063b1a147c60504ff029469d42738c0a097e12f8407106620c48458f912782362c95e8d7084bf101c4188f9127823f9c65742578816060e1fe80690e0620c40c19357105208542b08f8509fa0f5a12ac1ff22bd06ce02181b284a32fec08e4243970a2f8480c823f833205da0f6c6070e061c8c01081ed0439060e1fe80690c0a1c0c41c883126ae2224414856121d20f5c1f08182847b418466f42358ac2037210ec527161d082e5c28be1169907660108f5683431b2c997419b8336068476641d38e4a2c320dfd14d145a1ab489341b5948a298c18a8a5683572c2c3968af48343181c7ab41138222044c1998238833718443028ede83331c7c38c82a70c623e6a068c0d12189065e28b9476831f100c11e832682ff4a047754147861a0bea017c343005d04b639a812c827f0fe41e040e9880203a2075c687048503761fe81d281b3186c86540bd810e095204ec54908f1026e2208fb480d719fca30404d809a1412011c02308a500be094817e80574a04436402980fa12a2010c58d0042185c03585be804300bc01480bd0042026c04e918106760e648c291410a6200aa04ec029005e051c05e813f0042026c0758403010a163430c823b126225642fb8269250a066c2c685490a9e16ec06e409b80420274024806b0136020c15880bd07fe06c48c08359034205cc018819b2282097c7e980d882c718cc31f86f8813b0274017802901d73cac7a08ec51d1a3474308840d00762ca204ec09b07fe163430c92d7004200bc0148147027e08ec383809d036a15dc0e882c4813701ac010858d01d6460402491410136449410e80ac81370084075806b2282460404d82cb0159026e2c6806b0b7e17f48a0802f005202f404d90250d7e146c0b183db203e4a140c741639e623cec1908f3481d700840d1802f005201ac0b1813f1e8200bc01480bd0de6450407580850b1a100c1d89141005e00a405e86f31dd20c74762416382c602ba0c7cb6916921cb45b54163805202f404d902500d616341238619228a0f6c09f823b0a362c742fb8b6715fa2da45b28b491fe6058c1888b3e8137008403580bd0336065c0419181067a063c20182cb0135063e0c780ac832f02bc0c7c06b2281063626f851a828f014c62f413f80520b22069c89101a503ae0758eb519fe07b473940eb81d633c40fb8e6681f31a0c35a864b083a106c24c40eb83d6080c66f40d1890a453205ec58d0b8601ae01780290a6200842a8802b9e5629a47824029842600ac01480210a5e0fec2c680bd00d63fac863406b805200ac2c685c3004202f4297854f21ae01aa015c02907f6163430c914125ae00aa05ec2b907f6163415e928125ae4b8430c823e805700842a7852f07f616349c882130dba431c86b9359205200ac8b440a9827a352201ac14f069d00b65c081bf170500a601080350a5e163401480bd0152170c10986ef0dbe03ac06884670976042c87981d9005903ae2c680210b861b7c37782130a5e0ab432584bb00d502a605e8029004203e410980a881a3034432540a981d602a207cc021173e02b4075d281072902f60148021042602f41fd858d0c324b5c041917f01c6297c8a040bd80520d540534029806a3f9c0578029006a1ba41fd858d0c320f9426082630bed00a601488e5006901ae2c690f3073e3fa2014c0351fce00841fd858d0c324b5c1099141006a0f949ac80bd07f6163430c92d704260084014809d01d651ac1f9846900d503ae1fd858d0c324b5c10980210052051c04e4075970a2e0c3948b4c80d710dc21040358042095c2a78035010645fc8c0852f07f601ac5cf80ad00d24a041ca81ab05ce01d430b85bb202a04fc128851b01f203ac0698efe827f17a414e90c281d72ef49fb8f9b04723be203ac02125020e54034808322fe01241fd858d0b8201d41bf820b046a17bc47e8197027d01ae01082570a9e00d4041852f07f6163430c939104264b5c1bf864b201e02f4035828f032e06348ce406b8042020c024854f07f64e441bf82130a5e163430c92d70c9602f42f7917f08360364035818f01d6468a035c3fb0b1a186496b8049004e01ac0cc946b04c21c4c90f4257806a020c010804907f616342e191410b7e0dfc30b809b224e40040d081731fa64342129c0c704710946063819684730074a1b41bf8e4a2e120d5c0870355026e04d819a837b010c997402d803600b40ce407587f601d4a184177944e05dc5c3873716a105de39a8731169d04b63938b5281fb0c6418f8b3881e306fc67940db829a3982069ca21180e2e1c3948b4e81a30fec9408a92817301ac897409380d20944575407586da0da42fb4035815e0fec2c6861925ae084c010852f005200d409680870176)) (q (ReplayFast.packedGroup 6 0xbe0668213015200840178ef706fa0424021860503662ee401f8003172e4fbc68d84230a6249848b281a6808734dc6f98043255a000c3c78f390f66059c09781331b263e141a68ea88213343c5288f1c805f008405480cd005e457c2988f6b0c0a2a1a078c6f3005a1a04078402f98a600ba078c6f327124a6422b40cd81521c8c010851b019a03c47a2886b183a378c7f38ef70d9602942678d812556214a078c86b1fce3bdc1be80a5021218140788b4d0612098c2538b211a96089c6d841099be6492c6c940f19bda492c0528d86819b02a47a780cd0e46146c05480211ed618140788ef706fa082c0848d2d176e1b2c5c190270c0a2a24382837d169a1c8c0019403061220cc41d826904c6127c84587b515b22c844818e79237a05a42ed81a905560b0c17282e30846037c5bf92d108b62de2084d2b100862c0c0fb8e7e81e302a4391851b019a00847b5860502362a22066c02101523d3c7b58605019a06cc6968cbd094e00fc20393ef106614c48458840819b294468740a9823a496c05440ab8de612bc14d8681030102a60de80a9023a02ac39181090e0605340668eef07320f9c39180210a4e2bec5ac860701e1060639182ad05721a0c1cd8140819b48849ed8723090214cc37980210a4e04840668140829b02ac08e80a9037a042438187230042149c0a6839907ce066c5ac414da71215ec1588703074201ec1478dc103da36b2084c72300423b446438c8b1a520e0c0848de9029a008429381211dde0e641018afa829b008476881091bd2322c64383830e460484777839904062bcc51b8af509be1c9c57c41218de64f6c09193890b8a08b4338917882132fec85c40a9823a02ac3918021037a09ec777837d02120a9c38180a50042149c054812120ba3f6c50f938f14dd02a677780210152056416482be8213047405581bd04a20b2c010827b1dde09fc69287230042149c381827b1dde0df43c28181059a0534a228afb14964a4c26f810915d22c5418b8aee859b511455741818a4e06045a98a8f1572042419b8b45062a2cda165c27b00423bbc13f870306fa1c8c29382cb059a32e4256813709f60b2442f93170f4e29bc57d8c1709be0c645af42cd8e461c0c13d8eef06fa0e84010807b1bca149c09b828f059215ec98b85c109be29ba165c0210a4e3bbc0c08b53262e2ae409b843b19710946055811d037a09ec69282511ddd0b262938aaf143a137c2e08abd18220c6455842bf815205641578be1156509461288d82855f02a40ac8ab884ff0df469492ad0f1e1ecc0b3812f026e420c6f4427b9fce09ec38182af04fd0ac65d8802e855f084c8af93890b22163c13d8063055e15ec1d08d251bca01ec14742afa7b64f1c075902926223182147c4ad026e28c213fc27b22be14c46928d83027a010c780808b076e1e242118f9127b6025c1138dac84f70084645802e837b02ac785411d81561c8c010851b051e3bbc1be81bd05320e644c8827b0d964af45a8885310b6406440f87b516a62f1438186630df20dfc08e8d8507fa3cbc95784f3237909ee7a586071d9106f613f80ab051e3bbc1be87230a3600840de8527055e3d2c3818b53014a35fc09e827b15710abe39180210a4e0e84777837d09424af442982af0e06082c4f18b530fe217341318b22855f0084153c2a1014a36120dec27f01560a3c7778f47037a0e843658291a92a3a5a0dec0211e9634a425086cb037909fe055828f1dde0df4391851b00423c3c1488703041609fc15080a51ae50a8609e843127810a3e7f380ab0e46146c147802105220a8438182a704160e0c7648cf3053a39a2153c7230a360a8438186071d9233cc25080211c16217c27a84fb089e04bc09b8dc102360d0454242a180423d2c76884a11fce34a40de92ad0d7e1e3c3d990b9211e37a409792991f790a463918eb91e1e181c1c1870304150a3e391851b0156008414781770e063d2c78782911fce34a2148c4a10e06010c544903b265e1e3c39487b30236059c09b8de882ef1c8c1058b8506e240649cb8177148e09c2147cfe7051e02ac1488d251d2e3d1c14ed06110490a460108f4b1a521284021903b265e1e3c35f87350f664a640b3812f026e3ef46f4428f81563f9c13fc0211e0e1c8c28d8e7d1a1601ec2508f0f0e061c8c2c4803b20764cbc3c487350fe227945f089928303149c58440ab8302496c0554273a50231b2055c0ab03021844123872304bf146c12bcfe7053109560908a6c841341ac38c86b506a5060684080ab80a61c8c010925304be09fc1398181015609543818209270204ac14d8a1317f2108c517425580423b7a104c39907ce149c5ac40ab804233ec05580030816060c6784181851e0294929825f04fe09cc14782550412018c12b872300421c0c2938b0f0e060df45ac840b106620e41348263102a20ac56f8b2526761cec39e8a69035219640c0932084af095c67f428f84be496c053427384fe097c92980530e4600841398703052233bc61880ad051e0a6c1cc83e716b21c8497e8ab5281e04dc6de429ba71204ac92c8a1285230084929825f04e609fc1488063014a095c68442918042494c12f827304fe496c3818723194e04f41488cfd06fa082c14d8be125fa2ad214dcabb04f62d62148d38919ba15ec113879d232109fe12f925304fd08260108a6904aa) (ReplayFast.packedGroup 6 0x104766836701d90176250934100ba214c2be8cb280bb04f4250934110a6216c7c8882919661ed48cc805d012e13ec2c0816700be4a6c1ab90c081a3000c76240b59d9a0106020887d1e3e21f40688041016a049c096938100723a1c663933e825b010443e849501a212c405640b5824e21f4020860f081620cc3c580b4824f010443e8f0a824300fc9b4411d800635e2068c04101a221f478f40eba39a0992068c04110fa3c4c43e80d100820284307840b1066128474081ef129e47ea068c0411e163d1c02c80a11b06128409e8e97221e085c3cb80968083010406880eb00063cf2020c0af00964764057804b0106034405080eb07b23f349fc867108463d8c7b98041038e3652068c0af01d6475c06890eb0a624cfc0018e8c81a3028407580af23ae000c06882cf0a62045699f8e8c81a3183c20588332116000c4eb89d5160607bc74580d1100504262d9852104e903460688b0281f3000c68e40f1810a0f6402883bf077a154c02040eb81d63d52020d28105020102075d1d701d501061fe806926222bac5de846d08e61494020822281d702bc0508f2b01d63cac02d8c7b18ee3d6402590eb087a146429880f10c8e152c86b817081e34cac6f28001040200f46418127095503ae7a38e970102160ca118c511ddd03462d0926a819b0b6414f40ab80764cba050ced91ed23d3c0508f1900b2363c7ca8ea481533f349fc8aeb0a4a4452050cf4f0006475c79b4075823202ec788404186fe11b43b186b301f20d4a01cc51928bd00b637e855f0aa60f0a00ec021003a066c016870302ed00763918021003a406401c80a5003600bc0208703055e211c77782a11b0501060108d8505423f9c7774039803a006c01c86f31dde1bb40108723203200bc1098d2518f60df4068804127fa294a020c551087245da01cc02d0e060084391801d20321afc00d8f4713ca0a42016c01b03b1007601780210b8a15343918527003a04842a2802c803b17142a687230a4e007407885450331007639185270b8a03c45c5854d0e6215145c4401b808200bc391801b0072063490d401b80421c8c0209019003a006c01781770e0600e414c804b0de6023c581833b0211010600e801b005e1c8c010804100ea146c14a80ae80eb1c8c1cc8120808300740178723004200e4025911d0a4e171428d8075015600b201cc01b015d007600d80210335006e00e87230042006c01c870302ee146c020901909be2a72020c7230042149c3918021029a05045c88263164a170408e8591217a2d1c18c884c8073006c00e802f0e46008401c90190152146c26a84df094a3fb490d80a1019a4e7c7a18115036a010468340cd8042045406640a1a04a09340a380a70772028413840a9815203ac0c8826916062b6421e914d273e2c1459a40eb898e0ebc39188911fde093459a82c3169a10f45ba8661085621143bd837d051102a635f80530e4602a40c88269160606fc56c939f01d502a60b190270d7e1a044488663049a192c59a8b4d0d622d0c18783211de900e6010802f0036007439180a90a361c8c0548039094a047492d8114823b1c8c0964039887a051c23b848b0a9a4fe41de8f9b003200e4154800322964ac41ea8d1e81531c8c0bb81210e0200b4172811c80370074017872300421814a26837d0036060480c817d01a2294c92d80a91a7505f63028723289a0df406881bf14a600040f88eac81a31c8c0688891204a09340008adb165e05f4579401b8c0a008464f80530e46146c21e80031e7e29ec1ec91d907a2151c2a6801b070a0ff415083ec83031c8c0c08be1047d0606302872301e206047b2818503322e2c3988b8883331c9c3958b86830b29042a2854d1fe10606078872309421b2c26789dd1716277c429872b0fe22e1c2bd85450a9a16f20bbc723048505360cc848b16e1051e240848b077504863918120825b2c2c0e9821c8083000c20588330f16023402091d71c89048611f8074822b051c7168d0681e304b46078b50815307dc756401d805e1c8c01080a9003a1c0c0bb851b087a04a4509401d815200bc39180210a4e014c00181210de64e248af80f125324fd42a6843d14264f6c095801d02820e1c1c68263014e09cc8bc8a3d0462045200ec68108ee122c8bc8421003a0ef2090c0a9005e1c8c01085270a362c0c3918109071a098c1348b2115b204740168339065e2cd491e8b4302fa0774708411d8a8a3fbc2a685c482132e143918b4d00ea064439480d1204a224456c80eb966a05f41908e56819b1c8c0d5821c81530c3401780210c0a02a49c483f5082902a60178c510e46146c01780210a4e181469d8723193e061405486bf0e4e1cc409685c5171202ae2a6854481533d9400084a100824cba017c723004202a401780cd02123d4c76586070706097c055839904aa00847a98de31dee3a5410c82f301d5042639180cd005e042408e860501560f9c1cc812714d904760178723019a042405583e7073202a477b80211db6184475481eb15e90426066802f01521c8c010851b02121814391825682131c8c76d861104ad03ae59d938b16350336057802f819a496c017404383ee1e62017c0a91e9e02a401080cd005e010c77b837d1ed6500c41d87b50f0a059a021c2130de64e248af93db00864fd42c8858f01d61a149e383cf000631a2021c2130241)))) (q (q (q (ReplayFast.packedGroup 6 0x1146ca804501a2031c00b805d074201d46b08c251b1d01d602e811d00ea00841d78d6128ce160c0c28d6f00f2353203ac05d007e0ebc01092fb20a9011606880c7002e017402280550042011c0678f8d080e39746f8883300ea20d2067c0cf1f1a0602022c05d01a2005c01f804502f20b447c6840717da2fac10f8db281a3031c00b805d1b12015408f80211ec6033c01f804501a204945eb938481a301547508ef1025a37ba067c03f24ae04bc3ca8fd101e61e5c86f8264818f034400b805d0426031c0b18d97019e00fc4358407106620c440a83b50a6205ac0dd40cf81f6033c01f83a1048218049a58b97106620d4211908b0f0630341688d4b268235120ddcd4b20c2350a07dc407106620c441a88150f06033c1d08241200e15f46ab8d410bf2002407d40cf9b22033c6b1416382c6365a0b5c3a1080e06b4419416382c621ac01f83a1080e20cc40a83b50a6206b46a64163875e058c29892fb27c23654023800301060e841208d7917b6353492b80bb029605448944163807e4fbc3008d94818f034400b805d018e058c02a8f8d080e39746f98833089a20d20b1c055080e39744188f91228e3e344358db081f7011c9de40c7802e0344063886b1f1a37da063c05d002e034407d8049007e000c0418bd707660ed42118531230221ac7c68407264a20c441a80f31f221e0c868914722ce031c6d585ef1da647aa07dc05d002e034400080fb10d63e346d94145825e4912068cd8901a2015408fce5d1ec1034602e8017042603447b1811f1b1104860e78aa8823f000c7998f6501060fe40d8811f024217f48dc8c9104b64d640b5412180922a1c09085310386067455490b502ea47aa08fc0011eca03ec75040d1837636247b28a8701a238da07dc0550e91034602a81790c024d2c9448121023e1ddc418822b0452089c1698f9118461f040e64017a4a6017400b821301a2008407d8d2f1a720e8469a84a1080e215441940fb804234e40018d1d1a5e100c11d928128663e14a31856f058a11840a7803f197e03ec25392b708460cc469e93e510f64b22068c05d01a2005c0108d2f1a7213b4001805d195a0b1c2e3803f177e2eec67386f1080e087c117816281a334bc01f8cad177e2eec69a8407028a123a00bd253002e01746978d3b0006347410580d1080d082e1d08461080e20cc6738589054603a465f40df847a346a068c83114ce34d200bd42f1a76005ca1780f8802f50bc65681d900ba034469780170c0a0ddc7c692450a2e32fc0978ef2802f015401f83a108124fbc5cb8121023e20cc4188427084a0b4c7c88fd1012a037c114805500fa2efca1e824b002d034602e80d1016e078469d40d180ba078469d805d03c24d2c4188f9101a107761fe8069010611ac23081c7041a0f5c359856d0b2d06fe0df9304825b04cc8cd812791ea1e5a02ec1dd00ba082c093925b0259049e14a81268417077402e91d724b63c4a101c51304b6468c83741dda4a6017468881dd01f107b67c78fc521a907768778d2e83b332b41b38d3483a70ff404284b303620d4c2c7851308c240a431482b2838f144c9ba41bf9f321fda0dec0b71ec906de0e5827c803717f469a801b1a7906ce225876c81a3339c69d91471959017602e81b301a101e625381f900f106d61fe814f097e3e14288821526a9066602393ff0332081a0d9c1b300ba3af20d9c05d07b2208c05741ab8b2244ec20b4199836e0d8a0c6c2450755029e511819680bb01740c680a6832f15340cb418da3ae0632011c3d9004506360c680630331069e2168000833302949298d1c831b06340018d7900063474001886b1f1a37720c6c18d2075065e8bc80c2831b000c3c48f911af2451c74640a780ba475c05392530006029468e40a7814e0172011c3f91446008a07fceff00363bda053c0ff014d05966fb8f6b26ee3dd20b1ccbf1a7a058c69a407980f2436a07fc0ff031a3e3400191d702c9063607f86f10006475c6bc40e387b24fe47e680832222038c6024181804237d20b2cd7d004235ea07fcdbf0006475c6ee40ed894e162404087f703e21dd41ef87f280bb03fc05280ff00ba21ac0768d7500aa375c8ed84a70266285c8d28797054a059c18181650c0a004c84580f70546494426782b70b0e1964189880e81db4d2c419908b030203b4378904f10623e446d486010dfe451c6b54181830206346ad86f11b5106369a588330f96171c58f944683034d2c4188f911066422c2be812503021bc48a38da88303351c6a884a7210a0a4c9a284ce82e307d413b4107894232ca02ec1711e4203fc0528d7500ba0154268405d8de2375c02e80031e0a315462c846104f208bc791407985e6041a02ec17101fe0294001805d1e420604782800117a601e47404185809212fc04180bb023241048e48d590bde052c18286310c7e190c2aa93e080f3160c77181f900f2058c791405d80ba05c60b88f2080bb02940c081851e3235d402a90771cb619fc3058c5500ba3b8a0c2cbd3000106066eb86f11ae905f60fc82e082e3008478f416388c209e20a6c4bf17a9051e42c8789270d04b60018f02824f000c79940f18c4e008431240ed9ad64b1c6a340b580063cfa054c6091e7d02861f88197214d025e3048f2080bf000c7824041815a02bc02f80411dc202d40018ec507b203c4054405f8142) (ReplayFast.packedGroup 6 0x11fc246847515aa282456b80f5081e11648d5842e80130024251801680731f84a0540318ac20b7a004c0311fce01ac0188009002e00e400180211dda3a440f580710006008420488390fc24d0c0e48a9f1c8901c60108003015101ae0188009002e00e43048a870a6200fc5cb84230bae166454f806a8063002400b92530072000c01f80210742347c304930b172e20e441884230fc200c467f86f327b632dc66f8589193a474c68d40398012005c01c8fe700e2008405a4071800618249858a87106620e429887e100ee01d4435807080ef3b9ca398e8a80eb0e840d640719b9a51cc6d5406ba61620e444487e1106600fc3048b97150e000c12383a103d201e473984911c0900e60049253002e000c01083a11a3e34649858283106620e44188ca90fc200c467f80df26b632dca4782a2806300840018d1f0c1251cc66f40098062496c0044031a4a601d402280170c122a1c2988009007e2e5c21180310bae4202018c00924b601a41fe8017261620e444488330c1200fc5cb8423150e14c40049253048e00841d08031007202040f58589280e1fd42b0849f07ae48fc230862501fd00e694080530042074c672818319da1b9c5ca923e8063005c3048a87261620e44448833007e2e5c9298599074201e46734009808a00247f38056801300c40048017004200e40f58efc80730084756403180d6005c3048a870a6201c48c0800900624c2c41c8889106201a41fe8085074221ac1ad817502e600e46e78e750b12501c64e856128c63bda01cc609007e2e5c543930b106201a401081eb23d600e2038c017001200c4304807103fa07ac70440719c4e01bc73a406b8062005c004925302be3402018c05700d6460400b8609150e14c40248009261620c401f8b97084620cc034808500420e84435835b02ea05cc8f5807102ea01a40b9802123d600c477c930b10761ed441986092502021412383a103d60de485281ad02d204bc6d880f31f0a0c8405c8363075203f42ac80dc80d7005c004930b1062015c3048a870a6220cc1d0886b00d601fc038cef720c206b46d3406b874207f40f581ad1b3900260048045973a005a004c009008a494c7f38074808b002402280211ec9011600b804500120084206883910761f843da806b1df901160049253002e00842fe86111a7600845348531008a101c41988311076422c3da8efd00d2091c01090a5025e3e140a182151d523fe40cc8df2808b3ab4203883110761ed477e84ed214a04bc7c282151ff20592004c0170c124c2c419883907421664543803f172e222403c80091fce494c67340098742166400b8609150e00fc5cb930b106620e444480790a62494c03880451cea01fc77b80091c02460408c816b1b4d002698588350f0618241d081c9190641ec03b8fa3001205842ec880280f31f2c6d1807880ff4c2c41c88890c1201a41fe846107ae1584a038e76808b1f2c32e83a11a02336c2128da3008901c600b930b10761ed441c87e100e101e632e80810b12011420887f480e31824035c379287101163e5808104324fcc0224039874236bc61080391d3d015e8408016808b01142c287f50bc2177c352851d2291011633d867d0bc50036179813309ba1e5c8cd800d001604040f2402b897e0ffc1af401b8c42010200bc01b24b6005c02e802b10f900e632e882900fe3274735851f00d500ae00b8ed50036005c02e80391fce3ad44358021080e20cc418804500563712022c7a700420e841518e6d0b120bcc60b8eda8073006c00b805d015a00e49dc8dc680733f9c75a8083080206c40108213007201146218e2104b64d640b5404580423f9c75a84a70072000c1d08213008a399ca488406808b096c041840103623f9c75a8047250201a423083d70ab200dc05892131bfe46049ac835a80733b7c0768e6c80570fbc6e4401b802e494c67b4017808a0294022801700ba084c015801b080e20cc3c592ad01f1006e92980390042015c00d8d3a80d701ac27b401b880e006c69a81831a79015e94081ff231100e60108085096610041a9803917fa144c11281a520e645e201cc0f900424a040e9402b80ba000c02b805d002e011401c802b192634e2015c21303c200fc1d0807114d2101c71b88331062205467383b30b06108c64e802b197d01c60f08d3480730174001803900af3cf400181e11a3900e69298d39008a02dc02e81e1042600e49408401002e518c69d823b21da50cc2b580c68073000c022805d00723cf40018091007e0e840f080b7199a2ea45d3805719bd00e600b804508020174109928100d201e409480710072033c7b840398b8e144c0e3826b0072167404d4071802e084c02e804500f204a40349281080202440f080b700e2033e11d942528c615bc162828d2346035a038c03f074233ac5e48cd7178e015e0fa816d1f76015ca27881b102603d407b8071038a1dd4243407980d24a047d2840100f23bec69c8ae325e61e443c4877501a2033c7c78eb11bf63fe4880804281a33aac00080e51be901e603492810802078405b8079019f08eca1294630ad615bc063c2c5038e118438a820280f333ac683847119ad011600b925b285e0764a17804480eb008469d4045808a32b202bc53d1f7607d43e4910d103622b40d480570eea06da022c003002e0b1c0a2826a802f005c05280c70042)) (q (ReplayFast.packedGroup 6 0x8e2c480550aae21ac1d081d301f100360d185570426008c025808f005621ac0928181019616240bc80ad001a017a065c06f019603420bcc589044e47bc3cb87cb034d05be1fc818682d747a425092b8827315fc2c09108825b17fc8744127886a40fa08fc02b0331042e0f9807481c706040a2820f02d500ce019818081270694031815e80af05e40318056810b021409c403d839200f43c187bb0312320a040c13d10c64f02030c043028900ae0ea809300420204015800900c2475c0c0810b0415018662880928057024c0308009108e00aa040c0210126084c030812d02de047c08e81830172314407181330302014c9008127010105be0108061012640f428984b302ea05bc02a816b212204a40f4412d822a024c266800880c30754049820d0012475c6df809318a206040108115042201ac0a180c700c204b2108c18100420844105c15f0416035a108d34110a63e449e0420da4b60022101c07d20e20802049c1d5012507fe0108164812704040108092839f0f9c0ff4093840600240b2903d012604547f3810b839e0602049d2570296054409780bb0232011c109820d00ba1184085802b01764ad404982c0841b015410d92008417032c0a24207819e05f40184203804200247f3925b013a4f043cb816504060452096c12d00ed080e250908b07424d043ef42018742440a0ffc1810df60e640fd8af883fb3044173835283f71b24367810883eb160c0fd8f88810f021c25c835283e3093c50c41ef87c60d4a0dcc4b9010e0d4c92c81b883d304b40c041e79f7e520a016c37f0059032e17980ca83cb16542c9844307850776901907c83b346847e841d385461e5c8cd41bb837600020e7c07502fa03e2016c05100590076276801c839b100416241c7841e02320ddcda300e906de15d857325a500360f8800c82773ebc1a44003800604ea0d7c003035d06d60018a7c8363000c3b741ad80060bc20d4c003191106960018f5a8333000c7ab4185800631e20c1c00318e506060018eee82f3000c69441758006349a0b7c003197105ae0018ce082d3000c645416580063d520b1c0031c99057e0018f2c828b000c74c414380063d42095c0031eb9047e0018d20823b000c7a4411580063d1a084c0031e9904060018f0a81ff000c7a940fd80063d2a07dc0031ebd03e60018de481db000c60f40e58006375206fc0031b59035e0018de681a3000c6f440cf80063682063c0031bc502e60018de0816b000c6f540ad8006376a054c0031d9902760018f4e8137000c7ac4097800631d2049c00318f502060018e9280ff000c7444079800639f203bc0031d2901d60018e9680e7000c74e407180063a6a037c0031e5d01ae0018f2880bf000c71d405d80063caa02bc0031a2d014e0018f268093000c630404580063cc2020c0031c9100e60018e508063000c70340178006391a00ac0031c9d00260018d24800f360c001c0570012000c00a8f05002a002402e8003002e43ac2988115000d005e00a80031e660054001801700be3ba200bd467002a002402e8003000e183c7258001007a450c29887bf1d190056022800923ae005c7898069002a020c02e80311dc600e472580491d0217ac78c82f52552375a01cc00900ba001c30780391d1d00c600491d7002e3c4c62b928100d200541fd808300ba001c3078247270204ac0eb8e4b000208042f58f19081620e441887e104b2097410a83831e4614649f386eb2142249c2b584191bad005e8eb80070012017400b8be31dc5005e00491d700ba001c30782470b32005c74081ef024a0a4c5228a3f01e228e43ab8344802f001c004805d0002392c30791d71d02084410a8f85025e160c040824703ae01a402380171bae053c1038f1923aa200c06e8926802f002402e80070c1e415a00ac0170012000c7828017002a01049c08031000e002402e90eb0a62000c774820500e5010600a803121d614c4004805d000e00041008072802b005c00a800900ba000c0038f3317c6519c77440158062002402e8017002900c605a80178012017412380ad002e001c2cc800900ba091c31091d703ba010403580311e31005e02291d7002e01ac004800700ba183c0bc840b106620e482787cb1112001c004805d0c1e000c0298e8080d700247904017800e1664004805d048e475c03486210006183c0eb8e4b073a24bc4968add14ee2b6406e85611e4215f4120840b100620e4035888908c2482c0da80170a76367a035c00900ba001c3078f1d1c6a01bc73f40539f3e30ac32b8449280e05bc029405f800e002402e860f251620cc845904f0211014e1a385688063183c0c1928a800f000c0038f3d0006001c0108f3f000e00c400481a300bd00c6004805d000e00560008609000601bc7464007a3ae011400380091e3d001e00480211e42014c038800700ea002402e807700d20ff494080830062102c41c8889280e158404e83d701ba024c22f80151e260e142a786ed00d5005603483fd10722224a03856107ae113c2288219106220a43f088330f96422c2c4808128e63c64961913724d6060c38484f7002a196471581e6806301d4004805d00ee0ff4018946280ef008404b400780123c7c00480211e4201d4004805d000e344203ac0091d0101c60048f1f001201740108001012e3c840378e8080d72e5427140178012) (ReplayFast.packedGroup 6 0x1401c804100be003403989b8801b00147f682370802005c006871a80e7001402f8233046e053c01f84bf0802005c109851111e2118c23a82c1071a031a02fc005097e053c20080171f0a055c0728025022e044401a91e7066a28544dc84770a21010608580008073022400b851b0072187c048803100de05dc2508703034a1b1c0554039800a3fb400b851b00e6022403d8079035a0404031804100ee16240f9803900be40ec38183fd0f1208244f285f880ef475c03f4041808207cc03b4073813a022400b84a1021e146c039800525020ff4109807902020f64062845f014e06ac90780ce80e7005c30f809100de05dc381819880df38740b2406b88aa01ca022c1810df600ec061808d0f221e3c2878fbf00d607ec0228b1500e201cc381807680d704ac08e92bd028501160fd8fe2801700ec03d80450746016c086806b00de002c03b831b008101be039831b007101ae0a281630b1205b43b981e280171c0c03d85ff00162aec5be888509e20352022c06f008a01ac03f815f00be002c4459446821b06940388015035a0c6a072c005002e039407d4091800a005c04880fa820700140a78181029a0df40fb86cb28c900fe01f800481d700ec35c81a102550396031804481c7039408e4091816e04aa018c0050062050a00bc03d002e146404881b3020102460488008812f078404940918122025a028c05100090366080809783c20592048c01704260702028c0eb02c9005e00280170802053c28b88c6802f00f40048017020201440b280798742008408a903b0f1202740cc8c2700e901b600281492839014600b804b807a002401bc1e10201005e002803d02061f4401b804b000a014401e8037002e038c08187d10476011c10980c500da3e14227846502fe0e2c097869700120454901803b011a1e24414809d09421ef427c86bf28950146002801701c6040c11d80470426014403480c500da036c232838b28d609c2028c005020600dc3e8803d00970454004809d00ba01e403a403783fe040a00bc00501c6040c3e88021007a0f6401b81650012480c00285c700f6014483e87890f1e207c7df804b0082005c02f93b500b60f2c2bd82da8097207c01d807b038a045404b8185013a0174025926b276a016c1e592af0d9a103c09c4051a40641f43c687831f42017201bc00501c6040c1ec80910476100c0238213006e01441c881d104e10146002918d147900de0028fed00a208ec20182130552019c0908173147a00dc2a9810d2151024600282b51132024406c4103800a00f408c877f0205046600280e3008e084c08783fd07b2031422f81ab032e16fa087c199020f0014031805c80a7001407e806300a5040e076800481c7001401e861b0c3a038c9db80ed81d6024a071c61d0c3600f4071800501d702dc0cc40e382ea038c08e40e5837a0012071c0050286024c81d80c50aca1e24227812f27b1011e002804700c60b5c0b4409381260012070c6cb0d8e3bea068c6cb02d649aa067c03b1535031e5538af102c2282a061c18103ee038a026d15d04a60132056c4ef2261028625081a0812b045c01293fa8123164c2ba4083829e26e445d814c810315d42f9407da502151c7e381b70ae618f47c282b50186056a03cc4a1074600ec0a3403f808e018c0b44023807e008c03a403f800a0294054402390d603e403c82f30006040401f837903d600840cc8589043250647fc80230bfa204c35f82d4807b02940024003800a029405491430a62068c01080790006000401e87cd0376066203ccfe70301015680f90ce809744cc89b4049857a18ea023d2810091004e00983dd0205010e09891c10085001e0cd802102ca18340544005800a001a019c0d100c602b2018c0b701fd00ae1028033243500a61c7861b190a1da434980a0800b0754004925b000900461f8858f0b2216dc85d4005800a0452007d1e7253d003625e86b306a5002e2be812c800b155c023800515320602002c00f008e142c08f80050afa1b3c0058055001a037c11381f902e202541038797209e1f2c51985b123ee0984878400d801e001402380bb00aa047c2be81070d9e003403b817123020102006c30d0426020c08f802b01221f5425f812f02a2052c08791f51fa20c1445d879b0c7218fc55187b3031a46f452a82270bb601cc54b813f01c10016002800d028604f49e081d90f2e03cc84580eb001a050c9e087970f4e015406b918b0051003e0028119001e004406b813305e60154181401182fa046407c400f8232037c002811f028a002e005800f002100a608f814501be0046025800a800b142c10980910b323f9c0c0886b00aa00c407680df001a129c09991db234a056403b82a5060646f43cb80b10022001483b8df921161ee40b3844f0c3a0c44189830f00522ab4269818b0dc6108c298927a8063015408f8227027601542cc811f044e162404a87970f4e462c067800d006100a62cc811f0052037c067800d0b1200c60d180c704060392014c4a700aa166408f807d012204cc8ed82a506061e7c8de82f31bf200c430e800d0346056403b8079155602042e582008017129c2be81d30052002c3d693e8820f4d040838852819707ac0a2408f8b120512025c0132349008e84a81e2801b059403a811f044e155c0068055012a1e5c3d3886b1fce008c07281b10f55))) (q (q (ReplayFast.packedGroup 6 0x4404e4015a0760022008c1010b8e00fc1098001020e002c3c887891112005406f8fed000a00241d083fd042601ec0058589053a1fc405c849f06a6163c2c89029247e02d401787030bfa004411a85dc802b002401d80ad0b1201d2000c0090002040400a81e102ca00140348009080200ec00580170a62022c3c887890f1e1dd47c78fbf01f201d4021818122be171408a86bf2589005e004803b003e0ed200ac00500120404006803b0112002c012801d012e1e343c1881700ba018c7d093cb076645ec0e180f301ee03d4211815d0a62197402984a7084a013403881a9004a00743c48f8f0f221dd40048089012e076c1238015035a07140bd853705ee077c09a81048003006400280090202003401d800b03b6005c8bd808b279a1e443c484230cba1dd47c780f9030a066400080630a6e01742b2812f02a6055403a81bf0b1207cc0c0911728de4f241a8822105f204542128323259618bc0e580b30ff1005e0048101003e0a1c00b85310526313a00fc81d0f2600769568008802f001420085310012002c0c0803b01161e443c487751f1e01d407c826d002d0066006800f801e002200bc005001200ec85a8042801b00147f680170a2610042599073001a17f410980210012059400c86bf215a00da00cc0090042059401d81f500e9005e006861b004200e2006c005003a00642c9859507e2011c10980210802002401d800b02ca01d407c93870f1e3efc01381150a260034814850d0136005c097801e804f001400580f900420594109823b02fa520c0c080290135007601081650032165402382130b260074221802704b62bb2013c0270032165402382130b26007422187110042002400591d103ba474c01a878e804f00642ca80470426164c00e844321f50076010804b02c90066002800921ce00f401380190a623fdc9db801c804f001411d80270066065200cc0050476011c109818f007a0734010800900760224005804103a225a40ce81810186006404681950f221e2409787751f1e011403080d6808b002400580f9033e01d2020c00b01f2001411d899b004205947f680090096480c83e8bb50f1e3efc04d9483022900f600284010476063c0238213055200cc51e4039801200ec005808b0f1e059401ac09b01f2079c08a4033800a3fb420083530a06001411d85f68063164c0404009800a02940044015800a22bc00a4025800a002c019401f83020df436481f9212e07b440240178a2612cc09484e4801b3fb422e400b807a00240058021001a0362005c005007a084c01f80170016039404883fd0371002e012812f0076002c0c094272379005e00b8025000a002c0c0814f025e007c01880d1022900c6002814f001a040401e80790061005e002800d004a04041d0814f0076002c0c08017021203ec0358f6c804b005c04d80052106002c01e802501d2113c230805320761e443c48809103e040c957807e804b0014005803d001a005c0128f850aca4e5c017806f00890096002800b0076060402980a111c5007e07e807101fe1b2c0fb87bc801b002c07791d7000a084c00b800b007a007c010803f004a0604029809b001a238c36584a1015500967f680050802053c25f8127029a0d4c8f38083152a06aa00fc0170136005c005803d003e1bec004800b0302005c01e837d03f600ec10781c70f221e3c40487b3064a059c177812f029a146c583401f8016060401e801702ea04ac08e803b01d6022c0a284a10f22050c404810280170014052800b0011003602b800480170014005823b0426003400c806700ca026408d80bb1f7a43fc97182ff256a0b02006c00506024d6c006800b0476008400b821301b61c7406c80050236100c05e804f088a14ac5f4801f0bf617cc024829703260792006c11b000a002c03480db2502008410980bb01b20f6412490648017003c002800b007e003409182130de64f6c116843f22f2027c043400b801a002c1f4800f27b646d421e8531003b45ec080400f81120142005c005001a048c7ed80250146098c1338017001e12e4a048ff30112002c00e8141013500767f68005003a048c7ed803f0182084c1d886f30dc214a406e80ec80170014044800d003a048c7ed80250146099c10a8bab0162005c00784b928123fcc177889108ee1204245823927b64c4400592030125007600284b928120bfc0918fdb004a00fc10980bf014608cc160826304ce005c0078ff3244202440c882eb03e1003e00280170802053c289800f210d00360028213001a0074200814f097e00fc01a81d11756009400c8065022e0bfc0424035800a12fc0a78017006a479c0368117004a08e40ab93fb051608cc321836a806b001401c803f097e053c2008017042626e40b78511008223c4072847700be00d471f814104ce28f202fc005029e010403980250472055c195805e80e7001425f814f002e4a7c08b80250472055c949805f84ce050201cc005007e12fc0a78401002e084c01c851108c60104a358113066a0cf411c81168083001411b838705fe0dba01cc005097e053c8f380951fbd0076006801d0d7e045481d878f1f7e0104269401d813a00140398039002e022428d805f0212038c00e856504de034c5cd405f80be0032039c005001a238c029805f81ce01062118be88073005c0068be11fe64064a15400d822a) (ReplayFast.packedGroup 4 0xc000801b003200c41d18181022a059407c86030331000600b8fe70066005c00181810002008406540018066005c00a8dbf005a06041bc9143000600c4000800b004e3f5c5608ac915860c5c0668abe800300cc00b8015006206041bc80030052000401a8af8800300cc0188017078a00540c0844524360de4001805b0002094c77c8011003e0ad400480050ec21d7485982850192125c22783c91042201c1948035822a1b3c0b2403180620832019c101003a008c00b40318112005a000c00100a900ae000802a8037000400d402f8002073a016cfed03f900a67f6802c800f00040034027800206ba012c00107cd008600081b4803f0004a0240059cc2001200ec0050002016200cd3b90009005e00080ae802b100c0024013800203c2008c0010725003e0008398801b0004054400b8002075a004c35d06c200c44984001801603e4004802100020662004c165001e002401d808b0f123e3c0068137002612b4004803b028e01d2006c00d0139000600280090112002c2e380b7020e000400a801101ad00560028fed07b22bac00580c508be4edc1fe803f042606ac8b5807d14f607bc5ca4011800a00240838001276e022405b803b002a050a000c0050012022405b82130076002c00080110286035c00ac08f015900461098001002a)) (q (ReplayFast.packedGroup 1 0x8c00e810123ae017400680171fce00040198017000600c4012800f000a00ac01740058df6004c08e812b01c2001c5ab4001802e3f9c00b87230066) (ReplayFast.packedGroup 0 0x2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29121 : (runProg 6 (evenMask 217) (s29121,get4 s29121 0) p29121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h36 h38 h39 h48 h52 h68 h72 h74 h80 h85 h86 h102 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨(R u101 Z1999 101),(R Z6369 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2862,(R Z7490 u85 85),Z2862,Z2862⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3816,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5162 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),(R Z6619 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z639 u14 14),(R Z4177 u14 14),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1483,(R (R Z5481 u48 48) u86 86),Z1483,Z1483⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,⟨Z3211,Z7730,Z3211,Z3211⟩⟩,⟨⟨Z896,(R Z4488 u48 48),Z896,Z896⟩,⟨(R u16 Z1625 16),(R Z5847 u48 48),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u37 Z2708 37),(R Z7147 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,(R Z5074 u14 14),Z1161,Z1161⟩,⟨Z2112,(R Z6425 u85 85),Z2112,Z2112⟩,⟨(R (R Z2908 u104 104) u116 116),Z7510,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z336 72),Z3860,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1368 27),(R Z5191 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2278 37),(R (R Z6697 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),(R (R (R Z7619 u52 52) u85 85) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z706,(R Z4276 u36 36),Z706,Z706⟩,⟨Z1518,(R Z5568 u48 48),Z1518,Z1518⟩,⟨(R u57 Z2497 57),(R Z7010 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3263,(R (R Z7764 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R Z934 u86 86),Z4548,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6053,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2762,(R Z7312 u104 104),Z2762,Z2762⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u85 85),(R (R Z5096 u14 14) u86 86),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6485,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2940 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R Z5315 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6929,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3160,Z7654,Z3160,Z3160⟩⟩,⟨⟨Z737,(R Z4328 u86 86),Z737,Z737⟩,⟨(R Z1550 u86 86),(R Z5671 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2562 u52 52),Z7054,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3292,(R (R Z7793 u52 52) u116 116),Z3292,Z3292⟩⟩,⟨⟨Z985,Z4605,Z985,Z985⟩,⟨Z1762,(R (R Z6088 u52 52) u116 116),Z1762,Z1762⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7335 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1233 72),(R Z5132 u14 14),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2201 108),(R Z6572 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2956 57),(R (R Z7563 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4132 u14 14) u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R Z5431 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,(R (R Z6963 u85 85) u104 104),Z2374,Z2374⟩,⟨Z3194,(R (R Z7684 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z783 16),Z4408,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1586 91),(R Z5760 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2594,Z2594⟩,⟨Z3310,(R (R Z7833 u52 52) u116 116),Z3310,Z3310⟩⟩,⟨⟨Z1065,(R Z4668 u48 48),Z1065,Z1065⟩,⟨(R u37 Z1885 37),Z6247,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u39 39),(R Z7371 u104 104),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1112,Z4948,Z1112,Z1112⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R Z6386 u52 52) u116 116),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2869,(R Z7495 u85 85),Z2869,Z2869⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R Z1330 u10 10),(R (R Z5174 u14 14) u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2265 108),(R Z6623 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,(R (R Z7597 u85 85) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z647,(R Z4184 u14 14),Z647,Z647⟩,⟨(R Z1498 u85 85),(R (R Z5493 u48 48) u86 86),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2430,Z6992,Z2430,Z2430⟩,⟨Z3231,(R Z7743 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z906,Z4512,Z906,Z906⟩,⟨Z1636,(R Z5851 u48 48),Z1636,Z1636⟩,⟨(R u37 Z2716 37),(R (R Z7159 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R Z5083 u14 14),Z1167,Z1167⟩,⟨(R Z2138 u44 44),(R (R (R Z6436 u52 52) u85 85) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3866,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u91 Z1380 91),(R (R Z5215 u48 48) u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),Z6892,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3124 57),(R Z7625 u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4288 u48 48),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1526 u14 14),Z5594,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u121 Z2525 121),(R Z7014 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,(R Z7771 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4564 u36 36) u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6067,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,(R Z7322 u85 85),Z2771,Z2771⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,(R (R Z5100 u14 14) u86 86),Z1202,Z1202⟩,⟨Z2160,(R (R Z6520 u52 52) u116 116),Z2160,Z2160⟩,⟨(R u121 Z2944 121),(R Z7541 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z3934 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1397 27),(R Z5325 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,Z6948,Z2335,Z2335⟩,⟨Z3173,(R Z7661 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z761,(R (R Z4344 u48 48) u86 86),Z761,Z761⟩,⟨(R u27 Z1554 27),(R (R Z5710 u36 36) u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R Z7060 u104 104),Z2574,Z2574⟩,⟨Z3297,(R Z7805 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u4 Z1001 4),(R Z4624 u48 48),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6095,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2807,Z7341,Z2807,Z2807⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1244 72),(R Z5137 u14 14),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨(R u121 Z2976 121),(R (R Z7570 u85 85) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4142 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R Z5442 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),(R Z6968 u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3199,(R (R Z7701 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),Z4424,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨(R u91 Z1596 91),(R (R Z5771 u36 36) u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),(R (R Z7114 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3315,(R (R Z7843 u52 52) u116 116),Z3315,Z3315⟩⟩,⟨⟨Z1096,Z4676,Z1096,Z1096⟩,⟨(R u101 Z1896 101),Z6273,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,(R Z7375 u104 104),Z2841,Z2841⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1117,(R Z5038 u48 48),Z1117,Z1117⟩,⟨(R u57 Z2070 57),Z6391,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2879,(R Z7499 u85 85),Z2879,Z2879⟩⟩,⟨⟨Z300,Z3833,Z300,Z300⟩,⟨(R u74 Z1349 74),(R Z5179 u14 14),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2269 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7603 u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z666,(R Z4216 u36 36),Z666,Z666⟩,⟨Z1502,(R Z5506 u86 86),Z1502,Z1502⟩,⟨Z2434,(R (R Z6997 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3245,(R Z7747 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z918,(R Z4526 u48 48),Z918,Z918⟩,⟨Z1650,Z5871,Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z7164,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,(R Z5087 u14 14),Z1173,Z1173⟩,⟨(R (R Z2143 u10 10) u44 44),Z6456,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2931 121),(R Z7523 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨(R u91 Z1384 91),Z5257,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),Z6900,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),(R Z7630 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4300,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1532,Z5606,Z1532,Z1532⟩,⟨Z2541,Z7024,Z2541,Z2541⟩,⟨Z3275,(R Z7775 u104 104),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z967 91),(R Z4576 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6072 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z7327 u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,(R Z5111 u14 14),Z1212,Z1212⟩,⟨Z2181,Z6550,Z2181,Z2181⟩,⟨(R u57 Z2948 57),(R Z7545 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4096 u48 48),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1401 27),(R Z5366 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6953,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3179,(R Z7665 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z766,(R Z4356 u86 86),Z766,Z766⟩,⟨(R u27 Z1564 27),(R Z5736 u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,Z7085,Z2586,Z2586⟩,⟨Z3301,(R Z7809 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z1026,(R Z4652 u48 48),Z1026,Z1026⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨Z2813,(R (R Z7349 u52 52) u116 116),Z2813,Z2813⟩,Z3525⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3786,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1249 u86 86),(R (R Z5148 u14 14) u36 36),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2252 108),(R Z6607 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2980 121),(R Z7578 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R (R Z4150 u14 14) u36 36),Z560,Z560⟩,⟨Z1449,(R (R Z5454 u36 36) u86 86),Z1449,Z1449⟩,⟨Z2395,Z6973,Z2395,Z2395⟩,⟨Z3203,(R (R Z7719 u52 52) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z852,(R Z4444 u48 48),Z852,Z852⟩,⟨Z1606,(R Z5785 u36 36),Z1606,Z1606⟩,⟨(R Z2641 u116 116),Z7126,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3322,(R (R Z7849 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z1100,Z4696,Z1100,Z1100⟩,⟨(R u101 Z1901 101),Z6289,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2853,Z7389,Z2853,Z2853⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1152,(R (R Z5066 u14 14) u48 48),Z1152,Z1152⟩,⟨(R u121 Z2093 121),(R Z6406 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R Z7504 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u72 Z331 72),Z3841,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u74 Z1353 74),(R Z5187 u14 14),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2273 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3100 u116 116),(R (R Z7609 u85 85) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4256 u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1509,Z5529,Z1509,Z1509⟩,⟨(R u108 Z2473 108),Z7003,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3258,(R (R Z7759 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z930 u86 86),Z4536,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1656 u80 80),Z5946,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2753,(R (R Z7169 u52 52) u116 116),Z2753,Z2753⟩,Z3385⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨Z1183,(R (R (R Z5092 u14 14) u36 36) u86 86),Z1183,Z1183⟩,⟨Z2148,Z6471,Z2148,Z2148⟩,⟨(R u121 Z2935 121),Z7528,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3880,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1389 91),(R Z5297 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R Z6924 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),(R Z7644 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4316 u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1539,(R Z5656 u48 48),Z1539,Z1539⟩,⟨Z2558,(R (R Z7031 u52 52) u116 116),Z2558,Z2558⟩,⟨(R Z3285 u48 48),Z7789,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4587 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,Z6084,Z1752,Z1752⟩,⟨Z2784,(R Z7331 u85 85),Z2784,Z2784⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3747,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1224 u8 8),(R Z5127 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2194 u44 44),(R (R Z6555 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),Z7556,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4124 u14 14),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1421 91),(R Z5399 u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,(R Z6959 u85 85),Z2365,Z2365⟩,⟨Z3186,(R (R Z7678 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R Z772 u80 80),Z4380,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1572 27),Z5749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u116 116),(R (R Z7091 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3306,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3306,Z3306⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z4660 u48 48),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u108 Z1846 108),(R (R Z6155 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2821,Z7361,Z2821,Z2821⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3810,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5153 u14 14) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7585 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4160 u14 14),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1467,(R Z5462 u86 86),Z1467,Z1467⟩,⟨(R Z2405 u48 48),Z6979,(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨Z3207,Z7724,Z3207,Z3207⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨(R u16 Z1620 16),(R Z5819 u48 48),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2646,(R (R Z7141 u52 52) u116 116),Z2646,Z2646⟩,Z3331⟩,⟨⟨Z1104,Z4709,Z1104,Z1104⟩,⟨(R u101 Z1995 101),Z6356,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2857,(R (R Z7394 u52 52) u116 116),Z2857,Z2857⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1109,Z4728,Z1109,Z1109⟩,⟨(R u101 Z2000 101),(R Z6371 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2863,(R Z7491 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3817,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5163 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),(R Z6620 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7594 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4178 u14 14),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1494 u85 85),(R (R Z5490 u48 48) u86 86),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2424,(R (R Z6988 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3219,Z7735,Z3219,Z3219⟩⟩,⟨⟨Z898,Z4500,Z898,Z898⟩,⟨(R u16 Z1626 16),(R Z5848 u48 48),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 Z2710 37),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1162,(R Z5076 u14 14),Z1162,Z1162⟩,⟨Z2117,(R Z6427 u85 85),Z2117,Z2117⟩,⟨(R Z2909 u104 104),Z7512,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨(R u27 Z1377 27),(R Z5192 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2281 37),Z6712,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),(R Z7622 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z707,Z4280,Z707,Z707⟩,⟨(R Z1521 u14 14),(R Z5571 u48 48),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u57 Z2499 57),(R Z7011 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,(R (R Z7765 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z935 u86 86),Z4552,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6057,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2764,(R (R Z7316 u52 52) u116 116),Z2764,Z2764⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,(R (R Z5097 u14 14) u86 86),Z1199,Z1199⟩,⟨(R u108 Z2157 108),Z6488,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z7536,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z486 74),Z3885,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1394,(R Z5316 u86 86),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z6930,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3166,Z7655,Z3166,Z3166⟩⟩,⟨⟨Z739,(R (R Z4329 u36 36) u86 86),Z739,Z739⟩,⟨(R Z1551 u86 86),(R Z5689 u48 48),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2563 u52 52),(R Z7055 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3293,Z7794,Z3293,Z3293⟩⟩,⟨⟨Z989,Z4608,Z989,Z989⟩,⟨(R Z1763 u102 102),Z6089,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7337,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3757,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z1235 72),(R Z5134 u14 14),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2203 108),Z6577,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2973 121),Z7565,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4134 u14 14),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1426 91),(R Z5432 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2376 u102 102),(R Z6965 u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3195,(R (R Z7693 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4412,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u91 Z1590 91),(R Z5767 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,(R Z7104 u85 85),Z2606,Z2606⟩,⟨Z3311,(R (R Z7837 u52 52) u116 116),Z3311,Z3311⟩⟩,⟨⟨Z1066,(R Z4669 u48 48),Z1066,Z1066⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6254,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R Z2831 u39 39),(R Z7372 u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,(R (R Z4956 u36 36) u86 86),Z1113,Z1113⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R (R Z6387 u52 52) u116 116),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48)⟩,⟨Z2873,(R Z7496 u85 85),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3825,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1344,(R (R Z5175 u14 14) u48 48),Z1344,Z1344⟩,⟨(R u108 Z2266 108),(R Z6624 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7599 u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z656,(R Z4188 u14 14),Z656,Z656⟩,⟨(R Z1499 u85 85),(R Z5503 u86 86),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2431,(R Z6993 u104 104),Z2431,Z2431⟩,⟨Z3233,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z908,(R Z4516 u36 36),Z908,Z908⟩,⟨Z1641,(R Z5852 u48 48),Z1641,Z1641⟩,⟨(R u37 Z2720 37),Z7161,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R Z5084 u14 14),Z1168,Z1168⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6437 u85 85),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u57 Z2923 57),Z7519,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3868,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1381 91),(R Z5218 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R Z6893 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,Z4292,Z717,Z717⟩,⟨Z1527,Z5595,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R Z7015 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3269,Z3269⟩⟩,⟨⟨(R u27 Z945 27),(R Z4568 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6069 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2774 u38 38),(R Z7323 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R (R Z5101 u14 14) u86 86),Z1203,Z1203⟩,⟨(R u74 Z2161 74),Z6521,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2945 121),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4060,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),(R Z5353 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6949,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3174,(R Z7662 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z763,(R Z4348 u86 86),Z763,Z763⟩,⟨(R u27 Z1558 27),(R Z5716 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,Z7063,Z2577,Z2577⟩,⟨Z3298,(R Z7806 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u4 Z1003 4),Z4636,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6105,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2808,Z7343,Z2808,Z2808⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1245,(R (R Z5141 u14 14) u48 48),Z1245,Z1245⟩,⟨Z2222,(R (R Z6588 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z7572 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4144 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5443 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u102 102),(R Z6969 u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3200,Z7702,Z3200,Z3200⟩⟩,⟨⟨Z830,Z4428,Z830,Z830⟩,⟨(R u91 Z1597 91),(R (R Z5773 u36 36) u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z7118,Z2632,Z2632⟩,⟨Z3317,(R (R Z7844 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z1097,Z4684,Z1097,Z1097⟩,⟨(R u101 Z1897 101),(R (R Z6277 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2843,(R Z7376 u104 104),Z2843,Z2843⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R Z5058 u14 14) u86 86),Z1119,Z1119⟩,⟨(R u57 Z2076 57),Z6393,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2881 u52 52),(R Z7500 u85 85),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3835,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u74 Z1350 74),(R Z5181 u14 14),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2270 108),(R (R Z6673 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3090 108),(R (R Z7606 u85 85) u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z668,(R Z4228 u48 48),Z668,Z668⟩,⟨Z1504,(R Z5507 u86 86),Z1504,Z1504⟩,⟨(R u108 Z2462 108),Z6998,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3246,(R (R Z7755 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z924,(R Z4527 u48 48),Z924,Z924⟩,⟨(R Z1653 u80 80),Z5872,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2738 101),Z7165,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R (R Z5088 u14 14) u86 86),Z1180,Z1180⟩,⟨(R u108 Z2144 108),Z6460,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2932 121),Z7525,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),(R Z5261 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6921,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),(R Z7631 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4304,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1533,(R Z5616 u36 36),Z1533,Z1533⟩,⟨Z2547,Z7026,Z2547,Z2547⟩,⟨Z3277,(R (R Z7783 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z970 91),(R Z4580 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6077,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),(R (R (R Z7328 u52 52) u85 85) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨Z1214,(R Z5112 u14 14),Z1214,Z1214⟩,⟨Z2188,Z6552,Z2188,Z2188⟩,⟨(R u57 Z2949 57),(R (R Z7553 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4100,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1402 27),(R Z5381 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R Z6955 u52 52) u116 116),(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,⟨Z3180,Z7673,Z3180,Z3180⟩⟩,⟨⟨Z768,(R Z4360 u86 86),Z768,Z768⟩,⟨(R u27 Z1566 27),(R Z5737 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,(R Z7087 u104 104),Z2587,Z2587⟩,⟨Z3302,(R Z7810 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R Z1036 u68 68),(R Z4656 u48 48),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨Z2815,Z7350,Z2815,Z2815⟩,Z3531⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3789,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z1254,(R (R Z5149 u14 14) u36 36),Z1254,Z1254⟩,⟨(R u108 Z2253 108),(R Z6608 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2981 121),(R Z7579 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,(R (R Z4152 u14 14) u36 36),Z565,Z565⟩,⟨Z1455,(R (R Z5457 u48 48) u86 86),Z1455,Z1455⟩,⟨Z2401,(R Z6974 u104 104),Z2401,Z2401⟩,⟨Z3204,Z7720,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1614 16),(R Z5788 u36 36),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2642 u116 116),(R Z7129 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3325,(R (R Z7850 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z1101,Z4700,Z1101,Z1101⟩,⟨(R u101 Z1902 101),Z6291,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2854,Z7390,Z2854,Z2854⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,(R Z5069 u14 14),Z1157,Z1157⟩,⟨(R u121 Z2096 121),(R Z6408 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,Z7506,Z2894,Z2894⟩⟩,⟨⟨(R u72 Z332 72),Z3854,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,(R Z5188 u14 14),Z1355,Z1355⟩,⟨(R u108 Z2274 108),(R (R Z6692 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,(R (R Z7610 u85 85) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z703 74),Z4260,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1511,Z5538,Z1511,Z1511⟩,⟨(R (R Z2485 u80 80) u104 104),Z7004,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3259,Z7760,Z3259,Z3259⟩⟩,⟨⟨(R Z931 u86 86),Z4539,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1657 u80 80),Z5950,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2755,Z7171,Z2755,Z2755⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1184,(R (R Z5093 u14 14) u86 86),Z1184,Z1184⟩,⟨(R u74 Z2150 74),(R (R Z6477 u52 52) u116 116),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2936 121),(R Z7531 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3881,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1390 91),Z5309,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z6926,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7647,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4320 u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1542,Z5659,Z1542,Z1542⟩,⟨Z2559,(R (R Z7032 u52 52) u116 116),Z2559,Z2559⟩,⟨(R Z3288 u48 48),Z7790,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4588 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1759 u102 102),(R (R Z6085 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2790,Z7332,Z2790,Z2790⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3749,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1225 u8 8),(R (R Z5128 u14 14) u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2195 u44 44),(R (R Z6556 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7557 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4126 u14 14),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1422 91),(R Z5402 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R Z6960 u85 85),Z2367,Z2367⟩,⟨Z3187,Z7680,Z3187,Z3187⟩⟩,⟨⟨(R Z773 u80 80),(R Z4384 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1580 91),Z5750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u116 116),(R Z7097 u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3307,(R Z7815 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z4664 u48 48),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6156 u52 52) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2824,(R Z7362 u104 104),Z2824,Z2824⟩,Z3540⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5154 u14 14) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7586 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4164 u14 14) u48 48),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1469,(R Z5463 u86 86),Z1469,Z1469⟩,⟨(R (R Z2406 u39 39) u48 48),Z6980,(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨Z3208,(R (R Z7727 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z887,Z4468,Z887,Z887⟩,⟨Z1621,Z5829,Z1621,Z1621⟩,⟨Z2700,Z7142,Z2700,Z2700⟩,Z3339⟩,⟨⟨Z1105,Z4712,Z1105,Z1105⟩,⟨(R u101 Z1996 101),Z6357,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z7395,Z2858,Z2858⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,Z4732,Z1110,Z1110⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),Z6378,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2867,(R Z7492 u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R (R Z5165 u14 14) u48 48),Z1307,Z1307⟩,⟨(R u108 Z2263 108),(R Z6621 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7595 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4179 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1495 u85 85),(R (R Z5491 u48 48) u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,Z6989,Z2427,Z2427⟩,⟨Z3220,(R (R Z7737 u52 52) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z901,Z4504,Z901,Z901⟩,⟨Z1628,(R Z5849 u48 48),Z1628,Z1628⟩,⟨(R u37 Z2712 37),(R Z7150 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R (R Z5078 u14 14) u36 36),Z1163,Z1163⟩,⟨Z2122,(R Z6428 u85 85),Z2122,Z2122⟩,⟨(R (R Z2910 u104 104) u116 116),Z7513,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z382 72),Z3862,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1378 91),(R Z5210 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2284 37),Z6889,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4284,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1524 u14 14),Z5583,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u121 Z2516 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7767,Z3265,Z3265⟩⟩,⟨⟨Z936,(R Z4556 u36 36),Z936,Z936⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6059,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2766,(R Z7320 u85 85),Z2766,Z2766⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1200 u85 85),(R (R Z5098 u14 14) u86 86),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6500,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2942 121),Z7537,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z488 74),Z3888,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),(R (R Z5317 u36 36) u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,(R Z6946 u85 85),Z2325,Z2325⟩,⟨Z3168,(R (R Z7656 u52 52) u116 116),Z3168,Z3168⟩⟩,⟨⟨Z742,(R (R Z4332 u36 36) u86 86),Z742,Z742⟩,⟨(R Z1552 u86 86),(R Z5692 u48 48),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2565 u52 52),Z7057,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3294,(R Z7803 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u4 Z992 4),Z4612,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1765,Z6091,Z1765,Z1765⟩,⟨(R (R Z2805 u86 86) u102 102),Z7338,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,(R Z5135 u14 14),Z1236,Z1236⟩,⟨(R u108 Z2205 108),Z6579,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2974 121),(R Z7568 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4136 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),(R (R Z5433 u36 36) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u102 102),(R Z6966 u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3196,Z7695,Z3196,Z3196⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),Z4416,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R u91 Z1591 91),(R (R Z5768 u36 36) u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R Z7110 u104 104),Z2613,Z2613⟩,⟨Z3312,(R (R Z7838 u52 52) u116 116),Z3312,Z3312⟩⟩,⟨⟨Z1067,(R Z4671 u48 48),Z1067,Z1067⟩,⟨(R u101 Z1894 101),(R Z6261 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2837,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2837,Z2837⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z4988,Z1114,Z1114⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R Z6388 u52 52) u116 116),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2874,(R (R (R Z7497 u52 52) u85 85) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3829,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u74 Z1345 74),(R (R Z5176 u14 14) u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2267 108),(R (R Z6657 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3074 u52 52),(R (R (R Z7601 u52 52) u85 85) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z657,(R Z4195 u86 86),Z657,Z657⟩,⟨Z1500,(R Z5504 u86 86),Z1500,Z1500⟩,⟨Z2432,Z6995,Z2432,Z2432⟩,⟨Z3234,(R Z7745 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z911,Z4520,Z911,Z911⟩,⟨Z1643,Z5869,Z1643,Z1643⟩,⟨(R u101 Z2729 101),Z7162,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,(R Z5085 u14 14),Z1169,Z1169⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6439 u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2926 57),Z7520,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3873,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1382 91),(R Z5220 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4297,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1529,Z5596,Z1529,Z1529⟩,⟨(R u121 Z2532 121),Z7022,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,(R Z7773 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z954 27),(R Z4572 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6070 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2776 u38 38),(R (R Z7324 u85 85) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3721,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1206,(R (R Z5105 u14 14) u36 36),Z1206,Z1206⟩,⟨(R u74 Z2162 74),Z6523,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2946,(R Z7543 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z499 74),Z4072,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1399 27),(R Z5356 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u48 48),Z6950,(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R (R Z2351 u14 14) u38 38) u48 48)⟩,⟨Z3175,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z764,(R Z4352 u86 86),Z764,Z764⟩,⟨(R u27 Z1559 27),(R Z5734 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R (R Z7064 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3299,(R Z7807 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R Z1011 u52 52),Z4640,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1799,Z6106,Z1799,Z1799⟩,⟨Z2810,Z7344,Z2810,Z2810⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1246 72),(R Z5144 u14 14),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2250 108),Z6596,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7574 u52 52) u85 85) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4146 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1446,(R Z5452 u86 86),Z1446,Z1446⟩,⟨Z2382,(R Z6970 u85 85),Z2382,Z2382⟩,⟨Z3201,Z7703,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z836 1),(R Z4432 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1598 91),(R Z5778 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2636,Z7122,Z2636,Z2636⟩,⟨Z3319,(R (R Z7845 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z1098,Z4688,Z1098,Z1098⟩,⟨(R u101 Z1898 101),(R (R Z6279 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,Z7383,Z2847,Z2847⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,(R Z5061 u14 14),Z1148,Z1148⟩,⟨(R u57 Z2080 57),(R Z6401 u85 85),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2884 u52 52),Z7502,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3839,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1351,(R Z5184 u14 14),Z1351,Z1351⟩,⟨(R u108 Z2271 108),(R (R Z6676 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3094 108),(R (R Z7607 u85 85) u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z669,Z4232,Z669,Z669⟩,⟨Z1505,(R Z5508 u86 86),Z1505,Z1505⟩,⟨Z2464,Z6999,Z2464,Z2464⟩,⟨Z3251,Z7756,Z3251,Z3251⟩⟩,⟨⟨Z925,(R Z4528 u48 48),Z925,Z925⟩,⟨Z1654,Z5918,Z1654,Z1654⟩,⟨(R u101 Z2740 101),(R (R Z7167 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R (R Z5090 u14 14) u86 86),Z1181,Z1181⟩,⟨(R u108 Z2145 108),(R Z6464 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2933 121),Z7526,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z424 1),Z3877,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1387 91),Z5264,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6922,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),(R (R Z7639 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4308,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1536,(R Z5634 u48 48),Z1536,Z1536⟩,⟨Z2548,(R (R Z7027 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3279,Z7786,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z971 91),(R Z4584 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6079,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2780,(R Z7329 u85 85),Z2780,Z2780⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3743,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1216,(R Z5113 u14 14),Z1216,Z1216⟩,⟨(R Z2191 u44 44),(R (R Z6553 u52 52) u116 116),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2950 57),Z7554,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4108,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1403 27),Z5386,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,Z6956,Z2358,Z2358⟩,⟨Z3181,(R (R Z7674 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z770,(R Z4364 u86 86),Z770,Z770⟩,⟨(R u27 Z1570 27),Z5747,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u116 116),Z7089,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3303,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3303,Z3303⟩⟩,⟨⟨(R Z1037 u116 116),(R Z4657 u48 48),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨Z2817,(R Z7354 u104 104),Z2817,Z2817⟩,Z3536⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3791,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z5150 u14 14) u36 36) u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2982 121),(R Z7582 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4154 u14 14),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1457,(R Z5460 u86 86),Z1457,Z1457⟩,⟨(R (R Z2403 u39 39) u48 48),Z6976,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨Z3205,Z7721,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z866 65),Z4456,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1616 16),(R Z5798 u48 48),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2644 u116 116),(R (R Z7133 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3326,(R (R Z7851 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z1102,Z4704,Z1102,Z1102⟩,⟨(R u101 Z1903 101),(R Z6349 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2855,(R (R Z7392 u52 52) u116 116),Z2855,Z2855⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z5072 u14 14),Z1158,Z1158⟩,⟨(R u121 Z2102 121),(R (R Z6417 u85 85) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2900,(R (R Z7508 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u72 Z334 72),Z3858,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1362 27),(R Z5189 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2275 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),(R (R Z7611 u85 85) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4264,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1513,(R (R Z5544 u36 36) u48 48),Z1513,Z1513⟩,⟨(R u57 Z2490 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7761,Z3260,Z3260⟩⟩,⟨⟨(R Z932 u86 86),Z4540,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1658 u80 80),Z6045,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2758,(R Z7307 u85 85),Z2758,Z2758⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1194,(R (R Z5094 u14 14) u86 86),Z1194,Z1194⟩,⟨(R u108 Z2154 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2938 121),Z7533,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3882,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1391 91),Z5312,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z6927,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,(R (R Z7648 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z733 16),(R Z4322 u86 86),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1545,Z5661,Z1545,Z1545⟩,⟨Z2560,(R (R Z7033 u52 52) u116 116),Z2560,Z2560⟩,⟨(R Z3289 u48 48),(R (R Z7791 u52 52) u116 116),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4596 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1760 u102 102),(R (R Z6086 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2800 u102 102),Z7333,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1227 u8 8),(R Z5129 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2197 108),Z6564,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2954 57),(R (R Z7561 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4128 u14 14),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1423 91),Z5404,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R Z6961 u85 85),Z2368,Z2368⟩,⟨Z3192,(R (R Z7682 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R Z774 u80 80),(R Z4396 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1584 91),Z5751,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,(R (R Z7099 u85 85) u104 104),Z2592,Z2592⟩,⟨Z3308,(R Z7816 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z1044,(R Z4665 u48 48),Z1044,Z1044⟩,⟨(R u37 Z1882 37),(R Z6242 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u39 39),(R (R Z7366 u52 52) u116 116),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3545⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5155 u14 14) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),(R Z6617 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7589 u85 85) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,(R Z4172 u14 14),Z618,Z618⟩,⟨Z1470,(R (R (R Z5466 u36 36) u48 48) u86 86),Z1470,Z1470⟩,⟨(R (R Z2407 u39 39) u48 48),Z6982,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3209,(R (R Z7728 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨(R u16 Z1622 16),Z5834,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u37 Z2703 37),Z7143,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3341⟩,⟨⟨Z1106,Z4716,Z1106,Z1106⟩,⟨(R u101 Z1997 101),Z6358,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2859,Z7396,Z2859,Z2859⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1111,(R (R Z4914 u14 14) u48 48),Z1111,Z1111⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),(R (R Z6385 u52 52) u116 116),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2868,(R (R Z7493 u85 85) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,(R (R Z5172 u14 14) u48 48),Z1329,Z1329⟩,⟨(R u108 Z2264 108),(R Z6622 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7596 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4180 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1496,(R (R Z5492 u48 48) u86 86),Z1496,Z1496⟩,⟨Z2429,Z6990,Z2429,Z2429⟩,⟨Z3225,(R Z7742 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z904,Z4508,Z904,Z904⟩,⟨Z1634,(R Z5850 u48 48),Z1634,Z1634⟩,⟨(R u37 Z2714 37),Z7158,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R Z5081 u14 14) u48 48),Z1164,Z1164⟩,⟨Z2134,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2134,Z2134⟩,⟨(R (R Z2911 u104 104) u116 116),Z7516,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3864,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1379 91),(R (R Z5212 u36 36) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),Z6891,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R Z7624 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4287 u48 48),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1525 u14 14),Z5587,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u121 Z2519 121),(R Z7013 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,(R Z7770 u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z938 27),(R Z4560 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6065,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2768,(R Z7321 u85 85),Z2768,Z2768⟩,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3716,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1201,(R (R Z5099 u14 14) u86 86),Z1201,Z1201⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6510,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2943 121),(R Z7540 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z491 74),Z3891,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1396 27),(R Z5321 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,⟨Z3172,Z7658,Z3172,Z3172⟩⟩,⟨⟨Z744,(R Z4336 u86 86),Z744,Z744⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨Z2573,Z7058,Z2573,Z2573⟩,⟨Z3296,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3296,Z3296⟩⟩,⟨⟨(R u4 Z995 4),Z4616,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6093,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2806,(R (R Z7339 u52 52) u116 116),Z2806,Z2806⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),(R Z5136 u14 14),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,⟨(R u121 Z2975 121),(R Z7569 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4140 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z5441 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u102 102),(R (R (R Z6967 u52 52) u85 85) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3198,Z7699,Z3198,Z3198⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),Z4420,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R u91 Z1592 91),(R (R Z5770 u36 36) u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z7112,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3313,(R (R Z7839 u52 52) u116 116),Z3313,Z3313⟩⟩,⟨⟨Z1068,(R Z4672 u48 48),Z1068,Z1068⟩,⟨(R u101 Z1895 101),Z6270,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,(R Z7374 u104 104),Z2839,Z2839⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,(R Z5020 u36 36),Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6389,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2875,(R Z7498 u85 85),Z2875,Z2875⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3830,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u74 Z1347 74),(R (R Z5177 u14 14) u48 48),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2268 108),(R (R Z6659 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7602 u85 85),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z665,Z4212,Z665,Z665⟩,⟨Z1501,(R Z5505 u86 86),Z1501,Z1501⟩,⟨Z2433,Z6996,Z2433,Z2433⟩,⟨Z3237,(R Z7746 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z913,Z4524,Z913,Z913⟩,⟨Z1647,Z5870,Z1647,Z1647⟩,⟨(R u101 Z2732 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1170,(R Z5086 u14 14),Z1170,Z1170⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6448 u85 85),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2929 57),Z7522,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3874,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R Z5221 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z6899,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z4299,Z724,Z724⟩,⟨Z1530,(R Z5601 u48 48),Z1530,Z1530⟩,⟨Z2537,(R (R Z7023 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3273,(R Z7774 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z964 91),(R Z4573 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R Z6071 u104 104),Z1712,Z1712⟩,⟨(R Z2777 u38 38),(R Z7326 u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3469⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3722,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1210,(R (R Z5108 u14 14) u48 48),Z1210,Z1210⟩,⟨Z2170,Z6525,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R Z7544 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4084 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1400 27),(R Z5363 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u48 48),(R Z6951 u104 104),(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R (R Z2353 u14 14) u38 38) u48 48)⟩,⟨Z3178,(R Z7664 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z765,(R Z4355 u86 86),Z765,Z765⟩,⟨(R u27 Z1560 27),(R Z5735 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z7067,Z2585,Z2585⟩,⟨Z3300,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3300,Z3300⟩⟩,⟨⟨Z1016,Z4644,Z1016,Z1016⟩,⟨Z1812,(R Z6118 u85 85),Z1812,Z1812⟩,⟨Z2811,Z7347,Z2811,Z2811⟩,Z3524⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3784,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u72 Z1247 72),(R Z5147 u14 14),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2251 108),(R Z6606 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2979 121),(R Z7575 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4148 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,(R Z5453 u86 86),Z1447,Z1447⟩,⟨Z2394,Z6972,Z2394,Z2394⟩,⟨Z3202,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z842 1),Z4436,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1603,(R Z5782 u36 36),Z1603,Z1603⟩,⟨Z2639,(R (R Z7124 u52 52) u116 116),Z2639,Z2639⟩,⟨Z3321,Z7846,Z3321,Z3321⟩⟩,⟨⟨Z1099,Z4692,Z1099,Z1099⟩,⟨(R u101 Z1899 101),Z6285,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,(R (R Z7384 u52 52) u116 116),Z2852,Z2852⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R (R Z5063 u14 14) u36 36),Z1151,Z1151⟩,⟨(R u57 Z2083 57),(R Z6405 u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2887,Z7503,Z2887,Z2887⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3840,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u74 Z1352 74),(R Z5185 u14 14),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2272 108),(R (R Z6689 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3097 108),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z670,Z4244,Z670,Z670⟩,⟨Z1507,Z5509,Z1507,Z1507⟩,⟨(R u108 Z2467 108),(R Z7001 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3257,Z7758,Z3257,Z3257⟩⟩,⟨⟨Z929,Z4532,Z929,Z929⟩,⟨(R Z1655 u80 80),(R Z5922 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2748 u85 85),(R (R Z7168 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z5091 u14 14) u86 86),Z1182,Z1182⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6469,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2934 121),(R (R Z7527 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z429 u10 10),Z3879,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1388 91),(R Z5294 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6923,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),Z7641,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4312,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1538,(R Z5637 u48 48),Z1538,Z1538⟩,⟨Z2551,Z7029,Z2551,Z2551⟩,⟨Z3282,(R (R Z7787 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨(R u91 Z973 91),(R Z4585 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z6081,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,(R Z7330 u85 85),Z2781,Z2781⟩,Z3483⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3746,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1219,(R Z5123 u14 14),Z1219,Z1219⟩,⟨(R Z2193 u44 44),(R (R Z6554 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),Z7555,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4112,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1404 27),Z5393,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6957,Z2361,Z2361⟩,⟨Z3183,Z7676,Z3183,Z3183⟩⟩,⟨⟨(R Z771 u80 80),(R Z4368 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1571 27),Z5748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),Z7090,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3304,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3304,Z3304⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z4659 u48 48),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1817,(R (R Z6153 u52 52) u116 116),Z1817,Z1817⟩,⟨Z2819,(R (R Z7358 u52 52) u116 116),Z2819,Z2819⟩,Z3538⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3792,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5151 u14 14) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2998,(R (R (R Z7584 u52 52) u85 85) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4156 u14 14),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1461,(R Z5461 u86 86),Z1461,Z1461⟩,⟨(R (R Z2404 u39 39) u48 48),(R (R Z6978 u52 52) u116 116),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨Z3206,(R (R Z7723 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z878 u85 85),Z4460,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1618 16),Z5812,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2645 u116 116),Z7136,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3327⟩,⟨⟨Z1103,Z4708,Z1103,Z1103⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6350 u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2856,(R (R Z7393 u52 52) u116 116),Z2856,Z2856⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,(R (R Z5073 u14 14) u86 86),Z1160,Z1160⟩,⟨(R u121 Z2109 121),(R (R Z6420 u85 85) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7509,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z335 72),Z3859,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1367 27),(R Z5190 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,(R (R Z6696 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u57 Z3110 57),(R Z7618 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z705,Z4272,Z705,Z705⟩,⟨Z1515,(R Z5550 u36 36),Z1515,Z1515⟩,⟨(R u57 Z2493 57),Z7007,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,(R (R Z7763 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z933,Z4544,Z933,Z933⟩,⟨Z1659,Z6047,Z1659,Z1659⟩,⟨Z2760,Z7310,Z2760,Z2760⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1195 u85 85),(R (R (R Z5095 u14 14) u48 48) u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2155 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),Z7534,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),(R Z5314 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),(R (R Z6928 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,Z7650,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z734 16),(R Z4324 u86 86),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R Z1548 u86 86),(R (R Z5665 u36 36) u48 48),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2561,Z7035,Z2561,Z2561⟩,⟨Z3291,(R (R Z7792 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1761 u102 102),(R (R Z6087 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7334,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3752,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,(R (R Z5131 u14 14) u48 48),Z1232,Z1232⟩,⟨(R u108 Z2198 108),(R Z6570 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2955 57),(R (R Z7562 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4130 u14 14) u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z5414,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,(R Z6962 u85 85),Z2371,Z2371⟩,⟨Z3193,(R (R Z7683 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z775 u80 80),Z4400,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1585 91),Z5752,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u116 116),(R Z7101 u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3309,(R Z7817 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z1063,(R Z4667 u48 48),Z1063,Z1063⟩,⟨(R u37 Z1883 37),Z6245,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2829 u39 39),Z7369,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3546⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5156 u14 14) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),(R Z6618 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7592 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z637,(R Z4176 u14 14),Z637,Z637⟩,⟨Z1476,(R (R Z5467 u36 36) u86 86),Z1476,Z1476⟩,⟨Z2414,Z6983,Z2414,Z2414⟩,⟨Z3210,(R (R Z7729 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z895,(R Z4476 u36 36),Z895,Z895⟩,⟨(R u16 Z1623 16),(R Z5843 u48 48),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u37 Z2706 37),(R Z7146 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3351⟩,⟨⟨Z1107,Z4720,Z1107,Z1107⟩,⟨(R u101 Z1998 101),Z6362,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2861,(R Z7489 u85 85),Z2861,Z2861⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29121 ok29121)
