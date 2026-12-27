import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s21382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999474403246120) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 9371783744745506291740) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839167571) (lf 10335666202) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 9740061028098481635332) (lf 107214866546746) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538661720085) (lf 1135001672419442732) (lf 33538661720085) (lf 33538661720085)) (lf 53332690001951) (lf 3309885)) (node (node (lf 99516071190661) (lf 1117015865977405536) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504365) (lf 9933086740) (lf 33539064504365) (lf 33539064504365)) (lf 1925227) (lf 3539321)) (node (node (lf 86322065875085) (lf 1135030261064368224) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 666609719254876172) (lf 1614019) (lf 1614019)) (lf 1693423836756623476) (lf 1135014318682636312))) (node (node (node (lf 1335431) (lf 1026927928967725100) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 9150593952646429409308) (lf 11745419427) (lf 11745419427)) (node (lf 52232641372183) (lf 122058407919676) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 147337511018500) (lf 963877535526600768) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515687) (lf 9298167915131978907694) (lf 1515687) (lf 1515687)) (lf 9371954918371161194654) (lf 3293515)) (node (node (lf 10671546515) (lf 1135033563021803622) (lf 10671546515) (lf 10671546515)) (node (lf 103916399665309) (lf 1048695) (lf 103916399665309) (lf 103916399665309)) (lf 69826438291503) (lf 107213659177000)) (node (node (lf 52228882915343) (lf 8412490000317058220056) (lf 52228882915343) (lf 52228882915343)) (node (lf 98531217785703672605851654) (lf 9396125708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114816747) (lf 954848892238331932))) (node (node (node (lf 2483200005) (lf 1008901983371526190) (lf 2483200005) (lf 2483200005)) (node (lf 7181131823) (lf 7895981175048344272936) (lf 7181131823) (lf 7181131823)) (node (lf 15101239449) (lf 901228) (lf 15101239449) (lf 15101239449)) (lf 3277083)) (node (node (lf 6420178585566483398790) (lf 126456924258376) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639449) (lf 1117015860944044104) (lf 3825639449) (lf 3825639449)) (lf 8634112179769926238370) (lf 3318163)) (node (node (lf 10268876937) (lf 954848892573876252) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808194401697948) (lf 666607519023661064) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1728691) (lf 123154967126112)) (node (node (lf 4362330137) (lf 7895918118056491204636) (lf 4362330137) (lf 4362330137)) (node (lf 1925325) (lf 738668411596603406) (lf 1925325) (lf 1925325)) (lf 139105000128700) (lf 878297595452440606))) (node (node (node (lf 1543626759) (lf 954862086377865268) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 7084333445201925619756) (lf 7449468943) (lf 7449468943)) (lf 14967070875) (lf 3162411)) (node (node (lf 10403094675) (lf 1144030862913814612) (lf 10403094675) (lf 10403094675)) (node (lf 9150449853405299277976) (lf 12013600776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 61029808136231) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 864790094165835828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114341567) (lf 882780301137838088) (lf 17114341567) (lf 17114341567)) (lf 16712114357) (lf 783709907374686232)) (node (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 7231862348601457147924) (lf 7449731143) (lf 7449731143)) (lf 70927023841377) (lf 774711504212951080)))) (node (node (node (node (lf 286727) (lf 783720902490964012) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 1008892084880998428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1744981) (lf 103365099356196) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 84122371432581) (lf 1026927929907249210) (lf 84122371432581) (lf 84122371432581)) (node (lf 93091568007182266614972436) (lf 9150539918246993887276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 105784551419033653416149022) (lf 3195205)) (node (node (lf 7822122132367603810436) (lf 1144037463741677664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570860061) (lf 12617932860) (lf 68723570860061) (lf 68723570860061)) (lf 876643) (lf 3416479)) (node (node (lf 86321998758028) (lf 1144039659342381156) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 7231817308207136849932) (lf 1613893) (lf 1613893)) (lf 2040053) (lf 756690508633669660))) (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 1597579) (lf 1597579)) (node (lf 1333096278779019300) (lf 9298185919634883772444) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12618104422856248573974) (lf 108864805060676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326223)) (node (node (lf 6346382602072256233604) (lf 1035935129564659776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466535) (lf 1144013269854912564) (lf 1466535) (lf 1466535)) (lf 8657838175) (lf 3408215)) (node (node (lf 7895918115861830975622) (lf 1135043458626453624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021021) (lf 5682227753418909384712) (lf 139100906021021) (lf 139100906021021)) (lf 958547) (lf 107214061830190)) (node (node (lf 122606218076303) (lf 8264925054926368129048) (lf 122606218076303) (lf 122606218076303)) (node (lf 963883583311200390) (lf 999876090338721804) (lf 963883583311200390) (lf 963883583311200390)) (lf 16846119099) (lf 1008913529384468508))) (node (node (node (lf 10000343173) (lf 1035923581135798318) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 9297933724652820332584) (lf 3020201997) (lf 3020201997)) (node (lf 123159665344664) (lf 8191246189211708604484) (lf 123159665344664) (lf 123159665344664)) (lf 3244321)) (node (node (lf 7600842271574514024582) (lf 138551552344136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120705081) (lf 1144050653250650184) (lf 8120705081) (lf 8120705081)) (lf 59930162274341) (lf 3457381)) (node (node (lf 1269787) (lf 1134992877669023772) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 693629116787933192) (lf 1564735) (lf 1564735)) (lf 8121131109) (lf 136349106659448)) (node (node (lf 6509797401) (lf 6420223628153316507676) (lf 6509797401) (lf 6509797401)) (node (lf 1925327) (lf 122055320911886) (lf 1925327) (lf 1925327)) (lf 2089087) (lf 878307491057238046))) (node (node (node (lf 10134560903) (lf 1008913530995081268) (lf 10134560903) (lf 10134560903)) (node (lf 104465350049934) (lf 6862999537914772619308) (lf 104465350049934) (lf 104465350049934)) (lf 8389402715) (lf 3375413)) (node (node (lf 1220629) (lf 1026938372113596502) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 1112479277309526028) (lf 105016045559963) (lf 105016045559963)) (lf 15503777959) (lf 3391859)) (node (node (lf 237595) (lf 105562780532800) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 999873891315466248) (lf 12819226783) (lf 12819226783)) (lf 16443547861) (lf 837753102903230488)) (node (node (lf 55528357437477) (lf 6862972507520915324956) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731087) (lf 122055723565076) (lf 7449731087) (lf 7449731087)) (lf 70927023611969) (lf 810740301231980584)))) (node (node (node (node (lf 9518817198302440767492) (lf 878304193461829676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 8265096193911231774748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12544308434414017740820) (lf 11006754852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326217)) (node (node (lf 756688309476966532) (lf 1135014320964337722) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134702859460757) (lf 9298276000423524368428) (lf 134702859460757) (lf 134702859460757)) (lf 123710025162911) (lf 3342661)) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311901) (lf 1466476) (lf 68723839311901) (lf 68723839311901)) (lf 68726792429613) (lf 3178881)) (node (node (lf 2080595991) (lf 6346382606463792283672) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 7231862344203410636812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389615723) (lf 783712106397941788))) (node (node (node (lf 7158066364012550996100) (lf 878300895061114926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779002888) (lf 9372080982320913285148) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 9076798001593970114710) (lf 13154385988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277077)) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 2023615) (lf 9298167921729048674362) (lf 2023615) (lf 2023615)) (lf 1843423) (lf 3195229)) (node (node (lf 1677893641) (lf 1144052856904466556) (lf 1677893641) (lf 1677893641)) (node (lf 106115557073053) (lf 630578721870413832) (lf 106115557073053) (lf 106115557073053)) (lf 2007267) (lf 107214867136570)) (node (node (lf 999886538786652302) (lf 8265006119719660945432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 180324806475784) (lf 7231790287708884205582) (lf 180324806475784) (lf 180324806475784)) (lf 8658067573) (lf 1116999920441557020))) (node (node (node (lf 11074117765) (lf 1135002772938129454) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 8265096200508301541416) (lf 7315234829) (lf 7315234829)) (node (lf 1794139) (lf 122053173543006) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 79724123619464) (lf 963886881576763476) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 9298185950421209350228) (lf 12953526453) (lf 12953526453)) (lf 15369789605) (lf 3178861)) (node (node (lf 10404369013426366930962) (lf 864785696119324716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (lf 8389566549) (lf 139647641542782)) (node (node (lf 10625756967207314882584) (lf 9297915703657241051164) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1925339) (lf 8191237152325639897102) (lf 1925339) (lf 1925339)) (lf 69826438225983) (lf 1008893187278503966))) (node (node (node (lf 11208351879) (lf 1116991672963498036) (lf 11208351879) (lf 11208351879)) (node (lf 483379) (lf 7822257251347178405932) (lf 483379) (lf 483379)) (lf 8389304349) (lf 3359031)) (node (node (lf 46732801187861) (lf 1135024763170685014) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 16577036300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2040039) (lf 3539315)) (node (node (lf 4093878299) (lf 1144019868133081152) (lf 4093878299) (lf 4093878299)) (node (lf 8657575997) (lf 78074720927756) (lf 8657575997) (lf 8657575997)) (lf 1040503) (lf 954870333587488792)) (node (node (lf 88255274414894044227608610) (lf 8412499009715336232988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14966972615) (lf 882786898073387028) (lf 14966972615) (lf 14966972615)) (lf 70926620958785) (lf 107213658587176)))) (node (node (node (node (lf 1335429) (lf 954870334929666092) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 8265105201110486532124) (lf 3154452519) (lf 3154452519)) (node (lf 14295802005) (lf 999889284612472868) (lf 14295802005) (lf 14295802005)) (lf 3260685)) (node (node (lf 1171595) (lf 107215269199936) (lf 1171595) (lf 1171595)) (node (lf 466983) (lf 9298023799943902789678) (lf 466983) (lf 466983)) (lf 140202699612319) (lf 3490121)) (node (node (lf 10268893331) (lf 1144039662764933220) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187757) (lf 974958) (lf 106115557187757) (lf 106115557187757)) (lf 13429788191944845590572) (lf 85771571781660)) (node (node (lf 6375596055) (lf 6420241640352802766872) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 103363488743436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114833147) (lf 837755301926486044))) (node (node (node (lf 4630585349) (lf 107214061240366) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 1144001175227007006) (lf 12416524425) (lf 12416524425)) (node (lf 16711950551) (lf 13288603718) (lf 16711950551) (lf 16711950551)) (lf 3408153)) (node (node (lf 1216014783430770703) (lf 117660831105096) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9076653869361316282518) (lf 9298167925027583557696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7181492323) (lf 3342685)) (node (node (lf 84122774184073) (lf 774704907478728732) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100905971885) (lf 5682263782215928414216) (lf 139100905971885) (lf 139100905971885)) (lf 2056419) (lf 13087408200)) (node (node (lf 8191210140077751713934) (lf 9371954879332323426328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876635) (lf 84671925010446) (lf 876635) (lf 876635)) (lf 8389566573) (lf 1144021518205829148))) (node (node (node (lf 13221798021) (lf 864790093830291508) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 9371954888128416448552) (lf 103915460010125) (lf 103915460010125)) (lf 745499) (lf 3408169)) (node (node (lf 1812127763) (lf 1035944475614822484) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 9298194964217533874272) (lf 12953526441) (lf 12953526441)) (lf 15369543845) (lf 3309933)) (node (node (lf 6862900449933387776138) (lf 1116987275252531244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228243487) (lf 9127706632) (lf 4228243487) (lf 4228243487)) (lf 7852433461) (lf 756688309610414104)) (node (node (lf 303139) (lf 7084324429206577840156) (lf 303139) (lf 303139)) (node (lf 1679557) (lf 78072708431886) (lf 1679557) (lf 1679557)) (lf 140204511772862) (lf 1134993976845107230))) (node (node (node (lf 7305658333200028598407) (lf 1144013270727770164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (lf 1567320846086340636) (lf 3522871)) (node (node (lf 83418980840616371454885892) (lf 1026943869671735392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 98415686975500) (lf 35738222026805) (lf 35738222026805)) (lf 1876137) (lf 3424633)) (node (node (lf 499741) (lf 1008922874427998292) (lf 499741) (lf 499741)) (node (lf 12953567416) (lf 6936642381429482881036) (lf 12953567416) (lf 12953567416)) (lf 2089207) (lf 1026927927625547800)) (node (node (lf 95119098552483) (lf 7822257242551085383708) (lf 95119098552483) (lf 95119098552483)) (node (lf 1843405) (lf 107762474844186) (lf 1843405) (lf 1843405)) (lf 3227907) (lf 1026927928699289640))))) (node (node (node (node (node (lf 155653) (lf 1135014319756378152) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 8265006121918684200988) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295916691) (lf 10335813658) (lf 14295916691) (lf 14295916691)) (lf 3416479)) (node (node (lf 9740205143286557491204) (lf 954870335869190202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93089501971846011145191444) (lf 1144008871808401452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 69825498701855) (lf 3350935)) (node (node (lf 117110136316053) (lf 1135030260728823904) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504349) (lf 12013748250) (lf 33539064504349) (lf 33539064504349)) (lf 7449976939) (lf 3187075)) (node (node (lf 103914386186389) (lf 1144037460319125600) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 6051225687487578062860) (lf 1630403) (lf 1630403)) (lf 13872528070710259515448) (lf 1143997877564981272))) (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9298167905236374257692) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672326) (lf 12617351228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244303)) (node (node (lf 147337511141389) (lf 1008911878976176192) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 9371954891426951331886) (lf 1515671) (lf 1515671)) (lf 9371954918371161129118) (lf 3342667)) (node (node (lf 14429642899) (lf 1144040758518464614) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 2023552) (lf 139100906021045) (lf 139100906021045)) (lf 13503584176538450182222) (lf 94567664803884)) (node (node (lf 87421577519247) (lf 9150359763266782461976) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 9396142092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114816731) (lf 954870333855924252))) (node (node (node (lf 4630683653) (lf 1008901980485607470) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160048162) (lf 8264916056523206393896) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16711852185) (lf 1048684) (lf 16711852185) (lf 16711852185)) (lf 3326235)) (node (node (lf 7600770206283894702214) (lf 136348770959432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639541) (lf 1135030259721961544) (lf 8120639541) (lf 8120639541)) (lf 1876069) (lf 3342687)) (node (node (lf 12416393365) (lf 1008892088102420508) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401632412) (lf 84671522357256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9224480056518695862450) (lf 123158389719136)) (node (node (lf 6509813785) (lf 8264852999531353325596) (lf 6509813785) (lf 6509813785)) (node (lf 1679499) (lf 103363622961166) (lf 1679499) (lf 1679499)) (lf 139105000128700) (lf 810734803673841694))) (node (node (node (lf 4764852231) (lf 954870335466537012) (lf 4764852231) (lf 4764852231)) (node (lf 12752117926) (lf 783720897994670124) (lf 12752117926) (lf 12752117926)) (lf 14698569883) (lf 3195179)) (node (node (lf 14161191059) (lf 1144030866671910996) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 891787497708085256) (lf 1531963) (lf 1531963)) (lf 13208400242012121219110) (lf 3309935)) (node (node (lf 1286173) (lf 1135006071808557108) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 882780302345797640) (lf 12819325103) (lf 12819325103)) (lf 16980549861) (lf 878297595049787416)) (node (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 5302181903) (lf 103364025614356) (lf 5302181903) (lf 5302181903)) (lf 70927023841345) (lf 878296496611885096)))) (node (node (node (node (lf 548871) (lf 878297596391964716) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 1116978477548503068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704933445) (lf 107763145932836) (lf 5704933445) (lf 5704933445)) (lf 3178761)) (node (node (lf 92919001391241) (lf 1116994971498381370) (lf 92919001391241) (lf 92919001391241)) (node (lf 103916265447589) (lf 9298113870836938735660) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 3227973)) (node (node (lf 7822230218758660702340) (lf 1035953267949748324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221977645) (lf 16577429564) (lf 35738221977645) (lf 35738221977645)) (lf 16779141346) (lf 3359103)) (node (node (lf 103364630364300) (lf 1135043455203901560) (lf 103364630364300) (lf 103364630364300)) (node (lf 55531042054213) (lf 693631315676971020) (lf 55531042054213) (lf 55531042054213)) (lf 2039993) (lf 774704907143184412))) (node (node (node (lf 1335443) (lf 1144008872681259052) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 9298194926834138529820) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14967038163) (lf 122058944790596) (lf 14967038163) (lf 14967038163)) (lf 3490067)) (node (node (lf 7526974222789667537028) (lf 1116998270033264704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466519) (lf 9298167918430513791028) (lf 1466519) (lf 1466519)) (lf 794719) (lf 3490135)) (node (node (lf 1253401) (lf 1144050654123114616) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 6051162634893771505672) (lf 106115557138605) (lf 106115557138605)) (lf 111830139851395718072385586) (lf 98965711314996)) (node (node (lf 122608365592731) (lf 9150368770466037219352) (lf 122608365592731) (lf 122608365592731)) (node (lf 1035941177349128326) (lf 999876090472939532) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9372081034554964132026) (lf 1026927927893983260))) (node (node (node (lf 11074084997) (lf 1035935128356700206) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 9371720700947792756776) (lf 7315234853) (lf 7315234853)) (node (lf 136353804877976) (lf 891820485607211076) (lf 136353804877976) (lf 136353804877976)) (lf 3277089)) (node (node (lf 9731956877) (lf 139647305891912) (lf 9731956877) (lf 9731956877)) (node (lf 3825541145) (lf 1144052852273938504) (lf 3825541145) (lf 3825541145)) (lf 13134604257418382426148) (lf 3359079)) (node (node (lf 32437673631771) (lf 1144000076923781148) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 7305649318299359805448) (lf 4362592315) (lf 4362592315)) (lf 8121131093) (lf 136352529252472)) (node (node (lf 6510092313) (lf 7822176177757792567324) (lf 6510092313) (lf 6510092313)) (node (lf 1695883) (lf 9530343438) (lf 1695883) (lf 1695883)) (lf 70927023726687) (lf 954849991749959710))) (node (node (node (lf 11208302727) (lf 1026919680415924276) (lf 11208302727) (lf 11208302727)) (node (lf 104465350049934) (lf 7084360466799689891884) (lf 104465350049934) (lf 104465350049934)) (lf 8389402709) (lf 3391797)) (node (node (lf 29139004497941) (lf 1026938375871692886) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 9395658764) (lf 138001394393243) (lf 138001394393243)) (lf 1108012517094375590) (lf 3424627)) (node (node (lf 15944730714125) (lf 1008911879311720512) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 999873891449683976) (lf 17114325167) (lf 17114325167)) (lf 16443547829) (lf 864774700667502616)) (node (node (lf 55528894308389) (lf 7822203199355556839452) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695943) (lf 9932996628) (lf 1695943) (lf 1695943)) (lf 70926889590881) (lf 878300894658461736)))) (node (node (node (node (lf 1106053) (lf 864785695783780396) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8412670146501176623132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916741) (lf 11006902308) (lf 14295916741) (lf 14295916741)) (lf 3178765)) (node (node (lf 756688309946753158) (lf 1144016569262653498) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 9002857885867424759972) (lf 9372062976718496792620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 140202833862815) (lf 3162439)) (node (node (lf 5838675991) (lf 1135032459752079460) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 2023532) (lf 68723570810925) (lf 68723570810925)) (lf 1639378441399517284) (lf 3211649)) (node (node (lf 2080595983) (lf 7084252369413516525592) (lf 2080595983) (lf 2080595983)) (node (lf 1026937276964839618) (lf 8191093036038052151308) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8389615675) (lf 878297595318222876))) (node (node (node (lf 872488965) (lf 864786795295408174) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 7822194193255813709854) (lf 11342766217) (lf 11342766217)) (node (lf 15101255893) (lf 122059079008326) (lf 15101255893) (lf 15101255893)) (lf 3326229)) (node (node (lf 1215997190170861574) (lf 1144019867797536832) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1368215) (lf 1008911876090298432) (lf 1368215) (lf 1368215)) (lf 1859683) (lf 3244381)) (node (node (lf 3825410069) (lf 774702708455473176) (lf 3825410069) (lf 3825410069)) (node (lf 139101174472877) (lf 630578722004631560) (lf 139101174472877) (lf 139101174472877)) (lf 2007251) (lf 105562781081664)) (node (node (lf 999903581552459926) (lf 1143997876692123672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 180324806459400) (lf 7305577264003856629774) (lf 180324806459400) (lf 180324806459400)) (lf 8658067565) (lf 1134992877333479452))) (node (node (node (lf 13221601413) (lf 1135014320159031342) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 9298113868637915480104) (lf 59927477723173) (lf 59927477723173)) (node (lf 778331) (lf 122054381518942) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 9298276022413756923988) (lf 12416622761) (lf 12416622761)) (lf 125909316706469) (lf 3195245)) (node (node (lf 87421711769747) (lf 94567664255020) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 108860778528776) (lf 4228341807) (lf 4228341807)) (lf 8389566517) (lf 139651064135806)) (node (node (lf 1297089473536049180) (lf 6420241642551826022428) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1794187) (lf 891790798793261070) (lf 1794187) (lf 1794187)) (lf 115457138711704186634747966) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 1116999922052169780) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 9297996777246626889772) (lf 417827) (lf 417827)) (lf 1567320846489043028) (lf 3408183)) (node (node (lf 83417800140907063963435012) (lf 1135024766928781398) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450842) (lf 846775145632071692) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892521) (lf 3252619)) (node (node (lf 1946329101) (lf 123154966773832) (lf 1946329101) (lf 1946329101)) (node (lf 106115624304824) (lf 5682263784414951669772) (lf 106115624304824) (lf 106115624304824)) (lf 974951) (lf 963853892469833752)) (node (node (lf 88255274378863047984037892) (lf 9150368772665060474908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 90170288537626) (lf 13893165199) (lf 13893165199)) (lf 14167680482238421467232) (lf 954870334661230632)))) (node (node (node (node (lf 1597573) (lf 1008900883859898412) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 9298122869240100470812) (lf 6912548903) (lf 6912548903)) (node (lf 1098995421161226388) (lf 999889285820432420) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 1269899) (lf 954868683447631936) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 1144009971320029230) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 3162443)) (node (node (lf 10671562903) (lf 1117019160754192486) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187741) (lf 2023534) (lf 106115557187741) (lf 106115557187741)) (lf 1639378441399468076) (lf 107212853870620)) (node (node (lf 4228112399) (lf 6641602569237720039448) (lf 4228112399) (lf 4228112399)) (node (lf 56630687899719) (lf 107761535320076) (lf 56630687899719) (lf 56630687899719)) (lf 16980599019) (lf 864776899690758172))) (node (node (node (lf 1409392645) (lf 954858787842981934) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 9298113863140357341214) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15101255833) (lf 14899052638) (lf 15101255833) (lf 15101255833)) (lf 3490073)) (node (node (lf 9961593105864873598982) (lf 123154631229512) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (lf 15504023779) (lf 3162463)) (node (node (lf 10268893333) (lf 783712106733486108) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971869) (lf 81372987424776) (lf 139100905971869) (lf 139100905971869)) (lf 2056403) (lf 116557897359444)) (node (node (lf 2080612377) (lf 9298275989428408090648) (lf 2080612377) (lf 2080612377)) (node (lf 1486246157188972610) (lf 6936669404126758780942) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8389500989) (lf 756691608145297438))) (node (node (node (lf 1105927) (lf 878307492533633076) (lf 1105927) (lf 1105927)) (node (lf 11611177100) (lf 9298275998224501112872) (lf 11611177100) (lf 11611177100)) (lf 6376087579) (lf 3457321)) (node (node (lf 5570256915) (lf 1117009265149542484) (lf 5570256915) (lf 5570256915)) (node (lf 12953526425) (lf 9298276029010826690656) (lf 12953526425) (lf 12953526425)) (lf 134705543946405) (lf 3342701)) (node (node (lf 8043492070650799079562) (lf 1135001673762045996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 9127854088) (lf 12953575611) (lf 12953575611)) (lf 16980582645) (lf 878294296514854936)) (node (node (lf 319523) (lf 774704902646890524) (lf 319523) (lf 319523)) (node (lf 1679501) (lf 6051225691885624573972) (lf 1679501) (lf 1679501)) (lf 1148555360443547838) (lf 1135014319085289502))) (node (node (node (lf 1122313) (lf 1144021519816441908) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 963864884029227052) (lf 1466531) (lf 1466531)) (lf 1567320846488993820) (lf 3359035)) (node (node (lf 83418980840616371656237060) (lf 1026943873429831776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738222026797) (lf 12013649934) (lf 35738222026797) (lf 35738222026797)) (lf 16711983273) (lf 3449251)) (node (node (lf 1946329101) (lf 1026937272937513044) (lf 1946329101) (lf 1946329101)) (node (lf 12953551032) (lf 7231790286609372577804) (lf 12953551032) (lf 12953551032)) (lf 2023655) (lf 1116976279800709144)) (node (node (lf 99517413499043) (lf 8264979100320919928860) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679505) (lf 108861986488346) (lf 1679505) (lf 1679505)) (lf 3252619) (lf 1035935127954047016))))) (node (node (node (node (node (lf 286725) (lf 1144006673658003496) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 9298023790048298139676) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430134419) (lf 7231970438291049119770) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 9740205152082650513412) (lf 1008908580441292858) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 7896161321232462676012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69825364418591) (lf 3547567)) (node (node (lf 117110136348821) (lf 1135030264486920288) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570860085) (lf 12013830180) (lf 68723570860085) (lf 68723570860085)) (lf 893035) (lf 3219847)) (node (node (lf 103914386186381) (lf 1035953268285292644) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (lf 1693419988264583224) (lf 1144021517937393688))) (node (node (node (lf 1204363) (lf 1116999921515298860) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248672278) (lf 12617367612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687)) (node (node (lf 1206988891270258692) (lf 1008913531800387648) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2023609) (lf 8264979113515059462196) (lf 2023609) (lf 2023609)) (lf 9371954918370892693662) (lf 3391829)) (node (node (lf 10671546503) (lf 1144040762276560998) (lf 10671546503) (lf 10671546503)) (node (lf 103916399599773) (lf 122053777539166) (lf 103916399599773) (lf 103916399599773)) (lf 13503516619794991923246) (lf 107213927612460)) (node (node (lf 122606218076311) (lf 9297933715856727310360) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217821735768159698950) (lf 9396289548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17114816699) (lf 963856091493089308))) (node (node (node (lf 4630814725) (lf 1008913530592428078) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965354530) (lf 8486276985408123666472) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16711950489) (lf 1048686) (lf 16711950489) (lf 16711950489)) (lf 3178785)) (node (node (lf 7600842263877932630150) (lf 136352529055816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543145) (lf 1144037459110920264) (lf 4362543145) (lf 4362543145)) (lf 59930162520133) (lf 3514795)) (node (node (lf 12416393353) (lf 1026906486611935260) (lf 12416393353) (lf 12416393353)) (node (lf 9298010295745849426076) (lf 7231817306008113594376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2007157) (lf 125357412974692)) (node (node (lf 6510092319) (lf 9371657643955939688476) (lf 6510092319) (lf 6510092319)) (node (lf 1695939) (lf 107761669537806) (lf 1695939) (lf 1695939)) (lf 16980590780) (lf 837756401438113822))) (node (node (node (lf 4764917767) (lf 963869285632622644) (lf 4764917767) (lf 4764917767)) (node (lf 11745411214) (lf 8264925065921484406828) (lf 11745411214) (lf 11745411214)) (lf 16846119067) (lf 3309867)) (node (node (lf 14161240211) (lf 1008923973604081750) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 98415418392584) (lf 4094124059) (lf 4094124059)) (lf 13208400238163494748198) (lf 3482023)) (node (node (lf 1946378261) (lf 864793392700719162) (lf 1946378261) (lf 1946378261)) (node (lf 12819325087) (lf 8191246156226359771144) (lf 12819325087) (lf 12819325087)) (lf 16980549845) (lf 810731505138958360)) (node (node (lf 29139809902627) (lf 9297933718055750565916) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 107762072190996) (lf 7449862223) (lf 7449862223)) (lf 70927023808609) (lf 783718703467708456)))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1134992876326420508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7852433477) (lf 122056797306916) (lf 7852433477) (lf 7852433477)) (lf 3211529)) (node (node (lf 684626317392527492) (lf 1116999922454822970) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103916265447573) (lf 9371900847131911159852) (lf 103916265447573) (lf 103916265447573)) (lf 123710025195679) (lf 3260741)) (node (node (lf 7822230220957683957892) (lf 1035953271707844708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738221977629) (lf 13154803780) (lf 35738221977629) (lf 35738221977629)) (lf 68726792478821) (lf 3383707)) (node (node (lf 103364630315148) (lf 1144050654458658936) (lf 103364630315148) (lf 103364630315148)) (node (lf 11953868501719538221060) (lf 693631317019148300) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056315) (lf 774704902311346204))) (node (node (node (lf 1597587) (lf 1144021519279570988) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 9298275991627431346204) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14967038151) (lf 13154222148) (lf 14967038151) (lf 14967038151)) (lf 3178773)) (node (node (lf 7527046280383705464964) (lf 1116999922857476160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564839) (lf 8265006138411358617658) (lf 1564839) (lf 1564839)) (lf 8657838175) (lf 3539287)) (node (node (lf 1677910037) (lf 1144050657881211000) (lf 1677910037) (lf 1677910037)) (node (lf 106115557138589) (lf 76974940848136) (lf 106115557138589) (lf 106115557138589)) (lf 2023669) (lf 107214464483380)) (node (node (lf 122608365592719) (lf 8264952076524132401176) (lf 122608365592719) (lf 122608365592719)) (node (lf 1035945575395639430) (lf 76974404763660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2072701) (lf 1035913685531148316))) (node (node (node (lf 13221568645) (lf 1116988374428614702) (lf 13221568645) (lf 13221568645)) (node (lf 4094009357) (lf 8264925063722461151272) (lf 4094009357) (lf 4094009357)) (node (lf 136354475983000) (lf 999906876798517316) (lf 136354475983000) (lf 136354475983000)) (lf 3326241)) (node (node (lf 9731956873) (lf 139651063988296) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 8412724220483030745172) (lf 8120639529) (lf 8120639529)) (lf 13134604253569890156580) (lf 3408231)) (node (node (lf 10404368998033204142098) (lf 86871082860574) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 738665112927502344) (lf 4362592303) (lf 4362592303)) (lf 8121131061) (lf 138548129915004)) (node (node (lf 1297071879068287000) (lf 8264898035527627112476) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1794243) (lf 9530359822) (lf 1794243) (lf 1794243)) (lf 70927023726655) (lf 954870333990141982))) (node (node (node (lf 13355786375) (lf 1026927929504596020) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 810742495758942252) (lf 1466419) (lf 1466419)) (lf 6510256157) (lf 3424565)) (node (node (lf 46731190542357) (lf 1117010364661170262) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295844221082) (lf 12013633548) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892581) (lf 3473779)) (node (node (lf 1946378261) (lf 1116998270368809024) (lf 1946378261) (lf 1946378261)) (node (lf 17114325151) (lf 74774173548552) (lf 17114325151) (lf 17114325151)) (lf 16443416757) (lf 878307490654584856)) (node (node (lf 55528894341157) (lf 7895990175650529263644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1827023) (lf 9933013012) (lf 1827023) (lf 1827023)) (lf 70926889590849) (lf 864783496760524840)))) (node (node (node (node (lf 1138821) (lf 878307491996762156) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 9150539909450900865052) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295916693) (lf 7305793448880598712356) (lf 14295916693) (lf 14295916693)) (lf 3195149)) (node (node (lf 756688309946753156) (lf 1144021520219095098) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 9002857885867424759956) (lf 9372080991117006307372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140202699612375) (lf 3211591)) (node (node (lf 5838725143) (lf 1135032463510175844) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899919622172) (lf 901171) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1639370194860933164) (lf 83572548526104)) (node (node (lf 6375596059) (lf 8264843990133075312664) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 738667311950757900) (lf 954875284410613892) (lf 954875284410613892)) (lf 8523833451) (lf 810733704162213916))) (node (node (node (lf 1409359877) (lf 878307492130979886) (lf 1409359877) (lf 1409359877)) (node (lf 12416524453) (lf 9297933719155262193694) (lf 12416524453) (lf 12416524453)) (node (lf 16711868629) (lf 13288439878) (lf 16711868629) (lf 16711868629)) (lf 3227927)) (node (node (lf 1216014782356905990) (lf 1144021520621748288) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 2023591) (lf 1135012667535720512) (lf 2023591) (lf 2023591)) (lf 6913040483) (lf 3277149)) (node (node (lf 3825410057) (lf 1116976280136253464) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472861) (lf 630578723212591112) (lf 139101174472861) (lf 139101174472861)) (lf 2007219) (lf 107215269789760)) (node (node (lf 999903581552459918) (lf 9150593950447406153752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 745551) (lf 666610817424326670) (lf 745551) (lf 745551)) (lf 70926889492541) (lf 1135014318951071772))) (node (node (node (lf 11074183301) (lf 1144009972192886830) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 9150593959243499175976) (lf 59926403915789) (lf 59926403915789)) (lf 745555) (lf 3326245)) (node (node (lf 1543675923) (lf 1026937276360065108) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 9298167937122211463254) (lf 12416622745) (lf 12416622745)) (lf 16443547845) (lf 3244397)) (node (node (lf 120407194837147) (lf 954857688666898476) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (lf 7852564565) (lf 878287699444989976)) (node (node (lf 1297089473536032792) (lf 6641602571436743295004) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1925259) (lf 891790798927478798) (lf 1925259) (lf 1925259)) (lf 115457138711704186634616894) (lf 1026927928028200990))) (node (node (node (lf 13355901063) (lf 1135006071473012788) (lf 13355901063) (lf 13355901063)) (node (lf 417811) (lf 9150449846254446313516) (lf 417811) (lf 417811)) (lf 1567305452923551772) (lf 3424567)) (node (node (lf 83418980732527781374738436) (lf 1144031962425442390) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998078618) (lf 1112496869495832588) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16711999657) (lf 3375481)) (node (node (lf 237589) (lf 138548129792072) (lf 237589) (lf 237589)) (node (lf 106115624304824) (lf 6051198665889813790732) (lf 106115624304824) (lf 106115624304824)) (lf 974935) (lf 1008889888743620632)) (node (node (lf 88255274414894044026257412) (lf 9297942725255005323292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972559) (lf 7231862351899992031258) (lf 14966972559) (lf 14966972559)) (lf 3162371) (lf 1008898684836642856)))) (node (node (node (node (lf 1138823) (lf 1008913530458210348) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 9371909845535072895004) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 107764756545596) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 9298113871936450363438) (lf 1515699) (lf 1515699)) (lf 9371954918371161194702) (lf 3195211)) (node (node (lf 10268893319) (lf 1117019164512288870) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472891) (lf 1048627) (lf 139101174472891) (lf 139101174472891)) (lf 69826438324327) (lf 86871083409438)) (node (node (lf 6375596047) (lf 7895981166252251250712) (lf 6375596047) (lf 6375596047)) (node (lf 98531217821735768226848834) (lf 108861046964236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980599003) (lf 878307490923020316))) (node (node (node (lf 2483134469) (lf 963865987097739310) (lf 2483134469) (lf 2483134469)) (node (lf 3959808045) (lf 774711499716657192) (lf 3959808045) (lf 3959808045)) (node (lf 16711868569) (lf 14899069022) (lf 16711868569) (lf 16711868569)) (lf 3162395)) (node (node (lf 96217938927759) (lf 123158389325896) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543157) (lf 1144030862041055304) (lf 4362543157) (lf 4362543157)) (lf 15772459235) (lf 3211615)) (node (node (lf 10268893321) (lf 864776900026302492) (lf 10268893321) (lf 10268893321)) (node (lf 139100905906333) (lf 7305577260705321746440) (lf 139100905906333) (lf 139100905906333)) (lf 2056371) (lf 116561319952468)) (node (node (lf 4362330141) (lf 9372062965723380514840) (lf 4362330141) (lf 4362330141)) (node (lf 1679555) (lf 90169483231246) (lf 1679555) (lf 1679555)) (lf 114852675792889672658419772) (lf 878294296917508126))) (node (node (node (lf 1006706695) (lf 98965375221812) (lf 1006706695) (lf 1006706695)) (node (lf 12617883788) (lf 9372062974519473537064) (lf 12617883788) (lf 12617883788)) (lf 14967070931) (lf 3506473)) (node (node (lf 82814444134824463330082835) (lf 1117009268907638868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711688377) (lf 9372063005305799114848) (lf 16711688377) (lf 16711688377)) (lf 1099004218327990436) (lf 3162479)) (node (node (lf 8043618172539944263818) (lf 1144008873016803372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (lf 16712114405) (lf 774702708119928856)) (node (node (lf 811043) (lf 7822194192156302082076) (lf 811043) (lf 811043)) (node (lf 13758931085) (lf 7231817312605183361044) (lf 13758931085) (lf 13758931085)) (lf 140204243140798) (lf 1144001176099864606))) (node (node (node (lf 40134925950983) (lf 864793392365174842) (lf 40134925950983) (lf 40134925950983)) (node (lf 1466515) (lf 1008900880974020652) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 3391803)) (node (node (lf 99516071190675) (lf 1035951072684589152) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026781) (lf 9932529684) (lf 35738222026781) (lf 35738222026781)) (lf 2039977) (lf 3473785)) (node (node (lf 4093878293) (lf 1135023663994601556) (lf 4093878293) (lf 4093878293)) (node (lf 565315) (lf 666609717912698892) (lf 565315) (lf 565315)) (lf 2023639) (lf 1116999920173121560)) (node (node (lf 125906229436579) (lf 9150422815860589019164) (lf 125906229436579) (lf 125906229436579)) (node (lf 1843345) (lf 122056126218266) (lf 1843345) (lf 1843345)) (lf 3293443) (lf 1116985075893731368))))) (node (node (node (node (node (lf 155655) (lf 1144021519011135528) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 954848888547246108) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043744303020015894674) (lf 999883787054333978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3514795)) (node (node (lf 84122371432583) (lf 1008913531397734458) (lf 84122371432583) (lf 84122371432583)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 105785658228184424664186958) (lf 3178821)) (node (node (lf 6641530511650192507012) (lf 1144037459983581280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860077) (lf 12616958003) (lf 68723570860077) (lf 68723570860077)) (lf 909419) (lf 3391869)) (node (node (lf 103914386137229) (lf 1135032460087623780) (lf 103914386137229) (lf 103914386137229)) (node (lf 1859779) (lf 6936669403027247153164) (lf 1859779) (lf 1859779)) (lf 1693423836756623416) (lf 711654512359882780))) (node (node (node (lf 1335435) (lf 1135001673426501676) (lf 1335435) (lf 1335435)) (node (lf 10920724715757726105608) (lf 9150611967044938924060) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104419007622332438) (lf 12617515068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293455)) (node (node (lf 95118293082253) (lf 1026927930309902400) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3359063)) (node (node (lf 14429708439) (lf 1135043454868357240) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021037) (lf 5460866824533992112136) (lf 139100906021037) (lf 139100906021037)) (lf 13503584176538449985582) (lf 95667176431662)) (node (node (lf 105014032031887) (lf 9371720692151699734552) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035945575865442498) (lf 882782500026875916) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846250171) (lf 1008892087766876188))) (node (node (node (lf 9463472261) (lf 1026916381881040942) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9150359772062875484200) (lf 1417261) (lf 1417261)) (node (lf 136354475983060) (lf 882808889648119868) (lf 136354475983060) (lf 136354475983060)) (lf 3211553)) (node (node (lf 7600842271574581174410) (lf 138547794247752) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362543129) (lf 1135043453861691464) (lf 4362543129) (lf 4362543129)) (lf 64328745918533) (lf 3391845)) (node (node (lf 828746454143238280) (lf 1116978479159509020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9298023808193998979228) (lf 693629116653715464) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8389599349) (lf 126453502009446)) (node (node (lf 4362313753) (lf 6346436651858344083484) (lf 4362313753) (lf 4362313753)) (node (lf 1794255) (lf 108861181181966) (lf 1794255) (lf 1794255)) (lf 16980541628) (lf 864777999202385950))) (node (node (node (lf 9597689991) (lf 1008905281906409524) (lf 9597689991) (lf 9597689991)) (node (lf 12752117902) (lf 9297942734051098345516) (lf 12752117902) (lf 12752117902)) (lf 1126021967331868826) (lf 3326251)) (node (node (lf 7748434236364146507923) (lf 1008923977362178134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 135798813736968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208400242012120989734) (lf 3359091)) (node (node (lf 1946378253) (lf 1135009370343440442) (lf 1946378253) (lf 1946378253)) (node (lf 17114325179) (lf 891787500392595464) (lf 17114325179) (lf 17114325179)) (lf 16980549813) (lf 878300893584719896)) (node (node (lf 29140078370853) (lf 9371720694350722990108) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989263) (lf 108861583835156) (lf 6375989263) (lf 6375989263)) (lf 70927023808577) (lf 878297596123529256)))) (node (node (node (node (lf 548883) (lf 878300894926897196) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 1144000075715379228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5704818709) (lf 11006738468) (lf 5704818709) (lf 5704818709)) (lf 3227913)) (node (node (lf 756683911430455428) (lf 1135009370007896122) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915996881045) (lf 9298167914032467279916) (lf 103915996881045) (lf 103915996881045)) (lf 140202833862871) (lf 3293509)) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 13289021510) (lf 68723839311925) (lf 68723839311925)) (lf 68726792478765) (lf 3441023)) (node (node (lf 1302559) (lf 1144052853481914492) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 90169349013516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523849851) (lf 878296495806578716))) (node (node (node (lf 1597603) (lf 810743599766863918) (lf 1597603) (lf 1597603)) (node (lf 1333096278779019272) (lf 9372062967922403770396) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14967038103) (lf 13154238532) (lf 14967038103) (lf 14967038103)) (lf 3227925)) (node (node (lf 7527046286980775231620) (lf 1135012668542779456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564823) (lf 1144016568389795898) (lf 1564823) (lf 1564823)) (lf 1056865) (lf 3178845)) (node (node (lf 1677910025) (lf 1144052853146370172) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472885) (lf 8190984947447971807240) (lf 139101174472885) (lf 139101174472885)) (lf 2056437) (lf 102264246198330)) (node (node (lf 855771350710796430) (lf 9150395792063801491480) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 81373390077966) (lf 40136939708425) (lf 40136939708425)) (lf 8658067579) (lf 1116978478823964700))) (node (node (node (lf 10000375941) (lf 1116999921649516590) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 1144006672785145896) (lf 7315365933) (lf 7315365933)) (node (lf 136354475966616) (lf 999907977518104646) (lf 136354475966616) (lf 136354475966616)) (lf 3178789)) (node (node (lf 9731940489) (lf 963886877818667092) (lf 9731940489) (lf 9731940489)) (node (lf 8120639513) (lf 9298167936022699835476) (lf 8120639513) (lf 8120639513)) (lf 15369789637) (lf 3539303)) (node (node (lf 10404369013426501156891) (lf 774711504548495400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 103363220307976) (lf 4362592287) (lf 4362592287)) (lf 8389566565) (lf 138551552508028)) (node (node (lf 1297089471254331416) (lf 8412471988117571960860) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1925315) (lf 9530507278) (lf 1925315) (lf 1925315)) (lf 70927023595583) (lf 963857191004717086))) (node (node (node (lf 10134610055) (lf 1035926879670681652) (lf 10134610055) (lf 10134610055)) (node (lf 434227) (lf 7084387488397454164012) (lf 434227) (lf 434227)) (lf 8389402653) (lf 3473717)) (node (node (lf 46732801155093) (lf 1117010368419266646) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261234) (lf 9396215820) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504023721) (lf 3506547)) (node (node (lf 1946378253) (lf 1135012668878323776) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 74775381524488) (lf 1581121) (lf 1581121)) (lf 991351) (lf 107212584845336)) (node (node (lf 88253503491431971867082756) (lf 8264925057125391384604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695887) (lf 9933160468) (lf 1695887) (lf 1695887)) (lf 70926889394241) (lf 878307491728326696)))) (node (node (node (node (lf 1204357) (lf 107213927022636) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9298113862040845713436) (lf 1368103) (lf 1368103)) (node (lf 16443416773) (lf 882795694166409252) (lf 16443416773) (lf 16443416773)) (lf 3244301)) (node (node (lf 1155211) (lf 105562444988480) (lf 1155211) (lf 1155211)) (node (lf 9002839869819446395028) (lf 8265006131814288850990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610245099679) (lf 3227975)) (node (node (lf 84023517438318590189256710) (lf 1144039659006836836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115557187765) (lf 1466478) (lf 106115557187765) (lf 106115557187765)) (lf 1639378441399517228) (lf 107212585435160)) (node (node (lf 2080563215) (lf 7822176175558769311768) (lf 2080563215) (lf 2080563215)) (node (lf 1026932878448541828) (lf 738667313292935180) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523833403) (lf 878300893853155356))) (node (node (node (lf 2483101701) (lf 95666840338478) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 1008893184392626206) (lf 11342749833) (lf 11342749833)) (node (lf 14430150809) (lf 13288456262) (lf 14430150809) (lf 14430150809)) (lf 3375385)) (node (node (lf 1216014783430647814) (lf 116561319460936) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023575) (lf 9150593972437638709312) (lf 2023575) (lf 2023575)) (lf 7181475939) (lf 3293533)) (node (node (lf 10330428896601853558792) (lf 756690508969213980) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996946589) (lf 78074452492296) (lf 103915996946589) (lf 103915996946589)) (lf 2056439) (lf 9664815176)) (node (node (lf 999903581552427150) (lf 9298167903037351002136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 876623) (lf 666610817558544398) (lf 876623) (lf 876623)) (lf 8658067517) (lf 1144000076588236828))) (node (node (node (lf 13221666949) (lf 1144021519413788718) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 9298167911833444024360) (lf 59927477723149) (lf 59927477723149)) (lf 1007707) (lf 3375401)) (node (node (lf 1812111379) (lf 1035944471856726100) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 9298185957018279116896) (lf 16711622837) (lf 16711622837)) (lf 16443547813) (lf 3260781)) (node (node (lf 120409073901723) (lf 1008900884195442732) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9127690248) (lf 8523341883) (lf 8523341883)) (lf 7852564533) (lf 711652313336627224)) (node (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226382986) (lf 999877191192526862) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 140204511772894) (lf 1116999920575774750))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (lf 1567320846489042972) (lf 3506487)) (node (node (lf 83418980840616371656237074) (lf 1144031966183538774) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1548349) (lf 135799082156044) (lf 1548349) (lf 1548349)) (lf 2040037) (lf 3408249)) (node (node (lf 237581) (lf 139647641436232) (lf 237581) (lf 237581)) (node (lf 12953567420) (lf 81373255860236) (lf 12953567420) (lf 12953567420)) (lf 2040055) (lf 1008913529116033048)) (node (node (lf 88255274414894044227608580) (lf 9371729701549977747484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695889) (lf 103364428267546) (lf 1695889) (lf 1695889)) (lf 3195139) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 1026915282369413164) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 8412724189696705167388) (lf 11745435815) (lf 11745435815)) (node (lf 52232641470535) (lf 108864268189756) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 147336437276676) (lf 963875882702389312) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564857) (lf 9150593962542034059310) (lf 1564857) (lf 1564857)) (lf 8265145767599913156766) (lf 3260747)) (node (node (lf 14429659287) (lf 1135033559263707238) (lf 14429659287) (lf 14429659287)) (node (lf 103916399665325) (lf 1466496) (lf 103916399665325) (lf 103916399665325)) (lf 69826438324271) (lf 92368641548328)) (node (node (lf 6375858207) (lf 8264916047727113371672) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 122055186694156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980598971) (lf 85771235688476))) (node (node (node (lf 4630618117) (lf 963877534318641198) (lf 4630618117) (lf 4630618117)) (node (lf 3959808035) (lf 7822194198753371848744) (lf 3959808035) (lf 3959808035)) (node (lf 16711950549) (lf 14899216478) (lf 16711950549) (lf 16711950549)) (lf 3195163)) (node (node (lf 113810124972175) (lf 125357412614216) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 1144031961552699464) (lf 3825639465) (lf 3825639465)) (lf 15772475619) (lf 3277151)) (node (node (lf 101715094446217) (lf 85771571232796) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084401006900703232156) (lf 666607518889443336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1859763) (lf 117657408987222)) (node (node (lf 6509813789) (lf 9372080980121890029592) (lf 6509813789) (lf 6509813789)) (node (lf 1794253) (lf 738668411462385678) (lf 1794253) (lf 1794253)) (lf 16980590836) (lf 783713205909569566))) (node (node (node (lf 4764803079) (lf 107214463893556) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (lf 16846151899) (lf 3522857)) (node (node (lf 10134659219) (lf 1135023667417153620) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 9372081019704308629600) (lf 12416524441) (lf 12416524441)) (lf 1892455) (lf 3211631)) (node (node (lf 8043618171440365453450) (lf 1026916382216585262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 8191237149027105013768) (lf 12953575583) (lf 12953575583)) (lf 16712114389) (lf 878296495538143256)) (node (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 693635713723482132) (lf 6375989319) (lf 6375989319)) (lf 70927023841401) (lf 1144021518340046878))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 1026915279751938092) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 3440955)) (node (node (lf 99516339658901) (lf 1117015862219309152) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311931) (lf 12013699092) (lf 68723839311931) (lf 68723839311931)) (lf 136354878750888) (lf 3506553)) (node (node (lf 4093878285) (lf 1026943870007279712) (lf 4093878285) (lf 4093878285)) (node (lf 581699) (lf 666609718046916620) (lf 581699) (lf 581699)) (lf 2039929) (lf 1134990678310223896)) (node (node (lf 99517413531813) (lf 9297996768450533867548) (lf 99517413531813) (lf 99517413531813)) (node (lf 123159128408208) (lf 10335649818) (lf 123159128408208) (lf 123159128408208)) (lf 3318163) (lf 1116999921246863400))))))
set_option maxRecDepth 524288 in
private def p21382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316460a856310ce1e9c083821111f203ac0f58bda8fc332dc4838c97194d09b62e182070bd6179449587e104da32d4415833319391f8640087e1192f0ccc2e3426d92560d8410385eb0b8615bc04d82cd192e209c3bf8b4d10a2086465f8cc104da330c31b86090ce20a6c1a9888f04f20c641764cc38136025c09b81c901d206243d9426d813609b41378271124e223c19582ec998301fc4634cbf8226044447881b90fb1325e658892a965715e4595492b840e17c42f285c311fe204c45985990b8a0cf464b45c3840e24ac65385c3197b22cc2f889068b87081c49588ff0b320bcc3fa8775114632ec43385670b860cec0e387a68df31bec37c4cbb8616246a179c20711fe026c2f887ed1976216448d82f706020bcc43e4cbb8b3232962b385be96530db4215849e9257081c6528b2906ee0bdc4958cb719730b4446748e58226044447281b90fa132de65a89070bbe240a65ac5eb0bca24ba652c20706ee091c0138015066a0cbc1058ca5196200540128107196632dc2f28775196a219a65bc78310f232d607581e717b532ce3d385e50f6d32c62bc836116552f6e04d809717b605bc5ba4ca5840e1fd42f2880506c216646524caf8136025c0c54c15866a0cf460a4cad83861f1a655c7e50dfd32a6180891a994f17942f388a2994b2014651c5790bb1230e04d8279118532861178585193f196c37286fc993b025c12e882a91db09dc168829491af23b42f285f111ae22ca64cc6030dee161264bc76b03921e6a62cc32f0672305640985f110352ce611e883296531fd42f588009257246c493c8670bd621d248dc2cd0ade09bc2a681e7121f1614142890b91161bda47fc8ed120617b445148ed8bd617c445741b586be06ba0d8c1b1055e06d241bc09b012e20da474c7050c8d236e29c85be83730db40dc48d78b32170a467c36106f1230e1ad82ec8373026c04c8127037122ee19785c68c731c2431c46e78c121b9c29548938c72222e384866a90e30a8c14f809b013206ba42ac5a50bb52136304867105351b2e38686ca90932154415823d1125211e19a818a907b15ac14b483b887a127a41bc16902ee2dca404c09b012e202240fc16502e62ca2406c17b02da2e22404cb3902ce2c9a3f2c6070c7506e624d81b88e3f09e446d465d84f215e42d2854287630a9c2a1432184ee0a4a14bc277052d081e5a68099012e081c03d832101a21d22190c65d07fa1cdc22283fd06420ec232ec3cb078601ec04c80970cb91a662cc85be8cbb03441ff43b38eea1dfc2f7876a864301fc38a42678b6630b2103c097004e005447f82070b1613dc2c4826704ba096c0f1821106560ce419087ed100217bc3fa83b187fa1c7a190c01d002a0c8410c87e5011e02441fe843d08862024115865d0c0e1a641d888c70bde22ea1d8c3b1076620341cd890b0716235a406c8e90716233a404c8af114611ac44d47e581322cdc1308b58864320cc42885ef10820ff43934267878600540148397003a0f2c1d58027041e0c8441b87e51092211c40481e904ce024421e8443107a20ec1cd838b18290c8600a8027041e203419087e0901b0054013820f078600a41cb80990642207c4068bbd04c23042406c32103d6203413b8297109a2d442648b56909b007400a87fd82820242190c09710e1081e47f80970ffa246c46184ff109a08641038823064221c664c877b8492092c5d04321909a208c04d8027002a082c13b8321047a222c17682f305e20d6c493892b0bc622aa190c823109a21c43d783210ef521c613b8823109a058c43888ed11560c5c3bd48ed924e026c1b785e3068624ac46dc5a518b121c642683230ef708f44454207812e097412d82f703c6081c438826f057e08b432c865d0c06181c3358699050a0a0c1d885530ab20e6c49388db11da0cf421b87af01d61dea47fc4f109da243c64b88ff19370ff43a4490f921e1ff40138015041e208c0f48c99812e303e6078251171d325e04b8027002a097412d821106560ce445585ef124d325612d832b0421324e1cd838b18512d761cd8b5c969b02641324b2b8b321762133c097165609445a6426584ca0ab413346318dc218c22e3c5c70a5e1712179c2790b3e0bca1bdc27905d90dde1bd829f06ed32461b085da991f025c02780aa991b10b41d44c8b8daa1a2e379868a885315d42144c5780a6315a1d5c3830755322604b805307ba02b20a9c92b11fe17a445541198236046424f83d30061031604c80c482430f6c04b83eb070601cc06583a900620ffc0558c5f018604840a98369092312440d94c63812e318a2fdc0a10c2e17ec345838e990f1864642c6e10d69320e1be84c9071d19961be84c9008a0e3a2ffc5ff0cc93206022837d071e07d434786538d82194a331c7050cc531fe05b8c6798ce198a630c03d18c2028263ec2db06f131ee212852b0d5231e638486e88d271c0c3494c77853619a463ac70d0ce131ce09881ce8cc31984381861298e3018c05b4c6f846e023a636c36d0b32316a635c6130c3f1c0c30f4c698e0618f2633c7050c41319636c86c10c35318e1ed80ac98c307cc30b86518de6194262fc3ef01893176200842498b715e424985da98b30d9c17a42f186ce16941784c5787ba0e5a62ac57909c7088c275411f8862047c2274201896a138a0fcc1f9040200c22c0c56f0b01) (ReplayFast.packedGroup 6 0x81c13688ff05ea32da211c175106d09b608782070136025c13681890136026425881b10876110407480ff0846152c2a688608847108c2b784270fd23264143c26f0136025c143442788460f2c00e8029075215bc29487c310c2217443281150802161437a86f70c12180c35386a518ba109c2088485075e0e6c1c5887910de21ac25d8c55105e1d7610c88f88a5309bc2b7809b012e161437b8603050f19ac14382f70315108e16682c30fd10d26137828684db043c21d8441040e15bc13687890f421e94166854b0b0a1bd430486a7069211f462e8529022a1e1a1a4c10f088209b43d0843b0f4a1004103854b0f120b342b7879f0b0a1bd430486a70ce2108c3d983490736177c3d687b70af60d842ee46ff80f6051a136c26d021e11041038099012e009400a86ff0eba20dc0a0810d0962034404c86070b8e099419183390e66179c424476591c2179c44d46078af2181a3b0c7090ded1d7613688370dfe009400a810f088222ec08646ff84da043c220883702821bfc3b0873a8dff081c37f8471115e179c3ae8927037a1f6237fc207021e20dc0a086ff0eba177c3a687618132025c068475d88e224ba3acc7090d491bfe0878143119d09b613681750f1109b6087843b0882081c2b782cd04da05d43d0879f0f4a152c2c286f50c121a9c338c4010ade108c1cd87ad0af614a43c3811518ba11f424287b70c0f16642eb4529813602640d8811b092606bc3db835f0bce1e6a211c09b0132109c211811508fa06c43c3426d821e09b410343498f6617b43cd426d84da17b42ef81750f6e1e6c17ac2db119d09b60ba87b2821f081c00e801504da0bd408783490a52181c2ef88010dfe1ecc04888c700fe19c440446ff8136025c0c446078692026c04b801d002a201449785470c0e1bfc04888cb00fe19c40c487b68ce3026c04b881e8c0f026c04b818911c224bc23887b68a53081c17a810f069209b4012801501d214a4402892f0bda151c45986710c0e1bfe167856f0866232c47a807f0226161465581368ce3026c04b8025002a041c43c818b05ee0cc431dc91b105514a610382f5021e0d24136809b012e009400a85e70bbe22bc400852910ea041c0c582f70662246c4134529804a005429486078212170e19683768a53200407482cf0ade10cc46388f100fe044c09b86370c76182430386a70dfe16142948549084e244c1cd84ed123d0d263bf85df0f05043e1038025002a1d843e2810f069222ec08343498f761d943ac837705ee0ccc3ae410f8ec20d243dd810f0f8a20cc03f885d0fc21e7a1a4c7610f8a009400a810711761d82087c207059e1d841368025002a170c3e2810f01d2041c0848137065e0b44219837506be1f3a087c761040e0b3c2e187c5013602643dd8349026e043c0888837036a1e1a1a4c26d0ec2081c3e2889710e20d7c1ba82f706660d240ba86710f29225e44b83fd0e31225e07581bb0f85170e10382cf0ade18ec30386ff0b86211e2a585848b871d842e187c5004a005408487a10f761f8443047bb84ee0cbc16885670529170e41982070ec20bd413687c5059e170c3db87bb11761f8443c45c38b861f1604d8097108d170e45d863b0c0e1bfc167856f0f8a170c3ca47c5886618ec30386ff0c6e182435382cf0ade026c04c8025002a22ec08387e110ca044c2c285290f8a109423e81b090671d8404d8097004a00541a488bb031623923e2c43311761f3c3e18865090a10923ddc0e90ade10cc3e2476185ea09b4103856f0ec203a43df84330f76179c16488050f061f1646588f500fe044c09b86370c76182430386a70dfe16142948549084e245c1cd84ed12451eee459876b0f761fb23dfc09b012e009400a810902160cec0c547bb859e15bc04d80990866225c44f807f022604dc31b863b0c12181c35386ff0b0a14a4212847d090a06c43e34761813602643b4876b0ec21f1c3b9c4b103611da604b809b0312179c3c181c70f6d0d263ac8025002a0cd419788e485eb081c136834905e91d8604d8097031206ec3cd475d92361d72338c91b0f150d262cc8b4d1962249c1a487bb0eb10d262cc85791656175c247836b06ce0d2465889270ade0b343b485850dea182433887bf0eae1d843b98219022a0a6a3dfc5990af2175c24789270f9e0b341b58349124e15bc2c286f50c1219c414d8219106607043df476984e221f43b481c10f891eee3f681c10f752d362a285be85eb0bd41368b4d0efe22bc0e089270fb109ae1b5826a969b09b410385ed12570ff439948f9859a15bc65047278e9a17b439947238dca196a17ac26d11f20bd41fe872285eb09b417a83fd169a1c9a17ac2f50e5f026404b801d002a024406842f586c20bd411e872e924f026c04c849303610bd604d82790b4a0bd247cc099012e007400a88f90122034438a48f98b8a081c00a802506560cc4083831906c22d3447c837910e2249c3e181bb0f29249e167856f04de15343f087910f321e1c10c835302220a6c33886090dea161247cc015004a239608387e90f121f8607588368f9f044c08887ce8b8b025c12e45c38a9a1612136c207012e170c13687f50eea206c16687e111ca17145a6884104320974481854711fe15bc17b832b06620c6449387a7110a09bc075835318ee0a1a2e2c81b0fc21dd43fa8027004a00542cc85c50b7e)) (q (ReplayFast.packedGroup 6 0x1341cc415384ee03fc16a829480531a8c1dd40278de6183a012c33506ed00560128099002a00a4132885106ee1d243d983310636209c11e888e802b00a400a8027004a22bc481892f0bd2189a087c7050da5009e39f8026804b009431340278e76189c00a83d30796128c39587d10f8e17a43ee4015812e005400e8099004e043c14381b50372034438e8090821f249c1fe86090e65009e3138029004e0ff4012874c804f189c014810f004e009445740278c4e025c04c80270be203440458206821f189c0148025120500a62d6870d02a6043c451802902a61c3408788a3120e178c313410f855e043a0a9c10f02a60abe16d873682a7043c31385ef0bc2054c38685ad07a60f2c3e382af10761caa0a9c09b0132046c38a81af06da22ca087c70d021e0ecc0a98626850f0ca445182870ee90ca63a883290ed51d460e58cac87671c3408781b5002a007404b809901a2024438e81b90b5a189c01483b3195a228a38ec4fd089906d60138732821f1c342d687510e3a06d4467862705b2043a38ec09b013206c4395871c836b0f4c04d83cb0132128c0da849c8ea3025c00a801d0132034404882d90e6f233c39b41b5885e06d239bc70d07a60f2c313871509461cac3e885e10fb91c3639b873f0e191d2604d80970e8f05a40bb8b8485cf09c40a582e68e8309c4173473f813602643b947158136026438a473b8e6e1c361fe871c8e171c34385473789621cae04d80990e562ff40c98bc88e57026c04c8195033a2ee2157c8ff115509ae157837882a7054c27e826a8e4f035c0a646a78cda0282313c09b1806116404b8ba502de02645e781930e4e1c1431086270002001c353462781322f3c31380b48e4f11640b786150c7e027c001814c8e331884344c7050d111c561af8379054606ba353c09f0cf7053463486128ce3027c1c6866d8c3a1a0c348466b82de027a313c099179e108e1f48c448053172404c802904d62f3c2118c4507d2141c13085270dc61b0431380b88847026c014826b180602640c98bce823331ac05a402988460dbc01389270c1210ec22284f30796007401483a90e6e1cfc3a3874907361c9c61c4027813600a40138015003a0f2c04c866b0362126c1b681af02321d040e587148cd71c740e287408c131c740e087148c0f0504046442389fa108a301c6fb0cd9161e0778348891f1c3433d44238132025c06883fd011611340dc82870eea0ca60e28756850f07040e587d084db15bc2c34025804a09b41fe8736804b09ac27e826d19361c6400a826d004a0a1c16482c312561f141bb832f021a108c3ca42878e3209b41358025002a0a1c21d83290f8a0b64084837906ee108c1ae835b06661dfa194c26d050e10ec38c809b012e1efc21181890f361da42478606850f1c6413584fd04da009400a844b07fa0a1c194878706ee0cbc3354329804a00542e485990ea21bd46528609021a1a9c21187a10ce21e92143c26b04da1c6427e844b07fa026c04c80970f8a062c0c4833d065204ec143878918da06bc3b283690c06179c3c18b3910f9180e2a5809701360624074818b06761d443b08878850f025c04d818901d2062c19d873f0f16179c3a8873b0e561bdc2a58603050d1e2e08a809701360624074818b067615bc44d88590a960a1c30186a90dee317424287508f13025c04d818901d2062c19d87c70f961f0c2f3854b0ea21d863b082868eff1e443cc823d0f151d462b787510b322d342c247518ade211c470471984da1104135878907fa181c27e8025002a1d243a885e70e661f141bb832f0efe1c623c4c4b104d91e1e39987490bce1d423c1c8130bce208a3bfc107084519ae08684230e3118ee5bd816717b9176648583488b8b15e424785db055e10c21e1c26f0a9a0f0a260c42d093d109e2b185be87630d7c1bc426d84d613f42e38025002a0ec42b28567089e09b419a810d084e108c31d442785be233a136c26b09fa0ec42b281530a5a113c16f85670b8e14bc27c809b012e009c00a85d9055a09b419e81890426050411d43c38ade0b0c48743b180520f54013826b09f213cc26084fd07860a9416c83b102a50f0e13584fd07860ac42bc837902a50f0e13584f909fa171c01380150b8a109c0a98333066a084c31d83c30cb708ec302c2ad06f10f0e19a83c309f200540148397003a0f2c27983ab09fa0f4c0128379055e0d7c251860508461054086463b99661eba302c431089a111c0a0841a884f00a41ea802704d613e427984c1076316642ec84270761171601483d5004e09ac27c84f3098213f42e38277065e054c2cc8543084f16641e983cb0c0e2ca42ec42f389f2084a136c025002a043421187a70f3617c43d74153884e054a135c207021e09ac2f885c504da32bc179856511ad0bce44d846d0f3509b6087820704da1714213826b0be21fb4302885905e63162302c2f7059a15bc04b826f0a9a246c2c288130dee180c335828503c6096a2e2c20704d6043c65888bb0bca20141bb887905ee0ccc31d426b821e09b4103826b0b8a043c45d826a8b8b1fd44338605118617144428ca91035181617b83331236206a135c20704da1fd4166810f0ade025c21388a30b3209ac5a685850dfa181432d822903c632944338cbb04b6206a294c29b18ea195a135c099042e08641358840884f329c65e410f821e) (q (ReplayFast.packedGroup 6 0x8cc3d9413d828a04f415c4a5b8a0a1462497c45911fe12ac634880092571874194492787ca18d2491c2d5052918ce31986b8923f0e2c45348418956210248bc0e102bd244e1eb815f0b4e0bba487c395072e133c423490b81a60034086827f03e9241e0798080920707f401848ff832a116c0a640f381e617d2433c17310ce225a3ddc1a70f7523d62b0858b0641106620c839491e311640c9882b029923a6010821091cb213432b822e8277050c09d82b891c3063c05a48d79166232e0e7864b0c491ff602487fc918f01dc15c48b387ce22ca393c1930e4e02d2461c0d701e922ce0ce80b4915f10ac20348ab80c60f8c0c988a382ce227e05a8c6b013d226e02e808290f321e404f48978262020a447c4a908e519b633687d889d318c430c43ad89d20eb2432c37d10c92216083856d021121f61ae837290f319b41c748758c42185405047e98a0e07643f448718cea1af2437c02b041d1c161f4870490d7118c2a148678f4e027a432c17b081e0eca36cc6d90e0f184c30f870690c3103c07a485d98d61f2a374c61b0c2617fc30f86e890b3103c1c6485586d6328a428c4cb0d9219da383c3e90e0d212632083ba908f104c20b85429083114c23a483b8c3a027a31ec63d10651fd602187f4906f0abc2fe483381ae05b40a6482f8c3e02d2415c6410c4a02d2413c6210169208e05d8c670485207e28684788c7b18f43ec481b885a0e9a409c621016d20262828674900b18d436848018d5e11d23fac51519161f623f6c3dd00a602aa366c6c70d991fa613082428fc3114c01447dd88b2053a26dc3b908ed134e26984db0a851f6620783908f9f31a422c87cf02991f4622986348f9f003c31a452389be1724291479b81c2056a3c8c033013d1cee28286348e13017405a470780ba1c1613080b68e070fcc03980c88df713c422646f3846e0242378c4a30ddf16941b382ee8ddb001c05a46eb87e601cc06146e9816e0024121411f8afa047a0b5c03b02d517ee1be85fa8dcb05e43c842ed8ae60bb236ec3f1191908062b9820089cb15cc27244e78ae6139a1c6c37d07190e461be8390871f0df41c744258aea1092362c57518b9160e2b785828b0b15bc2c245d58ae217522e9c5710ba50e961bf83a4873b0dfc1ce43a386fe0e8a1d0c37f07410a0e1378282850b09bc142428984de0a221cfc37f073d1a6e13c873a8d0b0fd43cd465f8d0a197a341c6fb0d3518ae37d862a8c031a0c30046678d06199a32ac6830ca9190e34186428c671a0c31946298d0618a233ac7050ce90046382801081bb1b1406e46ab8d8a1aaa364c6e50d911b1e38486e88d831c2438346bb8e121b1a33ec7090cf91a063608680822f1bcc08b45f98de617e234bc6f30d2d18d638186348beb1c0c2fa46a18e061b7234fc7030d7514ae378852a8d3b1bbc295469b8dd614aa33bc6ed0a550eee34f83ba8ceb1a741dd46738d420eea31ac69b07750a6e33b829a8c5719d414d45f78ce60a6a08bc635022d037631580dc802317dc00846018c0200422fec5fd002117e62fc80108beb17d400847cb87c631c20dac38103691f1e2bc8c9082bb026c0ae4159813605620afc09b02bd058604d8160874f0e0c1d340c181320302064c0990191175e2bc85d682b7026c0ad4407870a101a057c097015d02a604b80a8872b0e041ca45dd8af21772073c27d01cd0a5613b829489c715ec27144eb8af613aa1d6c38307590ea61c183a887270e041c9439987020e621cbc381072d031e04c80c681870264061474d8132317a056c097015902ae04b80aa886315f421846e187de1d3235fc38118ad19ee37086be82d705ac06b867b014913061f884c08dc71b0437141e5899e13542a140f383ca03ca2fdc03f04aa13242fd47c580d201ac15c47c399161452308c6830c21025620e812b0891024e049801301291b4e2dd8476842b017c369420d853614ac63c86728033085400c820c8f7f0b4416d81068f77068c15c47b78bb614623d9c239057119e614d86850cf118fe382863e8d6323a435847af87020f641ca479b813211840d4879a8f5b05dc0b48b868f4f183430ac7050c291e961c08059072d1e862d98c468e1b026c38642f184f20bc23cfc8a5116a179445646b58d6a1b84346479b82b6007c06147998b4607ea3caca5b14ae179452f4715876e0ed438a4791876a16dc3c5c4af08ed1e262578ab88f0f09fc08547838542098a38ac5bb0e291dd62dd85168e2b1c5428b46e98dd214aa3b9c151001a09123b5c021041d1da6010820a8ecb008c1eb47618c32192c0ea4757819e0ffa317c6f30c5d18f631e87030d0d1d4610f826285df09e4177474d8132019c06680c28c9b1a0c32646a5870201341cb46398c721a923a4c02d07ad1cfe09581088e77167c1774737870e150a399c4a908ed1c9e1da87268c3b1a0c30e464b8dc2192a395c7050d611c5636b8c8508ed1c36070846102b51b6601980a08da700cc04246a382ce0ca406b867a8c831b8432046718446098a307c4a1014118262dd825702fe145c63280a28bb70abc35b44a584fa09ec01844a198ca145a1e5c6c10db2145a1d9c03f0ce10ca601d8173013d0bb610d8200855f1b0436c4293894a0f1c250428787920f4424f42078af20d9c42a41fb8af2176a0dcc279063e0a5414982ed00aa07ec0708030836b) (ReplayFast.packedGroup 6 0x35fe229848899c3114c1be80290c3a339a2fcc4a919c109ce13a8273007e17e466a4d7d87b2106602b84189af7184c6734c8380aa320a336c03f0cda0ca21d9c37d076531660ba8c5899cb03346724d798956114c678492b92561ae2303c049019a019c30347f589921fd26bbc3eb07510fc61f883d6875b033c1d64d7580ba22ca47fc45308ed1cde1c28736844312c42244121819632fc09086eb044233aa461c16511fd206e0b288c28a470fc4216881b0a460a4a69bc8b31a6e188226cc4d9048935ce21983a69ae30dfc22983df0c6935be1f38c669adb0174699c19d07ce12ac2298d329ad713b440d4d6988a6249a672c0670dc233946964d6781c205626b2c42f093d16f62a785bc8f5b05e43d646c589021b126b1c56d0206248a6b0c1ed050916f62888593060e16f2136c2cd04d91986221810684871984121422f80fe08ba6afc2511845357610c82289ab7154c1a44d598a9a0a1241bc50503b220dc28a4d5786d617723c8c3390b8d046608c87909aab1b0437b4d5386d632da6a7c2d30ad6081414b414d9a9e05326a8c2d70529353e1da80b491db15b408288ec9a9b002c05b4ce586d23392695c0cf1a55352e02486069a6734cc2444d498c521b0a6a3c33106ed2ace0bb80a285d301fc0e18ab285170ba41314235851608d41054d458302323a6a0c0511a81350e02882590159350612c80ae98e705d46394d3f85be08ea69ec2b3047534ee1f8881a832f0f3c018406180c2065c05a4d398282024a0a9c56102a520be41780829a6f185465749778b9625da3b5c0130ed534d61f5806d075534ce3618629016934c61f583fe9a5f11640c9814e9a5b019c3a64d2b808e318a66fc23719070a3c1054a6f83061c323d2c27106aa19e23a4c21b09cb12d42724673833a29ba320c09b08ca0bac3a445ff87c6337a04ac617004e184c349805f07c2020c04a839e848b0f643d241518a0a093c17283bb0ce619042ff8151001a0912640c04519061a3c2ff82af0992076412585051902091428c827f05c616b41a24cbd8962341a3abc047019e0fac65e87569a5311640b4814c9a4f011c68f46d382f212ac22986d29a4b0f641c94c6788a61a7c30f84ab1166067402d8c6699bf1a4c30f806319be02d420e8cf29a47017c1d04d218b42328a239c38d0d6a11ca685c4b107fd1d5e1ed875699df05dc41dc47710761ae2463ccef01451b1608a86c4875b0f6c685407780ee0eb203ac075118d347e1ee83949a3b022c16f81469a370fac1f684309a331c042c24d178282113a08fc11f088d345602f83af0105344e1148c9f0b09344621684469a1f12d41064d0d80e60fcc1d447498e92057a685c0470155342600988e89a0f0fb41ff402b80aa042c01582109a0b0f8c66f493f927e25041c5894492ff25cc4bc838b12fd340e2498a6b86da1772534c56f059e0444315430394d20c0c4ea82f913b10c0e53482fd060629aa537c05d105e0212534c9d714d20c345374cff820633fa680c03f014121e601f887899ff15b414b4cfd80ba02ca05dc06307c602ea67dc06300ba2d4a67cc05d010933de02a81068f8b1f1404846dd8706317436e807301a1046602e811899eb06a43704cf3831e127a376c6ed029933c60bd832919df321c23a4ced88b211da675c36904c533a61ed80cb0155339e01f8cac99cb0234047821f0279338e1f783fe99c3172c24544a18942029266fc063073d20ce22c883299bb1ad423c4cdb8c861ae209fc13f051a041a122c5050489336602f839e99af05bc66ac03f013d207e1be803f081e05ec04f86130c2e186431a868b190a207c1c848278262059406b80f50c5a187c63488269127024421e83a885130a24449813699a713dc1074cd18a921602667c07f11f13336230815c999700c42528221057133262cd859d07ad331e0098021042533162a685849987165c3a04cc1865a0dd265fc07307e603122e9c58f0ba532f603683a908760232595c36b16551a961ec86a4996f16640fd473387d60e4c1ca84ed00260eaa366c4530e651966000809e850f0f240eec287093a0db465141db83b207740ed865885db1b341764cb5857e07ac142822919671c8c337436586ca1e6a32cc22909961aec32c4cb188c206043cd4caf806632b60bb809e905f20bc3054cab82de116423a4ca98776321423945f98bf2185a008c0d70021329e0c980b48cab195436d48678066219a0f9c1d903e532961fa849e9943043c28a4c9d8066145463280a09937116433a4c9987ce067405c4c91803e0242646c461036d1c6601c83e3075e1c2438c838e8e1b06a438644bb8976150a645c04f07ba1062402c8050a2931e602284c9072131de62f884098eb018c1f180b48e7f00e41c6873f0105143e28784768e7f102439f490b872210244854c718d8618a44594c67891210741d44c5f8e761aba121c505048531760368bda98b3103c42c86b51081315e2d984af08f5311e13087ca8c631a3434886310c22311c07a48978086017c44b4c47800e020a60ac07317b70e0c36e48ff81ae23fa5c3c5a5169b0d9c651436586ca057a44bc3af112e1834344885980862162411c261104516e62fb85b90d8d235e0ce84ab11ad2ce664283ba9653210445986290d71209e02e872680230dfc03181930022209a52fc18f0f351ece22b8740828b)))) (q (q (ReplayFast.packedGroup 6 0x238429141dd8c5a1a1c42c842516b621841d78c0318720f6c1f68461096210b41f8849d0b420772212c3db074b033c65e419b9b4e3112099c2551bbd01865d288651c4e30fc5d281730086103c0308b5b075e04c46578c390cda185c69d8bdb098618bc34580130042310c07d8c7909e609fc1088c1280c3103c61f84b107da2c8458e807b18ba30e4621863d1806118467a8bcf07c6018c194866d103e184c26184c70992131422a84570c3e1a4c60986e70d8e31d43e58061046e195c354818f0336109424f83a509be087427f85f7045610d421e8133132d18f602188ab179e1b846dd818f0c7a304a713cdb3174904f6049808f00d604f2712c46508c60792711cab503962b0a710c1ff11e9303e1e383c90b551dee3bd8c0e9c3f0a841598d7d028d382e0268d5f80da0242126c24d1abd37862f38e0a80cb0664032436581c20d92079c03f1bc1037e03480de8083010407949138136244a70ec5a107ad386e6818d57018d375e1f28dd698cf0fac6b5465998ce34cc30986589c330dfc6d24e1788120e4a70ac0570f5d1ba612886e89c2717fc30946f38de6083a46dc56311b61372708c017003e023a707c1eb1837178460d4e0d91d2098a705c5df0bca2ae26efc03f1bbe0292704c17511ad2ca60318b289c0f36440bb8b290d72000430ec61d195924be06b892e87e3118404d838307e131965598c651ba138160c286849c07061c6474e018352128a6ffc4091b21214625b850d0b2221426fec1851a8137ee0c98c7489b7028c30d8619055e321426d85189a3304443d28d189b1f0a14659822c85db15cc25a82ec823b046c08e80c29407177c4b748e9818a0da40614773809623a40484123880a048c07346678c86199c3b9499386c20d6c2d543f380e60fcc1d5427b84f609dc02a8210894b0264252496592ca070c0dd8a0292cb26c40df899292c309e413b896112ca0c144b74c8d854e0aac13c827d02b232346c74d8d88c23632252c067094937e636886af0a2a11d42618409073137b60bc8dec9bef172c5c04849839e35fc34f864488b7092c28a414f85ca116c424814e9beb102468f4df3835203226efcddf0c2d24ae2d984af125611ea250c50704a21282652c46103523292072c0e5115d1af60ca88c308b61af209cc0e1027137c622c81690f15372e2d98dca9bdf05f46f6c5bb08f537ae2d084bd0a1537a649386af11fd12961c0804d0949379e0268ce49bcb092c1288b909bc7203c0f588209bc300f401d8be083e7092c0f946bd8c7e1af42454ddf8d160e424ecc11b036527560f583c28d37280c51185e314490c0e34d837b060514c6298850a8d3727540af89d90d360c3c4f24b699ade2da203ac4611bb22f6c0d580749bbb32340af4d77866e042a417c3e9105d29b60368d76947b28f40f58a6c9bb716dc3664dc78a0e371a6ecc4b10981375e2298dd69a53064c6944dd78b96121a3cdc1830f35371e01f8dc69bab09dc13d820a9ba70db424e44bf870e12fc1eb4db184ee36c2364c5b50d91344e1668d129ba316cc3644dcf8776321423c4ca99ad232a4368838b1b95373629d85be9b97140c289482f80ba20ba6e4c07517b5371e1f486e984c21ba4050486b90d605823e8c3e70fa137160c784c09b87132428c44d189ae13442a14dc182ee1e2e2d9878a9b7f103c5a04dbd8092339267bc28f19ed36ee03380cd18dd23fe25588fe9b730d6c18e869a9b6f05ec250c5b3094136d61d782149b670ca430c8c851b3536c616882b898df012c6374cdb8b16113231ec4c908b218f265fc07307e60eac65f822319d520ce6d78cdb106536be22c840f02da11d26d6c57d0af20a4a6d5c25b068d36a62bb844c9b4f140c6b44da58a060f8431a4c9f8a060f8433a4c7b881a102c63d4631807204c442c840f02ea18c220ac3610bb9038e20a80e2885710ac2a14917832a116c24540e381c622ba356c7a50d591b26281851689971b2426548718302245a244c45b10e21222379c3370421160e02586f2825b13243e14117993e160a06ac27704f60842032c0d500ca04b421081168273060c0af412982360ae206fc13901be04a26d1c36304c521860b480390262035c4304d8d87ea06a46c681608d6314146b846558a0a07cc32a851883ab0754358847a9b431abc3694d9f9ae2200622984ab02ea103c4004d9d855e1462244c19508b6122233ec67d0bed366e0ba8d9a99ef03840c18cf69b37103c4204d9988a60eec33d84ab09111c9e230872699d71bac6758cbe9b2f06046b349038412240a437c01710dd365613b827b0425364e22c816f08ed36460bb884099b30f8466c492788a6141c493414f88b606540a74d8f84fa09e40af4d8d803e030a52fc18314bd362e070818300aa0a3c086486b88ca21aa6c4c01b005e082a393c0e102c10ba60e082e885130b04144401187c600420b2c1650e4d23c60b488f08c7b010c31e467387ce19ca449c06d112524be0b4892e9a5f05a46974d118a921612660c4b11a21209e01a8826827f012409f473387b21cca13ac2d11981037613a80dc8fb3010c3ec4d5985863562662c2c31989330e1ab8cc2915f117445747c38f860e3a6c3c3f5035a0dac0644d2d819a34b2476c32d11d9347e0298d1e99ff0b5467f498d931a25c42f6898e9b0b046c0db4d8386ba09a26c0c2d106f1) (ReplayFast.packedGroup 6 0x12ac09080cb17c61bac0ba8131031e2122303c453095634345e18c2507ce35d40ce86250cf6122c2ffc5cb184d17de1f5837d182a12c42168d3b17b62f0c02d8c23184a140c1f485b90da213cc2788c2706ee171c660844d095e16cc6e88d631572295c56d8cbb155516e630f8635016a114467945098c5235d2174cc6b1165088601f8875116508561bb8c270a12307c0bb83b319ce18646428617004e184c349861f081221945f18879098600fc257809d04422d3c02f821501060ba461084530b710ba6258897f14120ba4068818b035228da110cb0b161236f40a08bc318ea34140ce841d04423082284c86517c6339c3098b0b16120fac2fb8b4f18ba36f42848c208bef02740bb83b310f210242618c270bee12bc25886dd12fd17de6578619190a30842298c270b7337046114539984200fc1be8cad0c26369c61245099ade2f0a270ccaf02ee1d82260c5a10bad127e642842398ae0162099c4c902650e961be8926874312bc02c41f78b6e01620f8c1f7000a07c20e9c5071045066e55582f915710666297853909b9053e08d8493036504d61f787650e99038e1c183eb07ad036e156829f047502561ed8cbc80c3199c36d4059829e30fc258805917de066404a8061029e30fc1f680db16b601645f7804f075e127c61c8687085a2f6c69d8d6b004213cc2788c43089a111c0818409042231e460940db81b6018204ac05917de02540cc40db87b6053c1d28c3e812b01841ed814f187e02541d28b5a812b018406d80cb012a2f3a06dc14f187e12c403083db1a0d02560a78c3f00b22fbc03080950302300c2588c43030e309c2dd83770b8e388c0e94095988601645f78061009e053c61f8b21163a2c7c59183ad19d22d6c5e7803900ba038c0cd809508a2118422f8c03032605a40e9812b025e04d408488850812150c1c684b30d0e1a34348861f18d23214308814d19fa34bc23c8cf901b608642c983530b71074e0c98039105e311204ac06100b22fbc0278ce9179e0eb45ad805d0336053c61f84b100720fb404a81090256226c30585ff187233042788d3a833701645f7814f187e007c06980e1180623c41f18bdb187102560a78c3f00c20eb45ad805917de013c6748bcf096200e41f68409071a1a1c34885ff0c2230e444d842d02561bec69d4061812a30e40a78c3f182a2f3c62e8b5b00ba12c41d086130c3e01840e98c311886108c0cd4095829e30fc25884c1179e2e940bb81d3186200fc04f805917de185c3458ba503a630c401f860716b60ebc1c68409012a3112260c14f187e0fb45d281d3186200fc02c8bef0742184c30f84b1115631d460184b9831e108623087270f361bc21d0cba502ee074c66a8c3083a701646be8bee83370df430981d30c69053e0a78c3907d601645f78b1f1646066c5ad806d1b7a1d5c1d48bcf174a10741a8c3e7041b05dc32c419b80b22fbc6be8c3106fa053c61c8c43041a2f3c0908ba5195e066c309420d80b22fbc6be8c3106fa310c22983e7033a1c24310867503a7140c62241999afa30c2090c04f0241053e02c8bef03322e9462283df06fe114c255814f0196033c5e78b5b00c606746ba86210c4618946be86750d2e19ec618848b075e14741d0414f80b22fbc0cc8ba507b6311402783df06fe02ac6a28e0302c6300c6138507029d067e2298e191b41066602c8bef1afa30c401f83df16422c740bb8ce70c26185c30c86930d3e35c4013864b190a23fc6c885510b22102c0e9818f033a067c0cc8bcf0dc22d6c02f83af1a4636d404181350972086c10641d38b2212ac22983df00b22c8458e8d7f0916073c0e9842106a20b1c284869d0d061b1c3f2870f0bee04dc2e983af09c2348a1c9c461098101861da845108a602d46e28c3e80b30e4c5d2803b195a18646428061186201640268393174a189c3d78dff187d016602c806118622d6c3508663187d1a861ec8cbc8cc70e4c5d28caf0c32321432586130c3e01640308c31095636446ba8c7308122f3c0c783ef018618f600987ae8c6301343d7462780c230c41ec805919790e4e02c806118620f7465e8d1f187e10241c9892f18050e4e0308c3100b20f7465e8c3f09561afc2618d1f08121fb46448247030a309c6218ded0b7614143db41dd90821ac4357405983ba2d6c098803502ea0184618863101962e9419486130c2e186463480270c5e321431e87af00b2304c1c98c0301ae230c61f8c1518720dfc02f89068727018461881dd16b600d4098863101962e9419486170c5e1864642863d0f5e004c00b83d90726192c30983ef07022c7c3138b230cc630fc2558c73031e03243508c3907e6088c71286a99b460582350c06118620e0458f8627164635c42808e2507ad198e1f784b108c206a41eb84a30192168442a463d87de05d40308c3107b20e043138409108203d440d8c3f01a6300c258846103520f5c25181610b422d32318c1dd16b604c40308c31179e034402e86bf1c1230fc6338c39188a310c62384d90c42304c331862d84961fa20eec06118620f641c08627009a1a9406780cd072a2e945e784090652381c3098c3f0c3e0fb42588c67187237ec63a8c03031e11842518deb07ad01860308c3f06fa366c357819b18850186030842503ba2d6c318849f8d42187c1d78c39096230545ed8bcf00b63114621850307d2)) (q (ReplayFast.packedGroup 6 0x6d61bb81b5051e02743bd4215871616f20dac2d5025609fc28f825117d600ec363840f185903ce01d86c6813f0ddc195832d065e0dbc16a812b042a129c34b80f3028e0404147839902ee25244a2893f013e144401e8c1681e70ddc1958215094e0dbc09581b502821b6c0798177013f1d8404f469792b624e4238895481830d7c1ae80c08b7b285c4fc8a150d2e16f46aa8cd08ecb0ddc3b282d5028e0a3c222809d06560cb419787af8ef608323b5c1df052d1d962b0857706ee0cac196832f05aa111421e8141052e012c38c808b03be089c6d8835f052605dc1b3820d04a230ea203c3c70792101a38cc56106ee0cac387c2d502821b6c14b421586ee0cb419782148df72a842368a9c8dd302bc3bd46c187b602ba1e9c4810d81083610686e907a62a3a374c47108de2a1a1eac6e907aa11bc23589ca8dd3294c52b846d13a119ce2f585e115250f5633989cc87a711b4545419787aa065a018c3d3079a00c236ec97d130e0e2c4ba46db846e1dac63742b580e20ad2190c5eb128d0ad615682b506411b360ba8b7a8643026466580c4842b085419046c782f60ca427480fa8d8328a4509846b143d0b9e1aa82e684db1be413646b19282152c4a340c180ce030234bca110bd62852348c5490aaa2852341c9491296177c4a3467b93ee27cc2f289ee845b0b3410c822c8ceb17ac2f08a2e8b0316045058a15144e28b44f1838b0a2230b22c0c581059a1bf437b87230d8208b410c89f113d227d42de89d289031204236846f15a11206566847115ad08560b18481042919ce528847114ad199e2f28a308cc7288451185df1449077e0ef820e8cb30864689462787d2189628186e88c4714444a4461d847a28022dbc5b70f42308a308ca07141a11ac50445ff86be14e2203c4070b56150a113c57906c236c208bc2cd022e089a2fbc35d0af6088c6d84539890a06ba28fc1b5028d14762ef8a588a1f27ec4fe85e5140112166ee8158890311c423789788777095c2dd84da86cf0d9c1dd8a19090a28921ddc483090228721b3c9c3138211fc4e24321842a250c2358940842b25244be846d130108364ef89e508d627720b5c3ab086101a616f8d1d011634f2020c0691842308c02084b1184e171c25785b3130101a623e806907b20f6c60e8c230a722e62034c4ab08a605ac5e183e7041a307c1bf8063184601a45cc81771166188430a872b0cea143c5594069842a2d3c1d68069183a347c204816302d62f0c1068b29183d01a60b5820d183e0dfc5e1819d0956114c1f383670c4a0eec05d806917c6366c357869f0916147c612406982d6083460f8bc3033a0d9c31280bb06fe0f9c22983bb042a2d3c1d681631a56011c255847d0082351469c8d4b02822fdc00f80690642102423a86af18d20904697432182160b4c0ff88f50642112c299843086cf08545a783ad02c634ac023816b1786067425583e70082321433d8d9b108235fc5f18409083a34e46a581410896007c710810a842b05ac5e1819d095611f40208d750c42189430a864b195e31cc5cc8be307b635140d8894d1afa083428e8c1c82d705ac6108453042a2e640bb8367169e32bc30c8c8518461e2c6134367842a2e640bb8b0b1612379c6728dbd183a012c5f18c09081e04cc611421582d6308425584530082085460e87ed00a632240b18247197e307c61185051ae237e210ac04116162c2410a8cbf183e0ebc5a7804719c908561be83db02d630840208c5917c6323c0b18c27184630942d98de882d70fbc020816b17320f6c685416b82d630741ec836682d708545858b090bee2d3c3708ce519ea36f40c7804b17ee2f8c6048459049205aa2fbc3af0bee307a28ec3af183d106630e86b886cf010465e40d7828a04f2020c04101ae033c5cc40d78082035c60f80cd0419035e02080d7019a2f0a06bc419183a00fc0318ce702ee22ac309861917ee187c6428c751166063c6108c2301ae12c423083ed1aca128c0208419183a2c2c5848409081e2f8c02481410e4e345c1b3858b090f05143e244198082033c5cc84d9181201040268177007a32b430c87af190a102461180d798ae309a020c041183e10640688d0d169e30542434041969e10645cc8033195a186432586170c5e009c30981770a3a30741ec8b0b16120dfc02f8d7d17c60634098808109b230246138041095e034c06b81cf17ee063c0ad84511c4a385c67845958b661b3228ec41917322d3c10a80d1075e307c36e8d0d090f121c6104419969e17fc60e80cb0832032c5e1805d00720df458383e3075e18446108453116612ac6998673033a18843118625083e1c6434486750d2e19ec1c68d230916103428e859505d918462588c23184e171c25785b31585181e22f81e48bff2d3c0658bc300ba014c1ee8381012e2c2c5848c8b121e2f8c61181750262235c61083ed096230946648265184e098425785b3154110661068c1e87e3172c2548ac4841b2f0c1f5820d07b20f6c60e8b9919ce184c6b785f7184108365e183f11842083420e8418841b0f9c1f58d6d169e1d5c1068b98883330841f583a900da181c5a743f187d612c4216841907e20e4c23081ab1a42127220ccbc317ee10641f48c2488332f6c02d88f101ae2f8c20c85f71839121e20e8c2508a612ac1f28611173232bc309869f0bfe121a308cd6d1786) (q (ReplayFast.packedGroup 6 0x14406a408992c60be44b3408789360db409381fb0a7610c2036c35902222132008c2d506ee0cbc196832b015200440a3810102060a3c36087ae806309445cd40118152077c044856b06ee0cac196831705aa09dc106828f041200c40438011012e02bc1de83bf06f2240c1af806d02ba048c22340c1807e1a9c1c840118062021c16a801106ee083414780a903be02242b5832d062e09dc1bc82b106be0f4c0368447013e10140ae8ccd07ee119409e406d8806045c073403180220ddc106828f03c20224195832d062e03cc018835f00da007c1e9406d8412023a018c2d501820ddc196832b041a03cc008828f062e027c242801f18dd004616a8377041a0a3c044820903c202a40ef832b065a0c5c0188437032e03040478e110bfe01ac0368159044e0a4c1b380f306f20d7402c8bfd18662e7c5f48bc90a1e19ec01d823f0021065e16a8377041a0a3c01880890ad6021c0cb81fd002a240a0fec3850702106a0cbc317051e15ac19682770806039c08b837882d7303c24e411785620d7c0ae841b08ca134a018c2d506ee083414780a903be02242b5832b065a0c5c1978277022e09b404384470afa0de41af83610efe00c40918405199a05742328d1b027b12ec0b54031841207f42b582771206065c0188204822f0834044820903c202a40ef8277022e0d74223857d0279045e1bb820d03c6078403d80a903be0cb41978116818303041bc4117927624dc4a486b1128e250c10c85eb022d083604482d5028220f2102c5ab0e6d02a604480a91a9e050404480a905aa081432d40a9856a0ddc196831705aa0e24080837706560cb416a83fd01520a3c15a820d062e0e641ea448185620de2203c46102710f560bb81691706092c5c54389828e0eb41c4809e87a7056404f43998762359a1c4c3b102b20ff470842b585aa09b41bb832d073227242208377065a27ac0ef89f3065e27d42a382150dee1d6437e87230dea0b342b7831713d2164c13880890ad60b5415a88f9045201ec0f18147087603a44f684010dce1044259838909b90ad6197832d13ea085c11382b513ed0e6610681df06ee0cb418b832f05aa0de41b0805907320f4c2ef861c87a708f44ff4399847a27f2106c1df06ee0cac196832f05aa08344f289e306f20d844f382b58bbe0162136c35d06f1083622081df06ee0cac18b832f05ee0b541068a4915222a2c539854b06f2233c1af8a95146a165c136420d88e20832136c2e70cfe1be410ac2cd0b09083622081df06ee0cac18b82f7147e2a2453882cd0b26083454685df042a05a4661421584da19fa106c44106ee0c5c1958a7104e2077c544856f05ee0b54113843b0762085c5428a3306aa0b9c08a867c83c302240a08d4e83bf13dc04441bf82ea2dda0dac1770d99027e0bb81e08113027c08182d50112051a07ecba50b662e82044c3770656027c044856d0e1d03ce02880a8811303f41bb832b013e040c68e8cff05aa051c04481df088210dc204812b0762089c196827f052606d40ba836701e62e7a0dac29316ee2fa40bb836681fb0ddc04f810305aa051c19683ac814705a40ba8bdc813f027c1bb832b065a028c08086c0813f03f41bb832d065e027c1fe83d2813f0b54051810101fa0ddc14785d30732027c195832d065e06fc0da8b90837f027c1bb80a3051e03f40df83fd09920cac196832f041a14445cb84af15860e2c56741bf86ee028c147809f05aa03f42e9832b065a0cbc5ca81b587fa08340f483d481fb028c080839906ee0a3c07e809f06560cb418b832f05aa09dc0548215037e06d415a86970dba24fc288816917150ad65c48ba702d2188c34b421586ee0cb4197894512f611c44c341bf95ee2ba42648af4836b359c09c85ff0f760f1c1e682b48147028c1bb832d06560cbc34b82d50146051c1bb832d065606fc28f81b5013e0cbc10a86dd0d9a252210ac5110b662e040ba894483c305d40b48b72836b028c04f837706560cb418b832f06de0b54095827f028e147c38c81bf174e2df40da8043081e05d450980fb0b7a18bc25386490d6607446cd8daf031e2ea46668b8a837f011c05440a386ee0cb419580a3065e0ff410641b5974e2df4207817513b9028e05182d5028e022468e837706560cb40da8445087a06fc1af836103c20a4c1b38c3a836b028c16a814700f6147c68e837707fa0cb418b832f09fe17dc61681e1036a085430841e182ea2faa0dfc5770ac21dac6d840a385aa051c044851f1a3a0ddc195832d062e0cbc13b80a30aee1584222843d052e0de4437820f06c207842038893041a06fc28883d2837f06fc5148ad708da2b420dfc2d506f20d7c27881bf142e283450d8c93145506fe2408a3b037e2b3a240c46d15862b546498ad881470b540a3807b0a3e34741bb832b065a0c5c19784ff0bee233c1fe80a30b0212041ea851103d217542a486590df5175656d846d15a516060da86910a22288c5168a3113a217940f48580836b273c5138a2913e2151c3ae40a386560cb4197820c813f0ddc195832d05aa1d9404f81b5014634740a3807b09fe17dc0bb89e313c2271c4e985490eb9028e04f837705aa0a3c05185d38116196a051c377036a1d94195832d062e0cbc16a81770146278c4f089e513ae1e344e386130a92164c1668585119e1bd44f3870b0bbe0d5c2ea89270ba5) (ReplayFast.packedGroup 6 0xc461644e389c6196448485df120919662f285eb1261138e494892d0bc2240214cc3870706138a118c14b180908ae1188299045507a66f181e703d221b232ac21b11f1148e29188c88c9318ec49885e9120918ee2f785e3121118e62f785f11251174e2e989290be22412311c2cf1a21187649685e31251185602c88b1115a177c2f588b51a062292308cc2f04c22f122fbc371183917561d880c88ba717b42f789008b7b1df42f6876c88071aec20145979006178c40345898af2166439b458181de2f822bdc8c51192177c466454b882220d22a0c541100514fe29f89208a831fbc2f687fe8a7f24742f688a88a7b226446285ed119114d61e783cd05ba264c1ba4525895e2412291c07f0f01147e0ce889e8a2b15b420d451185b209b2287c23704b50886031822089af0b6432d44d388e22272183c91f11390bee18382fb05fe20a2183c815060e22c2184c30910220c4c448430986020c1441441ef877a006c05683310155003600681ee829b1e7443f830911610026006800918d2187c0a644bb84961952135c2a304d505360c9814c894b114c252447388a612a423944b388b220ea252c4a910751236085827d11e90ba6174832882530b7c094442985b2233a208c8530bda213a1e9c17707a50a0e23083f51c0107e61af835d018d045e20081170c721042090c283090a04844d982dd06ee0ccc198831906562b2c5078aaf155203ac22d8669091e07e41d88a38850713f409089b3149e0b2c16e848508522a0c1368a9b05062b2c24a848d155112562a981e7092a0a12141c2cb066a0cbc5078aa901d6079c141849599663572246c23d062e2aba214c42906e9121617b837682431114562848515520484507844308da2af2242c485088a2b1416e844306ea2af42368a0f08d60cd4565448589fa293c15f8445158a0d741af835b153628e45578219088610f42428abd157e1b142ba86ac890b044408a89b3087a2afa214c35d06b62a6c541823d155d0a6e2ba829b0d5610a2233ce1d1945117603f840488b70b046ad444781e203b43b34415882a0d841ea8377066231f41bc82d905ba1cbc223849507fa1132223cd21088e14bc651444787fa0784016801b089e041c0fe442b901a18ea202c55703d6363a201c6f719890fde2f58058847f1cdc26b823e87ab0b44195837287a705d40bc8b78878f3524245434d869a086416288e4874f113c224858908550e661ec8ce28713091c695877a853b093c0204293853a0a4a1b4c4311a36128a1b3c57d1b510d661e383bf07fd04a610f812885f315f42bd83a6856b2b7456f85ed15750aae151829f036d0aa60788348853b0a7453b85df14e90a762f385e315210a4e54a8a790bda2a4a13ecd77021109ee0c38d40847f0b4416c8210844f141422d420d88a616cc4474201843a148410042098a9e164425b852a83f3164c17341e187da0fec1eb41df87da11741eb41978a9e21420aac505049e1dd20a8c3d9072d04a61b48128827b117c24e41358ac23542091c56105ae0a5a090c0ff065a15844914117822604da081c10902160a3c0c54101875e348a014c50707c200a2071cd6f0c25035628183e9005102a60c78522814337d441340798c421854656401d9622007412380a1160a09441278aed0082014403c84f91ba90286588824b00390226019860e80af12ac6bf401d803a0aa41538089003a028402b8aed01522b8458880d5160a00dc0718b0d0f860ebc587812102062bfa071c01d0142015c5768b1101960f6c58b83ef0fda058c02c8d1f07fe102425385b31ba2176c23d40d59622032c1ed8b1707de026429f853d05520a9c0288d4304c6142c6758ce91612031c09a8b0f02c611440aa837f07c2054458140a981960f6c1f780990a7e14f415482a70a82130c58886bf07fe2c342648b0500a2098c2858ce9018e04d4246815508cd02862838b1680af007415482a700ae02261318d2c80af015c5708c9d1621015e588801d00ae12946dd810080af01642618ae1006602240548b0509922c341ec839700ae0282054c27b014336dc57f408995c20074154829d044a13cc11d83f3048a2c3c5868033022e028200ec01d162e2bec06a8ae1011202a436c8aec8153130c58880a9160a132435f8b0c81132bec06a8ae100ba2c5c588850307d2022405b8ca10c4103560448b171622140c57d83e9003a048c5878d3509be13b429280d50d4a1b7c5828b0d0992038a091cb110a06048c586813d0da2145426184c901aa2c1209ec37f04f209f430f8da5017611440c7816108b22c0a091c06316220fa435284c31026038e2818ca081132c5c1308afa803b007458b407980a209646ca401d89e613e409184d904ee01e41f583ab003a331c586837d0112096409e40899622140c57d83e900b214fc29e808916120fec36486d10c6a114428580e280f313cc27c8123046e136415482a704d20aa4155807904fa2bec5868b0f15c204f41d78261012e20e40fc8a6282bb177c2f08a9e82470aa414e823b0d4a048c0678b17027b2bec5868dc715d9048e154829d04761a94153853d194609a458b8b05161a2c44264898512be14844c441178f4e36d2081cb050fea2c3206ac04b01a9040658284c91619022602c853d0a6a0a9c14e827904ee0dcc2e08b090b6a02244b040f38ea6039e2f3874a8153))))) (q (q (q (ReplayFast.packedGroup 6 0x171c19c828f04b202bc19685e71029096613b85670b120ef41c0801b06720a3c057832d105906d612c81b485e715e42cc801d0e6d09660538163003600b40868565046a01642df86910b320a2412c88a4836b029c0b183cd077a0e0400d802d0b8e06d4057832702be196a0b6c38102da2fe2118c38117c9084e17e82308147159c2cf83230b8100c602c80a7046a22b417d8163077a0e0400d83850b8e00c42b2841b0d220ce414780af05e500c62e380a702c60ef41c0801b185a084c2cf80a3067202bc01888248147058c00d802d021a028a109c8dd0b8e029c0b18381005e006c01685bf084e159c4888873021a03c40518327042620940f68be081470e040b183cd005a057c05142fb851224042bc8599003a1cdc2b2846d11b90bce196882485130a2448485e712010a262f885e91259099e47d85f1122109662f288b4814f0cfc11a802f0036029c36d88b10b8e0cec19e825905e6082a12cc2350db622c42e3833d102a0cec42d838111b61b744534203805e006c27b84fd0de5029e36d80a683ff0e041c185b3189506461cd843911d5045e03f8b5c815b099c02c40a7867e00bc00d8117014e171c19d833d03220bcc2e3833d00b20e04056832d104a17c440e83fd0e4902b62e3833d00b20ef400d80ad03fe20942f886c683ff0e040ff824b185907fe1c08c0a8323029c19f85c7067a00bc19d82f7022e01641c0801b0416236c0c881ff005e006c10587eb0dba1fe20ffc38103d2302a0c8c825101e1f8c16485e70a9a07a44168285165619bc40587231ab9029e08b833f046a01641c08639125230b4053819103fe091c0f18381005e006c1b885f7066e0c9412c86f310ee22442618d590696146c33486d7091e32145cd84771b261eca0ffc1e3125207fc10184f310ee245429f854d096a100c266419180b224a42f38931070230b44148191041e104432c824f047a307444881850e3d083e1b587508323078c02c89290bce24c42bc82c90ade08d400e8639120a0e1c017801b070a200c107820b0ad61cdc32e84ed0b1a224429f827106960bec10d82290cae123c42687410322340c3ed40a780b20e0431c8905077a006c05386df105106661c082990331054e01183c51a06030a053c74f014e096a08bc33f09f61b1408b8153066e23d20a9c11709fa21dc0a989150aae200c0f5828900b21114292428987020e143c0848d086a157c20d88f301d2044c2918288891b1e041c0801b005a237c246858082a70e1c1c0855c822f13dc017801b122a045c27e8210822f0cdc0ff813502a6200c07481050f020b1446f8555022e072c48241178f0210e4291811711e51b16017801b0d8a13dc27e820e8d8b13ec414833f070e0e0436686c50abb157426e46cd870223d4091818706591b1627d891510521b7443b44fb867e0e04017801b070a171c2ad85bf0b3e0cec19e83a109f6084c36286cd10da23ec41084fd088a0cb43fc8779030e079c20d8be101de2352366c33b067a00bc00d855b09f6084c1de83810d9a21a440786df865a0ff405646cd86760cf4017801b0ab613ec10982f7057a155c36686dd102213f43f181e9050a14143348517091e1b5c6618c8519d91b761c081ed18151b361c08c2c89f70e1c1c084dd09f63622362c55b0b7e166419f85c7067621ec19e882d005e15fc02c8381003617cc3898c2d09fa1cac66988071bca079c0c28ced17e90cfe11a80590f3a1b143d8833f0bde17a43da87b90797156c34c433f80b20e0419f82670f690cfe19f87970d8a1ec43d48445005a006c21f8109026a048c1de8d4107020ce432c878e867f1ea436287b1046a0f3c1de838100360e141e2802d04fe1b343aa81070db61ed42e3855b083616fc3d186410b3e03bc19f8bf117ba091c22c84770d6e14141e546db80b21b661c082668d9b1b1422287b08d8b08d43ce80590be21ea41fe871a8d77241423688de8d5b157c0fe46a7887e042233ec3810855120e0f683c2865b379433e423580b20ef41c0801b185a120c11a81ef06ee0bdc35380af066a0cb435682d90b66200c4148877123624a2358c81d0fee2114434849512091ab602c88cf0d751a9e11a81ef06ee120c02c83330d8908fe3eb81bb0ef908d6241838100b20f3400d802d06ee08fc13682db05a208d46a383190666057c083842b0f6a1ec42ef87b9082a1a9a11ac23f04da0b4416d82d90532120c1bb8059070200bc00d86ad046a209435888290bbe20b40ccc855033213fa358c381003600b436c423f89060ddc1c0801b00460f1401686b1018a03241af837918fa0b4411f86ad104a1b3441486d9866a1e3c08381b48d9b01642f586c787fa207211fc2a5003a0f3c1e6802f00360c6419984150b5608fc12d46b189060ddc02c83cd005a1ac46a3832b06320ccc0af86a70d8b105435dc3fd09c51ac61c086ad0c22202a241c48303de008c16e826d078a031427e84f7070230b4017801b06ee00c43088c951015120e16e826d09e20f341c0838500460f141c1826b119e0de41af80c907fa1844251836910721f0442b884b108a20fc241839b189107be0f783768d5b0e0432c46ab8f6a1ec42f587a88d4f0e0400d802d0e961d3c38d85df08561d4c17a81068d2f124c1034691803600b40838441021919f65d38249182d19ee1a2835b06f1196e1c080a28cb3) (ReplayFast.packedGroup 6 0x6d40ff820311a6110c21a877709fa239c24e84f10fee024408988fd00fe0b2c1cd821b0e922b8c5b286cf0b9e19e2101c01d021a172421f8135088a10fc431820303d6083a101c43f0872234427b8203041f13f43f942038ee200bc00d80230706089403f821101222d2c1cd84f111b107fe45e843f116d06d602c85e1003a043416e85c9006210241c588bd09e213f446087f1026a217c0da8439117106d60f582bf043600c41c5854f0b1e10040da865f045104d62bb83cf079a006c01684450ac21cdc2d5835b062e09d40848134836b12d42b886cf0a56080413782711072217c440831710f904362e480a300620164086843f113a13dc45381b187162262051c03100b20dbc05185c90bc604340da843f022313dc46488df07162452051c0590222028c2e983fd0e9d053e10d82190a7e0a642a5411189ee028c48a803102222414464838b087e237a088c0a3122a00c4464838b11be110c0e5878081db157c0ff40a380b20e1c1c185ef0146053c08881b10f52192462a885509ee23f429785a511f613f444387f705fe0b1410d88bd01da110c3bb807f080a21a40ffc2d7020a0a541018296836304440a78031087e13dc14c81c708720dac42a8d030bba16342d2847d088a13f40d88153069e083c3f988d90ee223440ff8882841f0e2c3fc890d0ef223ac44481ff858a086c089839b04e20a6a0d8c7f1116e22fc3b788b911022304162821b0aa2044c2ba840104e20d2c6874111829e00c408881b1087e340c27b81c7919a24641c588e2836301642f783830c92211404388e709fa1fdc162821909e213dc47e88fb117a03b41cd844309ca1ddc367865f045d04460a780590bde06c442287d309fa1fdc02c8649070e0e1427888fd117a15cc07684430abe1ddc32e811100fe221c138834c8363053c0d883fd0e7106c621f803107fa1cf41c584f70e8905b6410838b1031054e3ea838b0f99053e02c85ed00b2174c1fe874a822f085c02c8387070613ac29f821d0436152c107854081e306c41fe8152814701642f785ed0146053c078816300b217bc0a785d3036a0bec2f68117037a1f5a0a7c14f0886111407688bc829f058c00d802d021210fc0e38776822f0db40a740a786da316a051c0a3014e01642e985ed088203c60e3877c814f01642f6847111b9028e05180a70d5a0c4402c84f109fa13dc2d985b108e2218c46c87f311aa0af46ad84b503d6132c33740ed8062234c27b80ad871623ea053c1630aee01641e783bd078a09dc2b081350e6e190405385b302de2f7a053c3bd02c60a4402c85b316f9028e05180a7077a058c14883cf078a04d42bb82770ac21cdc320809e814f058c02c85ed06de00c42e981b505f6029c46e80ed0b7a02b42b58911071614f2056c2d502c60ef449182971a82027a053c381070a1452051c0590bde029c35680a3088a21a407888d2814f17b41b785d310e603ac07885bd08822372051c44710c603ac3b8403180b20e0405680a3185a00c42d98930806301640518117014e178c178803100b202b40518235088a043208bc0a3046a08ec02c410d8c9222d445885e11149028e018855b0146029c0b183cf077a0e041e285c70b7e19040b68be48147028c01880a702c6006c016810c814700c40538163046a01641e683bd0702006c01681170146057c2e38339015e10ac12c828f065a07fc40a85e9103907fe00d802d088a1a9a08bc1ff00b202b408b803109fa165c27883810036008c1c18931119224842f48905088a10e4048852316ba23ca0ffc38100b202b408b8c2d079e0f34018857704ee158439b85ab014e0c4431d87a105d60a2208bc0310aee09dc2b08737015a029c0b1823500b20f3c1de8381078a22d445885e1114a0a2461686410b6a1e82056c031014e058c11a83cd070e0e140168117015a22c40ff85610cba057c144823188de2292086c661021907fe11a8117015a22c401880a702c601641c38381070a16dc1a0865d0abe134a08bc3cb006102b61c080ad014e058c00d8117005a00c40ff8443021a21dc46f80f1046107fe36d82f1014d045e01880a702c601641e683870702006c1c28023005a0e0c2b0865d02be0a2427e84f106460bf4048842b021210d40ff878111e62324401811712410bf6018802d014e058c1e68385070e158432e815f051213c419183bd00360a44084843505f90c8e053803100b2110c21e81ff0d750bf60538163079a00b41c283870062158432e815f0512016427882f103ff17bc0ff88e7117a0e6c47e42f1838e1e02148c1231a8204d2144c031014e058c1de801b005a111421f8109024604d46a0867c83330a243cf4031846a066402c803104771b64458421388821db20ccc0590062029c0b185d303320ef400d83fd01550666053816300b200c42e981b505f61c7c0cc8031014e058c11a834104250666053816300b200c42e981b505f619f41488213051e0a3468182f103320dac10f82690dc208ea178c38100460f1420880c90c21084e053816300b200c42e981b505f6340c1c082f10bda223410987d685e30e0444882130fb50a461c3838505e20a4432e42fb879a00b40af869702b506d630e85ed0bce24c2018c031036a0bec0538163077a006c17e8791015d0bf601680a702c60f34051815f0cf90bee0538163046a01641de83810036)) (q (ReplayFast.packedGroup 6 0x462d68010822b0bdc18140f1849620da076c37d04e503ae1bf8c9e814f1d3c008c0a701da0164078801109c610a446782d106ee0bdc15d82a106c2098c07587ff104a213c24a887281d717ac35840a781da0164078801109c60d841e6801b005a351c20a83d5119e0ddc35581ef05b60c64083806d82be027a008c0f101da0434018801d00220b6421484f304da0de4496892510ae0d7c1ad81910ade151c10e87df112a13e40e3856d10f60b0c68c814c802303c40768117002213b407587ff0ff6151c2b78381070a233c1bb811505760b6c16882f70fce1d6c3f5821d04de161437a86f700da222c3de845b0b0e029c07487f3029714bc20d40eb81d623141668739082a233c1bb8115102e0b4417b8839092a217a075c2f501d61df4165807f09da247410d88cf06ee045416882f7109e21cc2a984951b1e20940f1841503de096a075c547059a03ac10c88cf06ee333c17b82d10ece12543af84150e2d03ae1668547119e0ddc16882f7022a20c43b1858512361bdc405888b0662116c0758792822b233c150836104c5004608b80f101da043402c892d0af6201c2a382cd002221ec08a885704da0ddc16d82f70f0a161448d86f7105a222c198845b01d61ee208ac10d00b203c42bd8807125a151c076821902960b6c1bc82cd0ade0d7c1ad87df112a10ec47b8215022a1e94380414b900e08640a74011821a03c44968547003a03b41e783cd05a206d42b5826d0b56215c39b8219056e00440a7411781e203b4086803100b2045c49681c70af6201c2a3814b04da215c10c8441029f333c3c2414d88821e120a5c919125a201c16d82d10f0a21ec311807f03d61bf427f8723053208b442b411781da03c41fe837705ee233c168874b0e421d144ea872c81e303b4086803105ba03c421f84f7022d04d60f487f90fd607b43f141218e8a1ce41c5873c815b02b446940f181da0434078812105ba233a078c0ed05ba03c409a84f7003a15dc076810d00620f3c1e681c710f6157c0da8204826b233c07640f181da0b7427b810d006203c42218117919e071a07fc2bf092903c607682dd021a03fc07888cf0f0903fe27b801d0aee00c41c3852f0abe071c1d387c681e303b416e826d09ee00742bb810d09fa1cdc278853505ee03fc07888cf123103fe467880681e30b0403f84050432086c42540ed821a028c0188387070a22d4076885b01e213dc278814b114e22a43b682c101fe0e2c44e855f0cba13f443f87ef060a086c22e40ff81462262078c059014622b42f5814d114903b608680a3116a01641c3838501da22b42a385eb114a03fc09a865d01e2124c08b40f18146043445a80ed115a151c02c85eb114a03fc17d814f01e21f220a7c385070e043405188b5026a197407688ad0a8e03fc0c78116829b0ff439a4135814603b4456854701fe1e742b684d281ff016429e80a3026a03fc44e413587020e14082851481ff028c4568059021a22d40188387070a0e2c453856b09f219742a0887f029e04d43b680ff05aa0a5c0f18d12826b016427c8541029e028c45682cd0ade346430a87c881db028c0a6803109ee03b409a88a6829b028c44c80a30f3a00c427b88a70716227421f8230829713dc4538031088604d60d8889c822f028c3e4887f0b2601642f588a50f3a0534173867f08e22274109835504e2043405188b5022e29a2086c0a300b2172408684e3026a177c45681ff00b2177c0a5835b10e60ef4017801b005a0ddc1bc831906360b6416d8825015e1ec43ff820b0efa041c0f380eb02ee2dd20a5c0590bbe21cc2c78571079a00b4446835706ee080419887b102be06ec3ff82d909e609b41bc891d109e0d7c29087d7029630020ddc26b060a154c13782bf042e213c10c820f06f20d7c3eb82e70cfe180c31581bb055204543be88dd086e23ba107c26f053e0b6c3be80eb1ab619a4036820f1099085e15f830504de0d7414c826d123a0b6c10d877d01d6356c334848f109a0b9c107c1130fae1244477420180b2177c100884f04070d743c1826c840301642ef8825047a22320ffc10d0146016409a85df115a170c16880590bbe1ec41bc826b06be004411f41b585a20d6c18b8374826b06d446f80a3116204d41688059021a172400e80310af60e2c48a856b03220de20dac5c9003a028c45881350ada36040c8c3cf079a0ac41ad8204826b043449480a3116221dc161813505b213cc49084f9122a344437a86cb040209b442941359006043443b80a3116204d4401891503d624a42a682c31a221bdc4458485050904d609a88df021a24a443b854d058609bc02c85c909c613b4490857b043615c422084330b0a1e0447986f502260e6c365884d0b9a139a09ac10d125221dc2a682c3014622c402c85c90062064449085850dea1b2c0da8803043615ec09a83af0a46139c16d826d0a42214a0dac059021a172401884f9122a0e2c2bd4191806213b448a838b119104d608689290a9a1952086c4f7021a24542e48031079a006c01183c5070623241c588df040613c427e8443086a241449088030122148c479849d08fe0e6c5b2410d89ee007408685c900b217840da88fb087e04d422284f710da22fc21f88d50036008c01683830ef2042c07784f109fa243404887f900fe064459e41b580b217842e48571079a006c01183c50706) (q (ReplayFast.packedGroup 6 0x1e6a11dc5bb099231e411d868f0772367211dccdd18f108d62d984ba84630a3c12d422f846e1dca116c629017508a61ef873a843b1abc6c842158096085210bc3651b0a33da10ac2371abd084e22981770956231a108c03319dd083e0b480f70c66218205cc3a51af501e61f2819d04c201e405c420b8982175c2d1810c838f071c1bd809b021906e622b81b8840b155c65a40ff862603fa081c055020508062ba8c7a82d7117c0b541d387d2074a048c04b0f8a0244168876883ff1e542f085eb14b907f64a489430bde24f20fac321129107be49e89470bce252a018c98d0062280c4b6415d9542057455141eb8f2a147452a41e986da00920f3c6630cea199c51641e1856a378456d85e3156d066e0f0819b156107860f0830f060a2ab20f0caa505fe2a9a0e3c5a905dd0706098805d1c1106f61b68cb681c7038c65641718c8e191431f861f0dd900f601e8ddf03ea10243c340f98fb21ad407b400d881e0a0400680f881e705c403183e301e506e625785af08ed068617683a281e70b940d080f2829714ec0a541b790ba0ca20dace0d01890666280810c82ff05fc6ed416d988e31020b3c377029a25a20a9c3f51be5053e5c38ccc829b01641b88040826f114c07541358b76014c1ee8d1f072e102426187b71bd904961628529029d04862b985750739044607083650221046e00b8c9080230044233411780220782089c011199104460088912821b00441eb40fb8cf60d1a07bc40f08e903ce41587dc81df15b4169829681cf06841f388a2815725940e281c1037a2652053ca6d1a6a1a9431884ef086e382a051c4590d4501a600880e1009e21c40ad8365036e0aac08d8125110a06e408340318bc6179c4c5402f81f6000c07b402d883a29b2012c0110f3238740fd402389321e6200dc1770a3d0046018801b0146004400d80251252006c011855f014e0b741bc40258afe01a2011c01b00220444034401b80d2008c27b84fd005e156c1de801b0b8e325c0738335065e02bc016877b02d9008e2ad869900b203bc012801b00460ff427e84f7005e02ac22184350d5a024407480f3121222d40e5878481e70f341e2849d0ae203cc44388a511ce1ddc3fb827106ae01fc1638113026e18dc42682190436211414c88fc81e70e0c2f487ef0eda22840ff807f16ca13c41cd88a8815702ac01740ef84f2167c2bb855b0e6d02b62ad85be815702b40778306805b0e0400d8385005a110c05540ef8bd2071a053c2a702cd01a60538069021a158c27c820100b200941fe819901cf171c64b832f1b11029e0348025079a0e041c2802d0706029c07380cd00b204342b2841b02820ff40cc844d06ee09ac18e83350bfe0da2073c0a700d200941fe838100360e1401183c500b204340cc85650b8e325c20d83350d8207bc068826d0ba9029e0178069038e029c01280590bca0ff4056408b811634fa034c01d00d2004407380f3125203bc65c887681df0d8463e8011003a03cc3c08387070a153466286f7111603bc32e856911be1bbc17b814c81df009420a801110520c24214891b1005039e0348011004a0d8463e8415005e039c41487811252245416786230716152437b88df111603bc43b84851ac103be0128415002220a41b083bd00360b44476856d06e602bc3bd828f03f9039e012806906c231f420a801d005e16240f485450ace029c6dc81e701ce0e2c10a82131042331416780ef06021762073c86311aa20640f68301078501a600e802f01ce028c2c481e901e631b42b38153014e0c1c0f5806910c6235408b81bd0f45045e08b8483103101a601781eb0592159c2a280250716084c2c283c303821bdc0f18215111606d41a4812101d2045c034813483d7159c102838b10c60c2c18681eb10310816109830b061a20840f5c1170241079e441838b111104863d1838b0f55039e00e80e701e6028a073c121005e0074453838b01ce2272090c01d005e01642e9858903d2158c133838b11a617c446e40f38ac61622073c1e9014500be00e802f01ce03cc09081eb01450486073802f113222f410588c481e7226445e88cd0bd20162017c0e701e600bc1b08c7d003a16242b2855b089d00be07980e7117a233402c85e5118a13f427b88bb077a00bc00d821106ee0cd419986e9102d03ce00888c881cf0ff401240a782422372012c02503ce039c39e801d014e15942c4820f01e601620f3c43f03cd0486462838b1221039e2048031004a081422280e7024108160128217087208140738409041e00c402c8745038e0e2c2f388c4840b00940538385070616642e240e7841e016407380a70ac6081210bc40903ce112a10ac76f07161de2109c5630ace21b2105c5f100b10096012805884030e1c1c084dc804b0094105873504021d0a105c0a70ab6082c3a1420f804a1cd2105c0250e6a029c2f4820585e61d4a100c5f10e9507fe450847f116907be00d802d0f7d02ae083841a804b029c01283bd003602ac1bb831d06661cc439281ef06f20d7411e872883df0ccc19782d91b121dea0f5c55b0b11009601280a683d315942c441e7806213dc09041df86be046c29c40a381460044458410d80220434498419187a20a1a0b3c361032100260b38008837700e468a41b58ab20aa20d8c38503bd053e1628d5c829b0b042c3402986fe00a208bc33d0b8d) (ReplayFast.packedGroup 6 0x274058807500ef03443504075801200042588075006622ac1f68c01185e11841d7807680eb002403a8b6c80ef384c6734075801201d45b38177014501d6004800109622b9c572802f168200f414f807516920b5c5b7403d885a01dc01e40a3801200bc5a08d7d16c23354309861f007e000425883ed115631d425c8b4880f335f4617403d9b9204ec66d402984c208b4014403b833a30f2004c03d04a2002401d803f00f2339c61d861318ba187c6238c34807b00246e3803a801300241288c40801300ec01e80a9187a00f461b8009182200ec68086130c3e31d40c7803f1156028c600814109620fb467b824a8153088461b403d8012028c0a08a6d083a0fac62e821506a23062004c03b00121324620400981460504024803b007a34040608c610c36184c20480090ca607c413f810b01c2300201ec22501460504024803b1a02030430d84090ca6046c084816303b200f2051c02f04de2fb201dc02f0076028c6be826e814730b4002803b807630ba00dc3c907a20442000c0010066006c3838cac8137114c2fc400196aa000401f80790035000600d8005005e2cfc00d8d7d16be2d8c2e583e9033a12b4229807909160004638401b805e006c5f6405586fa1cea00dc01b00ba34dc04d803b0036301c6268055183231442fd82cd18a501560bb8c51003600ec6268cd50c2e1a2c30d82af0136301c0198055072210246c58c210146095c52d4055803600ec6268cd50c2e1a2c01380550136301c070805d013a02c4054873f030603440b340a999aa1864642861b0d020384058838b014611e41da84510232063c10b816118420b8c12b8315038a11ea04dc01b00660174073816f0cd6116430c8c850136102423c8c51014716cc629409b803600cc02e80e7007631340b7866b0c32192c309861f0c360abc0a4809b18320a6c3848009076e314412a84c9026617ec630851900fe11ac0e7409b806601740738b250cd61864325861318d2187c0b7809d0136078c0a48b1500ba0a6c6948d2f0166034c06c83530432040c09581250399026e019805d0cd6185c013861318d2052404e80810256040c0698d28807700bc6be8bec80372dac0178b411afa2d8401f83e7195a006c309806316ce0fac6b7402f805e026c0db80e3015234ec5ed801300762d841ec84ed072d00ee05483290c26187c04d8bdb00b631a40b284b101c600bc0b981b700760fa4051889f04c62d12054c0e3005e06dc01d80a9014601e45af40a9805e026c0db80a881c700bc04d81b707d60ca430980e316d200146b78b6a81c70ca430c8c850c2631a430f837d005e026c0b981b707d600ec21684b117b6016c0b280e307d2227c2dc818f0a060e4c5a340e382e603a45b68dbf04d902a61f5803b01c62daa017c3290c323214174802f050e05cc05182b5185500be04d80b1013a06dc068813100ba00ec1948617004e020431786130c3e186c371886702e612c435083591bb202a40c7811901660edc10c8c2f0c1200bc33642e9850e05cc04d82e9077e30ec6ec818f02320fa462042e9816202740db80d1050e32f461d428780ba0ba213ac45508ae19da0dbc09b036e317461e809b14da10741f58350836f026c62e83290c26187c1308005193230ea0b6c40f1855054625781e08147026c04e80b10146029c06840a387b20fac698873304ea10cc27683a90026054204dc0a3036e026a051c09b00760a1a04dcc37007632b4309861f0f96028c0b680b10c2200ec65686130c3e31d40c783e300c6006c04e80b1187a0f6404d83ed09621a8412184611b5a034400e84a30d4a18c42d082f1897a211a051c2f101463002178c03b195a028c309861f188e2fea0b6c3290c26187c17881730c32321415a816c85e30ca430c8c8502e60ad461a420584c232620dbc261036d00be1c58205005d039620980e481530fa428180a902310bbe6e8805885d70c946c68188857f0f9c0ce82bf1ae90b9e282880485af11640bb84af0b66370441d86af000631a469442d5966207045be42d3830a0eb2167c3e70a120b02166cce70c3232140bb84af18ae1e2c1c583b508a20eec08c8a5f18410b262d984af09b50b1e0c18c8c858b096c5ce8b8f075e3202161c5c706ee01640a6878885830df43f042bf89560f1a15ec19711fd0aa6154838c85770ddc2e38a04856b103c21142ab8d5e108a154c6b518ad0a9e2998dcc8537064c0ce8c0683bf0604070832b0632041c0ef8d968533176c62b4297919631d214ac177037d079e34183fd03cd00b60168b9c84df00145f5424387da09ba0d2c05d03490016130862704a200141218ab2851324d41fe89b484971184378872683db326c3108ca682fb05d428185b318ae1adc35982af0c5e374428981ed005d00360be800c842f060c10b420f87d2092a034c18100d1010e22c820e801b010c0064069813601a2143c3e90c4a30d2142c1130b7d05760f08d8302b90a062ed8dca81d703ac5d641a587d2069213ac3eb075635cc31e41a584c231fc31640df885e069406f4273827e121a0fbc1f7008108ee129840f02fa08ea138cdcb00b109be230810c84db315c5b74267874a2002131c18f0725096612386c8838f0d8c0e3424b8c3e09846a689268147064c051423d8b4e08f20e3c2ef0b4e071a11fc65d10d508f62d4810c808b01144854217842e)))) (q (q (ReplayFast.packedGroup 6 0x2c0108059001200041ed83ad16aa00ec057804f00a22fa4606816d026205f201dc00b004230ac00083ad16aa00e41be80090a060fa402c802d17fa02c41238dd10da21b5430f86350c5e1c24228818f00d2056c5f480d302ea05b4014c13101e900860058059001200046be86bf1a3e2fa4261840902ea30ec006c28118ad002e02c819d00120fa404d86c30c520812004c00100122d6406783db00162fb46a28c011c06010402d8c3d0eae03cc61b400b8002002c0048b5900b630f40108c2f075a058c3ab8c371a56091c255845307ce00ec58c8b151066366c07c8d9f18021adc35786b305a6194c340861f0d3e18bc02080bb00ae003420f814d032e090418a4021875a058c3ab8c371a4e10240ee8c408013002c00083db012e017401084b1005204c401a80810c1a182c31f861f02ca2c6c00e8c01048601ac0048c2f112e30dc216800480130f6c004406b8042002c014803500ba04c4040860d0c7e182c30f81650002300423083db012e090c25883ed0226000c2d3816b094610b40c78c75186d00a6010800107b62fb40148c1104f60196258806383ee0b0a014cd7d185e00e40058c4100b2132411a40218042070461e402197da008403c400b8052002c00083db012e30bc58d801d1afa2fb40ba81c10262028461e8c0107da12c412184610012000c09e84a3085a063c61b83a1052d00a6000802900b710945ac4029801600041ed8c2f16b230f40298397014e34ac1f38453098630dc123837f05ce3102005c225162a00040058b1916b2033c3ab8425075a024c69c8c37007630f40b1812b17da12ac6cd86af0d661ae430f80650c9a02ec1a681d08017002c010cc3d059e1414620400b80020f6c04b84b100162fb444b840f186e209c21680051801002e258803900ba0df400083db009e310402c85b30586061c13d85050d82304412384c90a2e03c436a86510d160112004c053072e0bc468f400587da090c2308191093a000e22f85a1021900060008ba100022e8c00180011736140c00280011afa1a9431884c30812002407e851280131b5c6428059052a315a001c0090016000403b8b9f003a0014258807b02820d9c024800300d60a8c217871d0f89000e0028141096201ec02480b100060084014826504c2016c66f838880b7274c53281c9133100a60018005028201ec024850f023608c40834021800a050462e80210b0600a2001c005096202c41f6807b00ea016c00140298052018c12d81d709620014058826504c20e2453289990386074a02dc005046e12c400080b104b60994130838914ca12bc5d680071719000e002807b0ffa008404880b1000a0fb4258807b00ea317401487fd00b600840a0811b00920fa4000826504c21f2c31086890146096c19b827d045e10242618391000623c45c240a399060e2453281cb133102460028c5d0052024425880b104ca0984051833d19060e2453040a3800202c413282610f962a6454b8621095e11a40754091855a001400080b106620cd46c18c83014501ae00280490282000405881450ffa046c3e2806b027e162c146826905c20cc4048833501470e2413080fd14cd01d60a083670092038406f8075058e060c139407b8962001400085c706ee01ec06f80a304ee09e457c8af3095e066a051c3ed096201d4230814106ce01240a287c501ae162c1708d17020a0fec088407b829a00043d6818b01fa0aea03bc00b00ee00045cf407780022e840008b7700ee1f6434782af04e101de00084c9171e131426484c70a0612c4002823702ea103c1f4837d00f600040588aef15d6016407e84af1b9e09d413282610e4608ac526407583561082005c00100162e8a002c001165a01d40008b9b00ba01dc000800907d2140c05480770012007428183e906fa017405183eb000202c4258842d000a2ddc0df85b9081e0aaa054cb9f058218a438240a380022cb401480b30146137c1f183af02021a5403b8001174601640548137173d02ce00080751735028e1be80010166130c05180c101a21a1a060c03900020352059c0c10165035601e8b9c818308941be800101460304068c029075e2e8c03b80010a0601646b480a9173d030600080c1075e2e72060c60b007233e2059c4ff0afe0df403b800117462cb45ce805901fa140c1d780a9173e172c25487d10e2217ca054c0b109620344257897280ef00045d04075816201dc00080751afa0b545d4407580ea000459980a9000235f45bf81c1175502a6058807680eb02c403b807481470004596407580ea000459784d9034a2e4a03ac001041e1abc03a81750382165459a407588a635f40008b271bee0afa016c459167237c2014c0011739002e1be845307d20004283819d059e00a46cc802d1659001e003800b07d201d4003c4590a060fa40f680d5000e190c6944075801e23c201ec3af071d00be1298dc2801300045d1400589620fb417c803d01a20d62000c005000200bc6168d7d17d5000600480010162028c054801d00e902a62be82b7056215e41f684b1093a36b423081ae814700bc5f5407580122d5c00480010962027405880d106b200f402c8c35095e0ebc4b94005800a01d461b80b1013a0024068800109620fb4017842d05f20d6400e8dd9093a0db46e4858b089a050c5f6403d89620fb42168dd91ba600f203ac0090002) (q (ReplayFast.packedGroup 6 0x267c4d089a7133626944ce847f1c1d01de4e389db00fe264203ac00107de0ff42098d7d0116036c07784f309fa1d4426b871d07e60324093808708620a4c0d48497031204541a38c26800f000400a86a51afa0f646928417048a1afc1f7816307a6001c077828509ae36aa003cd7d0d4a00fc1fe8007000200546928d7d07b21afc1e9809f02c600fc2098417072e004c00b8245003a0fbc142807509fe048c2c5825b01f501d600080750192069c03b825b068636041a24077802a08f40ab84bf0a8501d600080bd0446030201fc0011a4a0f641cb801307de1d341cc843f007e01be03784fe807f00041ec839700261d3412286a5007d01be4748670809b0004026806707b203343188ce308820232035ccaf00a501a62d9821080c70004258806080bb000403781a30185016e00a83c107a212f40b0823d0a1500fe06d875080770004065805a806f093414e8ba0806b0004065809480533054000c059000216cc059400181b201ec0bb800100d600d402e83ed096200a403a80628053036403d8029007e016405084af096500d606c807b005200fc2528058805300dc000c0b30156000403d806b005200d43188409017500d602c8069000201ec055806b0052103c495400180d61094000402982c605ec1d6807a80370ebc62c400180ba0004014807900ee02bc1f2801b0a06338403d402980d201ac2298db300f60f6c3ab80cf075a00d40b180f70d5e0e941be8453007608a4054400180ba00a403580a70152022403d801b00010226048806b0c6210246bc404580660342014c029011100d6253804507fd00a6204802900f601ac1d6816308a60f7c1bf80d718ee00ea014c40909b20dfc05a80350052369c10e40898c6201ae02c80b301b201ec128806b016616cc281805301b2022403d40d980d6035e00d80b281830a2c0ac405380a62cb45ab825116ae2d646328058816326c44ca828913720ddc19a85df136d028e1fe8ac481370f9404d409981320fbc086405396ae03045aa8b590a06028c05880cb1912091c0298ce90956035c5a18185026a010206bc0c116aa2d641f28503014602c40658c89048e014c6748163032a1f3c36882ee818302c406586a101470f6c0588b5101962d64281837d197e2d4c1f08cbd00b22d5401682671686351459d409787b204340d8860681030f6c701407d856601bc0da40619b1a2e1c141405b87b60fbc0d48d8d1c0a071c063402f994606b401740579566321c47f405182621382022c3ef07da12bc06c404386d60092017c36b018d006e02880b1005e04c400d804500d2103c021404580a202c401781310036347c204804382fa0162017c0ab005e00de6be8068805f02ac017805d009e006c02880b10a0601940c386c1048e0764264837d006e0164113812d0b661b5415784bb0ca21a2c03e80450bf900be00d85031afa01a402180410b761b4c2ed802e8087006c6be806909920df41f2804f00a202c401b8503030e1b0412381d9074a0b04327868703e61994022807d0c01006e040801b00a202c402b83db00d2028402d827b01560e84021405b803602840b48041049e0b94030401b8102015c03483db1bfa01042dd801b0156014402d80b080370f6c6fe804102f2025c0c0801b0486001402e405b808205e4098840f00b2053425781d480af1364040405181ae0f6c067805700a2380c055405180ae0eb4028818101550146212805d0eae0f9402d819f00a1016e034837d0a06028c0168c2680af01a46958247075a058c212826700b6103c060805681af347c20483ad02c634ac1238503084a35f406080d7184e04d406cc4ab00ad035e16980a1015624bc02e408b9c3e022a06ac5650509003e0078da681a310646c840c18532374205dc329016f127c30c40b58492084a030c50502aa1164030400180022f4a059c001179502c60008b36815f00045da40ab80022eba054c00117a9028e0008bba814300045dc409180022eca040c001177901ee0008b7080f300045d8407780022eda035c001179901a60008bc480bb00045e4405b80022f4202bc00117ad01460008bc6807700045ec403580022f02014c001177d00862e583e5095a1af2005c1a90841002601a8028800f0adc152814706cd00161be8de880030084000800b084a0164257800907d2001422c81690326001c0b88b5718e62faa002c00b0962018c000842507da0164257800907d20f6c04b80b104ca001401d8b4317fe350c02e85b304c2210c05b8aa10c42016c4048451022d001600584b100c600041f68059095e00241ed80970162090c2308005030a015c251805b00a20ec415082dd04c2057202dc285022614c2028c00b0002025c1ed84b1000a018c0c2805700b212bc02881e080af126c0a740518002002c212809707b612c4002842d19f6018c0c2802100b212bc00483e9087a0a440558347068202d41238b870c421a6c08781751ba22faa010c00b0962018c000842500b212bc00483db012e02c4027818704f61b04010803b000a32c4070840703be126c193831f03c210f4083403b96862ffc0d28bf2804302c400584b100c60004132818700b212bc004816904c227ba005c00b004230ac1be8059095e00241f480011876140c0168bfd007606140c0804100c62fa411d816d1bde30341fe86b700a2318c15782588077) (ReplayFast.packedGroup 6 0x1ca035c0b1001501a6009805700be021a029c021025200f601e80528043008402940678126014a032c23900a5018e119805280c305040294047808e014a024c04900a5017e03e80528097012c029405780ce014a02ac06f010d013e05e818c808305dc02b402b805602ea01ec06701190086033808e80070084001403b80b6333201cc04518c500be16c8378805b32bc30c8c850c261a7c0bb800b015200a420e8001007200b46eb84a1187500b662085951879009e6c5843719ed00360008c4118221324006400f817e002e0058027001e013c631824707b6323c0b18e0300823514000837d00b207dc2e38097094e25d41d78c35186e2fec2818715005900ae001802e804f009c0008b9d00562e7c22983df075e003c01c805901fa2e842398409007616540b1874700ee362c162403b80020df462f402b804e2e840138ba3001600ac0318b848057140c0138b9d07c200041be802d00b1003e007802716ee0f6c0008be7075e002c0098059012a2fb45f4804312ed009e02c800f0056009c5f484a908a601a45f540278056003c5f3805f00020ebc57e809d00720a5465783b310f2184c30b86190812102c2068693004e32140418db502560152015c03b001e00aa005c00f001600f4015803b995e18646428177186a00ec02c8df10b2a2fec0558c32807730d402086d300ca30ca015c05f00020ebc01c837d195e05dc30986170c3203b41d988790d261a7c0138c85081610346da81bb059604bc01583df095635c447f8121020212dc28685910412086c17681db0d3a19e42e885f5122e0372015c001195e185c01381bb025e04ac6da8225075e05dc43c84c307661034205840900be03b40308c3b0bf6303402c802b00760a3c0204061825632bc30c8c850c261a4c0bb805580be00041d784b10892016420e81b919b2068201ec00b008a003c0008be715fa2c045f583af00be0a5465785fb076621e430986170c3210242058693004e321401e81bb17d204ac258844900b210746e083b5073d00f66578619190a184c15e8d70807705dc6578619190a06e4309869300be0ebc0bf86e502020e7c25a8200801701145d0803b008a2e7402f8001075e00e40058085044a06ec095800f16ee016402a803d0d1a32146f88b85030633dc16240558002130c2648b8f051e33dc015874708120aa201dc045173a00041d78041174216ec1bb814d0b8e2ad2005c045173a182c0058b9f07be2e7c2298ba100aa0002005c60d0e5601140078b7700162e140308ba0801712c4009800a803729ac6ab807a801f000401d801b007600042078039026205d442086af0d6618bc61a80f5001e30da01dc001081e01ac6198175186a020401d8b9d016e32ba040c06b1866000401a8bfb173a21842748cd680d7225c000c00700d6030403584b106fe020461783e1185a01640008503005a2fe2035cc2b00b2022c035869f0135022e229808100d6063c0458c2906fe0f7c39d8c2c8137026c61740c1805230a2040cc2d185e01145cd807d00a600cc0bb84a100b101ae3098081008a01f40358b9a810301643578c2d1be22fe40318c2b08a61b4c2ca8dc1008205d45cd808117c901866f8805880030184000402f805e000205fccbf000102660da8000802b0264000400b80160002001c015000502f61758000817700541054025802a0092008c015002102d60fc80008167047400040b187e60002057c8e9000102ae53780008153343400040a78e060002050cd870001025e671800081230054089408b8dd60002044c6850001021e062800080fb0334000406780ce000203dc0c7000101ce061800080b706a40004051817a0002026c0bf00010116065800080430fd4000401387de0002004c0730001001e02c80091882002403d800709b2130c006cc11174609540bb82c88013000400a801d000e1354026805309860f641f784af050a00340198cad0c36186415786e30c96372c5898009081238541ca8beb00260144639836f031e032412f80451876172c1f2802117fe38940cc8526808b000400a83d9072a005c00383ef115e12c40f284f700060542004c0150002001c589804d00a600cc6568619190a185c3178177003a0fbc022847b195630ec0fb8bff012e29bc0d48beb0012034c02d400d800212bc03d800709862e846e586d70c9632146f88b8500fa1024006820d02c606fc3868b9e80fb000403d800701fa2bc400e84d5099e013402983d91c2a0e540df8b77002e23fc6398b9f01ca063c258823f050501ee000800709aa0f641f780cb19121fb4671807b09ee351c65e8e1b0062016203dc015050901be00088e90ea201ba03cc07d000101c60008071043e1d3203bc179008101d615086048087005400081e90086031a01fc01501a9001e00a8001048a1afc12d877b000e00fc1fe8d25082e0f641cb8013002e35f4352805307de0a1403a807709e201e40c489df13ca0fdc4f14079802a000435283d9072e004c02983ef00f2082c03d805905260dbc10180c9034e31f40438673150201fc4d2408794fa01fc058407b948e290c1fb8a4880f3000400980170352054c23082230d5101de000801509fe0fcc21a8443024601dc0c48ca5041601ec03c8a43148a292c5248a41073611fc2f08c4e80f301fc03c407b94fe28f45418a8114f629f423f8c1a80f3))) (q (ReplayFast.packedGroup 5 0x3c1fd80130175008e1fe800e803f003c1fe8150802f00a40054007800e00440058203014d004602f800e800f003c0288069001e0ff41d882db05a2006c003801700fe007c1af800f009a004401185e10bd62b22011cac70bca2b2a00fc3b105a20b6c00b807f15860ec416882db002e01fc56083b105a20b6c00b807f001e177c051835f001e0134008c0230022003a00bc00f00a2005c4db89a9135a26d407f85df133e10544dc401786be003c0268051002e26ec2f289bf004600461fd8010802f003c2f085eb135626f44d7841501fe268a003c01b002e0d7c01183b105b609ac1bb8007003e016c10381fb0272052c227401f8366126c226401d814e002a00dc00f00be13c40354003804a000c651400f804e003a00bc1ff03d5003e00b800f0079005e02180130036011c00b802b006a008400980311a8e01d4032802f06320cac0f3809f003a004c04c801f00921194231803704b5011e00b80130aee011c2c5804b009e01b4030844500a602bc007805680a7004c010818900ba007415c8071001e019a027c0130086006a025c0430026006c0098021013e01740238577002e00740368445001e015c03380af00c5011e16e80468087005c0158021002612c40278089013e02044a1804705ba07d200bc02b006a0084199833d002e12c4044809f127a250c2f485f112960f2c4a34017806a00ac193833d06660084009806f00860efc03b800f003a004c02b806900e602bc02980170092057c0f789d909fa019a021c02b006a008403b801d0086012c12d40438026024401f80ad084e0a9c19c8021002602fc12d805500f210c4684807b089500d62e3801300fa020c1ed80350085020e12e802a810312c40fe407d86ee00841e9818d00c101ee05982df0dfd01de29685370b7d01be6a981bd00f501b6036897112de17844b5406d80da263c2f7898280db178c2f4898080c3252c49e85e3129101260b1806c807b0184024803c805700ac4ae807712a217a42f3895712b213f4222806e80ef004c023802f00ed00ae0158013010201f44a8408187f2255c2f885ef12b20f2c4ad407d8852011c03bc2db00df24cc4a7895300fe019a015c01300550196152848080c7018c03282b8808f02d41bc402f816a00ba01cc5b30952114c1be83e507e2140c6544021808a003c022801300ae01a402380af0ea2008201bc4d11a11009e0138247008a00e40078046804f1dec0038659004e094400e8b130096002c0148c3b01723102013cba115e2007428280070cb20df401b877b0096002c01480a9173e10745d183e5095612241338b85004e2dda025c01300ae017c034804b00a6) (q (ReplayFast.packedGroup 3 0x17c0008033014a186464280030b5a37041dc860e8003001c010800f00be000c2d68001001600a45d18005173d001e0038021000600342df85650022362c3a3401180420a52006c00f0026000c1fd80908013000c00685670011003600d800f0006004c04880ad07fa00fc0088007001a006415384f30162047a008c00f002e017a006c0030ac600262df859b0b3a006c00a4007801e017c0118025002e003c0228001001a12bc0168ba100722e7a001c003000e0b641d880110a220072001c00f00be002c00d8013000e0024013801f01760284001402789ea02c200dc3fb001d001e007805f0036001c00f8025802e) (ReplayFast.packedGroup 1 0xb2000c2e38005000e0024123800f00be000401980a50c3232140018327067a16b425780411b262ffc01d8c3a800b001c0048247001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21382 : (runProg 6 (evenMask 217) (s21382,get4 s21382 0) p21382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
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
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5137,Z921,Z921⟩,⟨(R u57 Z2067 57),(R (R (R Z7341 u24 24) u88 88) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3327⟩,⟨⟨(R Z162 u8 8),(R Z4476 u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1324,(R Z5471 u100 100),Z1324,Z1324⟩,Z2389,Z3603⟩,⟨⟨Z499,Z4664,Z499,Z499⟩,⟨Z1505,(R (R Z6187 u24 24) u88 88),Z1505,Z1505⟩,Z2700,Z3864⟩,⟨⟨Z702,(R Z4887 u8 8),Z702,Z702⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6916 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z3073 u44 44) u52 52),Z4116⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5175,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2188,(R (R Z7638 u24 24) u88 88),Z2188,Z2188⟩,Z3384⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4524,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z5570,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2431,Z3668⟩,⟨⟨(R u91 Z550 91),Z4704,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1532,(R (R (R Z6491 u24 24) u88 88) u128 128),Z1532,Z1532⟩,Z2824,(R Z3988 u8 8)⟩,⟨⟨Z739,Z4960,Z739,Z739⟩,⟨Z1788,(R (R (R Z6979 u24 24) u88 88) u118 118),Z1788,Z1788⟩,(R u121 Z3142 121),Z4154⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1057 21),Z5319,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z2262 108),(R (R (R (R Z7685 u24 24) u88 88) u118 118) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3446⟩,⟨⟨Z347,(R Z4572 u100 100),Z347,Z347⟩,⟨(R u27 Z1397 27),(R Z5771 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2537,Z3756⟩,⟨⟨(R u108 Z606 108),(R Z4759 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1549,(R Z6762 u119 119),Z1549,Z1549⟩,(R u121 Z2944 121),(R Z4022 u8 8)⟩,⟨⟨(R u16 Z783 16),Z5065,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1892 101),(R Z7093 u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3206 u118 118) u128 128),Z4200⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4434,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1164 21),Z5420,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z2317 101),Z3517⟩,⟨⟨(R u65 Z437 65),Z4618,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1446,(R (R Z5982 u24 24) u88 88),Z1446,Z1446⟩,Z2613,Z3823⟩,⟨⟨Z670,(R Z4827 u8 8),Z670,Z670⟩,⟨(R u91 Z1586 91),(R Z6846 u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2976 121),Z4066⟩,⟨⟨(R u65 Z866 65),Z5096,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1970 37),Z7205,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3267,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4314,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,(R Z5150 u100 100),Z929,Z929⟩,⟨Z2117,(R (R Z7501 u24 24) u88 88),Z2117,Z2117⟩,Z3341⟩,⟨⟨Z178,Z4492,Z178,Z178⟩,⟨Z1331,Z5478,Z1331,Z1331⟩,Z2404,Z3633⟩,⟨⟨Z507,Z4672,Z507,Z507⟩,⟨Z1510,(R (R Z6450 u24 24) u88 88),Z1510,Z1510⟩,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4893 u8 8),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1712,Z6922,Z1712,Z1712⟩,(R u116 (R u108 Z3092 108) 116),Z4126⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5181,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R Z2195 u44 44),(R (R Z7643 u24 24) u88 88),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3390⟩,⟨⟨Z294,Z4536,Z294,Z294⟩,⟨(R u91 Z1384 91),(R Z5616 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u46 Z2438 46),Z3718⟩,⟨⟨Z560,Z4724,Z560,Z560⟩,⟨Z1536,Z6715,Z1536,Z1536⟩,(R u57 Z2917 57),(R Z3996 u8 8)⟩,⟨⟨Z765,Z4972,Z765,Z765⟩,⟨(R Z1813 u100 100),(R Z7028 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3150 121),Z4164⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1101 21),Z5325,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7736,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3471⟩,⟨⟨Z352,(R Z4584 u100 100),Z352,Z352⟩,⟨(R u27 Z1401 27),(R Z5787 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2560,Z3780⟩,⟨⟨Z618,(R Z4766 u8 8),Z618,Z618⟩,⟨Z1553,(R Z6777 u119 119),Z1553,Z1553⟩,(R u57 Z2948 57),(R Z4038 u8 8)⟩,⟨⟨(R u16 Z790 16),Z5074,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1896 101),(R (R Z7113 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3211,Z4212⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4444,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5431,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u46 Z2332 46),Z3563⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨Z1476,Z6048,Z1476,Z1476⟩,(R u116 Z2630 116),Z3835⟩,⟨⟨(R u46 (R u16 Z675 16) 46),(R (R Z4849 u8 8) u100 100),(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u91 Z1596 91),(R Z6875 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2980 121),Z4074⟩,⟨⟨Z896,Z5103,Z896,Z896⟩,⟨(R u37 Z1974 37),(R (R Z7233 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3274,Z4262⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4324,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z5158,Z933,Z933⟩,⟨(R Z2141 u44 44),(R (R (R Z7510 u24 24) u88 88) u119 119),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3359⟩,⟨⟨(R Z191 u100 100),Z4508,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1352,Z5506,Z1352,Z1352⟩,Z2415,Z3641⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1516,(R (R (R Z6482 u24 24) u88 88) u118 118),Z1516,Z1516⟩,Z2771,Z3887⟩,⟨⟨(R u16 Z725 16),Z4906,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1737 u38 38),Z6949,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z3110 57),Z4134⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z5192,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z2222,(R (R (R Z7651 u24 24) u88 88) u128 128),Z2222,Z2222⟩,Z3417⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R u91 Z1389 91),Z5691,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 (R u104 Z2466 104) 108),Z3743⟩,⟨⟨(R u16 Z576 16),Z4732,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1540,(R Z6728 u118 118),Z1540,Z1540⟩,(R u121 Z2932 121),(R Z4004 u8 8)⟩,⟨⟨(R Z772 u80 80),Z5005,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z7043,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u46 Z3170 46),Z4180⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1105 21),Z5383,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2276,(R (R Z7846 u118 118) u119 119),Z2276,Z2276⟩,Z3491⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4592,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1421 91),Z5805,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2571 116),Z3810⟩,⟨⟨(R Z643 u5 5),(R Z4802 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R (R Z6819 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2952 57),(R Z4046 u8 8)⟩,⟨⟨(R u16 Z800 16),Z5086,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u101 Z1901 101),Z7132,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3231,Z4226⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5445,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 Z2348 46),Z3572⟩,⟨⟨Z478,Z4642,Z478,Z478⟩,⟨Z1496,(R (R Z6056 u24 24) u88 88),Z1496,Z1496⟩,(R u120 (R u116 Z2678 116) 120),Z3841⟩,⟨⟨(R u46 Z681 46),(R Z4858 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u16 Z1622 16),(R (R Z6889 u24 24) u88 88),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u57 (R u27 Z3012 27) 57),Z4088⟩,⟨⟨Z905,Z5109,Z905,Z905⟩,⟨(R u101 Z1995 101),(R Z7254 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3283,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4336,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z5165,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2158 108),(R Z7559 u119 119),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3376⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4516 u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1364 27),Z5540,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2424,Z3658⟩,⟨⟨(R u91 Z541 91),Z4692,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1528,(R (R (R Z6487 u24 24) u88 88) u119 119),Z1528,Z1528⟩,(R Z2778 u38 38),(R Z3978 u8 8)⟩,⟨⟨(R u16 Z731 16),Z4952,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R Z1762 u100 100),(R (R Z6971 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3132 121),Z4142⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4384 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1035 116),(R Z5276 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2255 108),(R (R (R Z7659 u24 24) u88 88) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3433⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4560 u100 100),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),Z5736,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2499 57),Z3749⟩,⟨⟨Z593,(R Z4753 u8 8),Z593,Z593⟩,⟨Z1544,Z6748,Z1544,Z1544⟩,(R u121 Z2939 121),(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z776,Z5041,Z776,Z776⟩,⟨(R u37 Z1885 37),(R (R Z7056 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u46 Z3175 46),Z4188⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5402,Z1138,Z1138⟩,(R u46 (R u37 Z2285 37) 46),Z3509⟩,⟨⟨(R u1 Z417 1),Z4604,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1425 91),Z5845,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2583 116),Z3816⟩,⟨⟨Z665,(R Z4810 u8 8),Z665,Z665⟩,⟨(R u27 Z1570 27),(R (R (R Z6827 u24 24) u88 88) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2956 57),Z4058⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5091,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z7170 u118 118) u119 119),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R (R Z3259 u119 119) u128 128),Z4246⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5463,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u46 (R Z2354 u38 38) 46),Z3579⟩,⟨⟨Z484,Z4650,Z484,Z484⟩,⟨Z1501,(R Z6098 u128 128),Z1501,Z1501⟩,(R u120 (R u116 Z2686 116) 120),Z3860⟩,⟨⟨(R u46 (R u16 Z687 16) 46),(R Z4869 u8 8),(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6906,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u121 (R u91 Z3038 91) 121),Z4100⟩,⟨⟨Z910,Z5129,Z910,Z910⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z7333 u24 24) u88 88),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,Z3321,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5141,Z922,Z922⟩,⟨(R u121 Z2100 121),(R (R (R Z7342 u24 24) u88 88) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3331⟩,⟨⟨(R Z163 u8 8),Z4480,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1328,(R Z5472 u100 100),Z1328,Z1328⟩,Z2392,Z3613⟩,⟨⟨Z501,Z4666,Z501,Z501⟩,⟨Z1506,(R (R Z6246 u24 24) u88 88),Z1506,Z1506⟩,(R u37 Z2703 37),Z3866⟩,⟨⟨Z703,(R Z4888 u8 8),Z703,Z703⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6918,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z3074 u52 52),Z4118⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4358,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z5176,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2191 u44 44),(R (R (R Z7640 u24 24) u88 88) u118 118),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3385⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4526,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z5571,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2432,Z3670⟩,⟨⟨(R u91 Z554 91),Z4706,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1533,(R (R (R Z6492 u24 24) u88 88) u128 128),Z1533,Z1533⟩,(R Z2827 u56 56),(R Z3990 u8 8)⟩,⟨⟨Z761,Z4963,Z761,Z761⟩,⟨Z1789,(R (R (R Z6980 u24 24) u88 88) u119 119),Z1789,Z1789⟩,(R u121 Z3143 121),Z4156⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5320,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2265 108),(R (R (R (R Z7686 u24 24) u88 88) u118 118) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3449⟩,⟨⟨Z348,(R Z4578 u100 100),Z348,Z348⟩,⟨(R u27 Z1398 27),(R Z5772 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2541,Z3757⟩,⟨⟨(R u108 Z607 108),(R Z4761 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1550,(R (R Z6767 u24 24) u88 88),Z1550,Z1550⟩,(R u121 Z2945 121),(R Z4024 u8 8)⟩,⟨⟨(R u16 Z784 16),Z5066,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1893 101),(R (R Z7107 u24 24) u88 88),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R Z3207 u110 110) u128 128),Z4202⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4436,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R Z5421 u100 100),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,(R u101 Z2320 101),Z3519⟩,⟨⟨(R u65 Z441 65),Z4620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5993,Z1447,Z1447⟩,(R Z2616 u52 52),Z3824⟩,⟨⟨Z671,(R Z4836 u8 8),Z671,Z671⟩,⟨(R u91 Z1590 91),(R Z6847 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2977 121),Z4068⟩,⟨⟨Z883,Z5099,Z883,Z883⟩,⟨(R u37 Z1971 37),(R (R Z7227 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3268,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4316,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R Z5154 u100 100),Z930,Z930⟩,⟨(R u46 Z2122 46),(R (R Z7502 u24 24) u88 88),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3351⟩,⟨⟨Z184,Z4502,Z184,Z184⟩,⟨Z1344,Z5479,Z1344,Z1344⟩,Z2406,Z3635⟩,⟨⟨Z509,Z4674,Z509,Z509⟩,⟨Z1511,(R (R Z6452 u24 24) u88 88),Z1511,Z1511⟩,(R (R (R Z2748 u85 85) u118 118) u119 119),Z3880⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4901 u8 8),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1726,(R Z6929 u118 118),Z1726,Z1726⟩,(R u116 (R u108 Z3098 108) 116),Z4130⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z5185,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u108 Z2197 108),(R (R Z7647 u24 24) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3408⟩,⟨⟨Z295,Z4542,Z295,Z295⟩,⟨(R u91 Z1385 91),Z5636,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u46 (R u16 Z2439 16) 46),Z3722⟩,⟨⟨Z565,Z4726,Z565,Z565⟩,⟨Z1537,Z6717,Z1537,Z1537⟩,(R u57 Z2929 57),(R Z3998 u8 8)⟩,⟨⟨Z766,Z4976,Z766,Z766⟩,⟨(R Z1814 u100 100),(R Z7029 u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3155,Z4168⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4404,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1102 21),Z5326,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7738 u118 118),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3472⟩,⟨⟨(R u104 Z383 104),(R Z4586 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u27 Z1402 27),(R Z5788 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2563 u52 52),Z3784⟩,⟨⟨Z621,(R Z4767 u8 8),Z621,Z621⟩,⟨(R u27 Z1554 27),Z6797,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2949 57),(R Z4040 u8 8)⟩,⟨⟨(R u16 Z796 16),Z5079,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1897 101),(R (R (R Z7115 u24 24) u88 88) u118 118),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3219,Z4218⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4446,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5432,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u46 Z2341 46),Z3564⟩,⟨⟨Z471,Z4628,Z471,Z471⟩,⟨Z1483,(R (R Z6053 u24 24) u88 88),Z1483,Z1483⟩,(R Z2646 u119 119),Z3837⟩,⟨⟨Z676,(R Z4852 u8 8),Z676,Z676⟩,⟨(R u91 Z1597 91),(R Z6876 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2981 121),Z4078⟩,⟨⟨Z898,Z5106,Z898,Z898⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z7235 u24 24) u88 88) u118 118),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3276,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z5159,Z934,Z934⟩,⟨(R u108 Z2145 108),(R (R (R Z7511 u24 24) u88 88) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3372⟩,⟨⟨(R Z192 u100 100),Z4510,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1355,Z5507,Z1355,Z1355⟩,Z2418,Z3642⟩,⟨⟨(R u27 Z522 27),Z4686,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,(R (R (R Z6484 u24 24) u88 88) u118 118),Z1518,Z1518⟩,(R (R Z2774 u38 38) u56 56),Z3888⟩,⟨⟨(R u16 Z726 16),Z4910,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1759 u100 100),Z6954,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z3112 57),Z4136⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1025 116),Z5213,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z2250 108),(R (R Z7655 u24 24) u88 88),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3420⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4550,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),(R Z5710 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2488,Z3745⟩,⟨⟨(R u16 Z577 16),(R Z4736 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1541,(R Z6729 u119 119),Z1541,Z1541⟩,(R u121 Z2933 121),(R Z4006 u8 8)⟩,⟨⟨(R Z773 u80 80),(R Z5020 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z7044,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,(R u46 Z3172 46),Z4182⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5388,Z1113,Z1113⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7848 u119 119) u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3495⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨(R u91 Z1422 91),Z5814,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2577,Z3811⟩,⟨⟨Z645,(R (R Z4803 u8 8) u100 100),Z645,Z645⟩,⟨(R u27 Z1564 27),(R (R Z6820 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2953 57),(R Z4048 u8 8)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5088,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1902 101),(R Z7142 u118 118),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3233,Z4228⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5452,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u46 (R Z2350 u38 38) 46),Z3574⟩,⟨⟨Z480,Z4644,Z480,Z480⟩,⟨(R Z1498 u85 85),Z6058,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u120 (R u116 Z2680 116) 120),Z3854⟩,⟨⟨(R u16 Z682 16),(R (R Z4861 u8 8) u100 100),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6901,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u57 (R u27 Z3014 27) 57),Z4090⟩,⟨⟨Z906,Z5112,Z906,Z906⟩,⟨(R u101 Z1997 101),(R (R Z7308 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3285 u56 56),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4342,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z5170,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2168 u110 110),(R Z7560 u128 128),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3378⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4518,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),(R Z5550 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3661⟩,⟨⟨(R u91 Z544 91),Z4698,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1529,(R (R (R Z6488 u24 24) u88 88) u119 119),Z1529,Z1529⟩,(R (R Z2779 u38 38) u56 56),(R Z3980 u8 8)⟩,⟨⟨(R u16 Z732 16),Z4953,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1773,(R (R Z6972 u24 24) u88 88),Z1773,Z1773⟩,(R u121 Z3136 121),Z4146⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4386,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),Z5283,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2256 108),(R (R (R Z7679 u24 24) u88 88) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3437⟩,⟨⟨(R Z326 u5 5),(R Z4562 u100 100),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1394,Z5737,Z1394,Z1394⟩,(R u121 Z2516 121),Z3750⟩,⟨⟨(R u108 Z595 108),(R Z4754 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1545,(R (R Z6752 u24 24) u88 88),Z1545,Z1545⟩,(R u121 Z2940 121),(R Z4014 u8 8)⟩,⟨⟨(R u16 Z778 16),Z5054,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7057,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u46 Z3178 46),Z4190⟩⟩,⟨⟨⟨Z88,Z4428,Z88,Z88⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),Z5415,(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,(R u37 Z2291 37),Z3512⟩,⟨⟨(R u1 Z424 1),Z4610,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1426 91),Z5850,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2587,Z3817⟩,⟨⟨Z666,(R Z4811 u8 8),Z666,Z666⟩,⟨(R u91 Z1580 91),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2973 121),Z4060⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5092 u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z7174,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R Z3260 u128 128),Z4248⟩⟩,⟨⟨⟨Z141,Z4468,Z141,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5465 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u46 (R Z2355 u38 38) 46),Z3589⟩,⟨⟨Z485,Z4652,Z485,Z485⟩,⟨Z1502,(R (R Z6122 u24 24) u88 88),Z1502,Z1502⟩,(R u116 Z2688 116),Z3861⟩,⟨⟨(R u46 Z689 46),(R Z4870 u8 8),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6907,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u121 (R u91 Z3040 91) 121),Z4110⟩,⟨⟨Z914,Z5131,Z914,Z914⟩,⟨(R u120 (R u104 Z2053 104) 120),(R (R Z7334 u24 24) u88 88),(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,Z3322,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5146,Z924,Z924⟩,⟨(R u121 Z2106 121),Z7343,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3335⟩,⟨⟨(R Z164 u8 8),Z4486,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1329,Z5473,Z1329,Z1329⟩,Z2401,Z3620⟩,⟨⟨Z504,Z4668,Z504,Z504⟩,⟨Z1507,(R (R Z6354 u24 24) u88 88),Z1507,Z1507⟩,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨⟨Z705,(R Z4889 u8 8),Z705,Z705⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6920 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z3076 u44 44) u52 52),Z4120⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4360,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5177,Z989,Z989⟩,⟨(R Z2193 u44 44),(R (R (R Z7641 u24 24) u88 88) u119 119),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3386⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4528,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1382 91),Z5591,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2433,Z3708⟩,⟨⟨(R u91 Z555 91),Z4708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1534,(R Z6683 u119 119),Z1534,Z1534⟩,(R Z2829 u56 56),(R Z3992 u8 8)⟩,⟨⟨Z763,Z4964,Z763,Z763⟩,⟨Z1791,(R (R (R Z6981 u24 24) u88 88) u128 128),Z1791,Z1791⟩,(R u121 Z3144 121),Z4158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4396,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5322,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z2268 108),(R (R (R (R Z7687 u24 24) u88 88) u119 119) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3469⟩,⟨⟨Z349,(R Z4580 u100 100),Z349,Z349⟩,⟨(R u27 Z1399 27),(R Z5773 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2547,Z3763⟩,⟨⟨(R u108 Z611 108),(R Z4762 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1551,Z6769,Z1551,Z1551⟩,Z2946,(R Z4028 u8 8)⟩,⟨⟨(R u16 Z787 16),Z5072,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1894 101),(R (R Z7108 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4206⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4438,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z5424,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,(R u101 Z2322 101),Z3524⟩,⟨⟨(R u65 Z450 65),Z4622,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),(R Z6022 u119 119),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2618 u52 52),Z3830⟩,⟨⟨(R u16 Z672 16),(R Z4838 u8 8),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1591 91),Z6851,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2978 121),Z4070⟩,⟨⟨Z885,Z5100,Z885,Z885⟩,⟨(R u37 Z1972 37),(R (R Z7228 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3270,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,(R Z5155 u100 100),Z931,Z931⟩,⟨(R u46 Z2134 46),(R (R Z7507 u24 24) u88 88),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3352⟩,⟨⟨(R Z189 u100 100),Z4504,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1345,Z5480,Z1345,Z1345⟩,Z2412,Z3637⟩,⟨⟨Z510,Z4676,Z510,Z510⟩,⟨Z1512,(R (R Z6454 u24 24) u88 88),Z1512,Z1512⟩,Z2758,Z3881⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4902 u8 8),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1734 u38 38),(R Z6931 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3105,Z4131⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1013 u52 52),Z5190,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z2201 108),(R (R (R Z7649 u24 24) u88 88) u118 118),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3412⟩,⟨⟨Z296,Z4544,Z296,Z296⟩,⟨(R u91 Z1387 91),Z5656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u16 Z2445 16),Z3724⟩,⟨⟨(R u16 Z566 16),Z4728,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1538,(R (R Z6719 u24 24) u88 88),Z1538,Z1538⟩,(R u121 Z2930 121),(R Z4000 u8 8)⟩,⟨⟨Z770,Z4984,Z770,Z770⟩,⟨(R Z1815 u100 100),(R (R Z7035 u118 118) u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3158,Z4170⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4410,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1103 21),Z5333,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7761 u119 119),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3475⟩,⟨⟨(R u104 Z386 104),(R Z4588 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u27 Z1403 27),Z5796,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2565 u52 52),Z3786⟩,⟨⟨(R Z640 u5 5),(R (R Z4774 u8 8) u100 100),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R Z6803 u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2950 57),(R Z4042 u8 8)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5081,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1898 101),(R (R (R Z7116 u24 24) u88 88) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3220,Z4220⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4448,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z5433 u100 100),Z1254,Z1254⟩,(R u46 Z2342 46),Z3566⟩,⟨⟨Z472,Z4638,Z472,Z472⟩,⟨(R Z1494 u85 85),(R (R Z6054 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u120 (R u116 Z2674 116) 120),Z3839⟩,⟨⟨(R u46 Z678 46),(R Z4856 u8 8),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1598 91),(R (R Z6881 u118 118) u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2982 121),Z4080⟩,⟨⟨Z901,Z5107,Z901,Z901⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z7236 u24 24) u88 88) u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3277,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z5162,Z935,Z935⟩,⟨(R u108 Z2147 108),Z7522,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3373⟩,⟨⟨(R Z193 u100 100),Z4512,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1356,Z5508,Z1356,Z1356⟩,Z2420,Z3644⟩,⟨⟨(R u27 Z531 27),Z4688,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1524,(R (R (R Z6485 u24 24) u88 88) u119 119),Z1524,Z1524⟩,(R (R Z2776 u38 38) u56 56),(R Z3974 u8 8)⟩,⟨⟨(R u16 Z728 16),Z4914,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1760 u100 100),(R Z6956 u118 118),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3116 57),Z4138⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1030 116),Z5220,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z2252 108),(R (R (R Z7657 u24 24) u88 88) u118 118),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3425⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4552,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),(R Z5715 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2490 57),Z3746⟩,⟨⟨(R u16 Z582 16),(R Z4748 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1542,(R Z6730 u128 128),Z1542,Z1542⟩,(R u121 Z2934 121),(R Z4008 u8 8)⟩,⟨⟨(R Z774 u80 80),Z5039,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1879 37),(R Z7050 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3173,Z4184⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,(R u46 (R u37 Z2281 37) 46),Z3496⟩,⟨⟨(R u1 Z408 1),Z4600,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1423 91),Z5821,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2581 116),Z3813⟩,⟨⟨Z648,(R Z4804 u8 8),Z648,Z648⟩,⟨(R u27 Z1565 27),(R (R Z6824 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2954 57),Z4052⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5089,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1903 101),(R Z7143 u119 119),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3234,Z4232⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5461,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u46 (R Z2351 u38 38) 46),Z3575⟩,⟨⟨Z481,Z4646,Z481,Z481⟩,⟨(R Z1499 u85 85),Z6064,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2682 116),Z3858⟩,⟨⟨(R u46 (R u16 Z684 16) 46),(R (R Z4866 u8 8) u100 100),(R u46 (R u16 Z684 16) 46),(R u46 (R u16 Z684 16) 46)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6903,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 (R u27 Z3015 27) 57),Z4094⟩,⟨⟨Z908,Z5113,Z908,Z908⟩,⟨(R u101 Z1999 101),Z7310,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3317,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4344,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z5171,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,(R (R Z7633 u24 24) u88 88),Z2170,Z2170⟩,Z3380⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨(R u91 Z1378 91),Z5557,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2429,Z3663⟩,⟨⟨(R u91 Z546 91),Z4700,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1530,(R (R (R Z6489 u24 24) u88 88) u128 128),Z1530,Z1530⟩,Z2817,(R Z3982 u8 8)⟩,⟨⟨(R u16 Z733 16),Z4958,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1786,(R (R Z6973 u24 24) u88 88),Z1786,Z1786⟩,(R u121 Z3137 121),Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1044 21),(R Z5317 u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2259 108),(R (R (R Z7680 u24 24) u88 88) u119 119),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3441⟩,⟨⟨Z334,(R Z4564 u100 100),Z334,Z334⟩,⟨(R u27 Z1395 27),(R Z5760 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2519 121),Z3752⟩,⟨⟨(R u108 Z600 108),(R Z4757 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1546,Z6755,Z1546,Z1546⟩,(R u121 Z2941 121),(R Z4016 u8 8)⟩,⟨⟨(R u16 Z780 16),Z5055,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1890 101),(R (R Z7083 u24 24) u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z3180,Z4192⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4430 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),Z5416,(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,(R u101 Z2313 101),Z3514⟩,⟨⟨Z429,Z4612,Z429,Z429⟩,⟨(R u91 Z1427 91),Z5851,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2592 u118 118),Z3818⟩,⟨⟨Z668,(R Z4812 u8 8),Z668,Z668⟩,⟨(R u91 Z1584 91),Z6839,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2974 121),Z4062⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5093,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1938 101),Z7178,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3262 u119 119) u128 128),Z4250⟩⟩,⟨⟨⟨Z151,Z4470,Z151,Z151⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5466 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2382,Z3591⟩,⟨⟨Z488,Z4656,Z488,Z488⟩,⟨Z1503,(R (R Z6185 u24 24) u88 88),Z1503,Z1503⟩,(R u120 (R u116 Z2691 116) 120),Z3862⟩,⟨⟨(R u46 Z690 46),(R Z4874 u8 8),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6914 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4112⟩,⟨⟨Z918,Z5135,Z918,Z918⟩,⟨(R u120 (R u104 Z2057 104) 120),(R (R Z7338 u24 24) u88 88),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,Z3325,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R Z5148 u100 100),Z927,Z927⟩,⟨Z2112,(R Z7390 u119 119),Z2112,Z2112⟩,Z3337⟩,⟨⟨Z172,Z4488,Z172,Z172⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,Z2403,Z3632⟩,⟨⟨Z506,Z4670,Z506,Z506⟩,⟨Z1509,(R (R Z6449 u24 24) u88 88),Z1509,Z1509⟩,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨⟨Z714,(R Z4892 u8 8),Z714,Z714⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6921,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z3077 u44 44) u52 52),Z4122⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1010 u24 24),Z5180,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z2194 u44 44),(R (R (R Z7642 u24 24) u88 88) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3388⟩,⟨⟨Z287,Z4532,Z287,Z287⟩,⟨(R u91 Z1383 91),Z5601,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2435,Z3716⟩,⟨⟨(R u91 Z557 91),Z4722,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1535,Z6714,Z1535,Z1535⟩,(R Z2830 u56 56),(R Z3994 u8 8)⟩,⟨⟨Z764,Z4965,Z764,Z764⟩,⟨(R Z1812 u100 100),(R Z6998 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z3149 121),Z4162⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5324,Z1095,Z1095⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7696 u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3470⟩,⟨⟨Z350,(R Z4582 u100 100),Z350,Z350⟩,⟨(R u27 Z1400 27),(R Z5786 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2558,Z3776⟩,⟨⟨(R Z612 u80 80),(R Z4765 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1552,(R Z6776 u118 118),Z1552,Z1552⟩,(R u57 Z2947 57),(R Z4030 u8 8)⟩,⟨⟨(R u16 Z789 16),Z5073,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1895 101),(R (R Z7109 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4210⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4442,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z5429,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,(R Z2325 u110 110),Z3525⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨Z1470,(R Z6024 u119 119),Z1470,Z1470⟩,(R Z2619 u52 52),Z3833⟩,⟨⟨(R u16 Z673 16),(R Z4847 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1592 91),(R Z6854 u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2979 121),Z4072⟩,⟨⟨Z894,Z5101,Z894,Z894⟩,⟨(R u37 Z1973 37),(R (R Z7229 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3271,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R Z5156 u100 100),Z932,Z932⟩,⟨(R u46 Z2135 46),(R (R (R Z7509 u24 24) u88 88) u118 118),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3353⟩,⟨⟨(R Z190 u100 100),Z4506,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1350,Z5492,Z1350,Z1350⟩,Z2414,Z3639⟩,⟨⟨Z512,Z4682,Z512,Z512⟩,⟨Z1513,(R (R Z6458 u24 24) u88 88),Z1513,Z1513⟩,Z2762,Z3883⟩,⟨⟨Z724,(R Z4903 u8 8),Z724,Z724⟩,⟨(R Z1735 u38 38),(R (R Z6947 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3106 57),Z4132⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4370,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5191,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u108 Z2203 108),(R (R (R Z7650 u24 24) u88 88) u119 119),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3415⟩,⟨⟨Z298,Z4546,Z298,Z298⟩,⟨(R u91 Z1388 91),(R Z5671 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u46 (R u16 Z2451 16) 46),Z3742⟩,⟨⟨(R u16 Z570 16),Z4730,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1539,Z6726,Z1539,Z1539⟩,(R u121 Z2931 121),(R Z4002 u8 8)⟩,⟨⟨(R Z771 u80 80),Z4988,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R (R Z7041 u24 24) u88 88),Z1822,Z1822⟩,(R u46 Z3161 46),Z4178⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1104 21),(R Z5381 u100 100),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7790 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3488⟩,⟨⟨(R u104 Z392 104),Z4590,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1404 27),Z5800,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2570 116),Z3792⟩,⟨⟨(R Z642 u5 5),(R Z4784 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z6818 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2951 57),(R Z4044 u8 8)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5082,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1899 101),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3221,Z4222⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5443,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 Z2345 46),Z3568⟩,⟨⟨Z475,Z4640,Z475,Z475⟩,⟨(R Z1495 u85 85),(R (R Z6055 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2677 116),Z3840⟩,⟨⟨(R u46 Z680 46),(R Z4857 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1606,(R (R Z6883 u119 119) u128 128),Z1606,Z1606⟩,(R u57 (R u27 Z3003 27) 57),(R Z4084 u100 100)⟩,⟨⟨Z904,Z5108,Z904,Z904⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z7237 u24 24) u88 88) u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3280,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4332 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5163,Z936,Z936⟩,⟨(R u108 Z2157 108),(R Z7528 u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3375⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4514 u100 100),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1357,Z5535,Z1357,Z1357⟩,Z2421,Z3645⟩,⟨⟨Z534,Z4690,Z534,Z534⟩,⟨Z1527,(R (R (R Z6486 u24 24) u88 88) u119 119),Z1527,Z1527⟩,(R (R Z2777 u38 38) u56 56),(R Z3976 u8 8)⟩,⟨⟨(R u16 Z729 16),Z4943,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1761 u100 100),(R Z6958 u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3118 57),Z4140⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4382 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1031 116),(R Z5270 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z2253 108),(R (R (R Z7658 u24 24) u88 88) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3432⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4556 u100 100),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1392 91),Z5735,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 Z2493 57),Z3747⟩,⟨⟨(R Z589 u44 44),(R Z4752 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1543,(R (R Z6736 u24 24) u88 88),Z1543,Z1543⟩,(R u121 Z2935 121),(R (R Z4010 u8 8) u100 100)⟩,⟨⟨(R Z775 u80 80),Z5040,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1880 37),(R Z7051 u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u46 Z3174 46),Z4186⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4420,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,Z5401,Z1115,Z1115⟩,(R u46 (R u37 Z2284 37) 46),Z3508⟩,⟨⟨(R u1 Z411 1),Z4602,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),Z5841,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2582 116),Z3814⟩,⟨⟨Z660,(R Z4806 u8 8),Z660,Z660⟩,⟨(R u27 Z1566 27),(R (R (R Z6826 u24 24) u88 88) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2955 57),Z4054⟩,⟨⟨Z830,Z5090,Z830,Z830⟩,⟨(R u101 Z1904 101),(R Z7166 u128 128),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z3258 u119 119) u128 128),Z4244⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u46 (R Z2353 u38 38) 46),Z3578⟩,⟨⟨Z482,Z4648,Z482,Z482⟩,⟨Z1500,(R Z6092 u118 118),Z1500,Z1500⟩,(R u120 (R u116 Z2684 116) 120),Z3859⟩,⟨⟨(R u46 (R u16 Z686 16) 46),(R (R Z4867 u8 8) u100 100),(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6905 u24 24) u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u121 (R u91 Z3029 91) 121),Z4096⟩,⟨⟨Z909,Z5114,Z909,Z909⟩,⟨(R u120 (R u104 Z2047 104) 120),(R (R Z7332 u24 24) u88 88),(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,Z3319,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5172,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2181,(R (R Z7634 u24 24) u88 88),Z2181,Z2181⟩,Z3382⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4522,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z5569,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2430,Z3666⟩,⟨⟨(R u91 Z548 91),Z4702,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1531,(R (R (R Z6490 u24 24) u88 88) u128 128),Z1531,Z1531⟩,Z2821,(R Z3986 u8 8)⟩,⟨⟨(R u16 Z734 16),Z4959,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1787,(R (R Z6977 u24 24) u88 88),Z1787,Z1787⟩,(R u121 Z3138 121),(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1053 21),Z5318,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z2261 108),(R (R (R Z7681 u24 24) u88 88) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3443⟩,⟨⟨Z335,(R Z4568 u100 100),Z335,Z335⟩,⟨(R u27 Z1396 27),(R Z5767 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2525 121),Z3754⟩,⟨⟨Z605,(R (R Z4758 u8 8) u100 100),Z605,Z605⟩,⟨Z1547,(R Z6761 u118 118),Z1547,Z1547⟩,(R u121 Z2943 121),(R Z4018 u8 8)⟩,⟨⟨(R u16 Z781 16),Z5056,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1891 101),(R Z7092 u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4198⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4432 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5417,Z1148,Z1148⟩,(R u101 Z2316 101),Z3515⟩,⟨⟨(R u65 Z434 65),Z4616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),Z5852,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2594,Z3820⟩,⟨⟨Z669,(R Z4820 u8 8),Z669,Z669⟩,⟨(R u91 Z1585 91),Z6843,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2975 121),Z4064⟩,⟨⟨(R u65 Z859 65),Z5095,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1969 37),(R Z7185 u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3265,Z4252⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨Z1307,(R Z5467 u100 100),Z1307,Z1307⟩,Z2388,Z3593⟩,⟨⟨Z497,Z4662,Z497,Z497⟩,⟨Z1504,(R (R Z6186 u24 24) u88 88),Z1504,Z1504⟩,(R u116 (R Z2697 u100 100) 116),Z3863⟩,⟨⟨(R u46 Z691 46),(R Z4883 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6915 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3052,Z4114⟩,⟨⟨Z920,Z5136,Z920,Z920⟩,⟨(R u104 (R Z2059 u100 100) 104),(R (R (R Z7340 u24 24) u88 88) u118 118),(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,Z3326,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21382 ok21382)
