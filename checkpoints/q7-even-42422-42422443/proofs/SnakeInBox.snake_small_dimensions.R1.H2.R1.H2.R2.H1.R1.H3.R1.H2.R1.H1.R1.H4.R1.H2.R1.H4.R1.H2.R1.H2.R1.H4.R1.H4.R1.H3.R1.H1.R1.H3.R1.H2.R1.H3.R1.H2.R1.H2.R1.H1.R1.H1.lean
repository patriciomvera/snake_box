import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 10920724719606218145828) (lf 8855274923874838855732) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455614601) (lf 129751499767816) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 9445795929609149972560) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1294470) (lf 8264916047727113371672) (lf 1294470) (lf 1294470)) (node (lf 35737416622121) (lf 9298276029010826690656) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 7674539170375017906196) (lf 53332287348809) (lf 53332287348809)) (lf 17114816731)) (node (node (lf 48930482233365) (lf 9372062965723380514840) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120639541) (lf 1466400) (lf 8120639541) (lf 8120639541)) (node (lf 6510288977) (lf 129752707727386) (lf 6510288977) (lf 6510288977)) (lf 141304359002361)) (node (node (lf 1302559) (lf 9371729708147047514152) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 81372987424776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129722712165) (lf 114360215797796) (lf 62129722712165) (lf 62129722712165)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 1342130966160048162) (lf 9298239976024551850036) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436448781) (lf 84671790792716) (lf 5436448781) (lf 5436448781)) (lf 2056419)) (node (node (lf 1812127763) (lf 8412526029114077249560) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 846775145363636232) (lf 106114751766697) (lf 106114751766697)) (node (lf 761947) (lf 8707601874500905631764) (lf 761947) (lf 761947)) (lf 141304224768189)) (node (node (lf 10404369013426366930962) (lf 8855211860285916020764) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1531963) (lf 16577429564) (lf 1531963) (lf 1531963)) (node (lf 15101296848) (lf 990888681219162144) (lf 15101296848) (lf 15101296848)) (lf 9482770506747171700960)) (node (node (lf 87046201075363972919820312) (lf 8265096200508301541416) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325103) (lf 936823494652723208) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091565) (lf 108863462883376) (lf 139104396091565) (lf 139104396091565)) (lf 3440961))) (node (node (node (lf 1351813) (lf 8412417942723020161048) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 8486466149786613104704) (lf 33538393350157) (lf 33538393350157)) (node (lf 16107962577) (lf 7305649320498383061004) (lf 16107962577) (lf 16107962577)) (lf 16980549845)) (node (node (lf 86321931657363) (lf 8855301930079440338968) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 1112485874379390988) (lf 33538661720085) (lf 33538661720085)) (node (lf 105181121531399715726983196) (lf 1153002877057957908) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2089087)) (node (node (lf 51129505521691) (lf 8265105201110486532124) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 1112518864292118608) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676963) (lf 114355115524128) (lf 15906676963) (lf 15906676963)) (lf 3195149)) (node (node (lf 99517413499043) (lf 6862999537914772619308) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728433) (lf 9445471630853560107016) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507192090855) (lf 108864268189756) (lf 132507192090855) (lf 132507192090855)) (lf 3244369))) (node (node (node (lf 79791760605869319544422404) (lf 9371657641756916432920) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846773498580074636) (lf 9372081002112122585152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 108861046964236) (lf 16443482325) (lf 16443482325)) (lf 13872496543863466033208)) (node (node (lf 7822230218758660702340) (lf 9150548914451132366872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 936847139119169562) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 7305703371390492999706) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023808625)) (node (node (lf 51131384569869) (lf 9298167906335885885470) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 6493884492663606050824) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720617126) (lf 15972810784) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178785)) (node (node (lf 6912548903) (lf 8265105209906579554348) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 8707754990291166740488) (lf 1630279) (lf 1630279)) (node (lf 70926084202577) (lf 1062958370959065158) (lf 70926084202577) (lf 70926084202577)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 8265006135112823734324) (lf 97318121824393) (lf 97318121824393)) (node (lf 745549) (lf 666609712812425228) (lf 745549) (lf 745549)) (node (lf 1153054011731607728) (lf 15838576728) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214699017) (lf 9297933715856727310360) (lf 2214699017) (lf 2214699017)) (node (lf 3288703017) (lf 9150666049822886068324) (lf 3288703017) (lf 3288703017)) (node (lf 48934106505241) (lf 846758097832902676) (lf 48934106505241) (lf 48934106505241)) (lf 9372081034554964132026)) (node (node (lf 101715094446217) (lf 9371657643955939688476) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 936847139790258212) (lf 8120639529) (lf 8120639529)) (node (lf 6510223393) (lf 9445795899922336022554) (lf 6510223393) (lf 6510223393)) (lf 141304358969569)) (node (node (lf 10671579287) (lf 9297969753449839362088) (lf 10671579287) (lf 10671579287)) (node (lf 4362592303) (lf 7305604282303086018568) (lf 4362592303) (lf 4362592303)) (node (lf 110016824881924623630630988) (lf 990882084149723172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 1080987063388209219) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8265006138411358617658) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 792710503452639244) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 10403094675) (lf 9297969744653746339864) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328744) (lf 1112503466297262088) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 745499) (lf 8707655917696434176020) (lf 745499) (lf 745499)) (lf 141304224719037)) (node (node (lf 120409073885339) (lf 7084360458003596869660) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 16577511494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589652176) (lf 103359999082528) (lf 140752589652176) (lf 140752589652176)) (lf 9482770504547611443392)) (node (node (lf 15235063971) (lf 8855401018067335692328) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1062924286098145288) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399415980) (lf 8117504237917893689392) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 9297861658262689251352) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9371909865326282195008) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 8707601870102859120652) (lf 14698602707) (lf 14698602707)) (lf 16443416757)) (node (node (lf 117108525670547) (lf 7896107267041817853976) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 1112503466565697548) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890978005) (lf 8781713109969049321492) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985967)) (node (node (lf 33537051025421) (lf 9371972895929856196636) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 2023512) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 1071971067906097184) (lf 134706081079461) (lf 134706081079461)) (lf 3522835)) (node (node (lf 125905692598437) (lf 9371756731943835041836) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151792) (lf 8117360100739585015816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140203907735727) (lf 1071960072789884988) (lf 140203907735727) (lf 140203907735727)) (lf 3227993))) (node (node (node (lf 900803497552822404) (lf 7895963151853741735960) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 9150593976835685220424) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364884) (lf 8117504218126684389388) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664)) (node (node (lf 5838725143) (lf 8486511163792654336024) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 135801497583648) (lf 1466535) (lf 1466535)) (node (lf 6510272543) (lf 103364428267546) (lf 6510272543) (lf 6510272543)) (lf 70927023743041)) (node (node (lf 103914386186381) (lf 7084324435803647606824) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 8117197971152999383048) (lf 139100906021037) (lf 139100906021037)) (node (lf 8255283307) (lf 1153052355081388064) (lf 8255283307) (lf 8255283307)) (lf 3195173)) (node (node (lf 11342766215) (lf 9298167914032467279916) (lf 11342766215) (lf 11342766215)) (node (lf 126458200129735) (lf 114358336749576) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084186161) (lf 130855172161606) (lf 70926084186161) (lf 70926084186161)) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222793) (lf 8486466143189543338036) (lf 101716705222793) (lf 101716705222793)) (node (lf 745539) (lf 666609716570521612) (lf 745539) (lf 745539)) (node (lf 2056437) (lf 1153051255569743960) (lf 2056437) (lf 2056437))) (node (node (lf 5436088333) (lf 7084333434206809341976) (lf 5436088333) (lf 5436088333)) (node (lf 7583834161) (lf 9372081028500401651824) (lf 7583834161) (lf 7583834161)) (node (lf 66526426865689) (lf 990873288056242196) (lf 66526426865689) (lf 66526426865689)) (lf 70926889492573)) (node (node (lf 828746454143238280) (lf 9371702679952213475356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 1112497971423395888) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800609) (lf 90165859352608) (lf 53332555800609) (lf 53332555800609)) (lf 141304224751841)) (node (node (lf 2214846489) (lf 7822284270745919422504) (lf 2214846489) (lf 2214846489)) (node (lf 8523341883) (lf 84671522357256) (lf 8523341883) (lf 8523341883)) (node (lf 110016824868412175078228012) (lf 129753378816036) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195197))) (node (node (node (lf 10000343173) (lf 6346382606463792283672) (lf 10000343173) (lf 10000343173)) (node (lf 7315267629) (lf 9298185936127558189114) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 76971719786508) (lf 7449731143) (lf 7449731143)) (lf 8121131093)) (node (node (lf 14161240211) (lf 8264979098121896673304) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 12013600776) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 108861583835156) (lf 16846135515) (lf 16846135515)) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 9371756723147742019612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 990906275217506384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772459235) (lf 1071960072789655584) (lf 15772459235) (lf 15772459235)) (lf 3293443)) (node (node (lf 55528894308389) (lf 9298167911833444024360) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 6936714436824497684488) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856929895) (lf 990888681219489840) (lf 62129856929895) (lf 62129856929895)) (lf 3162443))) (node (node (node (lf 1368199) (lf 6862900447727854010392) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9371954901322555981888) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 792710506137124876) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 117108525703317) (lf 8265096191712208519192) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 9396215820) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733455517) (lf 936833390257373210) (lf 121510733455517) (lf 121510733455517)) (lf 1153061709118619838)) (node (node (lf 33537319477269) (lf 8855193846986918133790) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 16577822828) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 129749620555808) (lf 1892455) (lf 1892455)) (lf 3326229)) (node (node (lf 125906229436549) (lf 7896071249239915102252) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674953) (lf 8117414143935113560072) (lf 15369674953) (lf 15369674953)) (node (lf 1080995317913796782) (lf 130854501072956) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3244381))) (node (node (node (lf 9887797121271134789636) (lf 8855193843688383250456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879702695) (lf 8855446079352376918102) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 9395961868) (lf 118211661586583) (lf 118211661586583)) (lf 8389615675)) (node (node (lf 14429659287) (lf 9371954879332323426328) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 135802974158880) (lf 2023615) (lf 2023615)) (node (lf 12913153246644708950046) (lf 8117504225823265783834) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 70926889590849)) (node (node (lf 121506572181645) (lf 8855211866882985787432) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557073053) (lf 9445363544462503018504) (lf 106115557073053) (lf 106115557073053)) (node (lf 1007723) (lf 8707655926492527198244) (lf 1007723) (lf 1007723)) (lf 3162411)) (node (node (lf 11745419399) (lf 9298276000423524368428) (lf 11745419399) (lf 11745419399)) (node (lf 126458200121478) (lf 9127526408) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192107217) (lf 1153035862406791248) (lf 132507192107217) (lf 132507192107217)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 8855464075059188760628) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 7305604284502109274124) (lf 1925339) (lf 1925339)) (node (lf 2056439) (lf 130857722298476) (lf 2056439) (lf 2056439))) (node (node (lf 5436219401) (lf 6862999526919656341528) (lf 5436219401) (lf 5436219401)) (node (lf 132503030849709) (lf 806229004821676040) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 1153002877057499156) (lf 66526426767385) (lf 66526426767385)) (lf 68727329235005)) (node (node (lf 50029859659795) (lf 7379472334386467536924) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416524441) (lf 16577331248) (lf 12416524441) (lf 12416524441)) (node (lf 53332287299617) (lf 1071946878649925664) (lf 53332287299617) (lf 53332287299617)) (lf 141304224555201)) (node (node (lf 4362346525) (lf 9150449844055423057960) (lf 4362346525) (lf 4362346525)) (node (lf 12953575611) (lf 738665108095631368) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639781) (lf 103365904662576) (lf 139104127639781) (lf 139104127639781)) (lf 3277119))) (node (node (node (lf 11074117765) (lf 7084252369413516525592) (lf 11074117765) (lf 11074117765)) (node (lf 4094009357) (lf 9298276008120105762874) (lf 4094009357) (lf 4094009357)) (node (lf 101553901350691461298487368) (lf 1071933684510359564) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16712114405)) (node (node (lf 83418980732527781374738436) (lf 9371783742546483036184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 1153057303420731400) (lf 1532083) (lf 1532083)) (node (lf 1126020867820241050) (lf 8707800032884510294036) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 16577593424) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772442787) (lf 13288128544) (lf 15772442787) (lf 15772442787)) (lf 3178761)) (node (node (lf 88255274414894044026257412) (lf 9372026945722454507560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 8117306057544056471560) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69826438324327) (lf 8707854091473201627184) (lf 69826438324327) (lf 69826438324327)) (lf 3293515))) (node (node (node (lf 1122313) (lf 8486213926217247342616) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9298239982621621616704) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610133) (lf 846753701665669132) (lf 64327403610133) (lf 64327403610133)) (lf 2023639)) (node (node (lf 117110136348821) (lf 8265105198911463276568) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 936847138716516372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218653) (lf 1062934181702795290) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 51131384602653) (lf 9297996769550045495326) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 17181892736) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 1062970465587003424) (lf 131407143297191) (lf 131407143297191)) (lf 3277083)) (node (node (lf 8412526037914533249156) (lf 9371810775139363586092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14228717700) (lf 7674737322161552801800) (lf 14228717700) (lf 14228717700)) (node (lf 1974385) (lf 8707800060372300988486) (lf 1974385) (lf 1974385)) (lf 3162463))) (node (node (node (lf 11544002701) (lf 6641602569237720039448) (lf 11544002701) (lf 11544002701)) (node (lf 16040583343) (lf 9372062999808240975958) (lf 16040583343) (lf 16040583343)) (node (lf 135254360244374) (lf 120955675049996) (lf 135254360244374) (lf 135254360244374)) (lf 16980599019)) (node (node (lf 14429708439) (lf 9150666008041444212760) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 135803645329440) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510321753) (lf 9445669799132769419290) (lf 6510321753) (lf 6510321753)) (lf 70926621089889)) (node (node (lf 990878240020267148) (lf 7084333443002902364200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100905906333) (lf 7305577260705321746440) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943843) (lf 8117459195324550135844) (lf 16040943843) (lf 16040943843)) (lf 3309867)) (node (node (lf 1384489) (lf 8855401021365870575662) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 120955406614536) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191877809) (lf 129756331606096) (lf 132507191877809) (lf 132507191877809)) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 10920724719606218145800) (lf 9297996781644673400884) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 130851011411976) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731837136) (lf 14764703832) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1425542) (lf 8412490000317058220056) (lf 1425542) (lf 1425542)) (node (lf 3288719401) (lf 9372063005305799114848) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769431) (lf 693635712381304852) (lf 66526963769431) (lf 66526963769431)) (lf 17114816699)) (node (node (lf 48929945329673) (lf 9372080980121890029592) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543145) (lf 2023456) (lf 4362543145) (lf 4362543145)) (node (lf 8657838169) (lf 130852219371546) (lf 8657838169) (lf 8657838169)) (lf 141304359002337)) (node (node (lf 34636831121435) (lf 6862999535715749363752) (lf 34636831121435) (lf 34636831121435)) (node (lf 9298010295745849426076) (lf 8707529810309797806088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930661) (lf 8707800041680603316260) (lf 68727060930661) (lf 68727060930661)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1342130966965370924) (lf 9372026952319524274228) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7315628109) (lf 8707556834106585333772) (lf 7315628109) (lf 7315628109)) (lf 2056403)) (node (node (lf 5570256915) (lf 8486313005409049673752) (lf 5570256915) (lf 5570256915)) (node (lf 132503030833321) (lf 891811141637423112) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255152219) (lf 7674638249566820237332) (lf 8255152219) (lf 8255152219)) (lf 139105067180253)) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 936857586157355078) (lf 4094124059) (lf 4094124059)) (node (lf 17181712604) (lf 11811553312) (lf 17181712604) (lf 17181712604)) (lf 9482770506747171700928)) (node (node (lf 1335331) (lf 8855392010868080934952) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 74772696530952) (lf 12819325087) (lf 12819325087)) (node (lf 139104127590573) (lf 8707755012281399296048) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 1105927) (lf 8486204919017992585240) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 8855401031261475225664) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 7674584201973245181964) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 99516071190675) (lf 9150449835259330035736) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 846775145632071692) (lf 64325524299813) (lf 64325524299813)) (node (lf 105181121531399715726917660) (lf 120956211920916) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8658083951)) (node (node (lf 15944730714125) (lf 9371909845535072895004) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 1071971072536854608) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681061) (lf 990906273405468704) (lf 130307497681061) (lf 130307497681061)) (lf 3260685)) (node (node (lf 125905692565667) (lf 7084360466799689891884) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 7305703361494888349704) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735787) (lf 114361826410556) (lf 140203907735787) (lf 140203907735787)) (lf 3260753))) (node (node (node (lf 110512261111941) (lf 6346436649659320827928) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877965025444) (lf 8265105225299742343240) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832803989) (lf 8707754992490189996044) (lf 14832803989) (lf 14832803989)) (lf 141303956283577)) (node (node (lf 7822230220957683957892) (lf 9298122867041077215256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 936833392875012122) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 7674638252865355120666) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808609)) (node (node (lf 86322065875085) (lf 9298185920734395400222) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665325) (lf 7305541231908302716936) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925227) (lf 17180917792) (lf 1925227) (lf 1925227)) (lf 3211553)) (node (node (lf 6912598055) (lf 9150548925446248644652) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768226848834) (lf 8781541966586139164680) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 70926084202545) (lf 1153030364848652358) (lf 70926084202545) (lf 70926084202545)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 8486367063997741006900) (lf 101716705222821) (lf 101716705222821)) (node (lf 876621) (lf 6051198665889813790732) (lf 876621) (lf 876621)) (node (lf 1153054011597390000) (lf 15972810840) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288440841) (lf 9371720692151699734552) (lf 3288440841) (lf 3288440841)) (node (lf 4362477609) (lf 9372063007504822370404) (lf 4362477609) (lf 4362477609)) (node (lf 66526426882073) (lf 891794094777696276) (lf 66526426882073) (lf 66526426882073)) (lf 2072701)) (node (node (lf 828746454143238280) (lf 6346436651858344083484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 12013830180) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 846766893925957664) (lf 8657838113) (lf 8657838113)) (lf 141304358904001)) (node (node (lf 12819095707) (lf 7084387486198430908456) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 7674539163777948139528) (lf 4362592287) (lf 4362592287)) (node (lf 110016824881924623630630956) (lf 11006574628) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 1144037459110920259) (lf 2483134469) (lf 2483134469)) (node (lf 3288703013) (lf 9298023806540972556346) (lf 3288703013) (lf 3288703013)) (node (lf 663631) (lf 846753699786391564) (lf 663631) (lf 663631)) (lf 1728691)) (node (node (lf 14161191059) (lf 9371756720948718764056) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 98415418212360) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107586587) (lf 8117414150532183326740) (lf 6107586587) (lf 6107586587)) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 8486313007608072929308) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261234) (lf 1062958370958917683) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1859683) (lf 990895278289027104) (lf 1859683) (lf 1859683)) (lf 9482761497348356702400)) (node (node (lf 1017911383462019235) (lf 9150548923247225389096) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325151) (lf 1071931485487104008) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413930598572) (lf 114361021104176) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 9371648634557661675544) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 8855446067257749012544) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 6936768482219049484300) (lf 14430134419) (lf 14430134419)) (lf 991351)) (node (node (lf 117110136283283) (lf 8265042148516679974936) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 1112510063635562508) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218715) (lf 9445795896623801139220) (lf 139103322218715) (lf 139103322218715)) (lf 141304358887615)) (node (node (lf 51129237069837) (lf 9150620974244193681436) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 135805524607064) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 1153035862406725664) (lf 15906676901) (lf 15906676901)) (lf 3178773)) (node (node (lf 125906229469349) (lf 7084387488397454164012) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231119024) (lf 96766150443016) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407411994799) (lf 120958896275516) (lf 131407411994799) (lf 131407411994799)) (lf 3277145))) (node (node (node (lf 900812293645844612) (lf 8264898033328603856920) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 8265105231896812109908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (lf 136905708437688)) (node (node (lf 10268893331) (lf 8855446045267516456984) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 103366105989152) (lf 1466519) (lf 1466519)) (node (lf 8523620383) (lf 7674737332057157451802) (lf 8523620383) (lf 8523620383)) (lf 70927023611969)) (node (node (lf 121506572230797) (lf 7895981175048344272936) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 76974940848136) (lf 139100906021021) (lf 139100906021021)) (node (lf 893035) (lf 7305703376888051138596) (lf 893035) (lf 893035)) (lf 3227941)) (node (node (lf 15503532199) (lf 9371972904725949218860) (lf 15503532199) (lf 15503532199)) (node (lf 117661167575174) (lf 8707800026287440527368) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129722499121) (lf 990906273405534288) (lf 62129722499121) (lf 62129722499121)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 8855401024664405458996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876611) (lf 8117234002149041668108) (lf 876611) (lf 876611)) (node (lf 2007267) (lf 129757136912476) (lf 2007267) (lf 2007267))) (node (node (lf 5436219405) (lf 7822203197156533583896) (lf 5436219405) (lf 5436219405)) (node (lf 91882494649641645491191848) (lf 9372081032898448162936) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526963769417) (lf 9932374036) (lf 66526963769417) (lf 66526963769417)) (lf 70926889492541)) (node (node (lf 101165338640520) (lf 6641602571436743295004) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 1112503468981616688) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 990882084149297184) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751809)) (node (node (lf 35736342749209) (lf 7896071247040891846696) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 8707556831907562078216) (lf 8523341871) (lf 8523341871)) (node (lf 110016824881924623227781164) (lf 130852890460196) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3244349))) (node (node (node (lf 11074084997) (lf 6420169582758764707864) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 9150620990736868098106) (lf 4094009381) (lf 4094009381)) (node (lf 909391) (lf 990868890009731084) (lf 909391) (lf 909391)) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 8412553050711841521688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 16577003528) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 936830092259754004) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 7084387479601361141788) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 13959299123) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 936857579513495584) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 55528894341157) (lf 9371954888128416448552) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567457) (lf 7305649318299359805448) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826572574827) (lf 11811881008) (lf 69826572574827) (lf 69826572574827)) (lf 3195211))) (node (node (node (lf 1630343) (lf 7084261376612771282968) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9298185939426093072448) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076883) (lf 8117360102938608271372) (lf 51133264076883) (lf 51133264076883)) (lf 2040055)) (node (node (lf 99516071190661) (lf 9150539907251877609496) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 16577036300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766813) (lf 84668301180954) (lf 139103053766813) (lf 139103053766813)) (lf 1153061708850118846)) (node (node (lf 51129505521685) (lf 8855211861385427648542) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 15973376110) (lf 33538661785629) (lf 33538661785629)) (node (lf 61029808365639) (lf 130849266401312) (lf 61029808365639) (lf 61029808365639)) (lf 3162395)) (node (node (lf 6641602578041397330052) (lf 8855301941074556616748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295834757) (lf 103363220307976) (lf 14295834757) (lf 14295834757)) (node (lf 1144046262788374702) (lf 140750105870396) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3277149))) (node (node (node (lf 94568470126724) (lf 9150341748868272947224) (lf 94568470126724) (lf 94568470126724)) (node (lf 12819243183) (lf 9150593984532266614870) (lf 12819243183) (lf 12819243183)) (node (lf 135254360342726) (lf 1062926485121859596) (lf 135254360342726) (lf 135254360342726)) (lf 8523833435)) (node (node (lf 10671546515) (lf 9150611964845915668504) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 114354578415648) (lf 1368215) (lf 1368215)) (node (lf 12913288357932333383710) (lf 114359544709146) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 70926889525345)) (node (node (lf 121508719730837) (lf 9150359772062875484200) (lf 121508719730837) (lf 121508719730837)) (node (lf 103915996946589) (lf 666607513789169672) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040960235) (lf 103365099356196) (lf 16040960235) (lf 16040960235)) (lf 3195179)) (node (node (lf 15503581351) (lf 9372062976718496792620) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1062924286098604040) (lf 1646665) (lf 1646665)) (node (lf 132507192107185) (lf 120960238452816) (lf 132507192107185) (lf 132507192107185)) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 9371972909123995729972) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1917146) (lf 7674539165976971395084) (lf 1917146) (lf 1917146)) (node (lf 2023651) (lf 140753327095916) (lf 2023651) (lf 2023651))) (node (node (lf 5436219425) (lf 7084360455804573614104) (lf 5436219425) (lf 5436219425)) (node (lf 106114751783081) (lf 98415417753608) (lf 106114751783081) (lf 106114751783081)) (node (lf 103971162662587912732344344) (lf 7674584206371291693076) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68726792364093)) (node (node (lf 10404224882845128286226) (lf 7822194192156302082076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622825) (lf 1112518862144634928) (lf 16711622825) (lf 16711622825)) (node (lf 70925010280481) (lf 891809487940616224) (lf 70925010280481) (lf 70925010280481)) (lf 141303956250817)) (node (node (lf 4362346521) (lf 9298023796645367906344) (lf 4362346521) (lf 4362346521)) (node (lf 12953575599) (lf 792708304429383688) (lf 12953575599) (lf 12953575599)) (node (lf 130307900350637) (lf 8707709976285125509168) (lf 130307900350637) (lf 130307900350637)) (lf 3350935))) (node (node (node (lf 1155205) (lf 7822122132363240767512) (lf 1155205) (lf 1155205)) (node (lf 7315365933) (lf 9372062984415078187066) (lf 7315365933) (lf 7315365933)) (node (lf 132506252353737) (lf 1152998479010988044) (lf 132506252353737) (lf 132506252353737)) (lf 16712114389)) (node (node (lf 83418980840616371656237074) (lf 7822284261949826400280) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 98415686189068) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 8781587009179482718228) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 18143888236565) (lf 8855301932278463594524) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311931) (lf 1062963868517138483) (lf 68723839311931) (lf 68723839311931)) (node (lf 1053968771944571042) (lf 1062958370958917664) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211529)) (node (node (lf 95119098552483) (lf 9298275998224501112872) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 90169080578056) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438291503) (lf 129754184122416) (lf 69826438291503) (lf 69826438291503)) (lf 3342667))) (node (node (node (lf 2751537159) (lf 8855148807692109463576) (lf 2751537159) (lf 2751537159)) (node (lf 130304812884133) (lf 9372026958916594040896) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804051) (lf 8117414146134136815628) (lf 14832804051) (lf 14832804051)) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 8412679151501408124952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 1112503467102568468) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 6493992588950267789338) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841393)) (node (node (lf 33537050976269) (lf 8855301933377975222302) (lf 33537050976269) (lf 33537050976269)) (node (lf 95507501207548606221221916) (lf 1071986461069115443) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1108016365720846534) (lf 1071977664975962144) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293467)) (node (node (lf 8412526040113556504708) (lf 7896161321232462676012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15302459524) (lf 891787498916200456) (lf 15302459524) (lf 15302459524)) (node (lf 70926084202605) (lf 8781587036667273412678) (lf 70926084202605) (lf 70926084202605)) (lf 3211615))) (node (node (node (lf 94568470126724) (lf 7084324427007554584600) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071961176731410598) (lf 9150666047623862812768) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332287348821) (lf 129751768203276) (lf 53332287348821) (lf 53332287348821)) (lf 16980599003)) (node (node (lf 14429642887) (lf 9298239960631389061144) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 16576610336) (lf 1515577) (lf 1515577)) (node (lf 6510321745) (lf 10335485978) (lf 6510321745) (lf 6510321745)) (lf 70926621089857)) (node (node (lf 990895282651873428) (lf 8264925063722461151272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7084401006900703232156) (lf 7674512142180183867400) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846282987) (lf 108862657576996) (lf 16846282987) (lf 16846282987)) (lf 3326251)) (node (node (lf 22542605918217) (lf 7084387492795500675124) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 8707854069482969071624) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419347153) (lf 130855843250256) (lf 141303419347153) (lf 141303419347153)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 9371783757939645825076) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362699792520) (lf 140746616209416) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011731837104) (lf 1062970465587003480) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1425566) (lf 8855211858086892765208) (lf 1425566) (lf 1425566)) (node (lf 4362477615) (lf 9372081019704308629600) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348761) (lf 84672327663636) (lf 53332287348761) (lf 53332287348761)) (lf 16846250171)) (node (node (lf 48930482233353) (lf 7895918118056491204636) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362543129) (lf 129754385448992) (lf 4362543129) (lf 4362543129)) (node (lf 6510288929) (lf 140747824168986) (lf 6510288929) (lf 6510288929)) (lf 141304359002305)) (node (node (lf 2214846491) (lf 7084360464600666636328) (lf 2214846491) (lf 2214846491)) (node (lf 9298023808193998979228) (lf 6493947543058389352456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722662989) (lf 8781587017975575740452) (lf 62129722662989) (lf 62129722662989)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965354530) (lf 9372062981116543303732) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241755149) (lf 8781343810401557757964) (lf 6241755149) (lf 6241755149)) (lf 2056371)) (node (node (lf 82814444134824463330082835) (lf 8855247886883911794712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607917) (lf 1112497968739041288) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869851) (lf 792714904183635988) (lf 6241869851) (lf 6241869851)) (lf 141304224719085)) (node (node (lf 102815008792731) (lf 9297933718055750565916) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254890043) (lf 1112503470458011718) (lf 8254890043) (lf 8254890043)) (node (lf 140752589652176) (lf 1062946276330831904) (lf 140752589652176) (lf 140752589652176)) (lf 9482770506747171569856)) (node (node (lf 303139) (lf 9150539916047970631720) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 990866690986475528) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399416036) (lf 8781541988576371720240) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 8855139800492854706200) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 9150548936441364922432) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 8117306059743079727116) (lf 14698586323) (lf 14698586323)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 9298023787849274884120) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 1112492471449255948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105181121517887267174711324) (lf 129752305074196) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8523735103)) (node (node (lf 33537051025429) (lf 9371954881531346681884) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 1112519963803762768) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789605) (lf 13959299104) (lf 15369789605) (lf 15369789605)) (lf 3293453)) (node (node (lf 125906229436579) (lf 8264952087519248678956) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 7674638242969750470664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507192090799) (lf 990895278289256508) (lf 132507192090799) (lf 132507192090799)) (lf 3293521))) (node (node (node (lf 110512261243017) (lf 7084306412609045069848) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 9150548940839411433544) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206549) (lf 8781541968785162420236) (lf 134705007206549) (lf 134705007206549)) (lf 140754200477940)) (node (node (lf 7822230220957885309060) (lf 9371909843336049639448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 98417296834592) (lf 2023609) (lf 2023609)) (node (lf 1135030266232471708) (lf 8117360110635189665818) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023808577)) (node (node (lf 103914386186389) (lf 6420241649148895789096) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 7674476113383164837896) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449976939) (lf 1071986461069115424) (lf 7449976939) (lf 7449976939)) (lf 3277089)) (node (node (lf 11342766243) (lf 8412724198492798189612) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 936823495189987336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856716849) (lf 120959567364166) (lf 62129856716849) (lf 62129856716849)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 9298023803242437673012) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 6936642381429482881036) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 17180917848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435924489) (lf 6641611576436974796824) (lf 5435924489) (lf 5435924489)) (node (lf 62126769446953) (lf 9298276037806919712880) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 936830091722489876) (lf 66526963769429) (lf 66526963769429)) (lf 68727732019261)) (node (node (lf 84122707067016) (lf 7084306414808068325404) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622761) (lf 16577232932) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800657) (lf 891802890870751264) (lf 53332555800657) (lf 53332555800657)) (lf 141304358772929)) (node (node (lf 104464276209814) (lf 8855274917277769089064) (lf 104464276209814) (lf 104464276209814)) (node (lf 8523358271) (lf 693629115311538184) (lf 8523358271) (lf 8523358271)) (node (lf 110016382146554406048989228) (lf 1062939679261392932) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440955))) (node (node (node (lf 2483200005) (lf 5829873772398985314328) (lf 2483200005) (lf 2483200005)) (node (lf 4094042157) (lf 9298113878533520130106) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 891789696731185164) (lf 7449747535) (lf 7449747535)) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 7084387477402337886232) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880040) (lf 990890333439754248) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8255135771) (lf 103364025614356) (lf 8255135771) (lf 8255135771)) (lf 141304224653501)) (node (node (lf 120407194820755) (lf 8855247889082935050268) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 990906273405468723) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 12616957984) (lf 6913040483) (lf 6913040483)) (lf 3195139)) (node (node (lf 1351717) (lf 8855446054063609479208) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1152996279987732488) (lf 1581121) (lf 1581121)) (node (lf 1135039063399366828) (lf 8707800048277673082928) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 6198817661073102192664) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 9150593972437638709312) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 7305703363693911605260) (lf 14698569875) (lf 14698569875)) (lf 1040503)) (node (node (lf 86321931657349) (lf 9150485864056349065240) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 9395658764) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977949) (lf 738675003700281370) (lf 123709890977949) (lf 123709890977949)) (lf 1153061709118619886)) (node (node (lf 51131384569883) (lf 6862945487022662680606) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 16577691740) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 120952453791776) (lf 16443547813) (lf 16443547813)) (lf 3227925)) (node (node (lf 125905424130181) (lf 8264979109117012951084) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620096901296) (lf 7305757404690416893960) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140203773485231) (lf 8781641074365243818044) (lf 140203773485231) (lf 140203773485231)) (lf 3178845))) (node (node (node (lf 7379454317793297612932) (lf 8412471985918548705304) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9150548947436481200212) (lf 1433647) (lf 1433647)) (node (lf 5973401683) (lf 8707800028486463782924) (lf 5973401683) (lf 5973401683)) (lf 140754200477880)) (node (node (lf 10671562903) (lf 9150593950447406153752) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 135802302988320) (lf 1564839) (lf 1564839)) (node (lf 8523538463) (lf 108861986488346) (lf 8523538463) (lf 8523538463)) (lf 70926889590897)) (node (node (lf 121508719730843) (lf 8264916056523206393896) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 8707493781512778776584) (lf 106115557138605) (lf 106115557138605)) (node (lf 909419) (lf 7674638258362913259556) (lf 909419) (lf 909419)) (lf 3309861)) (node (node (lf 11745419427) (lf 9150666019036560490540) (lf 11745419427) (lf 11745419427)) (node (lf 126457260597382) (lf 8781587002582412951560) (lf 126457260597382) (lf 126457260597382)) (node (lf 13577380161132323012656) (lf 13959364688) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 828759099802173604) (lf 9298167918430513791028) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876635) (lf 81373255860236) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 140752253354076) (lf 2007251) (lf 2007251))) (node (node (lf 3288604681) (lf 7895990173451506008088) (lf 3288604681) (lf 3288604681)) (node (lf 97318524526761) (lf 806221308240166920) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287234073) (lf 1062930883167911956) (lf 53332287234073) (lf 53332287234073)) (lf 70926889361469)) (node (node (lf 101165338624136) (lf 6862963500321660567580) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526425) (lf 1112510066051481648) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 11006148640) (lf 70925010313249) (lf 70925010313249)) (lf 141304224686305)) (node (node (lf 4362346527) (lf 8265006128515753967656) (lf 4362346527) (lf 4362346527)) (node (lf 8523341855) (lf 8781343808202534502408) (lf 8523341855) (lf 8523341855)) (node (lf 132507057873125) (lf 140748495257636) (lf 132507057873125) (lf 132507057873125)) (lf 3277117))) (node (node (node (lf 1122437) (lf 6641530511643681980440) (lf 1122437) (lf 1122437)) (node (lf 3020201997) (lf 9298194943326812946490) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 9395503116) (lf 1712209) (lf 1712209)) (lf 7852564533)) (node (node (lf 1220629) (lf 8855274908481676066840) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 1062947927477813256) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 8117504222524730900500) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 981886983818403986) (lf 9297996768450533867548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 13960110160) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 108857557303328) (lf 15772475619) (lf 15772475619)) (lf 3326211)) (node (node (lf 88253503491431971867082756) (lf 9150666016837537234984) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 7674584199774221926408) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574823) (lf 1062946276331159600) (lf 69826572574823) (lf 69826572574823)) (lf 3244363))) (node (node (node (lf 13355901063) (lf 7822131139562495524888) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 9150620994035402981440) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327672078421) (lf 96766418878476) (lf 64327672078421) (lf 64327672078421)) (lf 2089207)) (node (node (lf 117108257235077) (lf 9298113859841822457880) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1062947927746248716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218709) (lf 990876586591125530) (lf 139103322218709) (lf 139103322218709)) (lf 1148555360443678910)) (node (node (lf 33537319477261) (lf 7084360459103108497438) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 16577839214) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400242012121219110) (lf 140746079010848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195163)) (node (node (lf 8412526040113757855906) (lf 9150449846254446313516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369576581) (lf 8707709954294892953608) (lf 15369576581) (lf 15369576581)) (node (lf 1144046262788341934) (lf 8117504250012521594950) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3293533))) (node (node (node (lf 10470137988) (lf 9297915701458217795608) (lf 10470137988) (lf 10470137988)) (node (lf 16040468655) (lf 9371954913417183887446) (lf 16040468655) (lf 16040468655)) (node (lf 135254360342678) (lf 1071933684510818316) (lf 135254360342678) (lf 135254360342678)) (lf 8523833403)) (node (node (lf 14429642899) (lf 9298185917435860516888) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 114361222430752) (lf 2023591) (lf 2023591)) (node (lf 12913288357932064948254) (lf 8707800036183045177370) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 70926889525313)) (node (node (lf 121508719730829) (lf 9297933724652820332584) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971885) (lf 6051198663690790535176) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726115) (lf 8707709969688055742500) (lf 15906726115) (lf 15906726115)) (lf 3244331)) (node (node (lf 15503515783) (lf 9372080991117006307372) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 1071931485487562760) (lf 48933703852103) (lf 48933703852103)) (node (lf 141303419363537) (lf 8707854109065387671632) (lf 141303419363537) (lf 141303419363537)) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 828759099802157192) (lf 9150620987438333214772) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6241787981) (lf 693631314334793740) (lf 6241787981) (lf 6241787981)) (node (lf 2023635) (lf 9445804952201567518828) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 7896017195049270280216) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 806234502379896840) (lf 132503030849705) (lf 132503030849705)) (node (lf 103972048137830297584074776) (lf 8117306064141126238228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 141304224768237)) (node (node (lf 10404368998033204142098) (lf 7895981168451274506268) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 1112510066856788028) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 936845484885409824) (lf 70925010214945) (lf 70925010214945)) (lf 141303956119745)) (node (node (lf 6509830169) (lf 9371810772940340330536) (lf 6509830169) (lf 6509830169)) (node (lf 12953575583) (lf 846751500763136008) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 7674737344151785357360) (lf 139104127639725) (lf 139104127639725)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 7895909108658213191704) (lf 11074183301) (lf 11074183301)) (node (lf 7315234829) (lf 7896161332227578953792) (lf 7315234829) (lf 7315234829)) (node (lf 15034097864) (lf 6493992581253686394892) (lf 15034097864) (lf 15034097864)) (lf 16712114357)) (node (node (lf 83418980840616371454885892) (lf 7896071238244798824472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 135799081533452) (lf 1466515) (lf 1466515)) (node (lf 105181121531399715726983244) (lf 9445669795834234535956) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9335178535360133824700)) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 1062963873282097232) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 1071965570347876384) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 99517145063587) (lf 9372080988917983051816) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 8707601867903835865096) (lf 106115557171377) (lf 106115557171377)) (node (lf 110620845065368920025317422) (lf 130853695766576) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178833))) (node (node (node (lf 2751668233) (lf 9150296712871999160344) (lf 2751668233) (lf 2751668233)) (node (lf 130303739076749) (lf 9298276011418640646208) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 103363488743436) (lf 121510330785941) (lf 121510330785941)) (lf 70926620893241)) (node (node (lf 7822122132367603810436) (lf 8486466127796380549144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 98416625713178) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 7674584209669826576410) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841377)) (node (node (lf 51129237020685) (lf 9298023791147809767454) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919622172) (lf 630578716770140168) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1108016365720846502) (lf 1153042459476590624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326235)) (node (node (lf 8412526040113757855876) (lf 8265096202707324796972) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125358554284164) (lf 8117459179931387346952) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129856946257) (lf 9445669823322025230406) (lf 62129856946257) (lf 62129856946257)) (lf 3244383))) (node (node (node (lf 11745353863) (lf 7822194189957278826520) (lf 11745353863) (lf 11745353863)) (node (lf 1450033) (lf 9298240000213807661152) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 130851279847436) (lf 66526426882133) (lf 66526426882133)) (lf 16980598971)) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 120958292295712) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 1062934181703254042) (lf 8657838173) (lf 8657838173)) (lf 70926620958785)) (node (node (lf 990895282651873420) (lf 8855220874082240544808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 666607517547266056) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1126030764565946594) (lf 8707755005684329529380) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178801)) (node (node (lf 26940786647049) (lf 8264979113515059462196) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 8781641045777941495816) (lf 14027399367) (lf 14027399367)) (node (lf 141303419347121) (lf 140751448047696) (lf 141303419347121) (lf 141303419347121)) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 7896071253637961613364) (lf 92919941079177) (lf 92919941079177)) (node (lf 647245) (lf 8781713103371979554824) (lf 647245) (lf 647245)) (node (lf 1085498367919390896) (lf 1153042459476590680) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11678236806) (lf 9150359763266782461976) (lf 11678236806) (lf 11678236806)) (node (lf 7583703087) (lf 9150621013826612281444) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882121) (lf 792714901499150356) (lf 66526426882121) (lf 66526426882121)) (lf 16846119099)) (node (node (lf 84122774184073) (lf 8264852999531353325596) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705081) (lf 135805524607008) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 8781713113267584204826) (lf 8657838161) (lf 8657838161)) (lf 141304358969585)) (node (node (lf 10551816850933027127318) (lf 8855247895680004816936) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362592315) (lf 6936669400828223897608) (lf 4362592315) (lf 4362592315)) (node (lf 62129722662957) (lf 9445669804630327558180) (lf 62129722662957) (lf 62129722662957)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 1135006070465912884) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370914) (lf 7896071256936496496698) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7315496973) (lf 738667307118886924) (lf 7315496973) (lf 7315496973)) (lf 1859795)) (node (node (lf 10134659219) (lf 9150395792063801491480) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607913) (lf 936847137911209992) (lf 132504104607913) (lf 132504104607913)) (node (lf 745555) (lf 96766955749396) (lf 745555) (lf 745555)) (lf 141304224719069)) (node (node (lf 120407194837147) (lf 6862999529118679597084) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 13289021510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712592) (lf 891816085010481184) (lf 17181712592) (lf 17181712592)) (lf 9482770506746634698944)) (node (node (lf 11208532131) (lf 8265105207707556298792) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 9127067656) (lf 12819226783) (lf 12819226783)) (node (lf 1080994218402152620) (lf 936845485422542896) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211591))) (node (node (node (lf 1122439) (lf 9150287705672744402968) (lf 1122439) (lf 1122439)) (node (lf 59927477723173) (lf 9298122889031309770816) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 90169349013516) (lf 14295916691) (lf 14295916691)) (lf 16443547829)) (node (node (lf 99516339626131) (lf 9371810764144247308312) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 1112497969007476748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105181121531399715324264476) (lf 130851816718356) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 115457138711704186634747966)) (node (node (lf 51129237069845) (lf 8855464061865049227292) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977645) (lf 1466456) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 1062963868517138464) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 95119098552453) (lf 9297969755648862617644) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 792708307113869320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507192058031) (lf 12617187388) (lf 132507192058031) (lf 132507192058031)) (lf 3342673))) (node (node (node (lf 756688309476966532) (lf 7822176175558769311768) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877965025420) (lf 9371909869724328706120) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443416725) (lf 936825694213242892) (lf 16443416725) (lf 16443416725)) (lf 1153058410315284664)) (node (node (lf 5838659603) (lf 8412724187497681911832) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 98418102239264) (lf 1564851) (lf 1564851)) (node (lf 8523620439) (lf 96767358402586) (lf 8523620439) (lf 8523620439)) (lf 70927023743073)) (node (node (lf 121506572230805) (lf 6862963506918730334248) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 630578720528236552) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315742819) (lf 1153051255569743904) (lf 7315742819) (lf 7315742819)) (lf 3178789)) (node (node (lf 11745435815) (lf 9150593961442522431532) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 8117504215927661133832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 70926084186193) (lf 129755660517446) (lf 70926084186193) (lf 70926084186193)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 9371810779537410097204) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 7674512144379207122956) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 1071986461069115480) (lf 2023669) (lf 2023669))) (node (node (lf 3288604685) (lf 6862972505321892069400) (lf 3288604685) (lf 3288604685)) (node (lf 7583703081) (lf 9372063014101892137072) (lf 7583703081) (lf 7583703081)) (node (lf 53332287332377) (lf 81369766297620) (lf 53332287332377) (lf 53332287332377)) (lf 68727731888189)) (node (node (lf 101165338640532) (lf 8855193845887406506012) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 1062947929356861476) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313305) (lf 936838887815544864) (lf 70925010313305) (lf 70925010313305)) (lf 141304224751857)) (node (node (lf 2214846493) (lf 9297996775047603634216) (lf 2214846493) (lf 2214846493)) (node (lf 4228341807) (lf 8117261021547782684680) (lf 4228341807) (lf 4228341807)) (node (lf 110016824881924623630434348) (lf 120957285662756) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3178813))) (node (node (node (lf 9463472261) (lf 6198808653873847435288) (lf 9463472261) (lf 9463472261)) (node (lf 3288702989) (lf 9298167921729048674362) (lf 3288702989) (lf 3288702989)) (node (lf 647239) (lf 936825693675978764) (lf 647239) (lf 647239)) (lf 8121131109)) (node (node (lf 14161207443) (lf 7896044216647034552344) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564863656) (lf 1112510063367127048) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853203) (lf 7674737328758622568468) (lf 14832853203) (lf 14832853203)) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 9297969746852769595420) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486450842) (lf 990906279244038224) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 1062952873400696864) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 29140078370853) (lf 9150593959243499175976) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 6493992579054663139336) (lf 35738221944865) (lf 35738221944865)) (node (lf 1957999) (lf 8781587024572645507120) (lf 1957999) (lf 1957999)) (lf 3342663))) (node (node (node (lf 1237127) (lf 6346391613663047041048) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9298167925027583557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380739747986) (lf 7674638245168773726220) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951)) (node (node (lf 99516339658901) (lf 7896161310237346398232) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 12013633548) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766869) (lf 846761396367786010) (lf 139103053766869) (lf 139103053766869)) (lf 9445881521099734106302)) (node (node (lf 18143888187405) (lf 7084306415907579953182) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311917) (lf 15839158380) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260004) (lf 720928) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293461)) (node (node (lf 125906229502117) (lf 9297996777246626889772) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 846751502642413576) (lf 581699) (lf 581699)) (node (lf 1144046262788374758) (lf 129754989428796) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195229))) (node (node (node (lf 1155085) (lf 8486258962213521129496) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 9150593983432754987092) (lf 7449485359) (lf 7449485359)) (node (lf 5973401671) (lf 8781587004781436207116) (lf 5973401671) (lf 5973401671)) (lf 8523849851)) (node (node (lf 10268893319) (lf 9298167903037351002136) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 108863664209952) (lf 1564823) (lf 1564823)) (node (lf 12913288357932333449294) (lf 936833390794637338) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 70926889590881)) (node (node (lf 103914386137229) (lf 8412490009113151242280) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138589) (lf 8781280757807751200776) (lf 106115557138589) (lf 106115557138589)) (node (lf 876643) (lf 96768029491236) (lf 876643) (lf 876643)) (lf 3457321)) (node (node (lf 15503515811) (lf 9298239971626505338924) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575462789254) (lf 990866690986934280) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419363565) (lf 1062963868517204048) (lf 141303419363565) (lf 141303419363565)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 8486529193584326639668) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328519692063703106) (lf 6493947545257412608012) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 2007219) (lf 8781713149551467921500) (lf 2007219) (lf 2007219))) (node (node (lf 5436088329) (lf 9150368770466037219352) (lf 5436088329) (lf 5436088329)) (node (lf 106114751783085) (lf 806225706286743560) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1071938082556870676) (lf 66526963769369) (lf 66526963769369)) (lf 68727329366077)) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 12013928496) (lf 16711688377) (lf 16711688377)) (node (lf 70925010280529) (lf 1062939679260966944) (lf 70925010280529) (lf 70925010280529)) (lf 141304224686273)) (node (node (lf 6509830175) (lf 8855301938875533361192) (lf 6509830175) (lf 6509830175)) (node (lf 96114251527134608856825886) (lf 9445426594857286320136) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 132507057873069) (lf 9445795905419894161444) (lf 132507057873069) (lf 132507057873069)) (lf 3326269))) (node (node (node (lf 10000375941) (lf 6862891440528599253016) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 9298239979323086733370) (lf 7315234853) (lf 7315234853)) (node (lf 7583965261) (lf 1062926485121400844) (lf 7583965261) (lf 7583965261)) (lf 16980582645)) (node (node (lf 83417800140907063963435012) (lf 9297996766251510611992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1112519958971924488) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 114359142055956) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 981886983952621714) (lf 7896071240443822080028) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 13959618640) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 990900775847247904) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 9298239969427482083368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 738665111585325064) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856897071) (lf 120958090969136) (lf 62129856897071) (lf 62129856897071)) (lf 3260747))) (node (node (node (lf 13356032135) (lf 7895918115857467949080) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 9150666030031676768320) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076821) (lf 8707655913298387664908) (lf 51133264076821) (lf 51133264076821)) (lf 2023655)) (node (node (lf 117110136316053) (lf 9371900836136794882072) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 98416223059988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 10335027226) (lf 123709890928797) (lf 123709890928797)) (lf 2105473)) (node (node (lf 51129505521677) (lf 7084387480700872769566) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 17181335680) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 14764703776) (lf 131407143526599) (lf 131407143526599)) (lf 3244315)) (node (node (lf 8412490009117514285188) (lf 9298023798844391161900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15302557896) (lf 8781496930589865377800) (lf 15302557896) (lf 15302557896)) (node (lf 1144045712696983726) (lf 114362497499206) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342685))) (node (node (node (lf 11543879812) (lf 9371702677753190219800) (lf 11543879812) (lf 11543879812)) (node (lf 16040452263) (lf 9372026971011221946454) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 1152998479011446796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114833147)) (node (node (lf 10671546503) (lf 9150620972045170425880) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 114357195898912) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 8781587012478017601562) (lf 1843297) (lf 1843297)) (lf 70926889394241)) (node (node (lf 846763051944411276) (lf 9371720700947792756776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905971869) (lf 6936642379230459625480) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 7674737337554715590692) (lf 16846266603) (lf 16846266603)) (lf 3260715)) (node (node (lf 8486285992611741450374) (lf 9297996778346138517550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 1152996279988191240) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363505) (lf 9445723872015111913552) (lf 141303419363505) (lf 141303419363505)) (lf 3342701)))) (node (node (node (node (lf 89070240841860) (lf 3383707) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342104577880981538) (lf 9150666023434607001652) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7315529805) (lf 8117261023746805940236) (lf 7315529805) (lf 7315529805)) (lf 2023603)) (node (node (lf 1812111379) (lf 8264952076524132401176) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 806241099449761800) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 90169885884436) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 10404369013426501156891) (lf 8412490002516081475612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9150449853405299277976) (lf 12617932860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474257) (lf 96762929217568) (lf 141302345474257) (lf 141302345474257)) (lf 141303419248833)) (node (node (lf 6510092321) (lf 7896161319033439420456) (lf 6510092321) (lf 6510092321)) (node (lf 17114341567) (lf 891787497707929608) (lf 17114341567) (lf 17114341567)) (node (lf 132507057823917) (lf 8117459201921619902512) (lf 132507057823917) (lf 132507057823917)) (lf 3408193))) (node (node (node (lf 1220741) (lf 8264843990133075312664) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 8855392024062220468288) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107839688) (lf 6936714439023520940044) (lf 16107839688) (lf 16107839688)) (lf 16980549861)) (node (node (lf 83418980840616371656237060) (lf 8265006119719660945432) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 806234502648332300) (lf 1482805) (lf 1482805)) (node (lf 105180088500219139439820828) (lf 1062930883168370708) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 9445872510601273245884)) (node (node (lf 33537319477275) (lf 9298023790048298139676) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 1062963869255565392) (lf 33539064504349) (lf 33539064504349)) (node (lf 1603345245797105700) (lf 1153030364848504864) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3178765)) (node (node (lf 125905424130211) (lf 8264925065921484406828) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728441) (lf 8781388844198808289288) (lf 141300197728441) (lf 141300197728441)) (node (lf 110621361578709332567638062) (lf 140749300564016) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 9297870665461944008728) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 9372062987713613070400) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 7674737324360576057356) (lf 14295916693) (lf 14295916693)) (lf 13872528070710259515448)) (node (node (lf 7822230220957885309074) (lf 8855401009271242670104) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 936833390257528858) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 90170288537626) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841345)) (node (node (lf 51131384569877) (lf 8855446048566051340318) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 6051162634893771505672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1108012517094375590) (lf 15838576672) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359007)) (node (node (lf 3154452519) (lf 9150539918246993887276) (lf 3154452519) (lf 3154452519)) (node (lf 15302557828) (lf 108860778528776) (lf 15302557828) (lf 15302557828)) (node (lf 62129856946225) (lf 13288276038) (lf 62129856946225) (lf 62129856946225)) (lf 3277151))) (node (node (node (lf 11678236806) (lf 7895981166252251250712) (lf 11678236806) (lf 11678236806)) (node (lf 3288719405) (lf 9372026976508780085344) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603545) (lf 140746884644876) (lf 48934106603545) (lf 48934106603545)) (lf 17114816747)) (node (node (lf 18143619751945) (lf 9298275989428408090648) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639465) (lf 135804450734112) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 120956614574106) (lf 6510321697) (lf 6510321697)) (lf 70926084087873)) (node (node (lf 990895282651824268) (lf 9297942731852075089960) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697948) (lf 8117233999950018412552) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1941613) (lf 8117504231320823922724) (lf 1941613) (lf 1941613)) (lf 3391797)) (node (node (lf 31338833158153) (lf 8486340042399976734772) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 9445723832432693313544) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 8781713142954398154832) (lf 132507057660081) (lf 132507057660081)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p25298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf405942d5856e0b522afc6570abd156e32b855a9c43195c710455d8cae15722b0c6570ac106ae15d81aa88e7196423944758cb211d223cc65908f1187e30f8ebe8fbf1fec3ef4e9d8286027c74e80709e830ffc0354f3f8082118479ec54d07bd3cae2588f2a9e770ffc0344f3988de105c1f287b310361e9a3fec27105f11f863f087fc9e6f10147594f35880a0f6a755c56b047a3aaa025c6c30b7d0126024804b05f13ba601780749c77136c77447878a3e11023bcc69b09850b6e16d860d1c761e1a0eec40d0ef107560ee801703a93cce028827701053cbe2178f2e9e63111425c4f2f8856375a796c18905f13cae257862c9bb710bc6ed4f299d721642793c08b17413c961118f238e661d6a3c4c2db0f461e223aac81b0ea93c86790814d02b23342790cd43027e33c278fc31307893c7639d874190361d0278dc1c9042d3c6604a8bd09e2f03440864f1580820f6a789c6810da126f634d858e937726ec4d886e313793c46023803100cd3b2e36582790ba50cb615c83a30659101e207840d080e1a6c7654f0f833a231c37188c29dab3b54042432b85720caa786c40307b11d4e3a980b910321d2a785c08f16dd3c2609c807488ef196423b47eb902a1faa783c4430c593c16107810900cd3b2e765858e901320243064f0386462e2a780c32319f13bfe00d81d69dfb103c20683231df33be40904937891624da77dc95d0322231277cc00b04491d863a98761034117362e6841a9def04fc0a88c809deb03b47584ef3897e3bc63e787be8fdf1fbc40d87be9ddf0bbc1e24ee99dd21372776c1e704f53bae01f83de9dd31184773c45b1dc11c863938721062e0f123a6c80f0e993b9642283c312751d8640c87609dc7011c017806a9dc33b1c20d4e998cb23a62763c57b0af218b23bcc7791d8d3b7e3bb8759023d3b760ec82cd05f1376e21584331bb53b6e04f80b69db3184c31086bc8cfb19f41954ed7823a002c110479190361e424c4c98f066a262276ac5c508353b4e18a83c49da313f42614ecf808e020a3bcc7790fc20c8c3ad811e9d8f103c7634ecd8ee21fb23cac7fb0f291d1e3cd87468ecb1fec3b247cf90361f3a765c7f31d931f4c2614ec78646088a762c15909853b0e05486be9d83011c0404ebf85d218a42ae4ebd84ea020a3acc7fb0eb13aee2c78eb98fea1f5275bc2bd0576007a714ce290b1d1cae39585c90e493ad6280850309f237da759c03f08c60f62758c06b00d20c640874eaf806a0f6a756c1e1114d3aae213802900e238a42c647f58fc21fd2754c3190225170e2e1841a9d4f03d423a46d18caa1b42752c0a9003d0ca615c83289d4717d42204ea188be18b23ddc7bb082d0ca61d183288e7b203c39e4e5f8ca6397a336c6530cd93a7e40d87ee864f3a3c16342b385660c9a74ec11d1c561cfa74dc40308793a6622184769d2f1dfc16346678ca6199a334c6530cd1205e1d485d08f072b3c0468ab08e6f1cdc3c142c785620b1a403c6550cee1b32101c3090c96080a3b7c8070edd204e2d086ba8f431e84330c81510250b6615b82d88407080c330876f100e205a408c2b706160b520d7c3090c960ac431981af0cc20b143bfc77f10213a5632186b89d27194c31e83110ccd3a46297855e9d1f1e7c3bfc81d0efd1fa640f87e89d1b07cc2e38560900b201c4024e8b8c4a0be2744c64705ad0b4e15b82d285af0adc16b4e87846a08dc62b4e859ae208f461e4e83884e08f42b5858e9d03221c246887c83ef069c0fb46bf896604ca168c2b705a11aee35f86110d7539fe4868985067e262a73ec65901e2110c23a4e7b8ca618e44694e798c7e1af473bc6210a9d395e15c83289333194c73b47858c821af21c4c38907720b6c3c2879c9327194c72b49918cae07bc29b855c879b26644c9847d13210456308862308d1043608a82e302190f261e682df079126764ce89950dc6266273bc31b0c7619aa73aca5114fe1bec5414e738632044c17982189ce30b7c1768218951b295c54686df151d39be05481329cdb00ec03a4e6b8632086a734c0d11ccf00dc03a43c3862a044a1ddc3c307760be2732c25d1cc700e403b4e61806e05c403a4e5f862e19b272ec03b07b5396e01d8076871f0e3c1c988b89cb3093c03b421d81e2044a10bc21705c20872469c31b0cd5234646888d311c211ec4764e57863a19aa4d2ce57135626bc23d89a49caf395c4d3847d1341395e241848d133d234672a88d908fa234272ac483091a233a46bc90111ca11f446b4e538c721992728c081010601ac03480f9074e0c64712477190321dc2727c30b078d39362618e4b8e861f4e3fd87d29c9315cc72480170356157c2a585cf07be16943408641088a18b2724c1ef03da1742399c7330ef1391e2b9841a9c8b17fc220476d8fc21db2721c5f10ae6169a3b9c81b0ee539062b6826f044119a631b86689c7f01ac0348e3d8632085271dc81d10111e9640c87a49c7315ac2c64785903e1e1271bc20d00d538d63b888190e7d38ce2f8843e9c630eac713c6771c4d38be2ff843e9c5b152c2d34e2b90321d4a714c7f50fc21d123b5c80f0ed5389e32a87030da1033606080cd003d389632b81eb05f107360df81cd003d388e18a810e9c4307ac2ae405580aa0fc270fc2fd066a0eda453c52d0aa9071e0dd81c7003d0c1617e8305114d) (q (ReplayFast.packedGroup 6 0x41ce40e90718e7e01c2803c46f1fbd3d1623790069cdf34547a28139161a2c2c8388bbb20e6311c09e8157011e337c6c78d6f096639bc0c581891fd141ce7a281391ccd41c67a281390112399c6234f45a0e23d14623411185c20442838cc9f029e3452837c2cb01b541b62b58224a0d701141f2506980d201ac076880aa0cf024468a5065808e3af2831c5c720c307cc2ae4f73803e3adc0f682f88cf319e47b9439387260f9a82fc0130036076a82ec26f0445416e250841d0e91416633a82b2a0af014c04150558cde0f9a829cd5f1ac61a446ab50518ae616a233bc6770da13b462508ed0a09f17cc2e8504d89f610e2825c3ab0da91e0639687ed0b1d1dbe2b985a4840306c415882010ede1e02801d0031cdd41261d1867ca08f10642d350458832137a821c04f07753dbe2b584a11edd41062338ea0a07f12cc09a503d8d16138281dc14b094a12fa7d1c5ad0b4e19e47d14ff79ea612847fb50398a0210e281bc5770aea118481ac45b0c5900460d28010a06731640818c0ca0631cb43de4fbb8a963eea0dbc1a5036d40be3d487c0a05b12943cc502b8a5e0fb2814c5730ba5081e1078207038e409e05382f8a04b3fa414a80ed1e21408e7ba8120a04315ac3dd875d0ef63b5a80fc56b0e5940763d487b0a03715ac3cc501982c639b280bc03707fe3ab473483d8a02b3b041d38ecea02715ac1188220a02315ac110500f82f601d23ecc04d0fb14036017900b82d601d228ac6910a2a131a804c3010c95401e27890058f6a1f32801c3a302693d3602383ff1e99400612b80769fff1ee43d54ffd8836007c29c81aa9edf105c3e98f6e9ff712dc25a8ff98a82151c3164ff78fa6105a7f9c04d1fe53bd677a80689feb05ac7364e59807639627f9c3ff0fb13fa602387fd10163fa27f8c03108c6205406e80e30c8e042416949e188de27827f7c74700e13fb60c4818b10163fae17c8fe982123c427f3c0f908f13d1e2528fc709fe38ac7a34fe58c7e153a7f1c4330e593f560238fd51fad1f661f587d907d93f86054801f034e0be40c5827300fd3f7e09e84a9030a13c43ed87dd0eaa1ea408e800707c91ff604087fd01053f76227862c9fb70c3c16a47518ea21f5a7ecc27704f20be222ec45d1f493f5e02388189fab02040418109020e1ff61d387fc9c6f00cc0238e368897112c23b4fd3830202027b7c4ff1edd3f4604f8fc69f9f059c05481349f9b106c09a868506553f2e0e2801e9f930b7c0c64fc7830a12a408e4fc58ada08827e1c04f00a20be27e0c041096e12d47dfce1f07bd3cb60c58f2c9f7b02a473784e3026a062c33e4fbb84a207527dcc01b03b13ede04f80b89f6b15942db858c9ef3152c7bc4fb387fe00fc23180dd01c603b418781129f6313f425e4faf8e661cc27d6c25700f13eae3a687569f530c4c10a4fa7861a0b4a7d2c5771f4715d43164fa18c8e0b627cfc7a90fa13e7623783e49f373cac316857708353e663cc87da9f2f189c23a4f958156113a072c54b1e29037e072801501bd3e4e2a0854707a23cac27185998b32106a7c8c4b50c593df63588f7c9f1f0e8433e4f798ae609447bc4f8d8e661d3a756c0351d593e2e24b89e28d4b1a943164f898d5616927c3c3ff0a963aba7c2c30d0c920b527c1c2571cb53e0613086838082152c1ef43a5874a1a0c36a4f7f8a5e15727becf2b08353dee22184749ef317cc2d34f77805e01da7bac759082d3dce33d841a9ee312940904f6f894212fa7a9c4a11ea53db62788f6b8fbe1eaa7b4c5470b5619041ef4f6781b20b527b2c6410d713d8e22380b29ec31ccc1104f5f813e051c08e432d8d0e0cb27aec2f91eb703cc07b801e9eb300dc0394f57834a08827aac6810c593d4e27c84be9ea30f647a7c6450a9d3d361ec80691e9739f41f547358ad6069439a87ba9e931edc3e84f439e8608827a3c7cd097d012602480669e8b04e47364f438ef61eea7a0c2291cb53cee36a87229e1f16dc162479f84da08823c5c78b0f3d3afe2b5881c9d5b013479d4e9d834e007a72ac4a5023d39460ae802900e1387e2a2854d0c59229e01a804d1e81207671584a5103a047240fce2b094a048440ec00d0e59206e04f8120903300cc1068066902b00fc23183de901f09d4042480d80a6021a405c20904220be2404c05301011fee25487b28fb3011c72847cb833e3c3a3d9c0291d39193e3278eac8d8f08ac743465f892e3952326c64f114d155632785548c97192c32f43e78c9a1b1a1f1c3cf07c50b161e783e685630ac416243e5879e0f923d1c3871c3d19f615c867c814b1e8c052479b902a1eca39ac79b0e691e5e3cd87968ef71e6c3bd475d8f361d723a8c79b0ea11e6640d87988023206c008476990361da23e4c81d10111e2e40e878a8ebf207c3af43978ff60e5a3dcc7fb0f951cbe407872e8f6f203c3e447a9901e1ea2396c8190e591ed640c87d88c1b203430647b39016183220bc7b7082d1ec63da84168f331ecc20b47498f72105a396c7b1082d0e5e3cc8396814b1d2405240118e5a004239ac73500211cc639880108e5f1cbc008471b8e36397a753c44b1d4d3a3632b8e8c9d23195c7484e538ca6394a469c65311a51b3632a86cc860b0c1c182433185720cc2197c2b9065d1b5632a86d48d9f1954367466b8ca619aa332c6530cc91b4e32a86d28167) (ReplayFast.packedGroup 6 0x1dfc6b94fdb864615b4811477989f62c2c3e687789d3b015c74e4f9d885e3e72163c635058d193632480d71fb5078e0f185b70c990c2631783090c951c4e31982b08cd31c4c18b8668a18b08dc61b46378c6e1992338c6710565430e1d486d2a17f135c1ef42d787420cc2090c7711c56088c10f8415001604820e5c30d0c8e072c16b463d8c7a42fa860c0d909b604543c250bf862219aa85ec3110c7a0b4a408c64901b22042641cc83027a050c6474c839906053c66945a98bfa1ab42d450bb8bf2174a85cc3a11cad42de35985a8a16b08f4859c42700e11c06380866881ef0e9c034806b01ee3bd408481e705f142c631d8992a15f0bcc13d50ad86e20f22720c1a51c8142ae029801ea15301f400f50a78072096403b50a586260f2a82ec56d20b9428e0c08084a1430c3c168509f8356007a3a3c41d0e8d207e191856d103d064e08d819306b5427622b849a9de33bc4261509b84ea415a84cc24500e140c68188438a12f004c0394eff80263bfa84ac01b13220fb23ffc77b0ffd156e297855aa11f004c03b441388220034209908f0646424e3ad90918e660892847c323029a0482846c0a7020e0382845c03507b9422634d85651c51421e2b98f13083542162b5823b0646105c3a487590e660484005906ca107097c03c4f6d87f201142378f6d07c942062528141023941fe0ac84ff0ef312842118778a0fb0ff41eb507b808a0b12831c809010603e423a862720c541e61fe843ea0eb0e6c13d50698886419e07c8474a0930ff41ec50398162113a3c8c1570f2201c2813c64108d1405e35685aca0130ef410582ae9f7300ec1ef4ec9858220d274dc05307d50f1e18a83c69cdf0bbc16f81129b2b004c7dc4c9f803a0762625c57d083529ce01a83de94d305cc06f4a6589aa190435a40d587561b4a03dc17500f5031606a80c5003d298e70f89cf80820f7a4e5c34d06a60d0c4fd497592ea0cfc4898335122d0cfe4ba8339067e270a4e0c23d0472373a4bac91513820d244e548e1847a08ec62548cd993e3132465c8cb13ae271c19a89ce9197232c4e583411385232e19d834b1381121e06b84868b27005c03a40eb81de03ac00f458b8b16102c2c948c98b8e0fb224ac96f0b0625d2249c5ef20a1122607a801e890f192416b448181e6007a1c4c3890902121c46584831199121e245848514d112061c48a631192125c53243898712120446c849311c1120624c849514e50e262408487091223b2140c28103be0e226c9c2dd0cd536462ab8054924310ac81c491f9242247c2c189249b1f222444285831105362e20c8d7b8bde16926b9c633201129be330880294db1064535c6570caa173a468c03d01b5197e468865f14d6121423f8a6e94d729b42478a728cbf124432f848b14d535be01e80df01ba0adc8134c9f88de3142585c565085a1cb23c8ce4b097d1d1e250842b0f3103de07b80ed00d110062008d150e8e35bc04a809b011e2eec6c08d93188d1d1e68a87911616360404b8bbb005e01dc68a8b0b1b0239bc3c880971776337c6c887471b1e144c20e82531ae615ac34d906708561284764841696172c2c64f84031775327e3a38d8f1b2a36442118b0b07e61e4468a8401193e39bc07f803b00ee094c6b9869b094213fc26187d107fa1edc6c58d7b08ae11bc24d4d959f061e42585cb0b20ea10fa66fc02f20012c363e684c296171e443a38d8f087a10fc2ec85ff0c0236446ca84230d222c2c3ea87f51e82163a585c4f70e8e363c2008c9f1cde405c26347919a2a2c345858c47011202445dd8d811d82011c04183a7080600d483447479a2a1d1c3c88d8119be311c0448e9b177504ce09a90490265337e66f8d8aa0ef05d4129807899bf1e446c087470882345421e8403177602546b786011b2a100464f80ff1cde146c086883f1cb605d41528d73076622fa3c8c7911a291d1e68a87471b021e460488097188e2eec017807502d6337c68a809717760244623809b1ade00bc8008d91083e15ac2008c9f1cde10ac7e884a920ce3dd23a3c4f71a2a100464f8e6f0a3e362c6ca81010e8e311c83b8d6f1cb608a412b82531b2235cc34983b30f221d8c0d08181030a337c0b590790d7d1e4668a8401193e39bc3aa87911fa20d7466f8321096605ac09a9079802a01d283bcd15080202545dd8d93805e011c76084031de91d1e68a8401193e39bc0148089011e2eec6b78047010609b413a8d9308661b0c3a38d910bfe100c21f47478ada109c2ed823d0b7e01c43a387fe9c53109c7148070a0eb17fc2fc8d910aca364a7f9c0351fe5419e1e78d7b1e9b00d47a6501788ae362a7afc4a51ebd401e2018e329e8b115c7a94ebf9cce05bc13144019b1610047308d8f094200dc73784f91e8a360420e842b200e05bc0b18d7319be34540c2809b1ade40046c8869b09863afc3e650079cda10027a2c4011cc2363c27c84a1006e39bc03b8e6702de058c68a8d7319be06147a28bbb012a35bc12b8d910646108c34d811f09861d743eb4f458806401c2008e6702c6337c68a81851cc2363c27c84a1006e39bc1ec901708a235ec25f842f1e89401e200803700ee39846c784231b220f6c2cf843e88032c345858c4720ce360468a8089011e2eec6b78031008e3b0404183a704ea3fa48348d9303120fcc2008cdf1b1635ec2198505200d))) (q (ReplayFast.packedGroup 6 0x1fec8f651ef8bfa47528f6cb0316023cb466b44e18d661382889ccb71a8a36046fd9113029e01c471a8fc4a3d737e465b8d451b02053c85a8e3522b547a635784e0996b055c65a4e8b8c323a2a8f3c6b7237b184c2be4819847a20626bac2391739206611c82351ae90afe1068eff03aa206415f91bc840b082c10282f8a3cb1ea43ba51e3800e3e720f8cf7303e20be25d8c2391761279e248848f13cd1036206840f1df1478623791df8a0629d63618a74a02f095480b51dd8832138a5d8c23517610d961b280e2a3b708d468b468d8d6616aa192c68d064a0d728ecc31d021d475e0a78070a3ab0f0415751d385ee0b9408751d1856e0aec0e951cf82ae053c5bf4edd807a459c00d804f1db9467e15b919ea39b0c8c836800b0235472e34983b306bd47260468091175945d630786190caa45d28e3c4b90835470e36b91c31bf545e63499178a20b093488251c58d2245e28e1c5db1bf9470602683eea37f2acc55882f8a37b03f405f45898aca176c2c451bb8caa17528dcc43b0c0546de0c0811aa2f3176c8bc51b58f7e3a7c8d947298ca6195439450ed88de43b28d9c5650bba163a8d8c5650bba16328d7cf91026d3f7e0b08fdea0e30c8c0a4812120e11386259816d09c144ae167912aa35b011c07b51ab82ce12cc7de513782ce44da8ccc143233241c28d4c433225d436627f90d8a34f02245e2421d814e0872793c08f1e4d46962ef8dfaa34706a400f51a1896604da2dec42d0b792e6e04680911735467e18582f8a33b014c1f6919ba0ae07cc86e40df8596037a8ccc4332221465e081814701714176191905c8b7b15942de51959d72162a8c9c2cd01bd1fbe3f784388f0312943c0504d885641328c8cea707e1463e25290849db704fc07f82c11db546360228f9c87630ec46a540dd9ef603728c5c10501fe32ca396c56508621cb28c4c56508621e628c3c39f0da5461628c85131b61460e342832ea3030c8c879517f8ab20fc2886c13f06464432694cd4d0d3634a210ec0a90319037675380e301ba0c3c10e517d835214ea8bdc56b0462163a8bcc5650b1d45de04a8c56a2eb1af43915173895242128b8c4a121bd45be2548f99225d45b61b981d896171294585513da27a10e2857c2ef215d45ae25087789e4b3c9408d516982d2098a8b3c2b7057607628b2c7a51f39458e0ba826280e705bc03951618062041c05380dc94d304241658a68a2bf0bb40c6515d82ca04d2095c0f30255456e2b582371ead4566252814d2109455e2ee8dbca2ab129489651538336292a8a8c5e51c31453e2158509087145361d0827a9e0b00cc0238f051e59452e2548b0aa2930ea41cd8724a28f090c4de5129a252351271cc2311c7145162529144a24f449c5d347818aca177c3c047978f2e1fda8a2c141097d450e04a8d32815b03b405686bea283433c89fc7cd20fd44f658587bca277026c5e1513982d644de25984e2a26b026c626475381fe3f4409d809f0ea544ce116813f06464174898cf23221944be0c284a909e13dd62548f751fa13aee83f869b1d7544b609f9084a25702a40b288d0a1bb202486e905682570e8c095818ca25302545f4512781362f2a7e7c4b31f9d449602380331d6d448e1398085073a0aaa7e5c1d11f9544867258070a23f021c00c8136a23b01443fe511b8cae196402983f09913446c0b0815d1911446e695815b1921446669881611ab5145e21685e10a2e10e27f4c2550d6616b2712c42d085234f23eccd5702ba324a240c06320ae09cc1388809008e00c487c8f111d6e04247f491010cae0fc2031d05704e6202483280470422120403183ed07d6187c07c8e248903084482b827304e2202483280471d6e1f6488083f10cae264424050b784aa42da7e2c1a51f8941ae218906aa22f08d468a511596f63f445c55113846a3602888c4a90e59443e0ea905f053a020a7f1c4a10ada3f8a882c20b220944362548185023d442e15e82b90269442604081890ff9441e10780669f2312dc7c847c78ef61f1a882c2c903a9440e32382d2a203196407c82f8a1ff0df40928384a1fb0aa415583130431012e219804a8903011c405806309012c3625090cf161943ee1de82aea1f3041c78850f781da043a844c2cf03a9207e0a6881e9fbf092c844428186060a027d9c42f1fbd3db67d98eb2939710bc7b6433f93960cfa585c41f1615416e215905a9e8f05047a3471386021c4a860c3772181104e0078412856b18043c340a5856a0292846c53921d50f1e1ce83c6a0b300c4846439187224162728c4251ca120461b78810a1eb00ec1ec4487861e121a753c6591d4d43ce2b68224a1e312cc20d50ef8d66438a876c4a109e143ae342857ca1d3085c18f4817902e173a710c52f1c413b0e0b38ec2a1cf0ffc75750e588063aba83dc42907ee41ea871c4b302da138a870c25f00ed437e282846f085e13c286ec3a704f503de76780f71d81436e22b84be8cc319843c640c38186007a265c4cb0835436625084c2a1af010c7e950d582d612cc03a80150d7e062c7e64fd182763f427dbc13b1f6d434e31d86649dc3116c2648ee0a1a317e421f50cf879e1284217872ca19b11447dc50cb8ba217541d5857b0da1432629e83d6a18f00fc79a50238d82173a7c7c03507fe0f62196c12f06591dfe221847286d30da47c747138e26) (q (ReplayFast.packedGroup 6 0x1e7a110c02923ad018e2b6846f08621d1439f87330f4a1ed47ce83e309ea00242dd8220800f284c003806315a5284e01a8047000e187430d860f05ea0bdc66f8e6d0a9e06ac7dc801f019211a480680b280c7018c003880b81222c0a031c0631672001a031c0070c36183c20190e51c5e153a003c04713a6018c83280071fe637a2003d06500c61fec5098dfb07c2376c4058d6120ca382c8328cc508de0fd4284912f0fb61f743aa87a91f3a001c7e381391cda31f2662d0651a05284e509906500c629a60488d6094271fec77a480b8ff633140319065198e384c031880b20ca29a420f8e189017384c031880b20ca10bc1e78a131c3331f466f8e18942715ac6b08f751a051f8e3f18fd09017384c023808120ca018c0238035031606244058067142631f277ac06314d1384e0318e1320ca3582725c15d1ca2392c7a24211808e138429391ef04224422709c09114d341946fd4063808e018c4e9c0351d6d105e21886c30a0611bc27a406380c6409420b4953894a108c89644819cda00c403480d121e9105e03184170902318403184170902274c4a94a11829233b24a9c063082e1fec5088433090234cc675818500c6105c3fd8953005612046998ceb027a15b411a8a691baa10948394cc59d9e3b041388fec94d306943fd8063102a331429e81f9042206dc70987671b861dc48c04417942210c403184170f331fec61a8c6b18e2308428483f508de061408e912f18ba1f6c3ee87550f523e74003908118f2118c5348e128b6310c41e78d4519ae353c21084a907ea140423784f10fb61f743ef87990f521f0c1f185b1087133b60159098882f284420b4cc5808e33123d8c27104e63faa20bc7fb08620f3c6768d15222e351466b8d4f084212a41fa850108de15b40d287b1082e3d0c3d487df240133b63fd8063012233b2709c04708c605cc8b087fc99db10c41e78ded19e615b4282846f1f6645bc1f98eb3188d284602380631422331678890f902121ff2623c421084a37ca508c211008e4422104c3e30b622482031c4010ff6018c1048a1094eb26440d58f9707e1284666f8a111fe6379a508c5e10aca107c2ee8e5b1fe608a41298cb11a72377c6e081011d7637948068ced013e3f447d580b68ed314c42be86110a9d08260318e5b04a639b409c8cdf041237e46af8cc51b9e38241fa851908620f3c08e8d01201a384c20e8fe30f9a3d12104c56500c610c41e782091a8a353c20f85dd07ea24843df87bd0e8e44446ab900d19ad10de04f80b68413018c72d8253045210c41f0802f008e284403f8ef507e6284c03381f90422082415182d11e5a3f9c21b85dd1b8637b48f18cf2886f06941e784370f7e1ef43aa876914ea32dc8a58c8494eb00b47e881b5058233a2509ce6d005e43dc07682e105be06348068123003e06ac31386130a6611a41ef4a1184a610c41f0802f008e41941368271052a0a6414b85611dc6019c1f980f12142284c2ee8dc3196e37b4160915b08de14145038777142206543ef85b509e9284e8ad87330f8a10de4a38437196d251e20f914e886f370c6f6846f0582284a031c7fb128e311c4a3806303973fcc630406380c6072c4a38c6b008e31ec21b80828fc744bc3ae87e2886f08cc62e829d982a30d4023827104e631c408085190ada00d421883cf07c241942378a7504220a74040910921ee44048fe843711bd29d68f7806718fe1b4c29380f114e9254e7f98d76928f100411a81ca8bc33fcc6eb41cb8396311c0e5895300c6011c041826d1fe631ec61a8c6118e215b47ab87770fbe17842048047128d17862b6826d1eae1ccc3e287750f6e1ea43a683f5186a146460a842d087217841fa8c35020214641e791fd08de416c7ce849b18f2001c22886ab016e438c62e41cb8802254c0e58ff313a7024469c41cb80c6254c767826d005610840488d5f1926353c2b68f5707ea1ccc3a287c500e2145c09c815b1ac634b42fe86ad04aa47bc80b83c103960e124a9cc6b1b023fcc02380831a8a375c015804720ca09b4889840908163d5c3bb87df1bda251e7e990de80c71fec0318237047a311a3fdc035080646b2031c40120ca47ac03182111bb608242b28047128e107c2ee87fb182a30d463083cf23fa3cb403f829505360a744a9819513a51fee20f82110412011c81e87fb00fd40f6031826d207a024469c83f51a9d251e8f5821100c608242b2857f008e31ac6eb8cb70056109c1e7919919e63cb403f826d128d47ae01a804700d60ffc1f980830afe09b44a3842d083e177481e8c71240e30d281ec5dd083e10b42b2802b012234e41e781a51f8a3d0c3998771093e1d143e287ed00e210e48d981390fb213dc81e494798d600ac8f5492d928e243c0d8892c816f00b40a880b693cb27144b681b113c9481e28c8fc50f8f1f1c21c40b7858202da078c0f108f148160d290f2a40712a40a28323034a15b41199093103543ee12a90faa4030f8c2dd84eea3c7141408e407384a601ca812cecf1d823ddc1399024823b11bc0c2912f095204fc3ed87dd0eaa1ea48f1811ca39b08ec8e651ff9e46046a8fecc351eea30828e8c03323a147ee3aa87db09e547e63ef87768bc3178463f51f7873a0ab28fac46f07c53fae87c8feaa3e708d458751f1960a2c1c17c51ef84aa47ba8f6c0ed03191fee04881811926) (ReplayFast.packedGroup 6 0xdc80080070ada39845fd807317aa40645c984a506461eec7ed877b001643ca051c0a10f3219cc050c7b1013a00dc80080731cb2025c80c8e6108620f3c6e180a107f237ac67789531bdd02866e18e5b045239b409c90191cc2011421883cf014a046401382db16762cfc6f78cf51bea06940828323240a1dd43bb873d0f521cbc3ac879500c20b1405180a11caa07ec0ff8553032a060c1ad835d0f120b0c347860c85b7009c204804508620f3c2118cf1165a2cc46f58323034a041490287750eee1cf43d4872f0eb21e5403082c50146028408f81fb03fe154c0ca818306b60c943c482c30c1904666c184231afd02966e18e5b045240647308431079e16c40528cf51bea039e2b685ba814b370c72d82291cda04e480c80b502321a6c013804508620f3c0d2915515be33bc571851105b6131c261845108a611542518fb90a7a13d43d6873120d60b1407380a50aa6183216dc56508621f543e687f50e661e942c78f0f1f8904662b280271b86396c11490191cc2011421883cf19e22cb45988deb225a12ac2568323034a041424f92050eea1ddc3b8841b0e7a1dac3d4872f0fda460c03082c5014204640fd81ff0aa622cc29e858d0b223ed40dc85b50d2e0d2c1cb82da916739b47dc8e6901b222cc0d888988b63360c2d88d7e8f63025c3d845bd82e63acc7c9881486bf00dc039409d800e1e341af8cc7013a3e0c5d4409d998e0d7c3c6809d1f06325204ec78d013a311c1af8cc71a06396c01383f7008a10c41e7822904ae094c697856d034a16f466c8e6d02d6356420e84fb09421d1c7a187a70f7e41ec2db84389a073e0c68b4cc786be001c5d3809d083e0d7c3c683cf008a331c0138c93046e39b401d8e5b0272094c69685bd19ae402c8b58d56998f311c1af8d14977714f457bc4051cb92bce34d91b31fc61fb21afc09d0f1a001c1af80971f06300239ac41d0e8e1efc826435f813a001c04b8b81000e1e3404e8c47012e1cd457983e11cb6094c202835e95e739b42b28431079e05ac20f8f7517211cd604b800717750d7e20f83cf000e396c72e82290a7a46c43f687f10ed600b40d281b905823f8c5e8428184a6396a113c41f0bba144c34d91b50871027604e8cb68327108c75d409d832602743c683cf1cda396c09c825704a6370c6fc8cc71be5064e04e8c470f1a001c0c9878d20ee370c62383cf008a00947368e5b02d608a46c085bd19e50276623878d08620f3c0038c8d17422bcc57b8d0f008a00942b681a51cda00ec72d81390452095c1298d471b860b042de8cd12016350c25084230d361cb47a187350fda1d9c3c7809d044e06d4140835e8b7b06942de4193976a064c7364cc788461622662c3bb055d311e72c878c95a31ccc808480b8bba30023c6c78d10162b3604b8a69811a30d2509c4251c95202e3e08d448fc306147e884a923f5056e0a882c1048e1a4c0ad42b387f20aca3e0c78d0f630224635479f974e1e66003879781222daa3c6c78d000e2daa3c6c67301221d2e0038ba68d8b02445d44673800e2fa2190c1a522b641b41368321223d1936218846f231a1b0c2f0c7ab0fbe13ba2dec09f06461cbc3ba9204884308cc2104193827241dc0b58dc3171608cc05bc2c1013e0c8c90287750eee1d343ac8795032602da2ddc4a506461eec3bd92048b63455466e45898d36018a28bc0a922b913d60d285650fea1db43998591094f06e41a0920488b32f445c784218646481215fc7ed0b190ace1e784a1203a463214ec2ad00a20eea113c4232389084634885888397094c0b4807882b7472c3cb858a820f057c056c69b098d01fe298857c80c73f8c3e690d8801312844e54007a0ca00245aa8009000e419472c8c7d00c600248328a6880c70024832804713a61fec6fd40098012001c72c8ad3000e38dc004840310162ce2004c00700c6396461a80071cb2011c4e98063039601fc2168063015a00240038e59008e274c03f843500c608347eb8c7b0d063eec767829d0c9900260038e59008e274c03181cb00fe10b40318009015b011c4e98107000e39643cc4009879e01fc20f85dd0aca001c72c8e37085a018c7eb80fd07e62b345688c71182a146421c87bf0f8a1ef43e0877323121f843d287b71d9e09b42de85bf0aa619cc1e785651eea11bc2538f9d0d8a126c0048459044e40443cd823b0f1a0aca03fc04700c6274c3fd80071cb231aa031c0071c6e018c1ff85bb1a71018e10880071fae38dc1f9820d00c616ec21080fd1abe353c3418fbb08de1404228864d093647bc3dc8d630f86145a031c04713a608442dd8063020e0afc03f8181086a16c2031c5bb042208f42ee8565079e10840038e3707e63f5c0238d4f192614044908e4b0052018c3df8d57233242d474f8cd70272056c8d880ad09ea34b22ddc091042113d629e9105021d0846023821113a61fec2f042bf800e08343d84211857e001c71b804713a61fec21383f3041a3f5c6a28ded188e37e423785050d0609442a58fb303aa33cc108864c820f001c7eb8109020e011c4e980331fc10afe0038e37008e274c3fd83cf07e637b46a2846f0a0a3ecc67984f5196e00a40a785bb045208f411c8df91b861a0c2a5821108a237cc15f8fe30e9516ee2828063044113d602389d31faa001a031c56d0e8a1cfc03187330f4a06047ce807f0012)))) (q (q (ReplayFast.packedGroup 6 0x14dc0d54357836210020b7c16f06ad1fde3bd87f69e971dec3eb4eb588be119c7d14e978ba6173c0f9855e869b0ff401f83d9069a3a6a743ce6f23d939f62508d15227d3716759881502e23e4a537cdef1f3e3d124e3c505126b061425489ca925f1114625480382023eda1acc279010d0d5e12f8f5886a73954791821e86a30924038901f0e7d0d368348808839b39f475381cd00d90d261a4834d06b20d4c506434d8692275c1ab89c286930d341a88349138d1fae3f58802924f29bc2f64355856e0c3417c4345868a373c3488dc4868b1a4c34a8e0486870d0c19e835506a624d21a1c343124e0d645014343868a0d0c49749fb86aa0d144fd4e858e1a1b4a6b9c6331d2e35ca61fc6e50dd226d2144ceb505110d1e7438e84866f0cdc1a7834714052a463738a8d94b22a345488a5a9033373c40c8237187d3c9e17082f30225388602683ff006a3ab40358e7d1c424702036c03507fe01340364f0f97a63bf60fe84009957055c0a78caa9a0708e46814a598d822962572c6e515c9084621182109df3179c8e14ef5883e46c275dc5eb2349399e20f91b29ca3024c7934b9b81262e6a726c5eb22a1392e2f591569c8310748264753804a1d4a71bc24d201138661158e409c2702a4801460d808218321eec3c107b91fee11387fa889717f480b40f581ea112a57ac24b15e92cf61258b3c8ef310743bc4df18cfe106a06ac0d5218602126f7c3f92319366e01380610e721e948c64d81883a143486d4d2f89f2427268ac3cf0e59340e11e822f1b3533c67a5908a99df098c72d4ced9d7a3ccc8214cd18c4e153a663c5cf102e3c4a1dac3b51ba52f561fe9079087a18042914ae387fa2b8a59fc6270c2611a259dce5321a63baa598c15d1c9a3942596c16119d92c368b681d6960b1eb413d4af395222a34573ca9115cd29665798a8d15222962579c6e10dd21b6c52e4ae78dea2a4a548c6fb0dca2a4252cc6e10db22962548c6f115212b9636c86e3149d2b8e74d805307da418c21f45cb8b9607cc04e4929a1ce0ffc026902b12512b7e7ce8f6b21bd2b760548f6c953f00d4054816708c63fc41b2c36521c52a760b58fac95333fe472e4a978a62153a4e9c25f00f526fe81b841a92fb18b422f844e92f7004c02b8f7f07b525e60b78e6692eb159421185df228d254e31d866a927f17e483c4933805e4382464c8c9087d24a68738f4f1f1d22ce2f88440903f011c04347d9864604843c7835a8f8f07bc29b855e86cb05cc05483651f9d1bfe332866d0c260b842ae433f92ea0cfc37f8927066e24a237fc347067a24ca373c7c70dce29343748a828dcf1b9c37f8a5e8f8f1bec37c86e114a1141e07680ef01010a262838e0709f637c213fc28912da09fc4bd428985060a244df450789fa141c6f547c58aea14ea088c2f302211f06079812301923d8a3d6c083074e02023ccc7990fb230d23ccc79918f2053c661479982a6055c60a47958a9601040eb44938d56124a143c79505220a1c4bc479592fa0a144cb4789843247dc17c477b8eba1dec77c46b180a60fb234bc22f162d1a3e15d82bd215519ce10a806687bb0ae415b825507b9183615d82b70a96076225fc6ad04c10b0e161892882fb049c0be424b897e092c04d8093157512fe125809b097d16c61a5833b140112fe12584bf008e12aa25fc0991535092e12580070f0612fc2d880971f062c122ddc76b036916c612580070f0612fc7c18ab48b1b025c0468aba897f092c00384bf1cb22b9404b8a9c897f092c00384bf153615ac20f84ab1cb600ec029825315462a842c6914115591636003805315460f3c0218237034a402c7308a99152e0c8c0168553813e13d67d7906c897f092c11b81a50ad6107c04b80270956396c736803b0086014c129813915de2bac1e78429097e2b748428323094a41b457e87751cc21cbc04f8ad6897f014c577841f20162bf4256c4fb0d362c32255c03b1d6d128e129817a88b3044c06d43dd8d5a0df2106c20d23a10e5e2a783de864f406c3d3432584ea15cc82741fb82d607ea16dc335064e1e8a161c93f068224ca125cae7012e2a7c113c04713a507ee259910a82333e8c35885ac81cf108c3f687cd0b1a12fc29e845107b902b6715842304763bf440f40a582b202b2051c427049645e2050c7c10f32025c3e0409d8a6a1572039c007079e027405080a31cc200dc0399001014a2e845d28b9d1752107c11d8af2814b028c04e8037200201cc73080a108620f3c72c8e5b203208a40528d471a5e356468b8cd9083a039a052c0a31cb608a47368139013a406472c803700e639840508431079e0f840038565014a0fdc2ee841f023207ec5dd858c83f7107c2ee87ed0fea2c2c3e28cd30307143421c4119883e17741fb85651cb608a47368139203201147308431079e34ac6898cd51a9a009c1919085240a127c3ba87330ee2106c39e87a90f8a1fb48c1906b08721634242853d11660182052cd431b863344211918e814702840038ba7014602340508d44814730d4050c09d08620f3c00380a10146398401b8073200239647368e5b203204e4114811903062fec20e80a4830710c41e7818303f60fd45e78953171907ee289841f0bba10c41e7822708722e1c58587bc8307107c2ee843117722fbc22c83f50a321f1a08ccbe71b862fac4a98b8a814b) (q (ReplayFast.packedGroup 6 0x55c0b08aec87330e6419544e98c6213a44a084ed128913a627584e9128518c6483890509ce24222ddc0510101034e7e591028187034c06141e583d207922c2cf9f1f39160620f913c8ae3009422b91968adf00e403a455596161fb477a453787fa412426b843c8a2b108c28a452b8a564672299c6911da114be35585268a57014c464905688db3f9c0ef43938ae63ccc13a83251d2202142e98e310b490d6e3b9901b04de003c8094315890631620f2c1e5003d0bf6299801e854718bc3254283834a0c8c3ec835b050616ec3c941fd87fa2f6a0efc809100a0202077c4011b6e07f45fc400b862a03bc00582a30d361a4c01b900106be398480c8077045201d409c81df1cb20bf41c986011c290e4e21f844107e613dc1a2811d1b110bf618a80ef00160a8c34d803720020d7c730901900ee08a403a813903be396411482fd1af20d16191910d034a3c8c836431581de002c151869b1cc2406467f42a3806e400480c82a31a010bf683c829920ad0a8e07780372002398480c80750272002c1af80770452077c72c8323030a4434254875b0eaa1ccc3ed82fd05460c545ea8d7c862b141488687550fb61d6c39984a9030a0c8c0d29205043e0894136840f0ac615bc2b8912f09e6194423686c1062a42ec70b43158d2a1a641c988210f922d6c49f8b2a854744343aa87db0eb61ccc2548185064639641a28d8d1c0a38440d284ff05460894360840f09e50bf686f8e0521be10bc34a84ff09e61b0470882a38c0236340d29205043e0894707826d0ac6174a08ec42f0239077e72c81df1a2e33644b18d590d2a359c30084a5034a110427b8d51054639543ad87550e661f6c90282251aca103c49f84f108de34ea151c181000e02144048ba904da34ec10f91e51bdd077e72c869b1a2633542b581a50646089425487750eee1ea43ac811f0302001c4048ba51a6e37bc69440ef801600dc03b8229203239841af90011cb2373c0778d0b1a56333c2b581a5084612943488dd30c02077c21f844109ee34a483c84031a4e272c5ce41df83020214404826d1a4e0f3c2178f4281df0d7c7308dcb06be371c1af8037001640046e786911ba6180483c835f006e40046e7901919d212940c28dc108460f3c21790df20361f6a005c03700ea04e480c8e6106be400472c82fd001614f40778dcf1a5a10046e58ce91cba43947dc83fd084612946e383f317a611446e084c5020a009c02287d10c621cf40d8806081df077c077901905460c8c66b42a3806e01dc17e800b0a7a0a8c0428297062a217a151c0070546002c29e803700ea40647308e591f7203242958051009e01f40c682f105ce0b7c3c4452b8106007c1388538862b39a47dc42a383be03bc005853d05fa00dc03a901900ee0d7c30082a51cba43947dc843b1cd2036429b82a31a5a371c5e9851b020a23ba151c7650646335c28d8cfa8407080c527819512c1080e0cf819712b9077e80c835f03730cbc3439183083503be005853d05fa00dc03a813900ee08a480c8e61200203bc8728fb908a239a445b81b91cba28dc21d8601054628bc59d898f1472017424b8ba28373357c66b8d570b0a1604252877b0fae1312077c00b0a7a0bf401b80771cb23ee401b80751cd2036445b8a03033628ac1508357131d03062338fb880170bf401b8075203201dc730835f2002396413e8435001606e447f8959065e03041528297054228dc4fb898f03be14ac2a7860f0c2e119c31c83d9145a28e42018203116e39bc18a8f2705f21fc4077452b83be14ac2978a350b6e15543f488010bda1b5c59d8a390df2148c51740c1a03200dc1af8e5920020bf400581b911fe256419780c1145525663088e76818300dc72c835f20320bf400581b911fe01d40ca819b033e256419488b7145e39a406083d9080610ec7398f27055a1fc48544959806e0d7c80c82fd001606e44ac885f1cae39a47868e6e91ff28c472b8329073223fa0dcce6106be06e46e5803720020d7c6e7800b00ea04e403b82292032108c6e38ce90a2212942b58a539e52130a0dcc32303711fc629981aa8ecb285419a8a4e8b23189c31084b88373294c005803700ea04e403b8229203240040dc845119f6340428884230ad63ca426341b980ea04e403b822920020f642018e5908022e4467d8d01034a009c0828511084615ac2c887ed0fe21fcc3b8876b0eca456c0dc826d066a02140c081a0999b433c3f64a53a03239841918cfe80174064730803706be002c5298cd5064634aa529c03720020d7c80c8e610016258c03b8229199a12845294ccd88461f543fa856b0b21294e8008963084601d409c84c31a5a13e4529400ba002357c03a813900ee08a472c8cd31cfa15ac2c887ed1c561dc4112800b034a3dc46664e7d9a2615ac0d285911d9a0892669c4231aad294e1918cd292c7373c1918cd891ff294c0ca8962856710bc159471d8e3a148a077c0ef0199217e42f8efa8a7306ac31386210a72471a46ac8ff11aa11f4471485f832a066c42f49278a461102318c03700ea39a406c88a8840718c402e8491040507d60fa8082904b108c73e47a3924e192a17ece6106be00dc80082fd0c7e19047dc42fd8cf21af2163c2fd0f460cd474782c68c6716d41f342db860e18cc16d480581f611e21f3c3e70bda201441245379ba60c8c68241ef83de) (ReplayFast.packedGroup 6 0x250e022810300c11b1e1a389430d8e3122489c34112251f7601a83d88f53275c4ec42c589f612842158275058a428c27942c588561f743d482c500863af2561c57314d63cac7234abf8526374a55dc08919ad1ad633c86b4956b12c433c84e28de329ec53e86f114952a6e74f8e82952b394c86983de83eb158474681f495071acc35786048287053c0a18cd694a32a0c54286f114a128b62f9905093eb3cac77349f386fa232c6cc49d793e6275c36c89d493e71b9436f89f093b327d44ec86f113e50d9601f846306c90c2e185831303b127ae2fd878686030c046b949c989421a447d842d58c860b524dec2ed05be086a4cec41f084637ca067c0cf2141261620e84fb094240c22b8c09f0ae1260e00982990105260610282ac92ff114486449458c1a43d2109c31303ce084a49dc85f1406313c04b8b608b1b16344a249218c923d9a487c22f1e8230da486c3fd01c91e262fa87868f071eb40c6472d9f12421a1f6c42307d9156633c8a6487db37bc7cf8f5280af015c2ac83ec8d9f17c42e94697883a3bcc21c464d81d6043a315c56b047626f230fc3c10e45183626b84d11c7516e613a8f331d7a02140278fc90f11128e72d84a31cd916ce2308ee08a6b3af4042804f031a0eac2ea85d30a6a157a1c9c5ff1c5e0ff41c98e448b1b08f48ed42a98106013c15491230409134e269828f051624ea269c90f05222432244c90b00ba20c218bc3170ccd103e1cf8f12872f049419440fb81f6122215fce5b22c639b215dc1752105082623784150816103c1fa850104121f7c27785b30b72248481783e284130fd4237840b081e1eac3e182088527140c14942a78ada10c43dd410b962e001c0858b1685270fe4326410b82160ba417382dd05d646fc0448b00841b109415941fb89422b7a085c24b159e185c315803b02163e0c0058e5900ea07ec10684d708d10836051844083f718a430b839682170afc591803b15ea001c72d8073154e396480080750452094c5a18b09167a04e46e1880f034a009c0c0810b15c20c8c83687750eee1d343ac8edb1caa2b647308b2e8217370c59e8aa715ea189430b82dd05d60adc0fd9019165e1af456c810b0d3603fc16088a883a729645798a608147083458b80a304561004149820d014608a417482dd0436074a149c20d014608a434b8f77159d0836051897f0bfe18341068293046e2b52149c0a312fe17fc10681ad049247ca106c60d12fe0b7417385ff014608a417482eb05262c3c56a820d156a02248f8429392fe18042ff86250c2e0a4c35a82930c1a028c114861f03a60a9c4bf858d014608a415c82b706f6134c4bf85ff0bf218943148c4a85271834051822905720adc36781d3054e0df411e829283a70aec15b804103a51b3e30680a30c3f08f455f460d9e82028a149c23b1585028e14980a312fe17fc5a7458d8c4a185c2ff86010d6d0afe01d868e814715fc3068293145a18a431282bf0532415c2c686010c3e2d5c5938acf079e109c367824d0afa2c7c20d80a3093e1cb43f646cf8afe0afc2c686170c52153c149829920ae2c9c3008b5705d60b9c04180130c4a28b4367860d07be0f6c74c843b23c22d1a30fc293145a18a431286170c5639640058e6d0a9e15f47dc841b09a211a22c6cb350afe0a4c15f829920ae001c3c186290c2e093c01d854f1e690afe1498e5b000e0ba417382dd05d6163459a8e5b145a187c30685650afe17643148625130614f44c0857d0836127c5678b27084e0f3c39682be93070a4c3008b570526001c17482dd056e443c10c82e70c4a28b430086cf130627ac4e4835712ed260e361860d945a2d4a149ca2d16a628b417482e713062c5c4bf898505ba0ba410d860d152e17ec5ab82e70c4a28b44bf89850bf61b3c58b8293080126264ce89bb0dbe1bc437b8a82930b28b458b898505ce0ba413d8ecf13122a5404a8aba9313022c0478a9a930b28b4314862505d20b9c175827b0afa020c042841b002601d4093818c92cb25944cd498384f63b3a4c0c3fd0d6125fe1258b3492cb0ae415b89850682262a3bec2b9056e262415c82b706760d2c4c14293945a176417482e704de386413d896513021dc42d0877d12fe1b7c1494acb87fa3972562c04122cd28b61138a2c9583092c5534a2d945a0b7417482e705d646fc04a8b00952f3bf417482e705ba0bac8df4a2d84962c5c2fc8b348a570ff4295458d8b1a46fa4fbcccd0b1d257651689f718a525064ae8940900b201469045958b2a2a5a51cc2ed042925764ae8ae901262be230ec61d08d10d1e1188346946b1c7c3054a31873a0e6c40f41e583ca0852516c06f13ee34840448bc8940701bc5cd885f1ca2469a4fbc9f7012a023c5b449f79866022c5d2498f9a4636ac0488c5492c3001c629495d811e02445894945a18a309a4a1c22f068d035e18780d7021d250655e8ac101362b2249fc27b0109242617a911c920f32d464649058ae616aa47fc08f1a8923267b9808283d3079c0f48082916f19e474a485f90be39445cd8d1c90bf30a45ae8099185d20866e7822d18ad201627f84fb1a39200625984dc8faf08e483847c9873a06323c9c05722fd1d560d381d68df301cc5cf4699987201cc6164651811231fa325c17f234205da318c6d9136513ae2758abd1596056456244eb89d62c740aa8afe89d7))) (q (q (ReplayFast.packedGroup 6 0x335c5cc82290646027c0d2802d09e9046e162800f000e10d437c8ebd002640045d48b9f02360a045ce411b8ad6107c34d84a109f6433c3e68f090985003e12581831cb639b41148a691d823b3c0c0826d043e3984806867302ea0afc007811a84470c8c4c2400f883e335c1368181027208a421a8f2f04462bb48108d27001e003419191ff20d9088e2548cd682373cfc66b817502722c1c4b18c950c1a027c7dc811b0a8a1d6c79587330836158c111421f94d23b3c1368ec1030239b409c8e5b045200ec10f897921c2429c0b487ef19ae355c2528a9115da322c6868f5f1e46456a576c3cf08524082548cc951ebe354471587cd1655087e0c18a69202a011c7678ec11cb639b401d8435043e2514093812304c6106c2e6801f038e15ec2e281c300ce0f7c76990b10a421e843918a911ac5087e0c18a69202a396c7368f330496335c0bd821f0fde098c6098af115fe2c1c57683cf08524562609c047040e3faa1a9c323034a0d4a10fc18314d2396c1148e6d02723b040c08ecf04da335c7328e47093e325c60983231caa1d6c399821f034a1002609ce651cda05ec80a8ec11e66092c5768c131fd5325e6958d13064606943964c13842a0b8c0c64b139c8e12bc2588ff915ed261604f8f248ce7403480a8047005e3b047998e65031a0b8c2838672928b3b0472381271dd11cb676f821e8bd71a1c197435b8d3634b20c1ce6d027200ec3968e2514d2011c0c18d1b1a7a0d6c69b8e61201605d46458cd7128a349a1adc5eb1cda04e472d8229083e12841ad87bf130a335c0b48d271c821a6c1f98b12930b08a420f85551a4e25e412c8c8b1a1a38643bb87d3165634d22aac41322b1060e0238e6d027200ec20f83cf03063984805817519ae15546918d2d192625166098323013e1ddc3ac89448aab45cc69841839a460f3c73681391cb626140c181691aae1de469641838bd60f3c114803b19ae355c58585550f7a14f41ed83f30306353a4c2c5eb079e39b409c8e5b045200ec20f8d5b0ad6128427d8985219e039e1f980e68e5b357c691803b21c2399473681391cb608a43968e612016335c2008d2d0242324a396cd611a7239941e7856d0e5a1002534c2c5174d060e20e8182824300b41608120928b46dc040472d9c321ccc82d8d56858b0b1453445539e7e0f6c1ec854513e912b63e8874d00050b16162841f1a7210a41e780591bd635f42a98ebd0026396c7368253027212b4805894522e6335a256ce6d027234e4162841f0ad61cb42568d568e5b37ac72d82531a591a6672c84008aa701141e78e591a32009c11b81a50076396c7368253027234c434c8d5b1cc2402c2a98c968d3315ac20f84ac87ef101487a42c5811a34e41fb8059086a372c42f8c370d320c9479982750be615cc748808520520eac39685f30589372e6e58deb1d7a004c8008d5e9b97372c6f5c0991a450b1619282751866154481486c10589372e6be8f831ac92516125843515da10144a24db58cae46ea6d8d08f1d7901ee129807a8aa7335c19185528e0b0e7c38286769b1312bc22d90388b5b152c2d647ef883a107c6ac458f8d36107c2c784070fdd35f621a8d7980e634e237cc0070df22eaa6b9c0a91a7700fc00f41eb83d63a4205fcf511d5d02ee3228f06800702fc00180ba85ff46ac359913684030bfc1004d299e2637c43684d21879e128479c4d17831a2b3a685c3ff1d3525ee1fe83eb12f60fa267fc6c90e4533961718eee99b3354407f8cbe99ab3c846e14a39862616dc0e48a3899a70bc41e54ccf812a34e2666c3791025243e121890e996b0bd413d4cab85ca0bc41e24c8998b636ac75d8df898b739347258dba98b330045e9869b17f1314e69080971791312e6908d9f19ca04746d84c498b0636ea614c6530caa1c8a613c2e305e6086a582cb0501050a36181838706760a32056c14d0159304e116905c9393108c4e4462b884618aa2d4c2550b510a9e1e782a693f7001c5e94533884614ca0fec40303f90d3e1a789fa95cf1ba45734c0d873e3a123eec4030fb9103e386840e97b711248334a6d94da392205bc13b016d0c8611b83208ef312843bc40ad8ee202b25eac0511db92b9e2ec8ae69663109459840a5884602925b0c65322e92d6e211914696af009c76d4b53879e4622294c43b0a512d3e2e48082968f109489084c28ecf025461d42858112358a141c283000e36fc04d809318750a0e8e48c3b012e2dc20dac64905b1048619181a505060a2c14281b502421d9a5a1c08b1b7d142628484ff1bd525866348c330136258259ecfff09352cbe2598e46965712940a38d808d9f15cc367411d8a0a0472593c09518692bd65fe8ebd1791276657a89d902aa05640a88c12963f07cc74885ce963b0bb42af8816962f18f44cc80e09627108c87a8e5d08a214f48ca84c4961f136c7b24af981a2388a57acc8913b230240af8c3295e73a04247849713bd2ba61188c2893b32ba465589d918b52ba66448c2a95ab36cc0038bf0876f36d40038bf2873b0e741cd808484270a6c109428d8dea0a341db44f39f3213ca3f5c63b0c720f5a3d0c4db0f09160621685808d6f0d9c1cb45ed8cf21ada2dbc31305420f120d9c1b30e250a8e18383b90f420a8a0f1c5b703c61fac2f64acf9f86021a0f9c5cf03e6174a4ecc15302b230324ebc7c7003d) (ReplayFast.packedGroup 6 0xd4e1a9868d01ee375a22ac9b10dbe26ca1a9c25f01ee0d4c3468b630f221a3422a824b08b11a3612f909b04550d4e3c980f7011a1154125845906a5115612f80f70d1a1e6c5d98b5f213611523cdc68d01ee0234620909b013230f2396c70d050d1a36396868d04be426c049893a8e5b1cb4346879380a6097c75e809710bd1cb612f8b6a8d1b097c07b868d0e5a02345ee472d8d1a097c396808d01ee1e460498bc28e5b023439647838122003a396c4a109f6092c11a85f301ee15cc73e85a5218e1a2c5988b788d1b03dc12f832d16c50d4e04c8c4c865b025c007425f81ee001c196868d128a19cc7748f770452097c6e183531e9a35da1a9cecf04da3b040c081391e9a33ac1a98dd48a33011c0038f330a311a367a6832d01ee001c6ce8c5f011e34ca28cce8f065d112604d8d6a865b0cb47a680071d5d0cbe3c18080865b3d3407b832d001d0c9604d8324865b026c003832581223132161c1010935087e0f783f0840f0b841e241219ce612e4224879280af0ffc75688a700ae38f207bc5730242399407b822b04fa17cc1288275021629ac15440f7808e1eb404081211cca001c4a0912500661a0c07b8b2f1e7e27d40c680f3234503de07b85730836048434184450a96011c0408e65000e25048928f3307c2038c10f85ef1cee27640bf811508d2030c7b283c91b860cb432482c281ef15cc20d81210a961a0c7328007128244941f0800f01360244628851901ee2cbc74084b10b661a341978c1707922cac51483231b3103de1f0800f000e0484732809b0122314428c84290ae6106c24f8683088a11442a58941224a00cc02380f707e63ccc071821f12c2176473b89d90d2d048619282070456391c74f83cf07c239b472d813904be370c3968b2f1cc22bdc74184b1095e151c2a0859f008a2b0c56c8e8d16120484570472d9d3e0c94103822b1cb6097c6e182291cda04e4723849f1b56351404a8bb5034a1e44041808104da06040938b8b1e061cb23c8c2071d3e15cc1f08325045636ac0638d45012a396c12f8dc31cda085c0278791171605ec78190c70a82167c58e818d1cae06144a6479195522a9c01d83e10f35081e3c88f77008e020477483250ce625146d8802f1e660f841034791864a250402387ad01023ccc01a82271d1e3a8401a804701021eb41928941044e3ccc7478ed107be11442b9841b093e3a7c7668edb1ada313c11a87909db7023c63547919ada313c6d38da90056144421287909da315cc68e818c9d9b351474fc3251d3e0f840078ec58136025c5e54e9f864a0f8474f8eaf928a00bc3398ee91eee36c402380811e66081e1038eeb0f8214e400f4ea1965e063274fc3e1001e0c9474ac09b131d3a3e02387ad05c6141c10a8048864b0f847998007064a3af474880131e692ebe62a809916d51e6e68e8f3488ab024c5d7445388aa114c3cd4e8d9ada328c0a28ce29d0b00ec870422b9406217c49d809501362d92090c22b02411cc604d800e828b00b40d283230466051404f873088b317cc13a90291c8e15cc73e8ba50b4a34a426783ab07be004c04342bd857a0adc17582dd08b13a0e5548aa716253a065d285ef0a8615245614adb81f611e256ccadb15b218b2284c5050a1139f62f982750ae629ac1928d1d102e3a4417982e11a2d1ae62b98f690b4e16ac2f786b8840f167c1034e7784b61192734d04107bd29b621791f4840f089c02380351c8e150473b8a6d1cd1038e2b98a6b1c8e03942a5868301c610142d28445044e190410384689cef15cc723822714d62c7c3408ffb097139ce25c85391cd3113400f4e5181c63d943414e4d8d92148a724c0ab015212e26b7c591083534767fd841a98273ddc767901512f209dc60982628763047469141a99e1e3662061c0c31b85031e7248be881872cac1d88d1c807b06a401e8bd52346076406180c7019635ba35cc6790d71392677e8daa9c832cfc7dc481785da3a4440b446580821a0c2b98f6908c9038e2b9825b1c59034e7e580e2814f029c0694e3b82ae05546e642078d06119c02385730a9600cc33c86b9208217bc76581a9234638b410380cb03b1119623484451c8d1176232845c8d1b096c3464ba58bde2e92718cf3f00820f7c8be9034993f005464f4473889211ca712c00716dd385e0038bee9c2b001c5fa4133896604cc26a801507bd384e0038bb88d3b1a743914e058c9211a26f5c1751dd11cc6398841521212d6e2b18b5a9b97144c00746478c8e3ee2008c02d002136c601790e1201d35f60038bf89037001c5ba4145828a027c0d283230e5e1d5c40d4d6fa32635ba2a8c551204534de12d9088982303fc6084d13800e0afa64bc007176d2e962b98f88973f04746734b2b858a36fc1d98d9895db01cc5fa4a91946216da534c0071dd245a47bb49858d3600ec87a83db08a214f479480a4900705a473647ef84ea36d23adc69b1d891d2e0548e131f9903067dc80c11d411be6137901289eb095c6d840038582115c0808002876b00b440140dfa2c20be408480de858b0ebc1da400f858a1d2c0074281849a475210fc0470f5a02046098f050b56060e33c84b8801f060c00784350126263a0a5c14b19ad060e0078c3482370eac694400f858a10d400780070df22e7c75e83cf0026010c8008ba902362e9473090772016396403b8b73173a)) (q (ReplayFast.packedGroup 6 0x6444af475b8eb608aa45bc1050cad1d6e4038065021600d43c183ff0eb5229e02c8ad490bf3d24697480780ca36aa3ffc23d1425195e68f8bc701fe32921f7c65707dd034e01a8815153e118c0b380a901a51f1e217901d1bdd15462a884ee8f5f2e0c5f9810117511e4e0818c948ec7014c86e919b23223a72032c76300c91876307861c8ec71e4c02b876280cb1cc4032479b9cba3ee422883f30d2d1e4e032809b01322e9a3b1c0650e623d343b1476595ba3b0a3b1c34f00cb01946fc43eb83ba119205fc03521ea2cfc05f42a19f72073630a8cd08343109c2118c6880cb44a43b28065034201341ff90e71f1e0fac0e689288343351475d8ded0a0a2ce459a8dd7085e11bc736813905223b046098181196e04043f181a119e61d8c80687cf1be626747a240658eca019402bcf8f21ce396c45380571c4101963b282a11a8a1e541f98e5b1cda00ec3c980470a4214240328067135a0a2c5258af906e23392032c06511d6454c189837114620f123cac0471cb600ec72e84811dc601a475881c905e638f2150ce5b1cda00ec7dc90f51a8a0fcc1508793a01605d46e18dd71bda047467942a1808e148428482a100ce26b41458a4b06e21e465188ed285430194475915306e20a823bdc5cb07e1015e0e480568edf071c788476591fe31aa3adc94123591a761bd869c8e43135c73646e78942108c27c86e68de71dec3d746e78d3612f2372c42314dd1b360a88ec88d731284211901a898b04048c58be48177045405d40bd817a1d4426246a38c7a26640ec468d9d823ddc80a900d0092063233dc0410cf219ce35e87851e79199e8738e211f1d18d636b85268b7f27bc36c89ec8a93151c2d245398dae29fc8c388070a71074636b8549230e397c0e845498dae1b9429cc5490a7102362df8091011a001c5d545bf8b7e30e2270c52709c118c68868f23084117be254818509e5172629383c91656292a2dfc0971c4916c6137856d1c321ffc2df45ad932e30fc4dc430f95e60c3a2d5c4d50d05074e37381d30b561bf43758a8e8b57074c3738a5b0dc6295a2c0c2510b5915563c8841a8a931b4c36682df0c22199a2a1c4230eb50d161a28d1288cb108c2aa42018c6a0802150c2a114710d1e71d9118868b337c33940bb8cb202ea12dc3f904b5038e17480e2866f17d42e4811b01090aee2bf8346854717742c040b7846602da12dc025128503de37d82a281c70bcc48440c3846e0d12049c0f7066e0aec061809304b617bc35580e285ab0b9417a821a84b703dc19b82bb0126030c341825b099e391a12dc0c30d0603dc19b82bb01260b5412d8f650cf6391a16ac0c301ca010434182d50d1a03dc19b82bb0126391c35c8679088a12e42d8846500ca44aa16ac68d01ee0cdc15d8093018615cc2a185a103aa1e543e385490d461acc40a8e3105ca0b522a4c337018603dc15d80930a861a343188d371ced150e07b83370576024c06186831c8e19e42678e508577092c59140cb993e032c7024283801e34ca0ddd1a31fb9024e04985ef0d1a1dba049c0c31cca0a0c0618093165e16c4023832f0093011c04087ad00660b8c17b85071eb606ec024409385060aec19b80c301ee15cc2d585430a92391c0498f2a8507030c73285b105760cdc06180f70ae61a34379825b008e149414483c90d0616945a790d309560a0a379c68d1209024e5638b1101262c92141c2831bb916c619b84050b610c3e44089e713b9074653d830f14f9071616481c503a23d72378d18510091b9653f8a7d0dbe292a19bc0c31cca0cda352c033078a3b4c883469d867e370a346c54b01850c3e36c8a7e841f00cc107830f00cd18c62d088b703a917ce6728e228bd715cc6bd45b181ca030a2abc839126e24f229cc6f10a722a0437d8a4e8a731bd437986ed149914a64dd8631135d13d64f489c5068227321acc18b06b112ae5288ae515021b7c526433781863e1c19b449381523e4409a44598d3a1a94391434b86961d94517434b88b20d2c1a08a2888b327f419d8a0886a716c45108335146d0d3e5cd8bae867b0eac1d385d2866f08ac15dcf790185097e1a18925122624520e9c6e71cea29ec3728a4a82430484465834f141a0cf4515416394b2074c5468ae70dda297a090c3ad066e232a061c25f0a7203dc061835309ea36748a18bd8818f1c643868b1f1b15030e1a9812105760d4c01d85391b86097c0908163018e085c72384af096215cc878911b0d1e37147fc85eb174a3ee406183c90c1a118416c8e7e82c709f4085849282431c840b184590a72097c063821706a600ec0298e470a72048429086810cf21a342ab416386a6391c25a84b70a72097c22c80c7042e014c88d84ab02c62a642f785290aaf030c1e48289132914e62f9825f0aae03dc552853904962c4c1a945f386a613d404c83530a72097c2ab824b01ee2c44589455786a614e41258e47095e12c488d803b1ff239b430683de8927391c2b985f304ae28b453584931efa155c66347918d0e0caa390ce8506a514e607b853906a613d412f800f0b8f025c89d453986a6391c125805320ae20245ed83f10b8e00ec0b185388d1b15cc2f78ecb0e41115622a89948a73014c7998809065e14e47ad45939dfa348a0b1c57314d6391c25a803b1a3a0f7c2d2864108d2058c5358f910aae164c29d44599f06) (ReplayFast.packedGroup 6 0x179e03d85e5800e177689a800e8abb17946d045438cce01ea289c04d07fe33c204ccf4d00f7026403d827d224d103608a892f08d10fde857832e843f2f6c40441e784fa1b1c1328efd042e25c204cc09900f505060f38ace81e312cc0b3874a816f0c8c11d840c812f15ac0a0408d80a6202419780f9043e3d6a03dc5ef012e023421a810b0aba2fe42a1807b01262bdc72c8e6d0a260fda03dc00f007601ec21a8e5913f6398480580b700e62bb40788b94816f2f8c5d98b79016e2e222dfc4a915bd0fee1fd8a108abb426c2a1808d012e2fe42ae8e59007601ec5d385bf1f06402c4fd8c07177a2e0c05b8b928b7f2e9c01d807b09f6043472d8e6d13f6415c4048299052e1adc5c08c030afe202c19a810117e10cd645288c1066a22d22c7c237080115762a1808d012e39845fc4543812e1e7a196c1670ec9025e04b832c8a27183430d8f4e812f426c04b832c8a032d5c7c6842089f70b642308646812f2b34046880920ae396c7c18e6d01ba094c35b829909f639840868501012e357a280c0971ac2335c2ee8c931a5a353c0818323116913ee04b8d568887009c0128ca0885716fc36d86e113e110a6160887886cb118c259816706ca3ef2209ce2b0ee247321fdce35084100466f780110f4d0fd63f5866487df37bc2378b3c86b72034179915e86a3058c6e9434f814230d20e0c65907dd023604681c1179505760ae858e8383070419641418282129411d8542838302340e042a1807601d479990a703e2007c05987c105410a9e75f8e5a83e306ac3f88e40838310d425d8521069e00ec15381f107f6024c08580750272070404b8d1f1a4a321c22b842b094207ac34b41c1807601d44048e5b0d6e014c3d6911b203208744bc832f003e366413180f91b2233940e181c1069619e406042cd8c7e3baa153c4bb086a144c40242a3916e195c0818c8683e3042c1a7803b00a6415c3d690af00a6446c0f8424982c636fa0f8d0dd23360b841f88ea703e107ae21a85d90bce015a046c41d086a042c1ad808d0492396c12989fb17be10a4039800f05460a9c75e804f1cb6094c01d8075101e0e5c6e581391cb212ec21a84a103d606343e485d90bee204c16f879b0a4a440c1a542a7883a10d403982a3101e00ec03a81270836158c75e80431cb6094c4fd8f83228210a420e83b707ea3482151ce5b04a627ec7c18c070ad64502124c797001d0826015835083df00ac12490b283370a9c11a8fee81cf15942ee84a51616039c151415d87e62612046c35b00a6023472d803b1cb207bc7c18ebd0452094c03a83f313f604e427d80dd02ba1a6c104880b1805057620e8c07085a104a06ec03b00ea20240298ebd1cb21a12046d09b011a12ec2ae408d82160d6c046810b01ba057421a850101422d745b987ff1745057606e8b6b02ba20240c480532236415c8848271077a066c093841b013a0fc423a84430d0602445b98ba3173208d4509415d8976473c0ae8b72833710d425d8521021a13ec49c883f03362e9a06ec05301ba0202046c08d059a2dac0488ba316e635d450942cd886a0b342ee80a1173a2d740b08fdf000a1de2166c2cd0a031b145b642cd80a635cc88d910900a6446c3e182510a961ca4166910e8827373c5c9841317790d6e28085af065a014c5668e5b007639647c1822904a6202403a818102720d6c342c1230f22007a1adc42d083a1a142b2809719ae20743f6835b1ccd1a16216841d1b9e340420984008abb2024029855c8b8f1a142e3455d8aba0cba3c9ccd9020a1e4a06ec16503120372403d0610b9635ba06ec0531ae603744c883f08e8f151c3a3455d85e603e41f8855d013a35ba2aac32b0d0a155206ec03f01b91f0e17182e114e91e460299057101209c40c48a748ea31d448a24749822a15f23a3cfa51a3914063a380971ac107be35880530076396487a807503de140440441eb84ea36d44078ebd0946013c0c687c907560cf415685d50af615e40f580c08e8f09d482b832c8e6b0f3c0a246098cf21e8473c8fb88a8718242a147298d06152c75a460ba28a1d447db44ad82a612b40524413894a15b421082330e66104c3a4460986463d2a232c23b08c9171e343841a8b63011c548879100cd0906120824318d9143627d84a10f3514063e0801e883f1a6c2868208882b007c31381aa880f1b0c2d843e38c16024c3044209883e163c20384151de210e20c8c50108de0fd410483cf09421cd43a387a70fb60f8c2da84ee80af015c0328dba80af01940858191007639b472d880700ae402c2e380532236202419780f91eb601548cd81ef0c1a070c7dc45c79cda05d46cc803b2016003c04b87290b8e2f1c0788b848e53003c73681751b321bc601d900b0f2a0fcc37847278d1a0d12378cda1173e36ca078c3f50239015e403819100ca042c6df86f10a4203c402b85ef9d8a348a078c41f085639b4007809701e2314c2e38bc7079e11bc2b5916f22822e140b48d9881e3003c20f842b1cb639b401d879507e61f0c42f8d9902d209641b883791b661ca439385190d82392c2b580f1105217bc2378ce090bf36dc6d08db3194e41fc237810110bd1f0e3ca83f3001e25e480c8d99189641fc3e987c3128e392c58c8c128d7337bc3d3842f079e1ae21fdc3fb1b651d6e21182b2832301943ad8c5481e329c40788fe711d6))))) (q (q (q (ReplayFast.packedGroup 6 0x60c20d42ff8966106c22e82fe8a93409c2a4846893ab2cfc20649d193a2122c4ea45c18b82106a516c51b0a222ffa3a4c43d0e9210fa42ec03102120c6c0334399877e0c7a1b0c36107310cb61968f3690af251c0ae893901861a5a42ac85d10aa11f442b43e588de0f92508ca11145315ac4d84a21812e1a5a508c5110b920c942a94a0d8af615e473449fd8ed23ee23dcc0970cb11d262fa8522893b2cfc3a443e587ca1eac3dc849c92f7068c75240fb807e0ff4824897b212a03ec7bd49f58b5e32224f6c4bb084a0684497490784fa042c55289ed17c1053e0a7890681330ff4824809907b527c67d082d90c923ee24f7c0a504762b443ea49ed8bfe094439447c790be025c32b409b8b5e026a032c5d900c916c61b885b08ce7010433942c3879e1f1a026c2270099057e28882c28007057c001407b884601ea3d7c7930f5d0a8e02c82a293d310bc876406584fa01924f3c419198d183e30b860e93bb401c04940e385c2038a4e9c4b520711b3e367809287270e4c04949cd9c86024a459c8b30125271671980928be317c404941bb9d6e06ea0e2c2b7038904ce26c8132937711844fa49b3885e348201ec61b007926c621191408197111c065404985d60122307c60f0c2a18442338a628a1f434c72989ce83b7143c25541d783ae3e140ed47ff8ffe1e6a05ccf450f9a1f447f1874d001a02e24b0c54708ce3baa390cd150f991b3623787ab0f7234ba263c4251659130626384090981190e2ed86c30e410e6e0b589390c861b32103c39b040d190e16c86430c9244e2262c961098a1e6a4abc10502022dd2214c101085125564ab834112a903ae0758112935f058c4d6c1211ba5265e28f91e88e43035447e42418e4243d2007c00f0481068600781a08d3b003c34e44c5801e13124cac00f1e0526460078ad8931f003c77b4985801e33520f1c00f03c5241e007890687cf003c1f347a3801e1e8a319c00f0c652586007918a92bf003c88a494d801e3c024a3c00f1bfd25160078dfa9287003c59b493d801e2aa249dc00f168124e60078dc2926f003c637492f801e31b2494c00f18cd244e0078d489213003c5b24905801e30ba47fc00f183523ae0078cb69197003c5a248b7801e37e245ac00f17d5229e0078d8290bf003c6ec4829801e3802411c00f1a8d20760078cb89027003c6d6480d801e36ba405c00f1b4d20160078da88fd7003c63447c3801e37d23dfc00f1be51ef60078df68f3f003c65d479b801e2dea3cbc00f181d1e560078cbc8f23003c6464783801e328a3bcc00f19651dce0078bec8ecb003c6794731801e352a393c00f1a851bc60078d408d8b003c64046b7801e33d234bc00f19ed1a160078cdc8ccf003c67c4659801e2e2a32bc00f19d5191e0078ce28c7f003c6d545fd801e2fa22f7c00f1bd9179e0078d448bcb003c6fe45dd801e2cca2e4c00f195d15760078bd88aa7003c6bb4543801e375a29cc00f18bd14de0078d9c8a3b003c592450d801e3772256c00f17cd114e0078ba08893003c5f24439801e2f1221ac00f1ad910b60078d86883f003c5da43b7801e343a125c00f1afd07ae0078c9a8383003c621415d801e3612083c00f189d039e0078c6a8177003c564409b8a061b0c29c4099967e02ea048c03b0a6e39b203dc457020d003e0ae81eb038210d403d80e70496024404980590132003c04d8b1b1b46315c6098ee91d821284654813903020edc8b890051b0107ae0e0843500f6039c1258091012607ac04d8c570e4e36e2150c2a102f507ae0e0843500f6092c0488093001e01346ac41c1813207aa026c04d07fe070401a8553125107c6229882283d7003c04d81eb114e01ea0f5c00f013607c421a80910126039c0f541f18bba01ec0738e5b1cda08a409c81f1214e3664216879507e6107c6db442d83e201ec125868c83e3396c073843500f602440498035085a011c7608f33054e098c53481f11eb60a82216c07b068a0242161c45705850c9622b82c1020212b20aec0990f0502fe2fe8f88812301ec0488035086a0c941f0815d01ce003c04d80bf13a6263a05fc32507c201ec073800f0136366404886f1064a039c05f415d864a0f84048843501ce003c05f8e6d02ea181c62d843502b902fe1f08435017d10767d082d908c229ca192c0e70a861cc46d0419182ea39b20aec0570dae14742e440e7800e01ea048c091013201ec003800f013636da048c09100f6001c04c800f013636f2048c09900f6001c007842d0122026c0c88db2817f3a540074091813201ec003800f064a01ec0488099000e157421684351b96107472d8e6d0a4204e43ca83f308721ef42868fe30b3e20a2048c09900f6001c0078325013201ec003855d0122372c20e800f1cb639b41148139013636646d1856502b9024604c843500f6001c007803501360244870898e8123026400784490122026c1e78dcb017e039c85385dd886a01ec003898e81cf01ec00380351ae230f472d8e6d14d208a409c80e719b502fe04c807b000e003c224809b079e372c0d685dd12f229a405f83f318b610b420e84390f7e15b48168ce68bbb10d44c744498132003c04880990bba01ec003800f0bce429c22445dd80f600d42ee90e100f602642f245dd813201ec0038c5b085a01ec0038dcb083a17743ca83f308721efc3b98e191b41) (q (ReplayFast.packedGroup 6 0x405401a80070ad2033c36b83e3152a001c36b83c901a718d469481d2819f15a449c80351f1e29cc1138007008e17947608479031a403425980d313a60bf426f80930bde1a0c35585410a8e156c20e84e3024a1a7c353859b0b6230a431686890e120d4c06782910c7d033e49c8007019e182c2b386e70a6d0d4e1a980cf147e11f452b46a7824232ac7cd469f8b3e1c7c09044df808e034c259900d000e24e45398057146a1c542aa826709c604840918fcb08390bf602380d30966403401a8a730a7a089c003880109be1a7c35386ab0272048c02b82fd0bb218b44c8893b1d5602ea373c08f0a71182e49c8c291e56138c2378a431482033c3848a490b6a2512067ca470e460e94513860b0682033c503460b948a22f42488a3c8ad337ac09ec007153d04ee09d890502861e4209dc13d11fe04ec3cb413d828604f4362456788de0a0a2aec0070c7d14ce2888101005a115c30544ef8d8610cc28587e089870cec1a0889a895b1a5c039865687430e8404244538032004c06d40b7816e22d421cc093000502de26184ad016e24243ff8448816f108c3cd84a10076396c73680b7127209640b48453011a257c2b5855d0eba0f3c21787ba816f02dc5288448816f39b409c84230faa1f343fa87331c5615ac05b90cf0cb21574736857f101203740938439149e2d6c20d44c3895a000c224809309f222d4261890908a625e480c87b91271130e25680030986426c50144c38892157427c842f012622d421183cf0942406c3ed89e90302407c3f6880f0872293c71c853d218d07c62118071085e11bc21184f909421cfc3a187b5219e1f4c4f484ef0ace15a47a9853309860e540f890548d9b23ec36c88f88c0f035453b44118822181c3668805162a1fea366c0070c0f10446be8bc88bc30ff4717420b81c63cb40c485230416331227ec46f0bc23e72240c52b17b910465fc85af0822000a20fc43b14cd104602387ad1d9e16bc3fd827d19690fae3df8b4d0ff50ed611888e084231e0c72c81ea817b002c251404b8f9a1fb4108897f139100362b2804a800b24e434d803b0822003400284230afe12ec16080bd104e114476c8fe507bd0a1e2918d4d09fa3552121c6c91d2d08be20c874a8327181c02b404b8bb6012a0b7c287055a3662052c0a51d7225d2001c0030f7d051e25486f31bdd02e625482c28007000c2f780b91f06051c0b78193006239640e58939142207464a3807310bd064e2f780030172128c0b7c1471f0640641af8939006214443e380730901051e06e84a306be24e406e814702b2144440481811f0639640b780970ec905be4a386b7114e12941918edf0841051e0a380dd0945051e82b826d101206047c1835f1046037449c823b19ae26141f540b98f1a000a014c457005202e2032c0070ee601cc2ae40319af2244a012c10307f21b346f740038f7e000c31f400f813e3d1a001c5ef00060094032800f02d23ba2007c5e7032617bc007816f004a179c01889ed0aca023c7a687970a72376c22b8153079e3fda032c003001e00942f38511028e3ba472d83790c0e019429081d100ad051e2f38193001e05bc01285e7006227b4288808f1e9a1e5c47f853908ae12943909144804b000c1158803001e05bc01286f9084614440a387730f3e08bc34b41478006003c0b780250df208c408684c5045614440a38259012a1e6c32c841f08ae1d3c1da422f88ae1d442b841478a422202012c003045600944018cd6804b003c0b789131046114c3c880250206115c21181470171064e047893682df000c2f38979015b023c073407b811e0702018c08f125d003e31f8003001e00c449980e68063000c742822a801f023c001800f1d0a2412007c00f0f2208bc509400f800605bc54780e6800718fc0018a911272003c0188511075e02b403d802f032501ee49c82430df214444ba87f30fa601ec04a879a815b24bc49b879712ea3ae403d403190462a643c887f308ae1f4c373400f80062a4449c803f006214441d7800f015a064e7748e5b0c0e16c4290819314951be604a88b4890328844a340ad9522000c0188939015a090e04a8772815b025445a82430159064e4fa8ebb128d003e4978937001e02b62b285df032500c601f8939120a244c411890f08461a6c0188f4d20323cbc1418cd7079e1e02018c93915321fb43d287711226208c229803100a602b437c897b19ad00c66f78282800718fc54889390bce14441d780310006039c7bb802f1dd239942d8852113e2282447582c10801000e01889390bce08ac04a8e650f361dcc20f874f000500c62f38a81153e24e40188e6520320234023848107e61d9408e8542953f2a440734a81812a24e41158773203244cc32c474f95021d3a54cc91312ea208a548c63f151f023c2f34a8d884a40ea540c7331c311bc604486f089fb13f42554a7f8ae629ac68e43c7824a0f1c1a54a7d9dfa2fc253dc08f1795052e0ab814a816f02dc2324a75949e18fa538cb970d262e1a537c5f10ae6296e58f88171a5128561608a1494b3434c7298fb88133026483c4a5188ae1b9a527c5d90bd2015a526c6930d361ef251cc7d50fea45ea2e0c45d1f710fa62228f548133028c56583fd21ea191401d8469013211142e083e8946f2eb40818c98946317c42b989cd06f21692517c5ff1fd1117622285488307) (ReplayFast.packedGroup 6 0xf346e341a7875234a2084cf831b3216bc7328108810f0b5c19883a3010d06861fb8082833f412c36a83a9010906760ce894f051e256a0cec291051625420cbca7d01de3bf40ed8bac832302ec0ac81910b6a1b8447b419191ae240444581af115505660ac805d0d9a23f20acc9b9136a1b644db414f85a6038209ec529062e1152084c40100ce3742083cb05009e063449f40ed9a4e02545e640d388222ff2067caa1012a2baa064c9bd1e3d02ee43b886f0b6a21c2057c6790e4a1a046f840ad885e0f92053c095009101b602486850d8a03fc1608095046621e412b864680cb01243a981ea809b069c582404980ca01240178939009a000c6f580e6809b02b4024802f127201340738035044e0004774834502d2187428c404d805e24e485380490126089c056800700021e5c49480bb019e24bc282806d009a116c23085391d8e10bc23790f10fc623fa036c9290a0a001c08380a70ad61e5c08080470fd6068429080af1e8a1f543e687f5219e38e429c853d1a16144c7538881038e01b2056c02f127201944bc80e680cb0194024c02f127202dc024907701410126115802f1272064405b4033840e41d2017c5fd005b00b401780330aba0124056407ba2361472024d1250d1900ce0238007066610d411680331cc240340f58685131e3ddc191809f04c6024c0ae826f0ada3f4c7924033800e034a017c02d005e00cc003843500f6001c21c82a6806700bc023800100663ba472d80c901a21dba019c0e70872023c09e800108a2001c402881310161a6c28884c10faa1fd453a862a805f00b401780ed066600cc09e817f000e0ccc21c8267008e001c19987ad0d4a19ec2aa8917124a0cec48a403380664494023800700020ccc7748e6502f6396c2d88003022a18742908ecf06b21e1419580491fb2083c284834a81db001c1148e5b047208b4083402f800e10d419980030126023c67781c0805b0ccc0d6802d016e000c0008007008e024c0178115036a1e1413187ad1cb60cac09e817f04bd00be0d680030126089c0038333005e09ac01a80471e6602043d6821d003e06ac30d86211db23fac19581e51f520c34090402f800e0a9a016c02d0002001c0848e61201a3ba401784d709b601dc2d88333035a00040da814f0696067c0ce815102b20b0444d90f701da3f220acc5050ef105461a58197033e2554101414f865242e440f41098002118c0038333035a00040da826100ca04241998797020e24a41608429075e17cc4e14065800e023c31f402d80ca22d412381a50ad600b432c8995027e08943ba87330e9a1d140f789091cc2131421b879a805b0cb42598065116a091c22481ad06661314086879b07360544160802d121209a485a88790e8a42f416c81b50e66071430a906706410196224893d1582024c3b9814f02b2019417f90f10f362a74484823300a614142199057101209b40c08fc50eee1ccc3ef874504421024278846b0ef505660a781591cc208aa0acc1ad06661314086879b073608aa0a7c0930cb204fc3b989952262108209ec15502b21faa084c235047e041a07acfd1030a142c3b040df8bee09d475e808519da013c0c58980819b15ac31584a50fed029e2bf8a4e80cf10cc2f184068003011c01a80a7000204f47748fb91cb63b0485381c30392007c0338123019a05ea067c107046224ba057c14f02a61e5a02bc047000e0e9c776806a800300d41ec80a700063b0402b804707e60ffc0578359000102be00380a700ae3b040018093019e17bc363826507fe089c01a80471e661eb405780df01ea06ec17c8109038b071443f89e30922276a0e2c1c510fa122c4ef41c588fe11f444341bb800e250207ac65310ba0be206fc13b02f2247448d847f08fa20c48ec8922819f011c0038ee9054e29a415040018006024c2d780070a4211e40c68a6904ca1b1c2f780cf0342001c00083b701a701ec21a40018ad600041f589430bba179c2a180e702ae07c2000c00100561fac4d98538819f208c42f850513c102be07a841508ed015e0238057000e0b8c1798215006a141c0334057814e000c34182f705e60bbc17180a7044e00d40038f8f07be3a442a685210cd602bc20c8fc108e6033c36b805701a6339438b870b0bae064c0e283710386096406f8f5b037507160038ce5006a0f7c0538521044e3ddc0e2817906de41620e2c2f705e60bbc1c180df038a06ee09d84e883271a1c16b40d39f1e00d41ef82270d061534053852105c619ac0578419019e034c3958ece81a7089c17b8fc1083200d41ef868305de011c33c867b03060cc4226801f1f96070c82c837b1eee05e2067c00707c6296a057c2f705de0b8c003804708363b1c057844f01f2021c2e285cd00ae1b5c1e581d2814f033c05382e3000e0bbc1e58035152a0f8c069800707c61b4c29381d30bc9034e171800705de0f2c04980d300ad029e0c980930dae033c17b803514e6089c0038047014e1abc87180570a320bdc17982ef05c63cfc2a28f2b083617142bd8ec7010e02bc88081ba814f033c1718a73008e0bf4053905885fb033c17781930aaa024c36b80071d9e0bf42e2805685fb001c06782e305de0f1404982f7044e106c87884b1095e298c1a2826b083a05dc34e41938dae033c179803514e6001c0c986830a820bf40d58f5b103d0bf600390ae819f))) (q (q (ReplayFast.packedGroup 6 0x53e5d3804904fa398408681f10f12080c2b78e63215a01243c48203214e15bc0b581b9058a2e4410380391cc639840a7420797e62fdc5e78f3f0d260c8c2f68a2a829f01243c482c5029e01243c4850f115a230c10384d709b22f4c1ef88c5039e130a103c0490f12110445f80a3091a146c45d8ab90c19080e13e82be83e3398401d8e6d201605d45c881b9021a2e9c13e8b8117e2300c5e9810106460ebc13788ad0066223a0f2c27d035a000415f81e483df09045d3843d009107965fc81e503d7000460041e5974e0794736816912f22e442118b810a662fc20f2c001035a078e13e8cee8283050417c40ab8c4e02ac84f41db84263e9c09041bb8f0a0b3435e41af8dae06ec435843b10e206bc43a86ed0dea078a0d7c1bb10d610ec43881af10ee1b5c0ed88730df61c1443241db8e020b7c33b41af8dc21b6c37481ae8377076c0dd887683b71b5c0ed88750dde1bdc0f1c8731cbe21920edc6d70c6e21cc37e8865073e34a20ddc6dd0dc61bac0d7c87510e619a443241a19cbe199431b866d10ca184443a82df0dbe1b4443b405980b2067407f81051981067651b8d54832f0f3c2178ff682e32f1c5c28bc3023a36620a7c1011701031e2f890790be215cc5358e47018e12c425780cf1f122ac47fc40cf9c8e15cc1c985f1000229bc4e685a50d66133c7c040c780022dac0678e470b2215cc2f88e970d023cc425c844d07261a0c10b849f174e3ccc45989c50356157c27b85230e06031c1f985d10b4a0f5400f804300fa053c74b86c103a6023c5e1414f971a2f1c0c2819c819f2cbc7238573072617c4000852b116627142918ecb019e0204096814f0bd6273471386ad0b9e098402089d6829f17c453f83d51d6d033e4e283f3116613dc1c98e470a56127c2f885730086033c53f8b1f15562a8c36081d2819f010c00980190be215cc59785231d9613dc1c980010bd60f7c3458e270d5a19f422886cf00fa04c409c80cf16ce2da45b185850981033e5d380cf011e2f1c7ce8bc282132f747ce8bee819f2e9c3d387cf00ca2572066c46f0c0d024e179804f160901b60478ba6806f25e401b800b04c601da025c4a1084634540254065884a436202bc5f9055900be19180cc805b140c255400180ae033c0008059005a179a000c0cf00ae024c7c185e7005e000404a880c8003015c0498003021239b40b880011cb6097406788eb021a0ccc27d845100da0194280802e8003015c049800300763ee400083d90a82151c202911b0d1e3cac20d859b1cb5042602b80931fea000a076d11b137d015e01d8f83019e0ccc732807500ae396c57180ed1f7239741f98109203243544f881a1022a053c22085a509ee148c2b981af010602140218181032e076c0dd8d4f012a2fc20edcd39012a2f7a0ddc1bb174e00246ab41bb83f602545fc41979a4636dc6d981fb1b41054608082c1111a0cd445081e31145053e19985f10b2e17ec21d819f0836434c1e4812702520d2c0a8814f032d04260768fb91cb600ec03a80cf066604240dd8597083613440bd41bb807601d40768fb90212033c199844109ae05ea0d0c59d0b42136c22e841a821303b47dc8e6108be04242b985f103061692084c03b00ea03b47dc80d908be39844b080cf066606e472e8ae300ae39947c181a1003601442b081070f8a0bc417382df073a18b47d2866b0cf2106c2d286810bf610ec1a58109029e301404a81979aba13e4143414f8212085c4c4850b032d042610b8dbf131203bc0ed8db281db042407690191cb6166c20d859f087e11041e8803b00ea13342a380571cca3e0c06783330a4606840d7801900a202140838e8705be053a084c0cf066600ec07690190372396c2cf843f07e6166c20d844107a201d42d1813915c63e0c02b8e65042e3ccc58f88171d221fc42078f130ba22b6c384826d021206ec6d941d3885e13f20ddcce707623682084c10914fa0a2c1478a57148611f451f4109845204240dd833b052226da0ddc291131904261e6898b13360d043ec8cfa81db396c2cd841b007601d42cf8441099a168c5718f8300ae399410b80cf066603b45358b1f081e05ec68e810b152e1df44b240ed819e0ccc72d859b0836167c220803b00ea13340bd8e5b0b36106c01d80750b3e110426680cf0666049c29181af0109033e01d90e100763e0c49c8d991cca01d42958057042e06a40848dd30bf627ac22080ed0ae6391c79981bb018e074c36487031b161fc4067817b1c92007c03e819d1a5a061467440cf81da391c49c80570212374c2fd84411f0614ac4f5857303a61c0c6c58a6b1b32033c68e41d39d2e2c7c31386130b223ee40e0d01908d1031e2b980c683771cb42e940ed9272015c0848dd30bf6110427b89eb1f0614ac6cc81af010a06040768d2d1e3212845e989cb1b8d06be2fd89eb00ae00ec72d80751cca3e0c0b785bb0102453413d907500320bc417382df1cde0ea40d7817b12c20b4c33580e10e46117c2ce8182835f406409b84191ff617020b7d0af00fa0cbc582812303da007a02bc03b1d823b3c4ee840300ad042636b89391cb600ec03a8e651f06085c0d4810902de17c42cb85a10b3e035420d8fb91cba1344869843b1b92373427c852882df24e4732803b1f0606a410b86d70a5601d46cc83c902de11b452c81a70b5a058c1488679161e) (ReplayFast.packedGroup 6 0x2f4a024c00f16d62f7c21783cf0092128421182088097114c0b282688093055c5d3402197be003420884a1084615945a987db00420fcc5f884f913d2435c4d94021801a02dc208843f00961804602400d801e2dac0248275013201c4052856b053e0a64861826d0bb208f4063800d084e1764749863721a62a5459d84e509ba200400980210272127c0c980811c520df4090818114e21ecc5bb40c7809209d404c802900e2029414f82990bb246e41fa90c304da003611e8c05001a1ea43fc868b153502960248275180501260388ba7009217e4601809917e230145d3804920ae01c45ef86c3013217e406a8083009e004c014846f08f2477c54a91b914f23acc5338499021a239204cc2b50bf901c62fe82b515c611b40328bdf1806301436185db019a2fc2032c44115c609f408580e3056a09d475e8db5010a004c0a9402b8b8e0cc2014cba7005202941288099179500a603280e50056325c5d380490bfe448c071843f07e6031c5df856d00e22ee401480fb02aa169c2ba81ab02390556032807100562ee45d38049018e2efc2b680e50bfe10fc1f98c9701c603ec01491230fe20476040821d1a7503ee015800f16be1094021805313662eca014cba7009200ac03280e5018e2efc0388bb9001e2d7c21281571036255c01440e580ca00ac5d3800f14f62d7a032c09100ca03ec08e807101a62e9c02485ff001e160407281fd0d162d9c5fa83cf02a904765d380c7009103ee5d380490bfe01c47228523018e034c00785810d0638b434586ad08a2158c07d83cf023a2dac0388ba70092031c069815582ae1094031411d81a6003c5b78347084a065a07dcba7009224342bf800f16c6241c5e68b790472284a052c02b080101c60158401174e01240528e450bfe019e2d5858080570244015806580da2f2a015c091005617f408e806700ca06b42fd80c701a62e9c212815702a22f5c6e38bb1142615b40388b770e7e03ec8678bcc82a3038c35682550b520f048f791230aee086418d8f3a823b003c5b585fd00da2f2c03385231c89019e2fe800f174e031c08e8bcb1e1617f44f5811d17962e9c047811d1796003c0338b70823b01945e9800f16d600ac2fe85ff01c606b412a90fd04da1acc51787f1056a394c29e90b7023a10fc5d382351f8a1dd43bb876b0eb206dc0fc83d115c60f5487d90ef23ba2b6c0758b9102e607147e88b7c823b17f40638c0280cb17f405285ff20f2031c722809108da0194291811d010602040c08c0304da09145ef8bf1180a3f148fc8416823b004c13e810b174e2acc60181010c622e42080d0f11b1240dc3a383de80cb024406380a5056a034c26387430fa617fc83c8e2f08da0fcc13e810b174e0554122802b00ca040434585a50a7a054455b8e1517c6347408e8b9082a31d14399876d034a129a080c5750aee10642b184c70e7e109412290cf03fa2f8c5528a1307f62de45c88961015225f2052cbcb174e02660478091801e2daa01cc55503160e82007c1eb001e024405b8e5b0132034c052800b04a600e45d384a301ba300c4128bde814b003c5e54099812202dc72d8229001e02642ec85f90bea14ac5e18bc91b7e108c2b5869113ed026604880b71e66396c01d8075001e042c2bf843f088241e41f9809907a2029472c800b04a609d44078ebd13e22cfc30e803917e206041cb8043009e148c2af8ba7021a0eec36b816b02a22ecc0fd8bb8814b02642288091016e41e401d80750272003c5e38bc31792108c2b581968133003c5e58091016e41e4799803b07be3a442208e5b00ea003c2bf8e590016094c13a880f13e2182401c8bf10baa432c1cb8fe70e1a1c245d3810d02d6040446a869b0986384c16088988123003c085803b174e01240488099056a038c05285f904ea203c2208db502a7432c2d98e9107bd02965d380490132396401d80750afe0294220814f89ae13344fe841a814b2e9c02481ef01320ad452c803b00ea05d47308e5909f6402c0dc800f007204340488e5b0bb210ec15280d508da02941ef865f0a7a2edc5fb815b16f9029626d834b0f96301204ccba7009207bc1f9803b00ea05d48058091001e05c204bc4cb0cf2479a01cc9fb1b31003e000814f001e25e480c8bf1007230045d38b9117e22f4c288809680732e9c5c8804904fa034c5e883af03720c8c01c85f5087e0fcc08e848080732f445fd83c90d762ffc3498a2a801f053c5d38049021a054c0078bf103c6398c01c80d316fe2f442fa8101075e02642368bdd08de22f446f828f073a16dc434409984fa14aa01ccba70092003c0a7827d007214ac0b54039829e003c5f88457174e040402481e30ade398c086827d0072373c1d7852b1b9e2fc42368be108de233c45e81150f4220441b088e3113a0d044574039829e003c5f88457174e040428881e30072043413e80990ec611b4052846f0cf6316447140a5979a02945f14099829e2fc45d3804903c615bc09c84231e8a1f443db874907e6057c237809917bd078e0f1800f829e2e9c0f290a7177a2edc5dc8b750846115c7368169001e2e420a9c14f174e07940f890a7177a2edc5dc8b751782108c0a984570bd21a4451c851483e3053c5d3827d058a2e9c02481f10a46181422041f187922fc45d38049021a28b404c816b0202148c45f416b97062dfc5bb8a2916f1)) (q (ReplayFast.packedGroup 6 0x4ae6b28d3d0d72356a031c523000e00340828503025637946f48de7094210cc3618691084615944158063031e13ca095c50308da001c006846f23c22364099800b021903c6080801d002e001c00680f11ac60414282852318fe002c0e58e59021a1aec6e9803911de22c472d89f1054a130a080c12b1fea0402095c12b003a3fd40f886d3000e0034571846d0266059e571800d02b234e40b0c08918c1056636183f908de107c8f0413398fa02246b040ad808a02b2095cff5041d01fe022842f08de0f9446f86e111c9019602781890101007613e810b003a020400c80130882019449390bf0d7d019600b801d01020064032844121e2148a032c4190a6243ac09b401d802e07c40c4801d0256249c878844100fe13644e78167000e04342988e531cb21b4c006857d0c32188c571820508ea0194058407fa1e2005c55a807f139d04ae0958365124d04ae00e8189002e001c086812b124e43c409980130ed20f7a032c15900ca35842ed8d5e80cb0434032800c826743c400b813300421992099cff521e2005c0f8808302ea0a5414b8269063e0dd4871412b800e00740c480e321fa01f4493800701c604340f886d3002e00348788ff5088202740ba80210ed21994095816d077a2ad42be862708ea0fc409980650b1a07146a74065811204740328c630c863192099c007021a003413e805918fe04cc044858c826720c443d8883110a221c4458199071a03da095d0f1004219943b48039012e0b644d7831301c2046402c8d8f1c350386200823310310076220852309ae007400c903f0072001c07181890882148c26b801d003240fc2e3807d008643c421f83d300ea0f4440a84d507e62b8c86981f10da6005c006857d0c360be41de8163055a01640fc8c7f0046018439c87a5011235546f78d3e803b110429190f1087e0f4c00b801d0256423400f401d831207c400b80070882148c878817505ca020c23084b309ae10fc1e9807507a2205426a90d30da604d400e80e102660814189829503b60d42099c2e5000e043403a80e3001a0404052919f06160a5c08c834310310466215897700ba222a080cc7f01e305ac6b140e1a1a6001c00683bd02c602c200bc1f10bfe391471780e10312005c1038523145e0f4487740b1850a31fa00bc01701622b8c69c4017872617fc0f880e1002e391429180b1160609f4085800701e213dc717800d07c23f9c6c4874702020464099801301060a5c6b183f3014a196c6b08431008a324c6a7810307c902c6003800d011203845718fe71c8a005c291800701e204341c98ff501aa003408e8c7f18c201966388c7d08de019200bc2b501c207c471785ff0726038c003800d04fa042c57180010ac2005c1e880b103be258422f816102fa106c0758fa482c307c42ff80e1056a005c13e810b0726038c57185611c5e0f4405881df0002060472284f70e9608bc24f90470b4a08a43458007001a080c10789cb18c205846f2420f800e0034104c1eb18e1080e003800d1b8e272c6e041df800205fc7e6841908b902c615a80e1031217fc1c981f101c6007405480b10f8a1874234811507760be4331819f08b1005e0708ae31fce000413e810b056a00e434189d3002e00540548123025a0f7c4ec8fa1083616643a3859b04be2c8200bc0e103e22b8c7f389d30726038c2b0800104fa042c15a8e450bfe001c00681df1dd60f7c0bf8013002e3f3404187c5083212dc82385a5033e0a5c38880eb08b1077e4e98001001a1d1c075cb0301122b4a070ce2f1c8a17fc1c980e3000e09f440480810ac20064009801b2002077c01c8131026e042c325896101d6152c1e880e081d704dc259849f083204c409c84f7000e00342d385a50a7608a434591af169a07bc56940e192c20f7c7fd82e505a603ac07041df83be080c003800d01122c0a103c393000e05441ee91ef0d5a0f04614820484070204009900115a6077e040804f002607c472285ff0726038c003827d02160be40ef8e37020207f60a8852283e309cc0c5808482c305840f7c023168d07ae0448d4e83cb0994363890a80f301d44c1807880af09d402b41e383c602540458c3083c7347c0448c50836f04140818c92832f11ec43441939cb643d47dc843b1e3629640b9824882eb038c745857d0c3618a43fe417382e62304145887082e70a44147886482e300ac1be416f820a040c604416b800e02420afcd03076a20820abc885109e222443d888b10c60e5433786f51dfa0f9a0aacdbf011630ea0a9c08b054504760828c10821f08f457441099012415c0c0826d044503ee4de835481cb094c80740d389961692066c42f08de1e943da855114d9031e08687dd23a616cc17582dd021d02de23789a8814b34a40b14099812a0032048c089001901c604080831e5a09dc0b7406d8f5a2322006c09100da0032032c6c311c900360068bca809316441218f3080530e8c097818c804318448de400d80520034600400f8bf20192006c00d016e2b8c00680b701c609f4007802100922ab45b48aaf01a62bd45ee84270bf209d400c80130086013c5d380850302434422083f309ee148c11e8e17021233b42378adf0f4e015c7d9849f0e823aa45c7841b04423cb42bc857b16fe0c3482080e08093008400680b71562300c5598bdf0bf209d45d3804908020aa4126856b1362) (ReplayFast.packedGroup 6 0x6409c8e6d0042357c013cd39186a109c6ab817d02650086003800d0112007415a8019027239b463c801715c6006409c8e6d000e008401383cf001a108c09984311bde12841934027800e05840064021801a022463d4019803a09f4085806501c6001c0068021020a006458183ba8033005c00e86010042001c0068105020601f415a801918522bfc5838abd0d1608f40c74019800e0034082810300fa005413e810b00ca07c407182f90032009a03ec00b1925006607e8c93002600640b2906e804f005400c8007003a180413e810b00ca005c0f88039004e01f409181df026e0abc25a84b704d2387c5ea4027855a0aac10282688043038c032801d0c0209f408580271cb605d400a81f100420f04155807d01c2194c18d814081c3005400c801d0c02009c01083c1055601f408b800700ca038c13e810b1cb605d475480e901c1045e0cf83a50d0204da074c165003a0f0400a801915c6038c2b0860108da0ad436b8017022e187c1bb836b026e12d4813885501d222f4461847d117503a60ca830501d1038600a801d0c02009c01083c1055601f4003806501c6005c13e810b15c6158472d81751d52006423682b50dae045c098882d1072211c1d28195060e03a2010c01d0c021104003806501c6005c13e810b15c615840138e5b02ea3aa400a86d70072048c04282ab00420eb41dd8719181a0e3c30c861b0afa106c0938ee510862124070884a82470074300800700ca3aa40098019056a005c03e829b026e04c425b817f033e06ec0914175800e003415780eb0775048e58b8722804f08a400a804315c6038c00e8601087e0fcc13e810b056a019400b81f1000e048c042818102ea0ab40fc818705f2081418d8027039639b430481270e46106c0d5c67f033d04d601190b31e3a0182013c00d0802009c030873b0e8204d46308c7903f630d20c3c00705ca2d84126821882eb0f041dd8b2116aa2d445818b4d104a2ca2010c065003a1804095808515c611b413e810b056a1b5c00b80e3112a20cc0928127111e106c01083bb0c32186c2be4021804209f4156889111a6225c23e8893093a036405a82db111904ae00383c31d520ab2091c01500322b8c0718561003a1804236827d02160ad436b8065002e07c408b800700fa0a5414b812302ea04dc25a84b7033e04ac086811301a2002c0b282e514c609a2095c007001a06ac0c383030255061e463885309da22f2095c27d0256218442d885910a219d41c6863282570654074c38b000e003413e83b90f3a1d7c0c380e90256237c46e85b511c906ae42680bb10ca0654095417586ce00e2091c6d702620e941b4872318520be418e882d10722114421884b10920e2c070c66f0c65005600e8601088213dc13e810b056a005c08b8007001a020c13680150072038472c867b02460a5c5b08175052a04340ef89d902fe20dc4228849105e20e41c3828d06761e2c3384175845201040548d730c1e468c0d181c31dd6124c7c884510272106c2b18174833330dc61983ed185905d60ba813518ba31e463d89ef186905d67b08744826b008c04490b31abd048e72c808301020074300844104fa042c15a8065002e07c4003800d04160b945b084eb022605d414d841b024e12244e08ad281c30054071801d0c0209f408582b500ca005c003812304d203846b981ab0c36184c3108ed90776067c15788d30e45038608681df01c1048e0408e6d0076049c0918ffc81c309a44ec817f01c220c200ac08301022b8c00e8601088213dc21f83f308da0ad436b8065002e07c4003800d0666072c00a8165024e04340ef841b004205d424e8e370ed204d414a81bd11a607142c68089033206cc11b8c62836711bc05688db036622720cccc0b188200946224135878213dc003800d055e08a41b9831f0cb603de0568029996231845098de4802b00741e081cb01c61804220827d021601940f88007001a076c15780150e220dd4014810d063e03ac17c4029803a18041e081db055e00541ba808306d2110438881f11c4e0a040e5833315c6038c2b086d7022e001c006827d016a35cc3f88401026600a407b81351432261c5118a01143e0e443308308826b0c0454481b1136903de09a85b501ee0c0451d8a8b058e297a07bca0f144a286c07b8a04826b04d450589ff143a285c07bc387033203da09ac30114aa28cc1638a86805324b401485b512960c044954029922225240d88930802b00741e080810c0209f40858065002e07c40718c2905f200a420d80150a2e42346b9402980ca12dc014819f06fe0c443914015800e005c571801d0c02077c08681db05020f0415781cb0666038c2b082b504fa106c3b4849d07be005409a83630f3220bc41a88411086078410041df836e00320edc01d0782072c041808115c61804220846d056a019400b81f1000e3aa414a81bd06f600a420d8175211a38dc6b990ff001a1a8438886a90afa189c23481c50b1a04143cc883d107611f442341bd8102019400b81f101c6001c18681750432106c02081bd025a007a0c7c4f9094207ba0bec565136504062828008803b0074078c5f9001e249a00ec01d1c1a0404291801d03e21b4c00b8007001a353c7058e091c06142c3618691150a022435d8063839631c200ec01d03e22b8c23680f102021b4c00b8007001a018c09581591a71)))) (q (q (ReplayFast.packedGroup 6 0x318c61b83f90b7d002e0058015003a01ca005c01500e600040058019000a001c00682b520ee373c3c980771a0e33246b28e1d027e0ecc07a4077803201cc00a800b1cb2000403b90771b9e001c086800d0f260ad40028079199634246b385011b2d01e60dc8dcf01aa140c36188f11172025c4b1890307660d0446388ab073a393a039c01918f6001400a80e30bfe391403c8055056a13dc03b8007001a01ec039809b184101ce00a8e45000a038c2ff8c6100ab014c4049057065e01cc07c8054813737bc3d587df08de12a48d48293187501e603c85e1002901e603b8c61002a391427b8005000e003403c8c1f0952272c0c28c3280f3001c00a8e4509ee00340618009030a30d203bcc71000201e463880151cb2002c00c80051c1e026c0408013008601dc1298dcf1bc2363467e8735197d026e0c08c7100f200540058019000e003472c8443000a37846c68cfd197e0f3c02281a5013e480c3978dcf0eae41dc7e88f5f1a9901ce7bf809d01a6201a02bc00500ad0066039801520f2005403980a101360064003800d18fe0ad403d856501be02f406140df802a001400c80730142026c63f82b5000e003406f8c19183e335c0808c1c81bf006400a8073014201ec2b2809b18fe0ad4003800d0952038406f407b987231d4282807a81c331c402283f905862b7c2118c3281bf006463040c3800a308205ec185186630b43ad8c308143038c00282750a69026e36b807300320054003800d088211b427b807b0bb61b0c104860708de318203dc005000e00346128c3918ca24d463a4073802a17e403c860101aa0064003846d00e501e6571801480e731f463f816718e1006600c8698809701cc389804a80e723cc443858711f1012e43c88a10b0e229200cc0150032012a031c00b000a039403b405781060ab4042804f0f91012e2208e590afe007415a80f1029e39b200cc015000a006466b801d20ee180472c800b000e00346748c851a0a0ecc16080ff1cb613ec08682a51135006600e9077046e069400c818100f204e42fc86010016012c191906d0eee1d64254811e8097374c6e88cad09de34b200ec005017900560028015003a176404d80e7116e018c03980c306be24e44c2824701c2415c03d85f7101e3af452681810086012c3b280310646015c39340738bb20014342824b006224e41af84a280c722dc002827d20ee398449c8063076e1a14108898f0ad6163c039810901b901ce0028685064617dc407842d03021a4c02bc3b300ad018e83b89391cc222dc2ec8005000e018c66b86c501c2415c32b807301422eec0ad4063916e037c03140e18532396a031c5e720ee24e403d80631289037e83b8939116e091c2ec8005000e17dc4078ebd2136060400980431e12012c3498bbb0b16104c3f640c3800a128a018c14d0061028600286970bee199a04dce5901cd00c611d802e803b00541a780050136396400e827d0216001401881d10d6e208c453880f1d7a3ccc0d28021009e0be4891833d0452094c2b189390646424c8864031800a030c0188e5b04a624e442b8073014103760ae80730aa5030e00e827d0216001400385b881430a0c32b80c30aa5026e72c803b011901ee03d8031048e001c00681a5064641b43ba874d16ae0284039809b0f3d02862e4809b9cc2000a03dc0050959018e09f905704da20240c08247000e00340ee850108ca23ac73087be80af0d743c78e2b0ee241b48e681a50d09012e3988829129a14342168667027e0f3c0d2814520da1e543bb8e610eb239543de402185c63f2200ac00101cd0016003800d002a012c00a805712720084003800d0002396c1278ff5203239b44f886bb0a4a0a240318a4d0bce23ac07f800511de0f1c40740639052229c3e1881d0d2a285202bc05700c63af40b48253212d015e00a805720ee000a02bc021002a015c301807b014217bc293809b1289015e00a805700421382050cef9116d01ee010801501421cc202bc0150005008613e8015021601ec00185f704ea36d402b8521000e3af484d880f1e660a747f3818b00423aa418d8405071217ba03dcff500c700540738007012200542f3405785c60bbc0c48ace80971ec42f340219e5a2b3a002c015000203747368e592032072c01881390009007603d80730fde232a002c9f1127223ac45b87bf128a10044ce80050b110066040808500260a6403b401789761a443289052802b019400b80e3000e09f400e82b5002a042c00c8b4b07760084639800b039639640868cbf0f5e371c01c8d8d058227c4736889b1132182419d88a88043006400b801502d6354200cc019002a007415a8007001a353c701856b1362371c0448062803300545718dde802b007430082b5000e0034220801504ea02140c0804b0032012c00a8065003a180421f844104ea04ac13e810b1b6a037c07183bb055607c402b8355004207e404281811d7a010c27b83f3056a001c006810501c201f603e825a81c3366c0048c9c80fb459439c404b802a019400e860104ea04ac13e810b1b6a037c07183bb055607c402b835500422b8c658801715c6379c00e82b515c6180422084f7002a09d413e810b1b6a037c69c8401000e00340448c611bca072c1928dc080433af400b800b009500666ab84f70011005600e8601087e0fcc57182b5002e001c00680150086) (q (ReplayFast.packedGroup 6 0x12dc0318467057a02a431682f900c200f403d82650d8e007403c8023123e0794345805b000d01ee00189cd097e17aa030c003042e39ac1aa88d08047000c7658f3314d60f4c15e82f907e6114427b800d00f201ec1e18e6b01ae00f4043868b0e06173c4eb8043000f000c00681e312ba108c25e87d10e7a1edc24d8007119a008c044801500c1001e0458095000d021e001857f04ca0d241c28d9900ff022c04a8c2a80f7000c2bf80db059606ec133815f1b1d01e6001857f01fa036c18682cb0376099c0af805d092a25c2031c00300920194799844514d6043459f8549204e11a474b855f0c2e192431d870d0ba23f6418f81f9042e018c021905f04521e64086800d003a01cc03b816f023a30c203bc841108a160c42440738006054c09a406380060204096812f038e0e0409089d902be247c6e7405380a610ec1ed83d70026020c2e280630835014e00190e5001a014c4e7907d1dd60f7c2368013042e1eb46948523018e033c13286c7091201cc30985790cca132c87881c50232320c63b40739d2e477431b806f838a0012033c5791add015e310857b1d2d014e02986190c4a18842bd89bb083604544f3868103e60d342af405380ce439429180030ab2434c02b85b3056e0ae416e82e7079634a4174821b158a014a02bc00305ca334c02b405f8006017a034c00d169a00145a8875b1651019e72380638992148a02fc2dd0436459a02bc65502c62d6202ac003001a348c0448c5480a7000c532826506fe26ba015cb4300061d9c6df401d8006357c63d808f1b75006625580190dde1b8c37e8a608033006437586f71525006652e86dd14bd005600185928023220444584e710fd003e485891900be20c2005c003044e00d402391ad21ca1f7417282f500d238fc0df80c50c99001e2378c2c800b000c2f78d4f169236cc3fd80988007004400c8003002a391427b800b000a001c006800f19ae00742b884570e9a1f44546401d801e353a008c019000e0034008801d01fe353a00ec0110006038c00a8393003a014c2b08007003202d408682b501aa002c00281430bfe00ac0078843108a212c2da8d52805700ac0088003002a391400e85ff000e014c033846d01c60e4c2b08019016a043415a80d5001601bc002800d09ae13640bb8073066609547f490fd1ca602941b7829b0322382a015c0110006007415a800b000e00340448d548023000c00a8e45003a17fc003805308da0e4c00c80b5021a0ad406a800b00de001400681030056135c26c81771fd2394c46b88d5002202c2015c019000e00340818003002a0074722805308da038c1c98561016a043415a80d5001600140a18e2f07e613dc2ff800f1086211442585b51a7a01fc6b4401d801e355a00cc00f003200ac00180151c8a001c005800519ae12940a58053084a015425d85230bfe0e4c02b801d1a7a34341fd815100ed015e0058425002a0e4c003800d056637bc2b1856d0f4e16a468c8741098e34c202ac0150726001c006800b004634d46a9819b1a2100ae0058007001a07ac015800f00f2015400c8003002a038c2ff800700c609b410c805680f3006400a80030bfe39141c9800703fa005413e800f02162c0c2de8c92805700640078015000617fc7228393000a001c16f802b00f2015412a90fb077a0c340a8837b06fa13642914079800a0084042826d00c7002c003800d004600140078cd70fae102c0a482390646014c0a38d3880ab014c0028cd7000600541c98007001a34ac6988d27056a12a455f40538006038c00a85ff1c8a0e4c0028054803b00541c9856d1a79006600180e3002a17fc7228393000a015400a800304a209f4007810b0bfe39140058007001a019c716856300321ca46478c91041a322a00cc00519ae002c003800d15f62bfc57884250171004636d86cc8007311c00a8393000609f4085800b00de0014008805300320074753821f083603b42bb8063010e1ac403c817704aa1acc26e852708960f041ea837d003e3a2417087f080f3004400a8393000609f4085801d043e03b420d84e30a5e411200ec01100a6311c00283f11d36018c20d801d07a60232031c0150726001404e85cb06b50076008805307e2001c00c810d223600541c980030bde09f40858419096212bc7fc80bf0a4e1bfc32f4019802a0e4c00180112236014c623827d0216001440a846312c200fc2a08f2b1f363e54055847105c20bb41388d168023311c00a839301ba001c20280150726000c75980190bde001c00688eb0a86027c1e78045002100660028764802b00540058007001a1bc4003800d003201e4005801d084e018a00cc019002a003c141401980a601e425480150016007403780052136000c82b8809065e09b40c080f3003204e47b6813a80f3001c006800b000a2aea00cc56b003100560078d4f003a00542b28005001e335c571800b084e001c00680b91a7101de0028cd7000e003405c8d2680e71eb40098273000e0f641ef843b00ae448c0e48e70802b003c57180151a7a354c0028cd7001600742138007001a018e2b580b8802b2b8c00a401d8016001c00680891abd0066003800d0016008c11e90b50e8a1cfc3998e2b1dad00562fc80a0801f05ac005c019002a002c75e8013001e018a00cc00b04ea02140c08ebd00860e4c84d8019000a001c0068c731846) (ReplayFast.packedGroup 6 0x3bac2338b3b0d6a012400b8507078600640154017809222cc77584670d6a2cec006801700ba000c23681e30006041401c8019007a0e741e58313092e12144d540498236069c042403d8006006409e839d214900e60018154802f000c00681e300060034024895d11de414c00b808922ed008e001800715c611b44598ea300124394006810d007a008c287866d05be34a413280118d8e0042011c00321ca0034003800911662b8c01e810d001e11b47518f33087a16bc0118b3f0c3a157c104804911d223b447380390c5e05e40bf80b100ca0ccc32e804b035a099436380208097000c296853f0fca1f9c3f487370c9e0ac40d780fb113d012600184f912b900e63cc883e8047000c011800c801f000c0038ae308da22cc751800921ca003440a810d001e00e44e784e50c6e0994363802880734394006800700122b8c40a803d087a0fcc7518451009200e461a40498006078c04580891b7e346c28183ee807b000c03b4039801243940068095005f000c62a4029800601dc010c0031102221c43f848303c5003e0018815000e22cc75184410012003c25990f102da00e42e185c50792099c0af80830026006c1ef8a9503ae136c0da87a91359003e00190e5102a04340038ae308da3a8c2208009001a003c1ef80130102008433680238cbe078a007c0a309a2003a004c007007611047dc8e6d01460024268900b001f183476a82f705e20632004c0031cda001c7518e5b215a04e47dc84511596397422090d3066e176411483f3000243940068ccd0032008c004800f00b204144bc901919ae359c0178dd2804738446f18e071aaa108c1e7842f1edd003e0018dbf001a002427c83ef012a34fa004c0031b7e02546ae40078006001c7368fb909ae397421d8f331596396c01d800121ca148c007826300be19ec00480d92032019c011801b1b2a1a8c4de82d50b6e1c8c72680c08047000c80c8fb901020cbc01082f719ca254c67f80c08013000c87280070002397472d8acb1f7239b4799800f09ae098c0028523087600ec006810d167e157c01481f9036e008c26b845109ee05cc38688110baa07646ca826d034602040c08009007a02546ab403d89ee00946f38d3913de3702004ccc3001232c2014d0e5001a2b2c72e8e6d1f72135c01483f3007a0254649403d999e011403e40298006008e65380231b6d003e00184d7087600344bc90a706e20de41b9810d042e003c014803d02e606dc002403d80060a8c4368c4910e100a6001800d1dfa03bc6d98ca7004700946d0400f8006003c77e82a311ea0d5c454400f800626dc43a899b05220a8a003c003001e2054291803f07b610ec1fe83f31dd61144003813909ee43940068023139a391c2b985eb0452127c3458029007a314404a8c30807b000c006803d00921f44260895c8093000c08287b7012a233424d403d986630b426080cd0f9900a6001800d03de2572011c003001e205429186d7007e0f6c799843b07fa3bac00380d901a204e427b85af21ca003401487190e1a1c7401e8165077e0dc4033821b03aa3a5c00280eb004628340828b00807b000c1ce8eeb007e0f6c1fe8451102a439400680c9078a32ac133815f05ba283420d801d093e363c0f1895d00ba04140cc81ef12de160c4b840298006003c40a8523007e0f6c7998eeb07fa10ec00380d921ca012c029865313321c443848953141a0b7c20d8e97009204a400e803d0576099401489f280a74394007803f07b610ec799804b07fa3bac233845f102a001c02986790d7a059403381832082158c034405380064394007803f07b610ec799804b102a148c0038eeb01b2034461487231c9a1b2c8208a0d00ce106c0b28065024e099c17c808120be43a2025c10b00be00a6001800d04ca1b1c10b8efd03ce0a444b4400f8006001c872800d021a003c26b84cd0a3e273c83e8e4704ca1b1c2368217000a02c420081c5036e18f40d088790362220a007c003000e05fc51883330a4617d436b90e5021a04e4006800f03f2085c61389bd05aa06b478a89cf07e60ff44cc8f3306aa00140258229003a00a40228073182a009463c404b800a06dc025801c801f000c003817f02f228c429185f521ca04342d7800d001e1c7431e87110e12014c092836703aa1b1c00281b702ad014e001817f0e3a18f429187110cb6439427b800d06fa08a41328f1507e60ff400281b701ed003e00190e5021a001c0bc85230bea05fc518800f0c3a1b5c2d7800d00a63ccc00281b70046017c586801b00e20b241cc40238006099436380230801014e001804104ca1b1c0028401036e008e43188871106221477e81ff00c1003e00189cf20fa11b413286c700dd001e00190e5001a014c28f8007139e3bac086821700f6008a003d0e5001a001c007803f057a03ac506400f8006014c872810d000e15cc28f85f50dae16bc006800f07fa1dfc799805b1332086c18982fb0f32018a03bc0790545018e03b806280f3078c045816e80ef00140db855705222112031c0030546211c420884500c318bc3d1405b8a3e04342fa800d0f32016c38c84d300a9016e00281b700ee0072011c00304ca1b1c3cc8488801f000c872810d0a3e003478a82650d8e085c3cc800e800f000c20d8445093e014c2fa8ecb14d6114428f84f721ca003421f8f3320f20fcc1e9804900ca))) (q (q (ReplayFast.packedGroup 6 0x6e0018d9e8033000c6d2401780063682007c0031b72368c0128ca88013002c0068019186a000c002800f0882001c004854d003e0f441fe83f30016003472d8e6d214e11b400b801b0cbe196c33582e105be041c86a9019036e34e46ab84f90159006e001800b1e4e04347379019020d005e001800b066e17d428790ad0cbe04347308ccd005a358a007c01f0876003c004800b001a006400f83fd000e152c2368c35214e15341e8801d0036000c6918d391ac2005c237802104de27e41458033148500864d189a908fe11f443889931369007600182291cb6043c61b400f8016003400c8c35003e0ff40038f331d2211b421d84f70012152c2a683d107e6002c00690a7001e398480c85230cf6335c00986c11a72011425481d28027175458f827908323e54009400f8006001c0048e5b039e002c78d90a71cda007c1fe8f331d2211b421d854b0a9a0f441ea810d001e015c2ea8b1f04f200543c384d9152a42b4052819d03250056291867302f6274c009c01318521c8c6c98ec68027000c65583c505ba3b1a007cf330016003432a80490e1a1c243c486cb063e05ec03282f915fa2bbc0128ad68013000c003801f07a20ff4005800d002a085c00e80011cb639b40e6895908da0014004843b001e0afc01b82630a4604340b4837106e60de425c80671852153c30b86390e460c7c36585cd1a2e013c041400f8006007c00383d10016003400a821707fa0074000846d000a002421d89590ab6067c007810d1ac206dc05d400f800200da004c9a50c72264c00780130012268200fc00b001a006400f803b1869007e581843d003a0904011841b0e9210fc003801f087a0f64322854b003a429c12085450bb215f4311846920320082011c43f000e007c21e83d90c8a152c00e90a70482151405185d91f22008666b8d571abe00c4696401f87b2002c0068019186a10f40038645087e165420d84c9088a00044ac84b9000e19142ca841b088a070200ec00b001a006461a400b808e100c01a800b00d5006604580188037000c0f48f1b1cf639ac0e240198006348a008c0031b6d002623f89a6800f001c57189cf08a20024872800d000a004400c80011cda04e426b80951a72357c1f68d5680330044872801b001900460018ae31b42001400389cf08a23c541f9800909ee439400683ef020a348a003c00315c6002427b90e5001a001c008843f07e600146d08d230112041462a90cd07dd004600390e5001210ec72e8054800f43940068ae3199e439400680070022006c0068001012a005e6b085df1abd0046001800921ca003410b8efd002210ec571800508da02da008ce5d00350026872800d0012004404a8b028023000c58c4009887a001c22083fd21ca002400085fb01aa005c2fd800d0032004200dc08b164d0066006846d000a022c63e815918c1005e0018007087a0ff422080090bf60354872800d1b7e36f40028da108da0562007c00f10d5004e2478485133d003e0cb88668013000c21e90e50012001c220860507fa005c009803b007e0f4c3d68081160a1b1c132811105c2006438d870f001e18f4013400f80061c3c383871b04ca1b1c10b800d0aaa0b444f98121011611b4819800e80330c3c00240178006001c00d843d21ca002410b84410c0a0ff400683df1d32005c1318e5b02be0074028801905be155413d8023003e078c0148717233e0f0c27a8021090a3e2a014c003001a078c01481b5090e0364010848900ba274419c896680530c7c78b833e8047000c0af8263001a18f438d870f13e6048403f401f8006057c1318217001a36640d4808b04fe25cc18a896a803b000c1318e5b02be001c00d843d07fa0f7c74c90e5042e2c14170801992a6008a00bc003000e006c21e83fd07be3a648728009042e005c0408083160a07b4170801f12a61f0403a802a802f000c003801b087a0ff474c800908821814872800d00a2006416f83bf04f6021400e8017007200f43638265004e121c014403d800639b40b481068073000c31e863b004e099415f89d4803b014400390e5087a002400d83fd1d32006402183f3102a25e400e4027a1fe05c200ec00304ca1b1c1658217001a078c4ae801d004e022404a851113ca30f200cc0030036085c22086050146254c17c8019002e25e4015c6c704ca008e001800d022600840f1805d12e6125c4b64019873a00e200bc003150619044ea40098006001c2208605014601044e780170012006c00c895300460b3c015806d00a23bfc17c836d06ea00e68a4872507560212015c0cb088e265c0594023800607646ca804c8033000c17082c91b2a2c12004c003002e273c020843d000e11041fe81f50146002400d801900ea099c3aa8eff1609006600c87ad1242365200dc0030125006617c80510b7607dc3e08f728013000c00b89cf0082001c21e84410c0a0ff40fa80a305c22c1400d8d951dfe1a8c004864904ce39b486087250356106c8be83e8802f000c4e78007088218148728c27137a26640f4835504360c4c00b801920be099c05780031cda273c00384410c0a1e840cf87248033000c0f480071609005e0018999137a110430282e106260c640018107132e44ac59f8115081a1b5432087248023022c63f400f80060754008400980820c2a003c0030012001c872800d1d4622cc571800f0046) (ReplayFast.packedGroup 3 0x56004800b001a00a4571803121aa003a009c0290882148c00380030e920f4485380010cf615142a68ae31e663a442368e6d1d2e015c2ea801304f20052008c02900061d2472d8e6d006210ec2fa833714b2009c012802c80072b8c018800900160034001800f800a005c4e38022800700a45718e6d0272396c114803b000200c4004800b001a001c29e900b203205a40018005001e006400886e50041006600d801909fe128434d8565005500a60188029005d00c6004800b013100ae2118a528053002400580908007000c6cc4027800636fa012c0032159008e0018ce68043000c653401f800618fa00ec00304c5)) (q (ReplayFast.packedGroup 1 0x34001801d02d2003a001c0090016003457180070052000c236803b000200c408590a7002a1d2433d83d10022110400985230caa1b247df89d3001d) (ReplayFast.packedGroup 0 0x85e70002029c00f8001800a2b8c014800b1cb639b400080310012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25298 : (runProg 6 (evenMask 217) (s25298,get4 s25298 0) p25298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h47 h52 h71 h80 h85 h98 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have good : Claims4 f s25298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1011 u52 52),Z5594,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1851,(R (R Z6878 u52 52) u116 116),Z1851,Z1851⟩,⟨Z2905,Z7816,Z2905,Z2905⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4959,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1206,Z5850,Z1206,Z1206⟩,⟨Z2228,Z7180,Z2228,Z2228⟩,(R u121 Z3143 121)⟩,⟨⟨Z578,Z5055,Z578,Z578⟩,⟨(R u27 Z1398 27),(R (R (R Z6334 u52 52) u80 80) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2440 47),(R (R Z7392 u52 52) u116 116),(R u47 Z2440 47),(R u47 Z2440 47)⟩,Z3291⟩,⟨⟨Z724,Z5339,Z724,Z724⟩,⟨Z1550,(R (R Z6760 u52 52) u116 116),Z1550,Z1550⟩,⟨Z2754,(R (R Z7542 u52 52) u116 116),Z2754,Z2754⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5648,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1909 37),(R (R Z6928 u52 52) u116 116),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),Z4985,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,Z5986,Z1238,Z1238⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7212,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3188⟩,⟨⟨(R Z643 u5 5),Z5098,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1447,(R (R Z6520 u52 52) u116 116),Z1447,Z1447⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z7428 u80 80),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3311⟩,⟨⟨Z800,Z5383,Z800,Z800⟩,⟨(R u91 Z1590 91),(R Z6785 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2794,(R (R Z7656 u52 52) u116 116),Z2794,Z2794⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4915,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1109,Z5727,Z1109,Z1109⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6950,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2978 121)⟩,⟨⟨Z486,Z5008,Z486,Z486⟩,⟨Z1324,Z6056,Z1324,Z1324⟩,⟨Z2352,(R Z7277 u108 108),Z2352,Z2352⟩,Z3211⟩,⟨⟨Z675,Z5165,Z675,Z675⟩,⟨Z1507,Z6620,Z1507,Z1507⟩,⟨(R u98 Z2573 98),(R (R Z7461 u80 80) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3373⟩,⟨⟨Z914,Z5431,Z914,Z914⟩,⟨Z1647,Z6805,Z1647,Z1647⟩,⟨Z2833,(R (R Z7701 u52 52) u116 116),Z2833,Z2833⟩,Z3691⟩⟩,⟨⟨⟨Z165,Z4936,Z165,Z165⟩,⟨(R Z1142 u85 85),Z5752,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2160 98),(R (R Z7005 u52 52) u116 116),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3076 u52 52)⟩,⟨⟨Z509,Z5033,Z509,Z509⟩,⟨(R u91 Z1380 91),Z6262,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),Z7334,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3269⟩,⟨⟨Z691,Z5296,Z691,Z691⟩,⟨Z1528,Z6719,Z1528,Z1528⟩,⟨(R Z2645 u116 116),(R (R (R Z7484 u52 52) u80 80) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3469⟩,⟨⟨(R u27 Z945 27),Z5481,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z6853,Z1765,Z1765⟩,⟨Z2867,(R Z7779 u108 108),Z2867,Z2867⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,Z5601,Z1021,Z1021⟩,⟨(R u37 Z1875 37),(R Z6902 u80 80),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2910 u116 116),(R (R (R Z7827 u52 52) u108 108) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u8 Z364 8),Z4964,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u8 Z1213 8),Z5857,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2232,(R Z7191 u80 80),Z2232,Z2232⟩,Z3155⟩,⟨⟨Z605,Z5072,Z605,Z605⟩,⟨(R u27 Z1403 27),Z6370,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2444 47),Z7396,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3296⟩,⟨⟨(R u71 Z761 71),Z5350,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1558 27),Z6770,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2774,(R Z7546 u108 108),Z2774,Z2774⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4659,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5656,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R Z6934 u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z437 65),Z4989,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1250 u72 72),Z6000,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7235,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3197⟩,⟨⟨Z654,Z5116,Z654,Z654⟩,⟨(R Z1494 u85 85),(R (R Z6588 u52 52) u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7437 u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3315⟩,⟨⟨(R u65 Z866 65),Z5393,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z6790 u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2803 u102 102),Z7661,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4919,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5731,Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z6956,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z492,Z5013,Z492,Z492⟩,⟨Z1344,Z6072,Z1344,Z1344⟩,⟨Z2356,Z7290,Z2356,Z2356⟩,Z3239⟩,⟨⟨Z679,Z5182,Z679,Z679⟩,⟨Z1512,(R (R (R Z6640 u52 52) u108 108) u116 116),Z1512,Z1512⟩,⟨Z2585,(R Z7466 u80 80),Z2585,Z2585⟩,Z3410⟩,⟨⟨Z922,Z5442,Z922,Z922⟩,⟨(R Z1656 u80 80),Z6823,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2841,(R Z7716 u108 108),Z2841,Z2841⟩,Z3727⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4944,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1146 u85 85),Z5771,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2166 u108 108),Z7010,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u27 Z531 27),Z5037,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R Z6304 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2389 47),(R (R Z7349 u52 52) u116 116),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3273⟩,⟨⟨Z705,Z5316,Z705,Z705⟩,⟨Z1535,Z6725,Z1535,Z1535⟩,⟨(R u37 Z2708 37),(R Z7488 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3489⟩,⟨⟨(R u91 Z970 91),Z5492,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6859 u52 52) u116 116),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2874,(R (R Z7792 u52 52) u116 116),Z2874,Z2874⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,Z5627,Z1032,Z1032⟩,⟨(R u37 Z1882 37),(R Z6910 u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2931 121),(R Z7831 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z368 8),Z4968,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1221 8),Z5871,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2239,(R Z7196 u80 80),Z2239,Z2239⟩,Z3172⟩,⟨⟨(R Z615 u108 108),Z5087,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1424 91),Z6460,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2448,(R (R Z7404 u80 80) u108 108),Z2448,Z2448⟩,Z3302⟩,⟨⟨(R u8 Z782 8),Z5364,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1566 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2778,(R (R Z7561 u52 52) u116 116),Z2778,Z2778⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4906,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1099 21),Z5696,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1970 37),(R (R Z6939 u80 80) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z450 65),Z4995,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6014 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z7261 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3201⟩,⟨⟨(R Z665 u69 69),Z5126,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1499 u85 85),Z6607,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2519 121),(R Z7442 u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3325⟩,⟨⟨Z898,Z5401,Z898,Z898⟩,⟨Z1621,Z6795,Z1621,Z1621⟩,⟨Z2807,(R Z7667 u108 108),Z2807,Z2807⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1134,Z5737,Z1134,Z1134⟩,⟨Z2117,(R Z6975 u108 108),Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z498,Z5022,Z498,Z498⟩,⟨Z1354,(R (R Z6087 u52 52) u116 116),Z1354,Z1354⟩,⟨Z2362,(R Z7299 u80 80),Z2362,Z2362⟩,(R Z3260 u111 111)⟩,⟨⟨Z683,Z5204,Z683,Z683⟩,⟨Z1516,(R (R Z6692 u52 52) u116 116),Z1516,Z1516⟩,⟨Z2594,(R (R Z7471 u80 80) u108 108),Z2594,Z2594⟩,Z3420⟩,⟨⟨Z929,Z5456,Z929,Z929⟩,⟨(R u98 Z1752 98),Z6833,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2855 u103 103),(R (R Z7728 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3745⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4948,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u71 Z1180 71),Z5819,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2211,(R (R (R Z7018 u52 52) u108 108) u116 116),Z2211,Z2211⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z5041,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z6316 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2404 47),Z7371,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3277⟩,⟨⟨Z715,Z5323,Z715,Z715⟩,⟨Z1540,Z6730,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7509,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3517⟩,⟨⟨(R u91 Z979 91),Z5506,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z6865 u52 52) u108 108) u116 116),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2888,(R Z7802 u108 108),Z2888,Z2888⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),Z5639,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1901 101),Z6923,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2935 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z372 8),Z4979,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1231,Z5966,Z1231,Z1231⟩,⟨Z2243,(R Z7201 u80 80),Z2243,Z2243⟩,Z3177⟩,⟨⟨Z631,Z5092,Z631,Z631⟩,⟨(R u91 Z1428 91),(R (R Z6480 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2453,(R Z7409 u80 80),Z2453,Z2453⟩,Z3306⟩,⟨⟨(R u8 Z791 8),Z5370,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1580 91),(R Z6779 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2784,(R (R Z7639 u52 52) u116 116),Z2784,Z2784⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4910,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1103 21),Z5705,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2032,(R Z6944 u80 80),Z2032,Z2032⟩,(R u121 Z2974 121)⟩,⟨⟨Z481,Z5001,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6028,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2325 u111 111),Z7269,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3207⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨Z1503,(R (R Z6616 u52 52) u116 116),Z1503,Z1503⟩,⟨(R u121 Z2532 121),(R (R (R Z7457 u52 52) u80 80) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩,⟨⟨Z908,Z5414,Z908,Z908⟩,⟨Z1631,Z6800,Z1631,Z1631⟩,⟨Z2817,Z7675,Z2817,Z2817⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨Z1138,Z5748,Z1138,Z1138⟩,⟨Z2133,(R Z6985 u108 108),Z2133,Z2133⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z504,Z5029,Z504,Z504⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨Z2371,(R Z7304 u80 80),Z2371,Z2371⟩,Z3265⟩,⟨⟨Z687,Z5256,Z687,Z687⟩,⟨Z1520,(R (R Z6700 u52 52) u116 116),Z1520,Z1520⟩,⟨Z2639,(R Z7476 u80 80),Z2639,Z2639⟩,Z3446⟩,⟨⟨Z933,Z5463,Z933,Z933⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6848,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2859,Z7773,Z2859,Z2859⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4953,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1194 71),Z5836,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z7023 u52 52) u116 116),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z5051,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R Z6320 u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2436 47),Z7376,(R u47 Z2436 47),(R u47 Z2436 47)⟩,Z3281⟩,⟨⟨(R Z719 u80 80),Z5329,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1546,Z6755,Z1546,Z1546⟩,⟨(R u101 Z2738 101),Z7533,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩,⟨⟨Z989,Z5562,Z989,Z989⟩,⟨Z1827,(R (R Z6870 u52 52) u116 116),Z1827,Z1827⟩,⟨Z2895,(R (R Z7812 u52 52) u116 116),Z2895,Z2895⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1014 u52 52),Z5596,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1857 98),(R (R Z6879 u52 52) u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2906 u116 116),(R (R (R Z7819 u52 52) u108 108) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4960,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1207 8),Z5851,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2229,(R Z7181 u108 108),Z2229,Z2229⟩,(R u121 Z3144 121)⟩,⟨⟨Z580,Z5056,Z580,Z580⟩,⟨(R u27 Z1399 27),(R (R (R Z6336 u52 52) u80 80) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2441 47),(R (R Z7393 u52 52) u116 116),(R u47 Z2441 47),(R u47 Z2441 47)⟩,Z3293⟩,⟨⟨Z727,Z5340,Z727,Z727⟩,⟨Z1551,Z6761,Z1551,Z1551⟩,⟨Z2764,Z7543,Z2764,Z2764⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5649,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1913 37),Z6929,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z424 1),Z4986,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1240,Z5994,Z1240,Z1240⟩,⟨(R u37 Z2284 37),Z7230,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3192⟩,⟨⟨Z645,Z5099,Z645,Z645⟩,⟨(R u21 Z1455 21),Z6570,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z7430 u52 52) u80 80) u116 116),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3312⟩,⟨⟨Z830,Z5386,Z830,Z830⟩,⟨(R u91 Z1591 91),(R (R Z6786 u80 80) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2797,Z7657,Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z4916,Z88,Z88⟩,⟨Z1110,Z5728,Z1110,Z1110⟩,⟨(R u121 Z2093 121),Z6951,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z488,Z5009,Z488,Z488⟩,⟨Z1325,Z6058,Z1325,Z1325⟩,⟨Z2353,(R (R Z7279 u52 52) u116 116),Z2353,Z2353⟩,(R u47 Z3219 47)⟩,⟨⟨Z676,Z5171,Z676,Z676⟩,⟨Z1508,Z6622,Z1508,Z1508⟩,⟨Z2574,(R Z7462 u80 80),Z2574,Z2574⟩,Z3376⟩,⟨⟨Z916,Z5432,Z916,Z916⟩,⟨Z1650,Z6820,Z1650,Z1650⟩,⟨Z2834,(R (R Z7708 u52 52) u116 116),Z2834,Z2834⟩,Z3692⟩⟩,⟨⟨⟨Z183,Z4937,Z183,Z183⟩,⟨(R Z1143 u85 85),Z5761,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2161 98),Z7006,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3091⟩,⟨⟨Z510,Z5034,Z510,Z510⟩,⟨(R u91 Z1381 91),Z6263,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),Z7335,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3270⟩,⟨⟨Z702,Z5301,Z702,Z702⟩,⟨Z1531,Z6722,Z1531,Z1531⟩,⟨Z2700,(R (R (R Z7485 u52 52) u80 80) u116 116),Z2700,Z2700⟩,Z3470⟩,⟨⟨(R u27 Z954 27),Z5485,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1786,Z6854,Z1786,Z1786⟩,⟨Z2868,(R Z7781 u108 108),Z2868,Z2868⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5603,Z1026,Z1026⟩,⟨(R u37 Z1876 37),Z6903,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2911 u116 116),(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u8 Z365 8),Z4965,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1218 8),Z5861,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2233,(R Z7193 u80 80),Z2233,Z2233⟩,Z3158⟩,⟨⟨(R Z612 u80 80),Z5073,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1421 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2445 47),(R Z7400 u80 80),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3299⟩,⟨⟨(R u71 Z764 71),Z5352,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1559 27),Z6771,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2775,(R (R (R Z7548 u52 52) u108 108) u116 116),Z2775,Z2775⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1096 21),Z5661,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6935 u80 80),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1251 u72 72),(R Z6002 u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2294 37),Z7242,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3198⟩,⟨⟨Z656,Z5122,Z656,Z656⟩,⟨(R Z1495 u85 85),Z6589,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2488,(R Z7438 u80 80),Z2488,Z2488⟩,Z3316⟩,⟨⟨(R Z878 u85 85),Z5394,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),(R Z6791 u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2804 u102 102),(R (R Z7663 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4920,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5734,Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z6971,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z495,Z5014,Z495,Z495⟩,⟨Z1345,Z6080,Z1345,Z1345⟩,⟨Z2358,Z7291,Z2358,Z2358⟩,Z3246⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨Z1513,(R Z6644 u108 108),Z1513,Z1513⟩,⟨(R u98 Z2586 98),(R Z7467 u80 80),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3412⟩,⟨⟨Z924,Z5443,Z924,Z924⟩,⟨(R Z1657 u80 80),(R (R Z6825 u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2845,(R (R Z7719 u52 52) u116 116),Z2845,Z2845⟩,Z3729⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4945,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1147,Z5789,Z1147,Z1147⟩,⟨Z2170,(R (R Z7012 u52 52) u116 116),Z2170,Z2170⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u91 Z541 91),Z5038,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z6306 u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2392 47),Z7362,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3274⟩,⟨⟨Z706,Z5319,Z706,Z706⟩,⟨Z1536,(R (R Z6727 u52 52) u116 116),Z1536,Z1536⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7503,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3491⟩,⟨⟨(R u91 Z971 91),Z5498,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6860,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2875,(R Z7797 u108 108),Z2875,Z2875⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,Z5628,Z1036,Z1036⟩,⟨(R u37 Z1883 37),Z6911,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2932 121),(R (R Z7837 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z369 8),Z4970,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1223,Z5872,Z1223,Z1223⟩,⟨Z2240,(R (R (R Z7198 u52 52) u80 80) u116 116),Z2240,Z2240⟩,Z3173⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5089,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z6464,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R Z7405 u80 80),Z2450,Z2450⟩,Z3303⟩,⟨⟨Z783,Z5365,Z783,Z783⟩,⟨(R u27 Z1571 27),Z6776,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2779,(R (R Z7562 u52 52) u116 116),Z2779,Z2779⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4907,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1100 21),Z5699,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z6940 u80 80),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u57 Z2950 57)⟩,⟨⟨Z455,Z4996,Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6016 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),(R Z7265 u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨(R Z666 u69 69),Z5127,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,(R (R Z6613 u52 52) u116 116),Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R Z7453 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3326⟩,⟨⟨Z901,Z5402,Z901,Z901⟩,⟨Z1622,Z6797,Z1622,Z1622⟩,⟨Z2808,(R (R (R Z7669 u52 52) u108 108) u116 116),Z2808,Z2808⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1135,Z5741,Z1135,Z1135⟩,⟨Z2118,Z6976,Z2118,Z2118⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z499,Z5026,Z499,Z499⟩,⟨Z1355,(R (R Z6088 u52 52) u116 116),Z1355,Z1355⟩,⟨Z2365,(R (R Z7300 u80 80) u108 108),Z2365,Z2365⟩,(R Z3262 u111 111)⟩,⟨⟨Z684,Z5218,Z684,Z684⟩,⟨Z1517,(R (R Z6694 u52 52) u116 116),Z1517,Z1517⟩,⟨Z2606,(R (R Z7472 u80 80) u108 108),Z2606,Z2606⟩,Z3441⟩,⟨⟨Z930,Z5460,Z930,Z930⟩,⟨(R u98 Z1753 98),(R (R Z6835 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2856 u103 103),(R (R Z7729 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4949,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u71 Z1182 71),Z5820,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z7019 u108 108),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z550 91),Z5044,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z6317 u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2406 47),(R (R Z7373 u52 52) u116 116),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3278⟩,⟨⟨Z716,Z5324,Z716,Z716⟩,⟨Z1543,(R Z6749 u80 80),Z1543,Z1543⟩,⟨(R u101 Z2729 101),(R (R Z7518 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3519⟩,⟨⟨(R u91 Z980 91),Z5507,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,(R Z6866 u108 108),Z1818,Z1818⟩,⟨Z2889,(R (R Z7804 u52 52) u116 116),Z2889,Z2889⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u116 116),Z5642,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6924,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z373 8),Z4980,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1232,(R Z5970 u80 80),Z1232,Z1232⟩,⟨Z2245,Z7207,Z2245,Z2245⟩,Z3178⟩,⟨⟨(R Z639 u5 5),Z5093,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1429 91),Z6484,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2454,(R Z7425 u80 80),Z2454,Z2454⟩,Z3308⟩,⟨⟨(R u8 Z794 8),Z5371,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1584 91),(R Z6781 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2786,Z7640,Z2786,Z2786⟩,Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4912,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1104 21),Z5706,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2054,(R Z6945 u80 80),Z2054,Z2054⟩,(R u121 Z2975 121)⟩,⟨⟨Z482,Z5003,Z482,Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6042 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,Z7270,Z2329,Z2329⟩,Z3208⟩,⟨⟨Z672,Z5144,Z672,Z672⟩,⟨Z1504,Z6617,Z1504,Z1504⟩,⟨(R Z2537 u97 97),(R Z7458 u80 80),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3352⟩,⟨⟨Z910,Z5415,Z910,Z910⟩,⟨Z1641,(R (R Z6802 u52 52) u116 116),Z1641,Z1641⟩,⟨Z2824,(R (R Z7682 u52 52) u116 116),Z2824,Z2824⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4933,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1139,Z5749,Z1139,Z1139⟩,⟨(R u98 Z2148 98),Z6986,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3052⟩,⟨⟨Z506,Z5030,Z506,Z506⟩,⟨(R u27 Z1377 27),Z6204,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,Z7308,Z2374,Z2374⟩,Z3266⟩,⟨⟨Z688,Z5264,Z688,Z688⟩,⟨Z1521,Z6701,Z1521,Z1521⟩,⟨(R Z2641 u116 116),(R Z7477 u80 80),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3447⟩,⟨⟨Z934,Z5473,Z934,Z934⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6849 u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2861,Z7774,Z2861,Z2861⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4955,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1196 u85 85),Z5847,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2224,(R (R Z7031 u52 52) u116 116),Z2224,Z2224⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z558 91),Z5052,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,(R (R Z6324 u80 80) u108 108),Z1394,Z1394⟩,⟨(R u47 Z2437 47),(R (R (R Z7379 u52 52) u108 108) u116 116),(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3282⟩,⟨⟨(R Z720 u80 80),Z5333,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1547,Z6756,Z1547,Z1547⟩,⟨(R u101 Z2740 101),(R (R Z7535 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩,⟨⟨Z992,Z5587,Z992,Z992⟩,⟨Z1836,Z6871,Z1836,Z1836⟩,⟨Z2899,(R (R Z7813 u52 52) u116 116),Z2899,Z2899⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,Z5597,Z1016,Z1016⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6880 u52 52) u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2907 u116 116),(R Z7820 u108 108),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4962,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1209 8),Z5852,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2230,(R (R Z7184 u52 52) u116 116),Z2230,Z2230⟩,(R u121 Z3149 121)⟩,⟨⟨Z583,Z5065,Z583,Z583⟩,⟨(R u27 Z1400 27),(R Z6338 u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2442 47),(R (R Z7394 u52 52) u116 116),(R u47 Z2442 47),(R u47 Z2442 47)⟩,Z3294⟩,⟨⟨(R u47 Z728 47),Z5341,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1552,Z6767,Z1552,Z1552⟩,⟨Z2765,Z7544,Z2765,Z2765⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5651,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1914 37),Z6930,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z429,Z4987,Z429,Z429⟩,⟨Z1242,Z5996,Z1242,Z1242⟩,⟨(R u37 Z2285 37),(R Z7231 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195⟩,⟨⟨Z647,Z5100,Z647,Z647⟩,⟨(R u21 Z1456 21),Z6572,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7431 u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3313⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5387,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),(R Z6787 u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2800 u102 102),Z7658,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4917,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z5729,Z1112,Z1112⟩,⟨(R u121 Z2096 121),Z6953,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z489,Z5010,Z489,Z489⟩,⟨Z1329,Z6060,Z1329,Z1329⟩,⟨Z2354,(R (R Z7287 u52 52) u116 116),Z2354,Z2354⟩,(R u47 Z3231 47)⟩,⟨⟨Z677,Z5177,Z677,Z677⟩,⟨Z1509,Z6624,Z1509,Z1509⟩,⟨(R u98 Z2577 98),(R (R (R Z7464 u52 52) u80 80) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3378⟩,⟨⟨Z918,Z5436,Z918,Z918⟩,⟨(R Z1653 u80 80),Z6821,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2836,(R Z7712 u108 108),Z2836,Z2836⟩,Z3694⟩⟩,⟨⟨⟨Z187,Z4941,Z187,Z187⟩,⟨(R Z1144 u85 85),Z5765,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2162,Z7007,Z2162,Z2162⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z511,Z5035,Z511,Z511⟩,⟨(R u91 Z1382 91),(R Z6294 u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2381 u102 102),Z7337,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3271⟩,⟨⟨Z703,Z5313,Z703,Z703⟩,⟨Z1533,Z6723,Z1533,Z1533⟩,⟨(R u37 Z2703 37),(R Z7486 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩,⟨⟨(R u91 Z964 91),Z5488,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1787,(R Z6856 u108 108),Z1787,Z1787⟩,⟨Z2869,(R (R Z7783 u52 52) u116 116),Z2869,Z2869⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5606,Z1027,Z1027⟩,⟨(R u37 Z1879 37),Z6906,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),(R (R (R Z7829 u52 52) u108 108) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z366 8),Z4966,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1219,Z5869,Z1219,Z1219⟩,⟨Z2235,(R Z7194 u80 80),Z2235,Z2235⟩,Z3167⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5077,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2446,(R Z7402 u80 80),Z2446,Z2446⟩,Z3300⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5359,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u27 Z1560 27),(R Z6772 u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2776,(R Z7549 u108 108),Z2776,Z2776⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4904,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1097 21),Z5678,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1961 37),(R Z6937 u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),Z4991,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1252 u72 72),Z6006,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2296 37),(R (R Z7244 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3199⟩,⟨⟨Z657,Z5123,Z657,Z657⟩,⟨Z1496,Z6605,Z1496,Z1496⟩,⟨(R u57 Z2490 57),(R (R (R Z7440 u52 52) u80 80) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3319⟩,⟨⟨Z883,Z5399,Z883,Z883⟩,⟨Z1606,(R Z6792 u80 80),Z1606,Z1606⟩,⟨(R Z2805 u102 102),Z7664,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4921,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,Z5735,Z1132,Z1132⟩,⟨(R u121 Z2109 121),Z6973,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z496,Z5018,Z496,Z496⟩,⟨Z1347,(R (R Z6085 u52 52) u116 116),Z1347,Z1347⟩,⟨Z2359,(R Z7293 u80 80),Z2359,Z2359⟩,(R Z3258 u111 111)⟩,⟨⟨Z681,Z5196,Z681,Z681⟩,⟨Z1514,(R (R Z6660 u52 52) u116 116),Z1514,Z1514⟩,⟨(R u98 Z2587 98),(R (R Z7468 u80 80) u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3415⟩,⟨⟨Z925,Z5447,Z925,Z925⟩,⟨(R Z1658 u80 80),Z6830,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2847,Z7721,Z2847,Z2847⟩,Z3742⟩⟩,⟨⟨⟨Z191,Z4946,Z191,Z191⟩,⟨Z1148,Z5793,Z1148,Z1148⟩,⟨(R u47 Z2171 47),Z7013,(R u47 Z2171 47),(R u47 Z2171 47)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u91 Z544 91),Z5039,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z6308 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2401 47),(R (R Z7366 u52 52) u116 116),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3275⟩,⟨⟨Z707,Z5320,Z707,Z707⟩,⟨Z1537,Z6728,Z1537,Z1537⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7504,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3495⟩,⟨⟨(R u91 Z973 91),Z5503,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6861,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2884 u52 52),(R (R (R Z7799 u52 52) u108 108) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u116 116),Z5636,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1885 37),(R (R Z6913 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),(R (R Z7839 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z370 8),Z4971,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1228,Z5954,Z1228,Z1228⟩,⟨Z2241,(R Z7199 u80 80),Z2241,Z2241⟩,Z3174⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5090,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z6472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,(R (R (R Z7407 u52 52) u80 80) u116 116),Z2451,Z2451⟩,Z3304⟩,⟨⟨(R u8 Z785 8),Z5366,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1572 27),Z6777,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2780,(R (R Z7563 u52 52) u116 116),Z2780,Z2780⟩,Z3602⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4908,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 Z1101 21),Z5700,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2011,(R (R (R Z6942 u52 52) u80 80) u116 116),Z2011,Z2011⟩,(R u57 Z2955 57)⟩,⟨⟨Z459,Z4998,Z459,Z459⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6018,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),Z7266,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨(R Z669 u69 69),Z5136,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,(R (R Z6614 u52 52) u116 116),Z1501,Z1501⟩,⟨(R u121 Z2525 121),(R (R Z7454 u80 80) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3327⟩,⟨⟨Z904,Z5412,Z904,Z904⟩,⟨Z1626,Z6798,Z1626,Z1626⟩,⟨Z2811,(R Z7670 u108 108),Z2811,Z2811⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4928,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z5744,Z1136,Z1136⟩,⟨Z2129,(R (R Z6978 u52 52) u116 116),Z2129,Z2129⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z500,Z5027,Z500,Z500⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨Z2367,(R Z7301 u80 80),Z2367,Z2367⟩,(R Z3263 u111 111)⟩,⟨⟨Z685,Z5236,Z685,Z685⟩,⟨Z1518,(R (R Z6696 u52 52) u116 116),Z1518,Z1518⟩,⟨(R Z2616 u52 52),(R (R Z7473 u80 80) u108 108),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3443⟩,⟨⟨Z931,Z5461,Z931,Z931⟩,⟨(R u98 Z1754 98),Z6836,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2857 u103 103),Z7770,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3747⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4950,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1184 71),Z5822,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z7020 u108 108),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z554 91),Z5045,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),(R Z6318 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2407 47),Z7374,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3279⟩,⟨⟨Z717,Z5325,Z717,Z717⟩,⟨Z1544,Z6750,Z1544,Z1544⟩,⟨(R u101 Z2732 101),Z7519,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3521⟩,⟨⟨(R u91 Z982 91),Z5508,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1823,(R Z6867 u108 108),Z1823,Z1823⟩,⟨Z2893,Z7805,Z2893,Z2893⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u116 116),Z5644,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1907 37),(R Z6925 u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u121 Z2937 121),Z7852,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4983,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1234,Z5974,Z1234,Z1234⟩,⟨Z2248,Z7209,Z2248,Z2248⟩,Z3186⟩,⟨⟨(R Z640 u5 5),Z5094,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1430 91),Z6512,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,(R Z7426 u80 80),Z2455,Z2455⟩,Z3309⟩,⟨⟨(R u8 Z795 8),Z5372,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1585 91),(R Z6782 u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2788,Z7652,Z2788,Z2788⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4913,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1105 21),Z5717,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6947,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨Z484,Z5004,Z484,Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6044 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2350,Z7271,Z2350,Z2350⟩,Z3209⟩,⟨⟨Z673,Z5145,Z673,Z673⟩,⟨Z1505,Z6618,Z1505,Z1505⟩,⟨Z2541,(R Z7459 u80 80),Z2541,Z2541⟩,Z3353⟩,⟨⟨Z911,Z5417,Z911,Z911⟩,⟨Z1643,Z6803,Z1643,Z1643⟩,⟨Z2829,(R (R Z7683 u52 52) u116 116),Z2829,Z2829⟩,Z3689⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4934,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1140,Z5750,Z1140,Z1140⟩,⟨Z2150,(R (R Z6988 u52 52) u116 116),Z2150,Z2150⟩,Z3071⟩,⟨⟨Z507,Z5031,Z507,Z507⟩,⟨(R u91 Z1378 91),(R Z6234 u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2376 u102 102),Z7312,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3267⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨Z1524,(R Z6716 u80 80),Z1524,Z1524⟩,⟨(R Z2642 u116 116),(R Z7478 u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3449⟩,⟨⟨Z935,Z5474,Z935,Z935⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6850,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2862,Z7775,Z2862,Z2862⟩,Z3753⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4957,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1201,Z5848,Z1201,Z1201⟩,⟨Z2226,(R (R Z7032 u52 52) u116 116),Z2226,Z2226⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z6326 u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2438 47),(R Z7380 u108 108),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3283⟩,⟨⟨(R Z721 u80 80),Z5336,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,(R Z6757 u108 108),Z1548,Z1548⟩,⟨(R Z2748 u85 85),Z7536,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3545⟩,⟨⟨Z1001,Z5591,Z1001,Z1001⟩,⟨(R u98 Z1845 98),Z6872,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2900,(R (R Z7814 u52 52) u116 116),Z2900,Z2900⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z5600,Z1018,Z1018⟩,⟨(R u37 Z1873 37),Z6881,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2908 u116 116),(R Z7822 u108 108),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4963,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u8 Z1211 8),Z5854,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2231,(R Z7190 u80 80),Z2231,Z2231⟩,(R u121 Z3150 121)⟩,⟨⟨Z593,Z5066,Z593,Z593⟩,⟨(R u27 Z1401 27),(R Z6340 u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2443 47),Z7395,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3295⟩,⟨⟨(R Z745 u7 7),Z5348,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u27 Z1554 27),Z6768,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2766,Z7545,Z2766,Z2766⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5655,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1915 37),(R Z6932 u80 80),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4988,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1245,Z5998,Z1245,Z1245⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z7234 u52 52) u116 116),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3196⟩,⟨⟨Z648,Z5115,Z648,Z648⟩,⟨Z1470,(R (R Z6586 u52 52) u116 116),Z1470,Z1470⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z7435 u80 80),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,Z3314⟩,⟨⟨(R u65 Z859 65),Z5390,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R (R (R Z6789 u52 52) u80 80) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2802 u102 102),(R Z7660 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z5730,Z1113,Z1113⟩,⟨(R u121 Z2100 121),(R (R Z6955 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z491,Z5011,Z491,Z491⟩,⟨Z1330,Z6068,Z1330,Z1330⟩,⟨Z2355,(R (R Z7288 u52 52) u116 116),Z2355,Z2355⟩,Z3233⟩,⟨⟨Z678,Z5179,Z678,Z678⟩,⟨Z1511,(R (R (R Z6638 u52 52) u108 108) u116 116),Z1511,Z1511⟩,⟨(R u98 Z2584 98),(R Z7465 u80 80),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3380⟩,⟨⟨Z921,Z5441,Z921,Z921⟩,⟨(R Z1655 u80 80),(R Z6822 u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2839,(R (R (R Z7714 u52 52) u108 108) u116 116),Z2839,Z2839⟩,Z3696⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4943,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1145 u85 85),Z5767,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2163 98),(R Z7009 u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u27 Z528 27),Z5036,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1383 91),(R Z6302 u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2388 47),(R (R Z7339 u52 52) u116 116),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3272⟩,⟨⟨Z704,Z5315,Z704,Z704⟩,⟨Z1534,(R Z6724 u108 108),Z1534,Z1534⟩,⟨(R u37 Z2706 37),(R Z7487 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3488⟩,⟨⟨(R u91 Z967 91),Z5491,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,⟨Z2873,(R (R Z7791 u52 52) u116 116),Z2873,Z2873⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1029,Z5607,Z1029,Z1029⟩,⟨(R u37 Z1880 37),Z6909,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),(R Z7830 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z367 8),Z4967,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1220 8),Z5870,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2236,(R (R Z7195 u80 80) u108 108),Z2236,Z2236⟩,Z3168⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5084,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z6390,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2447,(R Z7403 u80 80),Z2447,Z2447⟩,Z3301⟩,⟨⟨(R u8 Z779 8),Z5361,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1564 27),Z6773,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2777,(R (R Z7553 u52 52) u116 116),Z2777,Z2777⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4905,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1098 21),Z5691,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R Z6938 u80 80),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z447 65),Z4994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1253 u72 72),Z6008,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2307 101),Z7257,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3200⟩,⟨⟨Z660,Z5125,Z660,Z660⟩,⟨(R Z1498 u85 85),Z6606,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),(R Z7441 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨Z894,Z5400,Z894,Z894⟩,⟨Z1620,Z6794,Z1620,Z1620⟩,⟨Z2806,Z7665,Z2806,Z2806⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1133,Z5736,Z1133,Z1133⟩,⟨(R Z2112 u97 97),Z6974,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z497,Z5021,Z497,Z497⟩,⟨Z1350,(R (R Z6086 u52 52) u116 116),Z1350,Z1350⟩,⟨Z2361,(R Z7296 u80 80),Z2361,Z2361⟩,Z3259⟩,⟨⟨Z682,Z5197,Z682,Z682⟩,⟨Z1515,(R (R Z6690 u52 52) u116 116),Z1515,Z1515⟩,⟨(R Z2589 u116 116),(R (R (R (R Z7470 u52 52) u80 80) u108 108) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3418⟩,⟨⟨Z927,Z5452,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6832 u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2853 u103 103),(R (R Z7727 u52 52) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3743⟩⟩,⟨⟨⟨Z247,Z4947,Z247,Z247⟩,⟨(R u21 Z1152 21),Z5799,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u47 Z2175 47),Z7014,(R u47 Z2175 47),(R u47 Z2175 47)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z546 91),Z5040,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z6314 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2403 47),(R Z7370 u108 108),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3276⟩,⟨⟨Z714,Z5321,Z714,Z714⟩,⟨Z1538,Z6729,Z1538,Z1538⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7508 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3512⟩,⟨⟨(R u91 Z977 91),Z5504,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1815 u97 97),(R Z6863 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2887,(R Z7800 u108 108),Z2887,Z2887⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u116 116),Z5638,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6920,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u121 Z2934 121),Z7840,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z371 8),Z4976,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1229,Z5962,Z1229,Z1229⟩,⟨Z2242,(R Z7200 u80 80),Z2242,Z2242⟩,Z3176⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u91 Z1427 91),(R (R Z6478 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2452,(R Z7408 u80 80),Z2452,Z2452⟩,Z3305⟩,⟨⟨(R u8 Z786 8),Z5369,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1577,Z6778,Z1577,Z1577⟩,⟨Z2783,Z7565,Z2783,Z2783⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4909,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1102 21),Z5703,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u8 Z2027 8),(R Z6943 u80 80),(R u8 Z2027 8),(R u8 Z2027 8)⟩,(R u121 Z2973 121)⟩,⟨⟨Z480,Z5000,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6024,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7268 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨(R Z670 u69 69),Z5140,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,(R (R Z6615 u52 52) u116 116),Z1502,Z1502⟩,⟨(R u121 Z2529 121),(R Z7455 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨Z906,Z5413,Z906,Z906⟩,⟨Z1628,(R Z6799 u108 108),Z1628,Z1628⟩,⟨Z2813,(R (R Z7674 u52 52) u116 116),Z2813,Z2813⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4929,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z5747,Z1137,Z1137⟩,⟨Z2130,Z6979,Z2130,Z2130⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z501,Z5028,Z501,Z501⟩,⟨Z1357,(R Z6174 u80 80),Z1357,Z1357⟩,⟨Z2368,(R (R (R Z7303 u52 52) u80 80) u116 116),Z2368,Z2368⟩,Z3264⟩,⟨⟨Z686,Z5247,Z686,Z686⟩,⟨Z1519,(R (R Z6698 u52 52) u116 116),Z1519,Z1519⟩,⟨Z2632,(R (R (R Z7475 u52 52) u80 80) u116 116),Z2632,Z2632⟩,Z3445⟩,⟨⟨Z932,Z5462,Z932,Z932⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6837,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2858 u103 103),(R (R Z7772 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3749⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4951,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1193 71),Z5834,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2220 u108 108),(R Z7021 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),Z5048,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R Z6319 u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,Z7375,Z2435,Z2435⟩,Z3280⟩,⟨⟨(R Z718 u80 80),Z5326,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1545,Z6753,Z1545,Z1545⟩,⟨(R u101 Z2734 101),Z7531,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3522⟩,⟨⟨Z985,Z5530,Z985,Z985⟩,⟨Z1825,(R Z6868 u108 108),Z1825,Z1825⟩,⟨Z2894,Z7807,Z2894,Z2894⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3881,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5647,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1908 37),Z6926,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z411 1),Z4984,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1236,Z5982,Z1236,Z1236⟩,⟨Z2276,(R (R Z7211 u52 52) u116 116),Z2276,Z2276⟩,Z3187⟩,⟨⟨(R Z642 u5 5),Z5096,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1446,(R (R Z6518 u52 52) u116 116),Z1446,Z1446⟩,⟨Z2475,(R (R Z7427 u80 80) u108 108),Z2475,Z2475⟩,Z3310⟩,⟨⟨(R u8 Z797 8),Z5382,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1586 91),(R Z6784 u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2792,Z7654,Z2792,Z2792⟩,Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4914,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z5721,Z1106,Z1106⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6948,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2977 121)⟩,⟨⟨Z485,Z5005,Z485,Z485⟩,⟨Z1307,Z6046,Z1307,Z1307⟩,⟨Z2351,(R Z7275 u108 108),Z2351,Z2351⟩,Z3210⟩,⟨⟨Z674,Z5146,Z674,Z674⟩,⟨Z1506,Z6619,Z1506,Z1506⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7460 u80 80),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3372⟩,⟨⟨Z913,Z5424,Z913,Z913⟩,⟨Z1645,Z6804,Z1645,Z1645⟩,⟨Z2830,(R (R Z7684 u52 52) u116 116),Z2830,Z2830⟩,Z3690⟩⟩,⟨⟨⟨Z161,Z4935,Z161,Z161⟩,⟨Z1141,Z5751,Z1141,Z1141⟩,⟨(R u98 Z2152 98),Z7001,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R Z3074 u52 52)⟩,⟨⟨Z508,Z5032,Z508,Z508⟩,⟨(R u91 Z1379 91),Z6261,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),(R (R Z7316 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3268⟩,⟨⟨Z690,Z5294,Z690,Z690⟩,⟨Z1526,Z6717,Z1526,Z1526⟩,⟨(R Z2644 u116 116),(R (R (R Z7483 u52 52) u80 80) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3460⟩,⟨⟨(R u27 Z941 27),Z5478,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6852 u52 52) u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2863,(R (R (R Z7778 u52 52) u108 108) u116 116),Z2863,Z2863⟩,Z3754⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4958,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u8 Z1204 8),Z5849,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2227,(R (R Z7033 u52 52) u116 116),Z2227,Z2227⟩,(R u121 Z3142 121)⟩,⟨⟨Z576,Z5054,Z576,Z576⟩,⟨(R u27 Z1396 27),(R Z6328 u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 Z2439 47),(R (R Z7384 u52 52) u116 116),(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3284⟩,⟨⟨(R Z723 u80 80),Z5338,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1549,Z6758,Z1549,Z1549⟩,⟨Z2753,Z7540,Z2753,Z2753⟩,Z3564⟩,⟨⟨Z1003,Z5593,Z1003,Z1003⟩,⟨(R u98 Z1848 98),Z6873,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2901,Z7815,Z2901,Z2901⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25298 ok25298)
