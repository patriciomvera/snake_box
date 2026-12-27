import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32644 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303956250849) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 1597507) (lf 9371909869724328706120) (lf 1597507) (lf 1597507)) (node (lf 8121098281) (lf 1071941381092065306) (lf 8121098281) (lf 8121098281))) (node (node (lf 87970662170760) (lf 3424627) (lf 87970662170760) (lf 87970662170760)) (node (lf 504438345926295592) (lf 1035937875122503752) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 61578087612488) (lf 1112511163281424398) (lf 61578087612488) (lf 61578087612488)) (node (lf 7584211053) (lf 1062946276331094064) (lf 7584211053) (lf 7584211053))) (node (node (lf 405355854314045467) (lf 963877533110681628) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 3825639465) (lf 8855337961075482624028) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 140749501890630) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 1071986461069115472) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 9150611973642008690728) (lf 139100905971885) (lf 139100905971885)) (node (lf 12987084341976450596896) (lf 1152996279988125704) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445872513900345131196))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 96768366002312) (lf 1026906486611935260) (lf 96768366002312) (lf 96768366002312)) (node (lf 4899528773) (lf 9298194957620464107604) (lf 4899528773) (lf 4899528773)) (node (lf 1925347) (lf 8191147090228696973344) (lf 1925347) (lf 1925347))) (node (node (lf 12147957893) (lf 3408255) (lf 12147957893) (lf 12147957893)) (node (lf 132503030833321) (lf 1117019161089736806) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443482325) (lf 87968916832288) (lf 16443482325) (lf 16443482325)) (node (lf 8657969233) (lf 1071960072789737532) (lf 8657969233) (lf 8657969233))) (node (node (lf 51131384569883) (lf 1008913529518686238) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 9150611967044938924060) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 135805658841168) (lf 139103322218709) (lf 139103322218709)) (lf 17249018101)) (node (node (lf 432363708182921240) (lf 900827140743299136) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 8523341883) (lf 1144024268058640456) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 8707655914397899292686) (lf 15369789603) (lf 15369789603)) (lf 141304358887615))) (node (node (node (lf 39584029286406) (lf 3424567) (lf 39584029286406) (lf 39584029286406)) (node (lf 129754989985965) (lf 954855489643642920) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679555) (lf 9298240002412830916708) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 1153009474127577120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 123158389719136) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 8412724187497681911832) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 1062947930162167856) (lf 14430150809) (lf 14430150809)) (node (lf 111830139851395718072385586) (lf 999920069864292420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282853224602) (lf 1035935127954047016) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 8855392005370522796062) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 9445372551661757775880) (lf 69825498701855) (lf 69825498701855)) (lf 16846119099)) (node (node (lf 123705863938193) (lf 1117002671837872200) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862583857) (lf 9150422825756193669166) (lf 70922862583857) (lf 70922862583857)) (node (lf 15839568098) (lf 1071934784022298638) (lf 15839568098) (lf 15839568098)) (lf 70927023808609))) (node (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 138550009004156) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 98415418146824) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 8781496952580097933360) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 963877532842246168) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 1080958479038808092) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 135804584968260) (lf 16711753881) (lf 16711753881)) (node (lf 8121131109) (lf 1062970465587003462) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282395) (lf 878307492130979886) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 9297996775047603634216) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 74772159954952) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224768221)) (node (node (lf 1859747) (lf 1135024766928781398) (lf 1859747) (lf 1859747)) (node (lf 141300197744817) (lf 8855337980866691924032) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016421) (lf 8707583863400931000346) (lf 8121016421) (lf 8121016421)) (lf 141304359002361)))) (node (node (node (node (lf 548883) (lf 9482770506747171700960) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 9150611991234194735176) (lf 1859779) (lf 1859779)) (node (lf 540493534781308968) (lf 1062934181703188506) (lf 540493534781308968) (lf 540493534781308968))) (node (node (lf 96767761850504) (lf 3424633) (lf 96767761850504) (lf 96767761850504)) (node (lf 97318524526761) (lf 1135023663994601556) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 98416626008090) (lf 6107619411) (lf 6107619411)) (node (lf 8657969263) (lf 8781641067768174051376) (lf 8657969263) (lf 8657969263))) (node (node (lf 120409073901723) (lf 1080949679992627228) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 8486457122796149047324) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 120954265763920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 9445732885811436437596) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1144021519816441908) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 9150666016837537234984) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212065) (lf 9445732839631948070920) (lf 123710025212065) (lf 123710025212065)) (lf 9445872510601273245884))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 756691608480841758) (lf 12550791341) (lf 12550791341)) (node (lf 4899528713) (lf 9372081013107238862932) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 87965628399648) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 954848893111255172) (lf 107212585435160) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751733905) (lf 1135039057157390448) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 1062947929088426016) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1153024867290447932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6241624093) (lf 1116999920575774750) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 9298194926834138529820) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510330736797) (lf 140754065293392) (lf 121510330736797) (lf 121510330736797)) (lf 2056315)) (node (node (lf 88521357631633) (lf 1026927930309902400) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 1080987067414872160) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 846754800640425998) (lf 1876069) (lf 1876069)) (lf 140203773386943))) (node (node (node (lf 92918464454789) (lf 3391803) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637904994319) (lf 1134999474738790440) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794255) (lf 9372081023002843512934) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 1071944679627030560) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 131954482741360) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8264852999531353325596) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 135802303053884) (lf 16711868617) (lf 16711868617)) (node (lf 2007251) (lf 1062971565098647620) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165847) (lf 1144021519011135528) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 9298239963929923944478) (lf 68723839311931) (lf 68723839311931)) (node (lf 4649011904371877330974) (lf 720650711733633032) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 68727731888189)) (node (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567457) (lf 9298239972726016966702) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 1062927584633421838) (lf 1892455) (lf 1892455)) (lf 70927023611969))) (node (node (node (lf 351306061715726342) (lf 3424599) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 16040452263) (lf 1008905282241953844) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1071955126732570632) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 999895880608284720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1319065) (lf 1080971123154092056) (lf 1319065) (lf 1319065)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 135805658841156) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566549) (lf 1071978764487606342) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 1026927929101942830) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665309) (lf 8265042157312772997160) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329693) (lf 1071931485487398920) (lf 70925010329693) (lf 70925010329693)) (lf 139105067049149)) (node (node (lf 6711312418) (lf 1080987068958376032) (lf 6711312418) (lf 6711312418)) (node (lf 141300197728433) (lf 9150593972437638709312) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584145481) (lf 846761397039104026) (lf 7584145481) (lf 7584145481)) (lf 141304358969585)))) (node (node (node (node (lf 1597573) (lf 9482770504547611443392) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 1080947483117223960) (lf 3288670217) (lf 3288670217)) (node (lf 54981219098690) (lf 9371981927318366765128) (lf 54981219098690) (lf 54981219098690)) (node (lf 8255299691) (lf 8707854079378573721626) (lf 8255299691) (lf 8255299691))) (node (node (lf 1237139) (lf 3375485) (lf 1237139) (lf 1237139)) (node (lf 106114751783081) (lf 1035951069262037088) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045637) (lf 1112510064575086618) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202545) (lf 990895278289092668) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 981886983818403986) (lf 1144021518205829148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 9371909845535072895004) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 135804584968272) (lf 53332555767837) (lf 53332555767837)) (lf 2040055)) (node (node (lf 35736342749209) (lf 963877535123947578) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 1144013272942362676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 693632413309550606) (lf 17248821469) (lf 17248821469)) (lf 115457138711704186634747998))) (node (node (node (lf 9597689991) (lf 3440943) (lf 9597689991) (lf 9597689991)) (node (lf 128654538801314) (lf 1008893187614048286) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436416009) (lf 9150666047623862812768) (lf 5436416009) (lf 5436416009)) (node (lf 68177238007914) (lf 1062937480237973536) (lf 68177238007914) (lf 68177238007914))) (node (node (lf 954862087519273092) (lf 13087637648) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8855301943827497320616) (lf 7084252369413516525592) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104419007622332438) (lf 98418102403120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753663541484) (lf 129749620408388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 121506840682651) (lf 878297596123529256) (lf 121506840682651) (lf 121506840682651)) (node (lf 94905178124558541550665754) (lf 9372026939125384740892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 1153057309057876060) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8255266875)) (node (node (lf 106113677910169) (lf 1135014321366990912) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 1080989266438127716) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 999877188910612494) (lf 7315693637) (lf 7315693637)) (lf 9445881518900173848766))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 109962706681928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925339) (lf 9372081032898448162936) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 9445723845626832846880) (lf 1957999) (lf 1957999))) (node (node (lf 1261038684137005078) (lf 878287699444989976) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16443187381) (lf 7379454319987958022172) (lf 16443187381) (lf 16443187381)) (node (lf 16711950549) (lf 16576462916) (lf 16711950549) (lf 16711950549)) (node (lf 2056419) (lf 1153051255569743940) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915351) (lf 109964250415176) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 954857690277511208) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 6936768480020026228744) (lf 140202699612375) (lf 140202699612375)) (lf 68726792364093)) (node (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 8855446060660679245876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 9445723835731228196878) (lf 7449927719) (lf 7449927719)) (lf 70926889525345))) (node (node (node (lf 927828394321764486) (lf 3440993) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131403384938639) (lf 1116994971833925690) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 806241099852414990) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452463) (lf 96762392526896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 878288799225069596) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 7379535384781250838556) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 12013142086) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 1153052355081388102) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076311) (lf 1135014320159031342) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021021) (lf 9150485872852442087464) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 999873890375745544) (lf 70925010329633) (lf 70925010329633)) (lf 141304224653533)) (node (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 9298239982621621616704) (lf 141300197695649) (lf 141300197695649)) (node (lf 6912811049) (lf 990876586591420442) (lf 6912811049) (lf 6912811049)) (lf 141304358904001)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 864776900026302492) (lf 97318121824393) (lf 97318121824393)) (node (lf 3763487111394867298310) (lf 9372081006510169096264) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 16846266603) (lf 792721499911225376) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1144037460319125600) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287651155091524) (lf 98417028661280) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 7584194609) (lf 1153024867290349628) (lf 7584194609) (lf 7584194609))) (node (node (lf 33537319477275) (lf 878307491057238046) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 9298167905236374257692) (lf 16711622837) (lf 16711622837)) (node (lf 558499136593936412) (lf 135805524607056) (lf 558499136593936412) (lf 558499136593936412)) (lf 2039929)) (node (node (lf 53328528777241) (lf 1080971125435793466) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 1144019870012129344) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 9445453619753585475598) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358985967))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 12685025453) (lf 1144001176435408926) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 9372063005305799114848) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 990879885126320160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563219) (lf 107215269789760) (lf 2080563219) (lf 2080563219)) (node (lf 434227) (lf 1080958478770372632) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 135801497845808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753663525040) (lf 122052099571780) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12684894365) (lf 954870334661230632) (lf 12684894365) (lf 12684894365)) (node (lf 12685107355) (lf 8855193846986918133790) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976408625308) (lf 1153057310265835630) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980598971)) (node (node (lf 88521223381137) (lf 1008916280780783688) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325167) (lf 1144046258291196016) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 78070694854670) (lf 7315693637) (lf 7315693637)) (lf 70927023841393))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702671) (lf 125355869470820) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 806241099449761800) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 9445804910420125663264) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805780631) (lf 878300893584719896) (lf 10805780631) (lf 10805780631)) (node (lf 466967) (lf 9150341751067296202780) (lf 466967) (lf 466967)) (node (lf 16711852185) (lf 16576544836) (lf 16711852185) (lf 16711852185)) (node (lf 1728691) (lf 129749620490310) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572614550798358) (lf 131954482970736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 558481542260146228) (lf 6862999535715749363752) (lf 558481542260146228) (lf 558481542260146228)) (node (lf 9371954918371161194702) (lf 8117360100739585015816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 114852675792889672121417788)) (node (node (lf 319523) (lf 1026938375871692886) (lf 319523) (lf 319523)) (node (lf 106115691421873) (lf 9298113878533520130106) (lf 106115691421873) (lf 106115691421873)) (node (lf 135255434215590) (lf 720660607338283034) (lf 135255434215590) (lf 135255434215590)) (lf 70926621089857))) (node (node (node (lf 88520417992841) (lf 3391851) (lf 88520417992841) (lf 88520417992841)) (node (lf 62125695688745) (lf 1116998270368809024) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 135799216062478) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762365821102) (lf 1071953475719970864) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 8265006121918684200988) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 129754385449030) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 1153042459476590672) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 8855446054063609479208) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010214945) (lf 990866690986868744) (lf 70925010214945) (lf 70925010214945)) (lf 139104664527037)) (node (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 9372081002112122585152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121000009) (lf 84667764621338) (lf 8121000009) (lf 8121000009)) (lf 141304224751809))))) (node (node (node (node (node (lf 286727) (lf 141303956250817) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1117024662070427760) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 7583899689) (lf 1153006175592693786) (lf 7583899689) (lf 7583899689))) (node (node (lf 96766755192968) (lf 3539315) (lf 96766755192968) (lf 96766755192968)) (node (lf 61575939866664) (lf 1080973871396290632) (lf 61575939866664) (lf 61575939866664)) (node (lf 61579094270030) (lf 1062947927880466446) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084202605) (lf 1071953475720052784) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 405355854179819538) (lf 1008913529384468508) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 3825639449) (lf 9150485866255372320796) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 140754065293382) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 1153051255569743952) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 1080971125033140276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 8855473075661373751336) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976316379168) (lf 8191345235418162102280) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9445872513900345000124))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 1080949682140479516) (lf 101166412513416) (lf 101166412513416)) (node (lf 40136939708425) (lf 9150666041026793046100) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 846764695439769632) (lf 2056427) (lf 2056427))) (node (node (lf 14295670937) (lf 3441023) (lf 14295670937) (lf 14295670937)) (node (lf 106114751766673) (lf 1135033559599251558) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810645) (lf 135800424103968) (lf 1810645) (lf 1810645)) (node (lf 8657969201) (lf 1153024867290366012) (lf 8657969201) (lf 8657969201))) (node (node (lf 4093911069) (lf 1026927928028200990) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 9298185919634883772444) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 140746078945331) (lf 123709890928797) (lf 123709890928797)) (lf 16712114361)) (node (node (lf 432380750814494748) (lf 954870336271843392) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 4228243487) (lf 1008922876307046484) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 8781442890692871716878) (lf 15772475619) (lf 15772475619)) (lf 141304358756543))) (node (node (node (lf 39585103028230) (lf 3506487) (lf 39585103028230) (lf 39585103028230)) (node (lf 1433647) (lf 1008898685172187176) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 9150666050922397696102) (lf 1794253) (lf 1794253)) (node (lf 130307497500845) (lf 990879885126402080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 125357412974692) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 8486511163792654336024) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 1071955129416925232) (lf 15101255881) (lf 15101255881)) (node (lf 2023669) (lf 1062970465587003460) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9298113863140357341214) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 693629113969360904) (lf 69825364418591) (lf 69825364418591)) (lf 9372081034554964132026)) (node (node (lf 123708011454621) (lf 1135017070347386952) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222010417) (lf 9371846805035894243374) (lf 35738222010417) (lf 35738222010417)) (node (lf 16376439010) (lf 1152999578522927118) (lf 16376439010) (lf 16376439010)) (lf 70927023808577))) (node (node (node (lf 42882966872070) (lf 3539285) (lf 42882966872070) (lf 42882966872070)) (node (lf 131404458762415) (lf 139649520631934) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 135798813491208) (lf 6375989319) (lf 6375989319)) (node (lf 4132570630350539702318) (lf 96761721421872) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 1116987276057837596) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 129754385449028) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8121131093) (lf 1071977664975962182) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326811) (lf 900827139535339566) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187741) (lf 8265006128515753967656) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 990866690986770440) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224768189)) (node (node (lf 6778429481) (lf 1144031966183538774) (lf 6778429481) (lf 6778429481)) (node (lf 141300197744801) (lf 9371846814931498893376) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040457) (lf 6936768489915630878746) (lf 6913040457) (lf 6913040457)) (lf 141304359002353)))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1144050657881211000) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 9371972920119112007752) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 1071941381092147226) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1008923973939626070) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 98416626024474) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211025) (lf 8781650074967428808752) (lf 7584211025) (lf 7584211025))) (node (node (lf 837756402579759250) (lf 1080971123422527516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 8855392004271011168284) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 135804450734160) (lf 1810525) (lf 1810525)) (lf 1040503)) (node (node (lf 18144022470681) (lf 878307492936286266) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 9298239969427482083368) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17248821471) (lf 9445795890026731372552) (lf 17248821471) (lf 17248821471)) (lf 2089087))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 12550774947) (lf 94568604368926) (lf 12550774947) (lf 12550774947)) (node (lf 5436416069) (lf 9150621006130030886998) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930661) (lf 87966299488288) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954862087519273106) (lf 107212853870620) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607913) (lf 1144046256412147824) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641470535) (lf 1153057305031344160) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192107185) (lf 5369282628) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164998020239958042) (lf 1135014319085289502) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 67624059232283) (lf 9371981903129110954012) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053717661) (lf 1112511168515915868) (lf 139103053717661) (lf 139103053717661)) (lf 8523849851)) (node (node (lf 106113677910173) (lf 1035935129564659776) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 1135030262943416416) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 78070023749646) (lf 6778806341) (lf 6778806341)) (lf 9445881521099734106334))) (node (node (node (lf 110510650499205) (lf 3440955) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123601455) (lf 98967590404148) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925327) (lf 9298276037806919712880) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 1153009474127659040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18143619768329) (lf 136352529252472) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094107701) (lf 9371657643955939688476) (lf 4094107701) (lf 4094107701)) (node (lf 14430052505) (lf 1112510066856788028) (lf 14430052505) (lf 14430052505)) (node (lf 2007219) (lf 1071978764487606340) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 107214464712756) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 9372026940224896368670) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 720650711867850760) (lf 140202833862871) (lf 140202833862871)) (lf 70926889492573)) (node (node (lf 123708011454609) (lf 1026937276360065108) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 9298276001523035996206) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449927779) (lf 1071934784022380558) (lf 7449927779) (lf 7449927779)) (lf 70926889590897))) (node (node (node (lf 96217938927759) (lf 3490135) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226767) (lf 864793392700719162) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 1153019920025387016) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 1062946276330995760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 12416393353) (lf 12416393353)) (node (lf 1466535) (lf 8264925057125391384604) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 140749501890628) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389566517) (lf 1153043558988234822) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326799) (lf 1035935128356700206) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021045) (lf 8412616109902717845544) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 1152996279988027400) (lf 53332690051105) (lf 53332690051105)) (lf 141304224719085)) (node (node (lf 6711312424) (lf 1117015865977405536) (lf 6711312424) (lf 6711312424)) (node (lf 141300197728417) (lf 9298167925027583557696) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584145449) (lf 8117414153830718210074) (lf 7584145449) (lf 7584145449)) (lf 141304358969569)))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 756690508969213980) (lf 401449) (lf 401449)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992209000642732130) (lf 9445723842328297963546) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 97318524493969) (lf 1080987065535823968) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 1112511164086730778) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856716849) (lf 999902477678051388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983952621714) (lf 878294296917508126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 8412724189696705167388) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 129749620490291) (lf 68725987057693) (lf 68725987057693)) (lf 2089207)) (node (node (lf 53328528793625) (lf 1008913531397734458) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 1116994973712973882) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 720654010268516366) (lf 15101304993) (lf 15101304993)) (lf 115457138711704186634747966))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 1080950781652107294) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646728) (lf 9298240000213807661152) (lf 1646728) (lf 1646728)) (node (lf 68177036656740) (lf 1071944679626932256) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 1237015) (lf 107214061830190) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 8264843990133075312664) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248573974) (lf 135801497747504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507124990128) (lf 130849266253892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12684861595) (lf 878300894658461736) (lf 12684861595) (lf 12684861595)) (node (lf 11585104751532957909018) (lf 9298275991627431346204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811344028) (lf 1112519964743286878) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114833147)) (node (node (lf 106113677910161) (lf 1144021520621748288) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325087) (lf 1117018063457157220) (lf 12819325087) (lf 12819325087)) (node (lf 893029) (lf 1062927584633323534) (lf 893029) (lf 893029)) (lf 9408965512754617893054))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594819598) (lf 116559776448596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053962173398220994) (lf 806222407751811080) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826572574827) (lf 8781650066171335786528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261038683667218440) (lf 878288798956634136) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16443220149) (lf 8412471988117571960860) (lf 16443220149) (lf 16443220149)) (node (lf 15101239449) (lf 5369266227) (lf 15101239449) (lf 15101239449)) (node (lf 2056403) (lf 1153052355081388100) (lf 2056403) (lf 2056403))) (node (node (lf 34636696870927) (lf 123158389948512) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311901) (lf 1026915284315570216) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 792708305771692040) (lf 140202699612319) (lf 140202699612319)) (lf 114852675792889672658419804)) (node (node (lf 8265006124671624741008) (lf 1135023667417153620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288176160) (lf 8855301948771138011194) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 8781650056275731136526) (lf 6912794663) (lf 6912794663)) (lf 70926889525313))) (node (node (node (lf 927837190414786694) (lf 3490145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 1135009370343440442) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 98415820701710) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 990888681219342384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805780617) (lf 107213927710748) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 8486340029205837201436) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 7986610246) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 999920069864292432) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 1144021519413788718) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 9371846801737359360040) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 1062924286098456584) (lf 70925010313297) (lf 70925010313297)) (lf 141304224653501)) (node (node (lf 6912598055) (lf 1080989267981631588) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 9372026958916594040896) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098341) (lf 999883785980379162) (lf 8121098341) (lf 8121098341)) (lf 141304358772929)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 900805697045331996) (lf 101716705222793) (lf 101716705222793)) (node (lf 3763523143490421145606) (lf 8412724220483030745172) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1941739) (lf 792721500045443104) (lf 1941739) (lf 1941739))) (node (node (lf 12147957907) (lf 3539325) (lf 12147957907) (lf 12147957907)) (node (lf 132503030849681) (lf 1035953268285292644) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832804051) (lf 98417028677664) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186193) (lf 103359462293564) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 51129505521691) (lf 900827138461597726) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 9371954881531346681884) (lf 12953526441) (lf 12953526441)) (node (lf 558497487125119004) (lf 130849266335795) (lf 558497487125119004) (lf 558497487125119004)) (lf 8658034805)) (node (node (lf 53330676293661) (lf 1116999922454822970) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 1026930677746794568) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 6936768483318561112078) (lf 6913040483) (lf 6913040483)) (lf 141304358985951))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 94569275457576) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 8855473108646722584676) (lf 876635) (lf 876635)) (node (lf 132507057823917) (lf 999887084515278880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 109964250185800) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 9150395792063801491480) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 990890336124108848) (lf 15101255893) (lf 15101255893)) (node (lf 1007733) (lf 129749620490308) (lf 1007733) (lf 1007733))) (node (node (lf 14832378013) (lf 963877533915988008) (lf 14832378013) (lf 14832378013)) (node (lf 138001394393243) (lf 1144008873956327454) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 639585918440816648) (lf 1826911) (lf 1826911)) (lf 17114816747)) (node (node (lf 106113677893785) (lf 1026930679290298440) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 1135043457082949752) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 990869989521670158) (lf 7852564549) (lf 7852564549)) (lf 70927023841377))) (node (node (node (lf 7379454317793297612932) (lf 3375445) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468655) (lf 126455381098598) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 98415418048520) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 846773491532791856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 516119) (lf 954857689472204828) (lf 516119) (lf 516119)) (node (lf 16711950537) (lf 120952453627955) (lf 16711950537) (lf 16711950537)) (node (lf 9224480056518695862450) (lf 130849266335814) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572614550765582) (lf 136352529481848) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 558481542260146204) (lf 8855247895680004816936) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 8265145767599913156766) (lf 846751501434454024) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 114852565098911132447113276)) (node (node (lf 811043) (lf 1035945575126450262) (lf 811043) (lf 811043)) (node (lf 106115691421857) (lf 8855446063959214129210) (lf 106115691421857) (lf 106115691421857)) (node (lf 135255904018598) (lf 720660607472500762) (lf 135255904018598) (lf 135255904018598)) (lf 70926620958785))) (node (node (node (lf 97316511015049) (lf 3441003) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446959) (lf 1135012668878323776) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 78070694699022) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 1153018270220599344) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 9371810766343270563868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 130849266253875) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 1062971565098647632) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 963877534721294388) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 9371954888128416448552) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976450695248) (lf 999873890375827464) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 139104664395965)) (node (node (lf 15503532199) (lf 1080990367493259366) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 8855392028460266979400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8120999977) (lf 990876586591436826) (lf 8120999977) (lf 8120999977)) (lf 141304224686305))))) (node (node (node (node (node (lf 548871) (lf 141303956119745) (lf 548871) (lf 548871)) (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 8486529204579442917448) (lf 581699) (lf 581699)) (node (lf 8120770601) (lf 990876586591518746) (lf 8120770601) (lf 8120770601))) (node (node (lf 96767761850510) (lf 3375481) (lf 96767761850510) (lf 96767761850510)) (node (lf 61576946524206) (lf 1144024266179592264) (lf 61576946524206) (lf 61576946524206)) (node (lf 61579094270024) (lf 1071955127135223822) (lf 61579094270024) (lf 61579094270024)) (node (lf 62129856946257) (lf 1153018270220681264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 102815008792731) (lf 1026927927893983260) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 120952453726259) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 1153052355081388112) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 9150620980841263448104) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 8707854069482969071624) (lf 15101321437) (lf 15101321437)) (lf 9445872513899808129212))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 1116978479159509020) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416071) (lf 9372026969911710318676) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 846764695573987360) (lf 1941613) (lf 1941613))) (node (node (lf 14295670941) (lf 3506559) (lf 14295670941) (lf 14295670941)) (node (lf 132504104607917) (lf 1144040758854008934) (lf 132504104607917) (lf 132504104607917)) (node (lf 2007253) (lf 1112510064977739808) (lf 2007253) (lf 2007253)) (node (lf 7583965233) (lf 999902477678149692) (lf 7583965233) (lf 7583965233))) (node (node (lf 6241394717) (lf 1035935127282958366) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 8855473069064303984668) (lf 16711622809) (lf 16711622809)) (node (lf 123709890863261) (lf 140749501890640) (lf 123709890863261) (lf 123709890863261)) (lf 17249018041)) (node (node (lf 432380750814478360) (lf 963877535526600768) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 8523341871) (lf 1117009267364134996) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 846754799835119630) (lf 15504007331) (lf 15504007331)) (lf 140204578824415))) (node (node (node (lf 39585103151113) (lf 3522871) (lf 39585103151113) (lf 39585103151113)) (node (lf 26941189316623) (lf 1035920282936459304) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925325) (lf 9298240003512342544486) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167116) (lf 999887084515360800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429708439) (lf 126456924602470) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 8855464059666025971736) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 1153019922709741616) (lf 16711950551) (lf 16711950551)) (node (lf 2056437) (lf 1071977664975962180) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 1116999921246863400) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 8412724190796216795166) (lf 35738222026805) (lf 35738222026805)) (node (lf 4649011904371877396558) (lf 693629114774667272) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 2072701)) (node (node (lf 106113677861009) (lf 1144024269602144328) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221944865) (lf 8855392014166615818286) (lf 35738221944865) (lf 35738221944865)) (node (lf 134156258156770) (lf 990869989521752078) (lf 134156258156770) (lf 134156258156770)) (lf 70927023743073))) (node (node (node (lf 42884040613894) (lf 3359063) (lf 42884040613894) (lf 42884040613894)) (node (lf 131403519221903) (lf 1080959577745129518) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 990890333439754248) (lf 7449731143) (lf 7449731143)) (node (lf 4649083970762813587502) (lf 96762392510512) (lf 4649083970762813587502) (lf 4649083970762813587502))) (node (node (lf 10805780617) (lf 1026927927625547800) (lf 10805780617) (lf 10805780617)) (node (lf 1515671) (lf 1135001674567352348) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 130849266237491) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8121131061) (lf 1153042459476590662) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357582479) (lf 954870335063883822) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 8855301938875533361192) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 999873890375729160) (lf 1843297) (lf 1843297)) (lf 139105067180253)) (node (node (lf 3489988642) (lf 1026943873429831776) (lf 3489988642) (lf 3489988642)) (node (lf 106115557171361) (lf 8412724209487914467392) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040425) (lf 792718202181648410) (lf 6913040425) (lf 6913040425)) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 9482770506747171569856) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 1144052856904466556) (lf 2751782921) (lf 2751782921)) (node (lf 46184320770114) (lf 8855473093253559795784) (lf 46184320770114) (lf 46184320770114)) (node (lf 7449976939) (lf 1153006175592775706) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 1144031962760986710) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 98416626106394) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 103358791188540) (lf 7584210993) (lf 7584210993))) (node (node (lf 981871590655615122) (lf 1116999920441557020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 8265105201110486532124) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 122052099571763) (lf 68725987057755) (lf 68725987057755)) (lf 974951)) (node (node (lf 35736342749213) (lf 900827140340645946) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 9372026945722454507560) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321377) (lf 9445804897225986129928) (lf 15101321377) (lf 15101321377)) (lf 70927023726687))) (node (node (node (lf 4764852231) (lf 3490079) (lf 4764852231) (lf 4764852231)) (node (lf 12550791331) (lf 864777999537930270) (lf 12550791331) (lf 12550791331)) (node (lf 44535120437257) (lf 8855464099248444571744) (lf 44535120437257) (lf 44535120437257)) (node (lf 558507933760831588) (lf 990879885126303776) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 954862087250788484) (lf 107212988088350) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132503030800529) (lf 1135043455203901560) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 846775148047990832) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363505) (lf 120952453644356) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805813403) (lf 1144021518340046878) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051482) (lf 9150666010240467468316) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103053652125) (lf 1112518865097424988) (lf 139103053652125) (lf 139103053652125)) (lf 8389615675)) (node (node (lf 123705863954589) (lf 1080971125838446656) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 1144037462198173792) (lf 12953575583) (lf 12953575583)) (node (lf 7315693667) (lf 78070694838286) (lf 7315693667) (lf 7315693667)) (lf 9445881521099734106302))) (node (node (node (lf 92919001391241) (lf 3506491) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060943) (lf 102266125287482) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 9372063014101892137072) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 8191345248612301635616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428900450345598984) (lf 138551552508028) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136882) (lf 774711505353768988) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868569) (lf 4698177587) (lf 16711868569) (lf 16711868569)) (node (lf 2056439) (lf 1153043558988234820) (lf 2056439) (lf 2056439))) (node (node (lf 52231030448159) (lf 107214867365946) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860061) (lf 9372080983420424912926) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 720650712538939400) (lf 123710025162911) (lf 123710025162911)) (lf 70926889492541)) (node (node (lf 7084274890716363292816) (lf 1035944475614822484) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 8855301945472603127860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913024071) (lf 1152999578523009038) (lf 6913024071) (lf 6913024071)) (lf 70926889590881))) (node (node (node (lf 113811198828687) (lf 3539287) (lf 113811198828687) (lf 113811198828687)) (node (lf 16040583343) (lf 1008908580776837178) (lf 16040583343) (lf 16040583343)) (node (lf 7449731087) (lf 1153057303420731400) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735759) (lf 1071953475719954480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253513) (lf 1135014318682636312) (lf 1253513) (lf 1253513)) (node (lf 1466519) (lf 8855220867485170778140) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 140754065293380) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 7852564565) (lf 1071986461069115462) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 1080971124630487086) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399599773) (lf 8486403086197690269736) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 74772159971336) (lf 70925010329681) (lf 70925010329681)) (lf 141304224719069)) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016393) (lf 84667093516314) (lf 8121016393) (lf 8121016393)) (lf 141304358969537)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 335881) (lf 810733704497758236) (lf 335881) (lf 335881)) (node (lf 3763523143490488295490) (lf 9298239987019668127816) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 16040960235) (lf 9445795899922336022554) (lf 16040960235) (lf 16040960235))) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 132503030849705) (lf 1117015862554853472) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287651155091538) (lf 806241101060374560) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8657969261) (lf 1062952873400762428) (lf 8657969261) (lf 8657969261))) (node (node (lf 1286173) (lf 878297595452440606) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 8855446047466539712540) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 129754385449040) (lf 68725718556701) (lf 68725718556701)) (lf 2023655)) (node (node (lf 53330676293663) (lf 1026927929907249210) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 1144016571477246010) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 720654010402734094) (lf 141302345474209) (lf 141302345474209)) (lf 115457138711704186634616894))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 128655344107682) (lf 1116979578671136798) (lf 128655344107682) (lf 128655344107682)) (node (lf 647235) (lf 9372026976508780085344) (lf 647235) (lf 647235)) (node (lf 68177238007908) (lf 1153009474127560736) (lf 68177238007908) (lf 68177238007908))) (node (node (lf 2080579607) (lf 107214464483380) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497287824) (lf 8855139800492854706200) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967038163) (lf 98418102419504) (lf 14967038163) (lf 14967038163)) (node (lf 1153054011731837104) (lf 140746078863428) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14832345243) (lf 878307491728326696) (lf 14832345243) (lf 14832345243)) (node (lf 12819341499) (lf 9372062967922403770396) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811278492) (lf 1153057309192093790) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16980599019)) (node (node (lf 123705863954577) (lf 954873085252239432) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325179) (lf 1117019162968784998) (lf 17114325179) (lf 17114325179)) (node (lf 958565) (lf 1071934784022282254) (lf 958565) (lf 958565)) (lf 2105473))) (node (node (node (lf 6198790635083801870468) (lf 3440961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 117659288076374) (lf 11879702695) (lf 11879702695)) (node (lf 15906611405) (lf 806229004821676040) (lf 15906611405) (lf 15906611405)) (node (lf 62129856929839) (lf 9445732852826087604256) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330428900450345598984) (lf 878294296514854936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098981675520925874) (lf 8486258964412544385052) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852233) (lf 12013142084) (lf 16711852233) (lf 16711852233)) (node (lf 2056371) (lf 120952453726278) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 125357413204068) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 1035922483570327592) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 792708305905909768) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792889672658419772)) (node (node (lf 8265006124671490523280) (lf 1144030866671910996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268019740704) (lf 9371846811632964010042) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 135255904018658) (lf 9445795893325266255886) (lf 135255904018658) (lf 135255904018658)) (lf 70926889394241))) (node (node (node (lf 927837191354318991) (lf 3514795) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450033) (lf 1008911879311720512) (lf 1450033) (lf 1450033)) (node (lf 130856783569038) (lf 135799216046094) (lf 130856783569038) (lf 130856783569038)) (node (lf 9372026984762366017710) (lf 999895880608301104) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416458905) (lf 878297595318222876) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 8855274910680699322396) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 16576544838) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 1062970465587003472) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 8855392010868080934952) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 1071931485487415304) (lf 53332555735073) (lf 53332555735073)) (lf 141304224522429)) (node (node (lf 11342766243) (lf 1117018065000661092) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 9298276011418640646208) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584129097) (lf 1062934181703090202) (lf 7584129097) (lf 7584129097)) (lf 141304224751857)))) (node (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 954848892573876252) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 9298185950421209350228) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 792721500716531744) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147990681) (lf 3359103) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766697) (lf 1080989264559079524) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 87966299349024) (lf 1745107) (lf 1745107)) (node (lf 70926084186161) (lf 999902477678067772) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 4093878299) (lf 954870333990141982) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 8486529180390187106332) (lf 12953526425) (lf 12953526425)) (node (lf 558499136593887260) (lf 130853897093200) (lf 558499136593887260) (lf 558499136593887260)) (lf 8658034745)) (node (node (lf 53330676293657) (lf 1135014320964337722) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 1080973873275338824) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 792711604306575374) (lf 15504023779) (lf 15504023779)) (lf 141304358985919))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 837761899331797032) (lf 15906349229) (lf 15906349229)) (node (lf 58280156708930) (lf 9150621013826612281444) (lf 58280156708930) (lf 58280156708930)) (node (lf 139104396091565) (lf 1062937480237989920) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838659591) (lf 116561319952468) (lf 5838659591) (lf 5838659591)) (node (lf 417827) (lf 8265006119719660945432) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 999895880608145456) (lf 14430150857) (lf 14430150857)) (node (lf 958547) (lf 130849266335812) (lf 958547) (lf 958547))) (node (node (lf 121508719763613) (lf 1008913530189774888) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325083) (lf 9297942726354516951070) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 639585919246123016) (lf 69825498701911) (lf 69825498701911)) (lf 17114816731)) (node (node (lf 123705863938201) (lf 1035937878545055816) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 1144050656337707128) (lf 1581121) (lf 1581121)) (node (lf 134156258156770) (lf 999877188910628878) (lf 134156258156770) (lf 134156258156770)) (lf 70927023841345))) (node (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524477583) (lf 131952939237488) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 135798813392904) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 846773491667009584) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1253527) (lf 900827138058944536) (lf 1253527) (lf 1253527)) (node (lf 93696104730989123072213014) (lf 1008900885000749084) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 120958292295748) (lf 15101141145) (lf 15101141145)) (node (lf 2007157) (lf 140746078945350) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615255) (lf 138551552737404) (lf 88521357615255) (lf 88521357615255)) (node (lf 558481542260097052) (lf 9297969753449839362088) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 9371954918371161194654) (lf 846751502105542664) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 114852675792886373586534460)) (node (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 9298239979323086733370) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 720660608143589402) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 70926084087873))) (node (node (node (lf 97317584773263) (lf 3359091) (lf 97317584773263) (lf 97317584773263)) (node (lf 62126769446953) (lf 1144019868133081152) (lf 62126769446953) (lf 62126769446953)) (node (lf 504455940260085832) (lf 78073312182286) (lf 504455940260085832) (lf 504455940260085832)) (node (lf 9372022478413690945710) (lf 990888681219424304) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 261225272941174802) (lf 900827138327379996) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 1515577) (lf 8412616103305648078876) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 130849870561350) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 1071978764487606352) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 8486529186987256873000) (lf 139101174472861) (lf 139101174472861)) (node (lf 12986944728738600452128) (lf 1062924286098538504) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 139104127525053)) (node (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 9298113886230101524552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778593321) (lf 999883785980395546) (lf 6778593321) (lf 6778593321)) (lf 141304224686273))))) (node (node (node (node (node (lf 286739) (lf 141303419248833) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8855464086054305038408) (lf 1728707) (lf 1728707)) (node (lf 504459240069988392) (lf 999883785980477466) (lf 504459240069988392) (lf 504459240069988392))) (node (node (lf 792721505079378056) (lf 3408249) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61576946524200) (lf 1008922874427998292) (lf 61576946524200) (lf 61576946524200)) (node (lf 5839167571) (lf 806241100657721370) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 8191345257408394657840) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008776339) (lf 1035935127148740636) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 8412670146501176623132) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 120958292295760) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 8781650099156684619868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 9298194933431208296488) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490653) (lf 9445723832432693313544) (lf 141302345490653) (lf 141302345490653)) (lf 9335178535360133824700))) (node (node (node (lf 4764803079) (lf 3490077) (lf 4764803079) (lf 4764803079)) (node (lf 101166882300040) (lf 1134992877669023772) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535120453641) (lf 9298276022413756923988) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712165) (lf 8117414157129253093408) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 810733705035399300) (lf 3539327) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030833297) (lf 1117024658647875696) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443482325) (lf 1112511164489383968) (lf 16443482325) (lf 16443482325)) (node (lf 70926083956785) (lf 1062952873400860732) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51131384602653) (lf 1080971123556745246) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 9150620974244193681436) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 140746079264848) (lf 139103322218653) (lf 139103322218653)) (lf 1153058410315284664)) (node (node (lf 88521357631641) (lf 1008913531800387648) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 1135023665873649748) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 846754799969337358) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 140204578693311))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 1116985076229275688) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695939) (lf 9298276032309361573990) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167084) (lf 1062937480238071840) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7895918115861830975622) (lf 131951059927107) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 7895918118056491204636) (lf 1466515) (lf 1466515)) (node (lf 15101255833) (lf 103366106054716) (lf 15101255833) (lf 15101255833)) (node (lf 2007267) (lf 1153042459476590660) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 1135014319756378152) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026781) (lf 9298194927933650157598) (lf 35738222026781) (lf 35738222026781)) (node (lf 3542202753600629358622) (lf 9445426594857286320136) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 70926889607277)) (node (node (lf 123705863905425) (lf 963886881576763476) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567473) (lf 9298194936729743179822) (lf 70922862567473) (lf 70922862567473)) (node (lf 16376496357) (lf 999877188910710798) (lf 16376496357) (lf 16376496357)) (lf 70927023743041))) (node (node (node (lf 42884040736783) (lf 3408215) (lf 42884040736783) (lf 42884040736783)) (node (lf 11745419407) (lf 864790094165835828) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 1062947927477813256) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735787) (lf 990888681219326000) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416458905) (lf 1035935126880305176) (lf 12416458905) (lf 12416458905)) (node (lf 2023609) (lf 1144008873822109724) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 130853897093188) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566565) (lf 1062971565098647622) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326807) (lf 1008913530592428078) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665325) (lf 7822320299542938452008) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051153) (lf 1062924286098440200) (lf 53332690051153) (lf 53332690051153)) (lf 139105067180221)) (node (node (lf 6711214114) (lf 1035951072684589152) (lf 6711214114) (lf 6711214114)) (node (lf 106115557105825) (lf 8855446067257749012544) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098343) (lf 846761396904886298) (lf 8121098343) (lf 8121098343)) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 9482770506746634698944) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 94568201715736) (lf 3825606697) (lf 3825606697)) (node (lf 54980413792322) (lf 9150620998433449492552) (lf 54980413792322) (lf 54980413792322)) (node (lf 7449960547) (lf 8191345245313766752282) (lf 7449960547) (lf 7449960547))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 1026943870007279712) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 135800021450778) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926084202577) (lf 103359462277180) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 981886983952629915) (lf 1135014318951071772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 8855401011470265925660) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 122053777408080) (lf 68725987057749) (lf 68725987057749)) (lf 974935)) (node (node (lf 53328528793629) (lf 954870335869190202) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 1080959579624177710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490593) (lf 693632412504244238) (lf 141302345490593) (lf 141302345490593)) (lf 70927023726655))) (node (node (node (lf 4764917767) (lf 3408175) (lf 4764917767) (lf 4764917767)) (node (lf 102266259734690) (lf 963857191340261406) (lf 102266259734690) (lf 102266259734690)) (node (lf 4899512329) (lf 9298185957018279116896) (lf 4899512329) (lf 4899512329)) (node (lf 61579966890084) (lf 999887084515262496) (lf 61579966890084) (lf 61579966890084))) (node (node (lf 954862087519223940) (lf 107213659177000) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132504104607889) (lf 1144050654458658936) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672278) (lf 1112492473865175088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347121) (lf 122052099489860) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914654638235) (lf 107213927809064) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751533025091634) (lf 9298239962830412316700) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344076) (lf 1112519964609069148) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8523833403)) (node (node (lf 88521357598865) (lf 1116999922857476160) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 1035953270164340836) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 990869989521653774) (lf 7852630117) (lf 7852630117)) (lf 9445881521099733975230))) (node (node (node (lf 110511187435657) (lf 3522875) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567662002214) (lf 105564660170816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925315) (lf 9372081028500401651824) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 8707854082677108604960) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261025489527685128) (lf 139651064135806) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12685090997) (lf 6862945485923151052828) (lf 12685090997) (lf 12685090997)) (node (lf 15101239497) (lf 12013060164) (lf 15101239497) (lf 15101239497)) (node (lf 2023651) (lf 1071986461069115460) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 107215270019136) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 900814494748966952) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 9445453616455050592264) (lf 140202833862815) (lf 140202833862815)) (lf 70926889361469)) (node (node (lf 8264866511433774596240) (lf 1080980471888609364) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241712) (lf 9371846808334429126708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927751) (lf 8707854072781503954958) (lf 7449927751) (lf 7449927751)) (lf 70926889590849))) (node (node (node (lf 783713206245908614) (lf 3375457) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040452239) (lf 1080966174814896186) (lf 16040452239) (lf 16040452239)) (node (lf 16040845519) (lf 806232303759261710) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 1153018270220582960) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1515673) (lf 1144021517937393688) (lf 1515673) (lf 1515673)) (node (lf 1564839) (lf 9371729701549977747484) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 5369282611) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 1153051255569743942) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 8855337967672552390696) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 990866690986786824) (lf 53332689952801) (lf 53332689952801)) (lf 141304224719037)) (node (node (lf 3154452519) (lf 1144037463741677664) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 9150666030031676768320) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121016361) (lf 84667764604954) (lf 8121016361) (lf 8121016361)) (lf 141304358904033)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 3288670217) (lf 837755302262030364) (lf 3288670217) (lf 3288670217)) (node (lf 3173191301036161646598) (lf 9372026963314640552008) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 15906726115) (lf 6936768493214165762080) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783057) (lf 1135030261064368224) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531287650685304900) (lf 1112492472791433248) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7584194641) (lf 1071960072789721148) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214830107) (lf 878300893987373086) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 9150593952646429409308) (lf 12416622745) (lf 12416622745)) (node (lf 432396697558745116) (lf 129750358917200) (lf 432396697558745116) (lf 432396697558745116)) (lf 2023639)) (node (node (lf 35736342732825) (lf 1035935129162006586) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 1080969475228827712) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 720654011073822734) (lf 17248821409) (lf 17248821409)) (lf 115457101795695841518534718))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124066) (lf 1134993977180651550) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 9298276029010826690656) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 87966299504672) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838675991) (lf 107214867136570) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827363070096) (lf 7379454317788934766616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 98418102501424) (lf 14967038103) (lf 14967038103)) (node (lf 140753663541424) (lf 120952453726276) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 121508719730843) (lf 900827139132686376) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 7379454321087469649950) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298154428528259072156) (lf 1071986465699643500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980599003)) (node (node (lf 123708011454623) (lf 963880284506996808) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 1135039059036438640) (lf 12819226783) (lf 12819226783)) (node (lf 827461) (lf 1152999578522910734) (lf 827461) (lf 827461)) (lf 70927023841401))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 123156846215264) (lf 12819243183) (lf 12819243183)) (node (lf 15839494349) (lf 806232303356608520) (lf 15839494349) (lf 15839494349)) (node (lf 69826572574823) (lf 9445795903220870905888) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261038684137005064) (lf 878297595049787416) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516153) (lf 8855193845887406506012) (lf 516153) (lf 516153)) (node (lf 14295834777) (lf 7986610244) (lf 14295834777) (lf 14295834777)) (node (lf 1859763) (lf 122052099571782) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 126456924831846) (lf 52228882882575) (lf 52228882882575)) (node (lf 288263915149099036) (lf 9297942731852075089960) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 140202699514015) (lf 792708306576998408) (lf 140202699514015) (lf 140202699514015)) (lf 114852675792889672658288700)) (node (node (lf 1335331) (lf 1008923977362178134) (lf 1335331) (lf 1335331)) (node (lf 96718788228420168508112928) (lf 8855392020763685584954) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1108016365720846502) (lf 6936696432321592819738) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 70926621089889))) (node (node (node (lf 927837191354310790) (lf 3539297) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622121) (lf 1080969473349779520) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 98415820718094) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 1062946276331012144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 878300893853155356) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 9150422815860589019164) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 135804450734150) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 1071977664975962192) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 9298113868637915480104) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 1152996279988043784) (lf 70925010313249) (lf 70925010313249)) (lf 139104664527069)) (node (node (lf 11745435815) (lf 1135032463510175844) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 9372062987713613070400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584129065) (lf 1153006175592677402) (lf 7584129065) (lf 7584129065)) (lf 141304224751841)))) (node (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882300070) (lf 1008892088102420508) (lf 101166882300070) (lf 101166882300070)) (node (lf 44535120453701) (lf 8855473099850629562452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 8117360113933724549152) (lf 1958123) (lf 1958123))) (node (node (lf 14295474329) (lf 3383707) (lf 14295474329) (lf 14295474329)) (node (lf 97318390276241) (lf 1080990364070707302) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 98417028759584) (lf 14832804051) (lf 14832804051)) (node (lf 62129722499121) (lf 1062952873400778812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6241361947) (lf 963877533244899358) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 8855464061865049227292) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 130849870561360) (lf 139103053766813) (lf 139103053766813)) (lf 13872528070710259515448)) (node (node (lf 288248520107065368) (lf 1144021520219095098) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 4228341791) (lf 1117002670294368328) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 792711605111881742) (lf 15772459235) (lf 15772459235)) (lf 141304358887647))) (node (node (node (lf 21991843241990) (lf 3408183) (lf 21991843241990) (lf 21991843241990)) (node (lf 130304812916909) (lf 900812294115098664) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695949) (lf 9150666049822886068324) (lf 1695949) (lf 1695949)) (node (lf 132507057627309) (lf 1071944679626948640) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 117660831580246) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 9371846792941266337816) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 999897535378866224) (lf 16711868629) (lf 16711868629)) (node (lf 1007699) (lf 140746078945348) (lf 1007699) (lf 1007699))) (node (node (lf 14832607389) (lf 1026927928699289640) (lf 14832607389) (lf 14832607389)) (node (lf 16845856923) (lf 9371846796239801221150) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 8117206978352254140424) (lf 53332690001951) (lf 53332690001951)) (lf 17114816699)) (node (node (lf 106113677893777) (lf 1080973874818842696) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260913) (lf 1144052855360962684) (lf 35738356260913) (lf 35738356260913)) (node (lf 134156258156770) (lf 1062927584633339918) (lf 134156258156770) (lf 134156258156770)) (lf 70927023808625))) (node (node (node (lf 7379454317793767399556) (lf 3424597) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403519221927) (lf 136350985748600) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 98415418064904) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 8117414165925346115632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88520954929289) (lf 954870333587488792) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 1035922482765021212) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 122057803939908) (lf 16711950489) (lf 16711950489)) (node (lf 8389599349) (lf 999920069864292422) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615247) (lf 139651064365182) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 8855274917277769089064) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 74771488866312) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224768237)) (node (node (lf 15235080355) (lf 1117010368419266646) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 9298276008120105762874) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145509) (lf 8117288053041151606810) (lf 7584145509) (lf 7584145509)) (lf 4759827492747350900800))) (node (node (node (lf 97317584773257) (lf 3391859) (lf 97317584773257) (lf 97317584773257)) (node (lf 35187660800040) (lf 1026930675867746376) (lf 35187660800040) (lf 35187660800040)) (node (lf 52781994590280) (lf 135799216144398) (lf 52781994590280) (lf 52781994590280)) (node (lf 1974385) (lf 999895880608383024) (lf 1974385) (lf 1974385))) (node (node (lf 405340461017030674) (lf 954870333855924252) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362543157) (lf 8486403079600620503068) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 135805658841158) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 1153043558988234832) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103915996946589) (lf 8855464068462118993960) (lf 103915996946589) (lf 103915996946589)) (node (lf 12987084341976450695200) (lf 1071931485487497224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445872513900345131228)) (node (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 9371900862525073948744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098313) (lf 1062934181703106586) (lf 8121098313) (lf 8121098313)) (lf 141304224555201))))))
set_option maxRecDepth 524288 in
private def p32644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf140918285048601cc00a903aa09b117c829503d88c2117c22e8459207a41346e08dbf1b7a370c6d390451b7610e4804504da09a40b474f504d88be40f422e84590872413481f90551ae635c482cd0091add415e1378074a0ab117c22e903d20aa117c22c9053205a3b8481a847704de01dc0119020a0ab11648299055208a40c282ad02d1ddd414e8168eeca09b40f482650518c3e114a827c4f70abd413613a8459208e0f141428243209701d403b9049806202226b8cd711aea35dc822c4f70f3e4112823c45d08be116421c8e411c7638fc80c879f1c7213dc822c5870abd410e10b8286a083024c3c4503f806201e4038503da05a117c2308eed1b7e3a7c1e38e9f08b20a1412180770026005481d81150252047477087891bfd40ee1ad83272073187c11b50378a06043281ac437206704a428c5031887218c4773502f887218c471e502d887218c2815c7170e26158a23cc477086a159429a853308f240a6246840ca04f110c21f90258e2e1c4c2ac502382f60ee403b501b81fe0004021500b84ca01ca7fbc16b200111e680d900b1fee116c22e847908ee117c21c8565088610fc7588eaf1d663ad42bc8e2902d6157c2ad87a9096e408c038807700fa090c73186310faa0a12811cccf19a2008c01880391abe0bec07a90211cc601f41f681d2a0430844021501f8672043a80ec74d0c61406e22d84611b5540668048e3ca02f05ac0ba8ddaa02b02a41ba80aca017402c7fb845b08be118421b8565088610fc6d58eb30f3e157c0a1816b02ea38a46f685751d5a045c8088e8d0eea404e251813f0a654046222843f06860404193826f046619e4356824090571ab433c40b98202040c05c882b02b5403e3cf855e8ec71d8c3b786daa01b084c141500b9fee116c22e847908723cac77350098ea218c2803c3e307e20bea802c2c7058a007a801c0ed0111400613780769fff045425185329ffb03240ce805b04120a1a7fdc8130cde20327fcc26f00e53fde7fb845508b63ab422d85731d693b3676685731d813fde22d845d1d5e115422d84610aca110c21f8ff70f3e157c6d58ead02d615d47144ff788b6117c7594ff582d6156a7a8c4551ea13fce0b2816905f515862ba84848abb1584224855c9fe3112c228855a9fdf19b433384529f231c4c1da8f908f5f1c4c3d7436f86de1ce43c04fed864608927f5c2e505c2061a7f4c5890a693ee61d783f6913b3ee444e4f959f2a0b327f3c4eb09ca1fa47f2c6f70e4d3f8e1d787f107f90cc615d80fb06613f8615d83309fbf21447eec89f11391c9e38883230e4d3f6e27a815501fd3f6617883fc9faf06fc1fd485790ae216444d4fd581da015a41bc88b106d211e44f8846906b0ab40424815902a20d41664fd38e26152c3d782f109713e767ce82cc9fa31c443934fcf8d4e1a743488f009f9b03cc02b4f8b8e223e2a7e5c0f303a13f2637d86390efd3f1e07480a69f8b1c441918f8a9f871b4c3c14f5f86360ebc15583f690cb028c298483b9f722192415c2dd1ebe20aa40cc81910750b3615c82cc9f831c4c39987aa9f7f221c7dec89510b93eee7d580d29f2f1c547cb4fb9913e22127dbc31307ed3ed679982cc9f6718f43c24fb190aa222644588889f5f1bec3c14fad81aa3eae40b888c9f531ccc3c0457d9f26221a0c1c8250afa206443b417f82fe0bc40c14fa7854e1ae27d2c6ff0f053e8e40c88569f1b3e3406a4821911620827d0c7110dea3e5c17187269f3f1c4437c83190e4d3e767cc80d090fb225440f481b903621f43604f9b9ef220727cccf93103d3e5e2ce85d89f2b214c7c9c89510693e4639f87ae907b206c41e82dc9f1f0344798c2dd1e6220727c6c821111621527c5c6f30e4d3e2636a82fa9f0f1ccc36d43cd90a20f327c2c41f18bd208e06382fa902f205c4114f8385861c4c39f86da85ab0b0416a4f819cd61d2c7334f7f81da016a7bec39d1ef71cb4197c2bb065d3de644f88649eef1ccc3d64f758b2603a47b9c13b03a91e2627e810c8f0b1e2436287849ee31b442df45c78dfa1e1a1eac39707aa0b7479888508b831c540ff85a50bad0ffe2e086c70b8d0fee1ff82e107f53dbe5f68c350fb230e27b6c2e105de088a7b5cbef18961ef46264f6982c63d9e049810c9ecb1c042de43ef8fe60ebc3d743e187de0f8417d4f6385de0fda259c70f0965094612882dd1ec320c47afc88b1081089e0fd85da8443088417182269ebb080c2ce85d69eb710a47a14f5984b619da7abc5b10c5d3d5620185b9081d3d4e0ff81fd0ced3d4630d84529e9f18542294f4d81ca029a7a5c4ff0db50cde19b816102153d2612680649e8f140c2294f458422108c7a1c02700853d0610985b703cd3cfe12c80729e7b0c8410f4f3b863a0ff279cc4af0d82219c79bc89510fd3cd6343862e9e670b744198f31913e20f2797c02d00c93c8e1dd87331e453cb606f82fa9e5716cc3174f2985b20b6c1e84f278a1e1ba43ab487390ea21ca792c487095d3c8e389854f0fca1eba790c71503f60bea78fc3b50e7e0d0278ec47300ed3c6e1cc819507a93c6638986710bbb080c2ee4f179e2e310c2fb8b849e2f177c2f28b889e2b177c2f18c129e2707ec2eb4f11897203042764f0f83f61762786c29f048130ae386870f18552f061ca839717813c2e17f8345079d2aee17f83091575) (ReplayFast.packedGroup 6 0x3bcc8048efa84a7345c21a846708b610e41298dc520123722129c43508b6119c68b8e3f078a119413a84591a2610d422d8d1708ce38fc23284391fd2050c0ba90091a1234141298e049fd310d422d84651a2e3fa413a845904de412a416c87510593fa621c90091ded38fe21c8e472012390a68bc4351c7e345a7b0d0411c1538fe2b2846708b609d47b0858707f638fc6e48d97010a373409183c514321d342938a7a9c7f15947b0858708b609d422c8e3f1fd13d86233846308b609d422c8dc71c8a38fe09183c5050a068c12181432095345e21a8f6108ce116c21c8e3f1a2e3724776d01d1b9938fe231845b08723bfc80e8efa9a2f1194233845b04ea116427b8fe9078a38fc689cd131a2e0a141218eed209538fe232846708b610e471f814302ea40746938d2304a6383271fc3c504ea119422d84590872412c2af901d07f63c143378e3e9fd310e4723901d1c953d8621a846508ce118c22d84591d3e344c77d8d171b923c0472390451ddb050c0ba8e0904a704641e28437050a0a1c07f8101033e07bc1ce808d061a0b747b082529d3f10e47954e3f84822e5a21ac4351d3e14a47464e3d8a1e2a4a434c88b10d13806204862108a537ee31186210db535c600a822e99fb09bc829487d89ee3fa221ad02f08b210d46b8846108be117443e8cfd207a37ec0b5903f20b211641378077004610c48104dfb887241ca6b8ced90ea23b5243ed02f086a09d422c843708c2117c81e887d078a048c142824319fa4204825814302ea11e42ba8dfb20ba040267ecdbf0ea236ea43ec439203238e223cc3c5034510d6817843508f221f467e8ed90a523aaa67ec74508ba3b9c3a68eeb0b2a04ec251853899f708dc00a807690fb1d1427b8589027614d223cd089086a10e423c90008a5310e47ab447988b2118422f887d08f236fc776816b20ad11e623084390a5221f42c4845902d640fc23c811501d2073a43ec45f08c2116443e8dbf1dda05ac03c90451ae63bbc50dc3c7208521f622f84610b12110c817874508b21d3443e8dc11b86403c3cf81a90366156429984bf101921f6817858908861d1403c8fff08f3116422f853b205e1d340b58d7108f2410a292c327046d11e622c8589088605ac2af902f0e9a14ec222874507860d241df887d00ee00540118525208a340475a842d090a11e40988f1f046d149622f8eb30a4a10b4105804290fb14ec1218283041609bc292c45f08c2110c0c4843719f633f475980b9085a3804242813108f110d621a908888ef0c4c1fa44358a4a40bc3a284f7086a3b643a68e3f1db910d6292827508b2118422f8a1b086a36fc71e8eed078a11dc044887d20ae15e40a181a288ef38f42308dbf205e1d140189034886b118450d845f09ee1494817874508b210d43a6904710fa36546e08dc3078a161c822852f028612340d18477081a36aa43ec461143613dc817874508b221f41e282850486405c03a5047a05e1d34292874504ea02140448031206a21f271fc5871c7d40d61e28461143613dc22c8285048601dc80bc1430346159471fc4a30a5d21f622f90471c8238fc2c390168a4b10e429284612001149621c852521024002292c87d0872400450d844508b210dc22f85251b7e3bb482b814302ea37fc137810100e60c9c813c015046d286e81a81231b29149681784430e8a1494511908504ea11641e28a1907f6201c3f88533143e156423b84bd1435149621c85250a533d5c6d545258a4a409c294845f04ea116484283c520fe415c0a1817b02f209bc0398013001600e484380ad0192067a843c2c105f60c4c1208a4e90fb21f4844508188ba421c773487d887221f4800d0811db121f613a8085206a21f40448031088640bc3a28459200238f41e28479050a068c121814300ed400622f8275010a40d40448031205e1d34800907e90fb21f4844d0891db21174773508988724204843c43908ba3d5c7575083a0223b6c2348ed6a023117c22e8ee890fb045413a8085011200c401d850b205e116421b843520223b6471e8eb1078a0a14143824300ee050c0ba819f034637fc186847701fe1034046808f0dd21254069885d90fa2172808c275010a0224841907f205e1d3408a8031200310e4800814302ea421c8088f571bd9421e21c8f571d69404621b879f2021421621c8f571c51400622c9000a10710e422f90819eae3aaa83fc4391eae3aca83ec13b0a6141ee00d8452a0f3140c087507783c208da807c58f201d41d636386d10f0d41ce77390091dbd416621c90591ae541c639c8236a0df1e7c33c506d8de61e1a835c45320d3102436d4b5d96c20d145ae5067863a0fd2832c5690a31418e16481eaa0c30c6c1fb502fa05e40b476c503d88723bb48048ee2a077140c0895035a06a05d4091811d1bb540d608a81230252047471c90411bb540be21c8461205e18c46df50318192029a817d03d08ba40bc0b59030a05f10e481786311d3d40be22e9031207640f40ba902f078a40f40a18439024641843188ee10aea40d2830c43920c218c46ff5061887210dc3188d7300420d7407f819f0592022c06484a30159417e080826f20bb0c9c82dc61f20ab090411950538c3e19e280bc4f70286116421b901704de414c0808115094614c2829c327209b187c11b801d08a540ee01d904d04ea1164044902d1c7a)) (q (ReplayFast.packedGroup 6 0x10847aa511b805a119c88cc14500c53d1e30f8f46a22f09541185115814e1c1405451138e720d02888c16b08e240fa887c07908e609c47f9903ea21b01e40188ff988e63fe2885c41d21b5442625180aaa20f165429a510588ca173c20a46198c32440e30b86daa203029c84280a8a1ff08ec80b50fd83c2170a87dc4190486172433b50f9891a2252831c48d0816418c05550f78bf22b6287ac26f046d43ce283833f022143c62358f10a1df08ec32450ed89b20752825c46b209502c60418221147d02ae058800d015543ae12190e98c3608ec11850e781ea0752872c15f00ed438e28286da9c7f115432284fb8eee1d9427d8e3f0db53a6e0af909a9d1f0c8c10f487580423f32309ce9b21863a3a0d3c8750c25059603c8031034e05a40b290e19e2a015286fc45521bb1dc432250db8b6e103a86cc7450c89435e40988110e661eca86ac3b50e7e1eca841c4652105434e21f844b0c914346038803705f5433e236909ea19b03cc02a50cb8116040a864c4710abd431e27981029e5b13c428b40f181e23cb2862c41d1f99430e2db90c18842103a85fc5b7085e103a85ec3b1086942ee37e8782a1731e7c2ac50b78e820d0285ac0031e8142ce2c98534a1630bbc10f50ab804a42aa857c74b0d3a18d2856c01300ad42ae108842f00853d1e2378f46a1531d2c34e8630a14f1c0c852c31705a9428e079805ca14340d402a509f804a3d2284ec3f300fe074a84dc12d1ecd426633e855d212f1724254841aa12b13cc0805093899e0752848c3f30d5a0ad2847c84f114d423621d8518a11704b480e489f8a06227a844c00703cd421e3cf880e81bf037c78a50858e0a0b52841c5cf0831420602f8f2ea08f0f7c823505980fe4162073c02500c5036606c80e705f541fe03e826508e601d2822c8570ead407604980a8a0330934797501182aa3f6c807c00100c53c9600c80a69e2b086410d82fa9e2300940324cfb88e633ea294c6cd0a513c2e38b8f109ddb116c80e4cfd88b6406244fc46f201d2256201840c8823100c208440f8806103a199c2bb06650cb615d832c895f1c3c25748938e1e3c9238fc7090e3d12c638784b08f2b1c2c3ca47918e161e423cbc70b0f2d1e4e38587928837101420d4415880a105220cc4050831222e2f08f14882f101420b4883872a3c2a43cc8791dd922062398cfc90f3116c808485988de4112427c859109d209642c882490eb222c43c48419116210242fc88b10bd21ae43a886a90c321d4430482790ea209a43fc89510fd210e44a884290f722544494849912a2122414c89f10511b0644186c090f32204360461390f6184a421c8790c250b7642182dc9083210416e483f907e0b72797c4671e5d3c3e38a8f0e9eef1c4c7bb4f5f8fe23d7a1f7c71307dd3d7638a8f5c844f1c541135077885e3d523d5c7130f552aee1858aba8f671c4c3d947ad8e261eb2245c40709151ec638987b08bb31c542ec45dd8e2a17722eac7150ba93c4e38a8f128baf1c542eb45db8e2a176a2d3c4090b4d12e638b84b884e311cc1384f1f8fea3f12615c709185508ae00c822b022113ee27d8f1ea0e7057417d505d80fa039468b821b04323fcc82e81cca0db10fc224853084bb097417d4ff588e213dc2c48ff4a0bf099433b500b88e6402a82ecff300fa0f7c14882fb006e01ba82cc0f303a9415e2d98634a0970554031504787da40d281ec739046940d6019803505f540be23784f70b12156a816c41f09011e260988788a03b10942405019884e12027adc2151eb5017e121823080bb0174005805ea02f187c12d8230a0031d4428c4f3785ba1b0479b883e84e300e413880729fff1bec3c34fe986263d8618e80a69e3f13e436d4eeda106118c2328efc9d4f048c08e8ddc908b0b7442c88449d4b203c83688109d233a4409081271bb93a4672181191c09389e31090769bd70bec01c826700ed375e6eb8117024a37aa6ebce27023e375a71fc40708a5383e748874b1d31377e1618f1e9b53269c4d987c1135d357608e81291c1d347e39e87ae9a3709ac17d4d178062008402a434185860ecc1a04c7f824631fa689c26f1e3931fe094811d1bbd187610981e68a531b4430e85d90cf911662bb8518886b0b0c1a043c384de187c1184253859202b2105c6230db502e621a80b904a6116c22c84671b52118c752816b207e085c6ae40b984a610d4233846308b602e46e38dc90416058c6c8811d08b6119c2318dc708ca372c0b18d91028610e4318874d1b9a1e7c63f8459086e04041938349050a090c689420b886a119c22d80b91b9211946e584631b8e10e410590091b89082e22c8439208a3bb205cc253086a118c22d80b90416050c0b5815f1c0e047413a843720bd0efe30f823284171164129903f086a116c05c84630872082c6bd8d7d077e40246bc43bf88b240fc21c9045203a3602105c217086902e6232846308b610e47808efd02d6402477b80b9022a04747b040b98872116c2328f0108b2118c77e816b207e35fc81690091dee410c231846508b63bf42c480271a36347c0c48467086e0ef41e18349077e14a405c820b007e032409d81d08a53382c0988f60842f085c7ad4253886a116c12985291d4d21fe43f86c08a5314a47474d138c3e19f411b81e103ba176267dc26f0c3e33ea129cd17086a118c22d843904a6) (ReplayFast.packedGroup 6 0x4a5e460801e9f730c7c3f68fb89fab00847ea52958dea1c9a949c37907f54a461b08dde8fbf0f1c3a787dea51f0a0c18382848c9f13f4327477b8ef61b6a80fc4fd026e407a8e3c133238d4a362ba8482a50f113c33e50cb864e432a93fd28724fe3aea851c07f21453e3e016908280833c440f7802500c6010405a83a31f1d4a2e227801ea51303b468b52879d7619fc240845b1d614a161d784710f614a0e29080ae9c03119493044358baa176c3688e271c020bbc2818434a50316742ea527f884a3ac293ec431090149ee018821b04323fcc03741cd82c2073293cc00101fd49de04880db015949d62b3927388ba120a938c45f08ba3b2a065c45b019549be3068630a4db0aec1cf8844a4d71a942425269867208ca83dc507067641ea8edc46723b5499e22f8480a4cb185422a91911a3e114a87dc02d21f60192931c3c5050d046e279811b01fd4786093856b09e240028edc02d23b6018c25491e08c6f115422886370a6d49860138418a4bf3ccc8d6525d824a146292dc4f722d711548b552598606034224cc0bb1125035e28786e90931033e06b82d9019d495e3958790a4ab0c1438f52538df2494618c82d4a0c30aa48304f8f861a3e3a927c11d2021493678584e2a497009c2118040a493006400780aca48f121c24a5245852e08c2921c2af23d9166e2cd8f36a4830c741fc523f8d421212510ca25144217ec509507ba0f6044291ec45f0d26120291dc461246948e615183faa46f119c8ed523588561202919c77d0ef616f2918c13f015548be371871ea45b148437e877ea457153c1dd87b0a4531c2418880b5108148069008b710bce2db25cecb9d173617cc5cf51338a7e44ca913c0f3010548966ef8678a44710ac2188c5aa44309a413682faa43f04f490ec7750a65486e1098b7ea02311ac80852198b62485290bc6a923254856215840ea4271c5c38884e6a4231a643528ebaa41f14f4449520d9fba21ba905c02101054826904920b1ac210846b6520b885e10a47555209885610942188d5ea40f3ae40aa8daca3df118424051eda3de47b2902c5ef1649480e4238890a40318042f58c0ea3ff17a42ff8603170947f622d8480a3f7114422491f98e2a1c4c33951f7804a010a8fac00f046947ce2518532a3e3320c7978cf8a3df47bc8f886030bea2e028f8d1ef171217f461f51ef8bfe18142fc8b7ea3db47b48f78c070bf6304a8f7c5f70c0230228f6cb6f16e217cc5b551eb8d4a3bb28f4c00d0016031a8f3c60d08be10f28f2c69f090520ae3cf882aa39f04bc8e751e38d0e18c28f0c1430ab5477e08f84f301fd41661f990588a7300b420c45338a66110c29c51dd867a0cfc3d651db805a105a8ecc61b0469475e2cb83eb03a94386072802107be0f9c1f69101206a024487051d5883e45b28e9c0eb23a30b3c05350e180fe43828e7c44508860ce48e6c1112397006411a51c9804e105a8e3c0930c9f0ce408846478c8e111432751c58cd617728e1c1f7043d21de4128876a38302dc18180d1103a207c7bc8f93095e1af416651bf803e40140fe82fa8e6f02d40c980d48e6b1cd439b8452a37b0e943c951bb883e11fa8dcc7330fca1dfa8dbc72f1fc146d61d48434a3671ba428a8756a363070c1ba83f8a35f1cac3c951ad8dd20c241a882cca35738b43a58e30a3531f8c1dc866f1eed3eae37180d11f561c7a8d3c6ff0e7210d417082d4a34b1ef48d1c39b07a1468633487b0a33f0e641e8519d816a03428cdc105068146668cc8b7116da17845b55199a33217ec2f78c04a333303c2f28c08a32f0e648cac7cf06161c7c7d8cfb107a1464e30a864aa0cb13c4832519189ee11bc229518f88de41428c6c6971dd9462e2d9918983ce000c02151878d2e16cc2409185887218ba8c1c45f23031a2c240517f8b66079a8bec019001e02a28bdc56708f91ece1dd87b2a2d716448b55179891618627f8cff10ab20eec3d6514fa29e3d9a065c0270806010420b847f019615bc20691330dda103a8bbc07d02d6074a8bac4510a61161e2c390b88937126c2508618a17311bc85c5173823e13cc28b4f69825a3da2881c64f0c921cd4881517188e205ac038516f87e60ada8b6c57508fd45ae3b8852e9c4b11847125169883217ac2ef81e69d3b116c7768027083217ac7a14e2588b6117422f8e251d4239746d38e9d20ff05ac83f50c982d643228b3d1150db54596235814b00cd458e009805aa2c3140c0c2515f8e060b528aec61f21e9456e0a1819e873b1ce421a4251873a094212ec25d02f201c28a6c501229945662dc8410a2af00b42338062a2ab3e7c2735153849a019a7a4c46d1e91454639f83b50f59453e1d98110a29b188c229514b83ae3d028a4c5850a5d451e22a8648a2570b240f2416f82de05cc78a82fb01d6345a79ac60d1e693cfe0188f3ea0d703dc89547658eca1864835514589ee3d428a1c46908790976038825d00e5450620589a8a27f24dc2fd89c09a37099c68d425d876e0972796c56b1e593cfe03d8f3ea27b04d40498110a277051c89cc4f501fd44de2c8852ea26b00dc01c82faa267121c25784951f7a219a898c0eb206944be07780dd05f544b60a18062a03b03b480e4f7f80423dfa895c0db05f544a623591278296018a892c093224300842519120a2470084890c0ed0151447e25a848aa23b))) (q (q (ReplayFast.packedGroup 6 0x5ee9ec817b262a4f7498a85b1081e1a647ab84210c1609bc7a0800703ae4f6c81c82311bf20ce4120417ba7b200c498a817b1a264f720bdc0ed27b24c540bd93dd8b623d5479a936b88423b6a0bdd31527ba082423985b10d323d547ab8411050e0a0c20e84212702182c24683cb04863b5c76e817b0b161e7c276936b0cf94f760188f55083a3dfa9edc11722754f6698a93d7a1863b628f4c4b723d14f5637d85c4a7a71e54906857ea7a303b425184eca79f04f429953cd86260bea9e5c2c3058a40e29e4c47102d601da9e3c5b107fe2a729e2c7170e2615729e1c7510c694f060af901ea77f04ec05453bd9bbe416a7fbc4711fed45ee22e917a9eef1f9c7bb4391872208a41c553bb87560fda9dcc71109d54ede95b80aaa76b0f1c72553b38e8a14ca9d7c147275d4ec60a19040a75f04640cf53ad8c1a119421e4f398922123c79c53ab94ee2aac9d2c3af0f61127624e93a4a753051c27a8548a74f12fc40453a5812a13fa9d1d26d10d94d0e239826f11024d0c03b53a19a3608c29cfc4871e6d4e767808ed907fe1acc10985b70d1a173c61d822716fd4e6e1d6837907e94e6616382c101594e5e2d88634a72b1e7c2c5881081b7008406d809101514e4e0188d12a72303ac1679230a71f04cc0884359878e1d341ac538d817e0bea9c5c0db0122031a9c4c073088e112c238801f046e01bc083c0c3020d15f62be9254a70f155440653858856108467a538385ea087a9c0c42119e14dfe2b184c70abd4df61e5857103454dee01080ed26f3024c09980a88a8f051c27a8546a663140c998537786720e32083c3b3020e06029bac421085e35b29b9c3cb050d4dc609181a2a27b13f489e536f8aee4db61e481a2a6d700dc3928f20a6d3048c0948e42a6cf4cc40a0536589e6047c28c5363886622ea9b0c44308a2192a31bc4550c8e18dc326535f80fa09840b4806ea6bb159c2b98d889a2f039468b50ef8c3643ba0bcc54f0aaa139a01bc03702f212dc04880dd018d39562b385731ca94d6e0928f2ca6b3115432284510a5d4c9e21f9326a39311948e453578d5e11c4132861520dd4d5622e92e389ea10f27a1d2e31e854d4e27984f11c0d097603d80ed1a2e086c238803100f609729a8c4f5028e04029a7c61b04b208ca28ec5190a3a10dc205847ea69b0b1c16181109e1315bc2bc8f08a69716a471f534988564a7a9a3c41f23f94d162cb81d09d37057c81f84491d354d0e0a1878b0a914d0627e91c6a67f00c499ec07910e942f611a90bd04614c5e30d9316a6770064085533988864cde228864ca4e715bc939533588e205ac03a533388e201da998c09302254cbe21f844b0c99434636286d10b853fce7f990d0a65b1c5c06282faa6570c4c95053298c3643f411a487d88aa1df409e887ca5a31bec2e152c98f1a2aaa0e6c07f039900d603f8034a5771ef495d527b80f249ea958cfc125a1480637892c89f1b06447c651d588b647527d5c3111f554676181919ca32f1b7c8cb51ffa3fe48028e9c02123a53a762148e9ca3630c4c8d84ea9847a3aa2847c3ad211d49de0109276a5530e6c958453988ce14e290fc3a1255146de2ca921ea34f0dac8d3511f874246da27fc4ff223d227e0b1889ea04711c481152b986ee4ae2993c44b0c9543062d490c0a533115494c53258d4a48ea991c4212105449609a9124a6430eac139531f8efa0cda98ec61b0c954c6e2159182a633197c2a453178672472c08553158856436a989c09301be0f9c09691c7067208e422892d3046a0e1c119815d002a003c16791bea6231234984530f81de474215ec2bd057216dc0f4530d825a058496983a903a14c2e38185bc857f047c15f41cd804221d4072812d006a411c0e6501d80424072984c02101ca422a15fc2bf0576431a983c59d1e254c162c48530a60715cc24152f388c24bca980c36b24a54bfe21592eca5fb04e41c852fb827614ca820c13520814be615e82b903c94bde22d842724c1452627b9148866f13f409b853681bf04bc19b4035806a015c06f8058806b00d401980f11e2a017297ac239066a095c1174ea98c360cd41194e999d323aa27e6c24d05053a8e01880791f993a6674c84251d453a6686d8e98a5e71a5c24052f1803a08c2977c09b003d4bb622e92eb8ace11fa8a3c61b228d4b7622e92dca5d3009489452e789e21462972c81b11221d5a834c40720d14b8e2f29260a5c31014278846308794b7e2a787ae9ed3140c7b450b78c3608c2084c109216d4b762b7847ea5b711848b652d988d6018a8a1c4f122854b5e2129082a5ab1a043175241806201ec805508f8362490233dc3a10e5e0cbc84787928ceb19ec2258674a5a7024c085455b896e156a968c7b11f220ebc1c652bb8e564aec8d252cf8e5a1d5a966c6e70e5a18ac3aa4dd78dde0b3263fcc7f1bad4b2e29f8498a593144492352c7862248ba962c0c5030d3e3605a83091f1a467a961c0b701a14b064238f7aa57f1bac16652bd87a24aee42b8754a5730c4c95bc6ff05a949563729254a56b1cb47f052b387721ec2958c7bd255f1cac3ca52ad9fba1e4a7efcfdf233d465636f9194a5571dd429a52a98e5e1e52953c5a9081d4a962fb840ea5374a6c07f52a3805200ac42052a1875a0fe294fc6a509014a7637c82d4a1f7119c87d529b886e018a94cc77d0c95) (ReplayFast.packedGroup 6 0x32ec65f877514f61cb43758757112e22444448fdd24aa487c53c8a7d0f3e1fa4661868b14ed147e64a902905860b040918a15142e29ac5338a7511720d2c2bc85750ade29ec6628cbb197e1dc4296851f19824fb48c78cc2942f32548148a170aea32ec2b78cbf09ee0f246628343058645ac50c824114992866814834305820d141208a4a942f0b0c1608a6d068a29a250ac2c30582285c50a8345143140a6814944d9976325465891d519694f9627e934ca05332548148cbf0ade513417482ed28a211549f28c870302045c0a3813f159140a6a2684f728a211543be8cb1196a14bc201841f2051513664a944d0aea32ec2b78cbf09ee15e4662916b28a332c4a27c17b0109513665682e905be0fd4a2789a72899513e16282c3058e513c4c9808501120084018801ea89f0b041a2897d289b02140448031004240129c7c42d1ea90cee049833b271d512e34094498c1a3caaa23c7690a5d511638186daa8873be42b58efea8730f8486b5431827e14da3bdd4410ef51d962388764a85f1ce43c153ad822e37c29afc4490a6d4d660f0942e8ecb13dc2c2902509ee1154251849d22921ddc3b240cb8846032a9aac55f0976158a7f8c17500ed12d62258585096a3fc293dc6af24f54d3e2b2877126b149ee2c8877108aa4d6424d8644a48316a49ac514588e2451227fd14909fe1da279fc327022538062bc8aa58d1e120a3bdd0c30ef52a7e0ba93309537024c9c7477b80f609767ad8d6082cb173c2148e0080f750c4920816500f633a20b7c405275901ee0b2943100f650e4670407b82ca50c466c8cd10e261b3c361871500f6170c2e7868b15362a9454f85b30f1a49fc3578cec82cb50c4920816f19ce05bc0b29241286238cc12e8ecb1d7a1dec96e416f82de00c40109005088e3cfa8c0c5b3153905be0b2825d286200c403d924102de3f5420e887923023aaa82ec23b269d194e27a814708d24f6c00493550a92194c9394165804200c403d935f01ca21d468b905d1e2a49ec0b282912716130c0e9416f806201ec12c806f00424e240ee816f1faa1074a208f3f08e250c47158eb91bde045ca21913a82df01ec0b754438002420aa20c68b084a499aa1fc5b316a550f64a581e312a950ee21584211db150e62388f3ea86f096487452d188121104227864b25a219225a9cbaf16a617bc5d9447d8d4211f284ec0f30b2e42727e1c6c91f8550d609f9120a8671df422a8337099e4f92036c44900da044a8b5c4a322d550c63bd90daa85f170c381870124914f963be93e48ef71074018807b1fa91da63b4877a9e1315d4784542d8aee3bca7c4c23904612c063668f8895ff2c0457f85e7160550ae24f8095015150a68ff8c13181a17bc5b7507d88aa41f2a13c1390efa47caa12cb010bee2b42a11d16102214ca61bf80aca01f17247ac411b828a403c08d521d894648728e7d1cf265219228ddc45b237550868df820105f54ca630d9328a6bb047c808503da07a42f26c1d35d1b0615b46c3541f8476192a982c4f702764c12a0ec12920cb1d3c832541b8af211faa0cc1471b2131e663b8c790db5505e11d82b6a82b114429b541385420a54118541183ba08da994c3390c961de4994540f8126503609680a6a2cf078405f9166a8171df422a864ca34f047c704517d8c3602ac8d3917d04692dee347926696c72de45bd87c716c550263be8636a263008402c913100b9501e1d78678a803494c056425f84be5002a02c1331ecd500e238817500e13d6630f8f58a803098c17d464f826e193a9ffcf2f0cb214e29f5c23927d54f3616093cca7ef096c81c53f58f3e414e12d9052a7d7471c2289268a79f3f743ca416182c23d5420e933f26794dd62159374a70310ac9c05335885e10846bb5177885e36028b8c2c3058a08da7f9c129023a38121f6ccf108463182130c07d266a09842c6816b278a45c401c847101b23fcc1f69176a5ab01f412c933488fb15b423e526f88d610f283bc74b24dd05867aa8161243241dc2108edca0ef48642d8907727ee184a83bd159091a3d5496a921920ee4fd403f83e70b624fac3a2874b279e108476a53eb8c6a19fc9f553f5a43216c434a93ff27ea184a9ffd2190b62456434a848d0c6a1d143a593cf1af14b567aa921926d618342d892d4a7fb00540078056a7f70dac11a53f9827647ca9fbc69527eb1d3431a5313a38e113498953cf8b264f3a9dbc0e90276128c9db91f2a7e712dc0b3855ca4df1a0c93741619eaa4cf49f9841d00fe0fcc2d8842b0842165c079805d03aa4274104821904360454208848d09ca4e040f3932d000e05b40b08ed71fb637e29f9cf55085610846dc53f18e221c4c408507982c604bc19c9078a7d7096c9f553ef853e405a9f6c60d0d0a18c27b9c0e51ee54fae11c82b28f43098c3d08674a7d3049422c537d822e051c9be44598e9611629f3d0f90a5d4f9627e81370a69082e11b8e27041533ee6ef8cfa808b084402252e78ad64b9a9f1c24305053fb60fb8feca7c304fc299521d827e48720bdd31502f63a049efd11d1ce14f761f5812f03a13cde1ca8f36a3e7164c8f953bf81d2164c09d853303a24ae4055417ba7b205ec99ed31526794e7607484a3277d4cf69ba8f5482f74e740bd80311eaa107499e539da62a05ec886939c82f74c549ec817b223a38da7abc3cb0349)) (q (ReplayFast.packedGroup 6 0x1f4c1a483cf10ae4b323aac72d0eaa480c7f04315862a4ada3aec1f717651d663ac86bb0eb919c63388f5c87af0b0418a82fa87a70f5c16b83d2a10f1fa48834f6b97ea3dac8438bf29057165c4154bf58f162fd2822c455208928661a58a1899530c24654539b89464efa9c5c1ab27354c5e11e93169cab15d472a4cbb863e32ea8a7c093229d32661d08c98806700cc9c54d1780f2345a64fc009193d34561628d14a13311bc84c4e959d2a184a9ccc73b08a54e3e21892eca6e71a9493a534f898e158a74ad3151d294cce29f8e92a66300b43cf846f083319cc2e48418a5e716cc52c50e788d610f4002912890570fc4873433d88de20aa0bbc177067a4cc2749ce93262a184a96cc5390bbe103a933c42b0c252dee20e90a294d3117c9338b7b08fe19fc9a78e98819729a4065522387963a628f1c60d23c547ce34691d9849a40328c7c44b0c8945c635193729937183464d515388da454a856c00d215945868b08ed10d4639aa8b0c6990d2a39ba884c37906c608d2883c66f07721eb2854d0871ed6423684390a897eb2fd47b5908721192fd63df87c70f722fd285cc3b704e542a63e98c50a10f1f643e19086a11b1efc3db8bf0a10f1f3c6274bb3876e4cb25d7c29106364eea5cbcb97176e1ef45dc4b9b975e2e6c2f68bb2a0930a548e1450789fa04d4298433b8a0e0cea822c771220d40ee8af8644a05312e42734f759eea04ec62d92b923e5404e03e826521213e560bd80829f0b43443224f578062500a7a6c40309e610f269bd3ff23dd188630d86210b7d1e260b1878899fb05d42af4cf988de4fd266fc58f210d3316854843b27d1330e01893328b4b07fc2d285d8998342343194cbf859a04ac41388389977200c7e84ca98322467a61ccb31165a1f0458a46178c2e32a45f487c7187132a63e287dd17ed185e3ec87d70f7e2fb22d3c6170b4d326e3a5863099331cbc1974c9588aa1dc490b4c8b8aee3d5a643c02525b132160048cd498f30ebc1d4874298e3461c1624c5b827603a48844c5380420b0416380e528190b1663c82c518b6314a62cc2c1058e3f1a629c4171961151e0108f4c858b31e420b82c4881b11bc83742c5881a0b1463986a518b10b162068c792446319c121848123de117c63882830422151c1628c5298e3330c1628c70881b00842064c838c2a11548c8440d801203949cc848d08064e042064c79a62a338a63bc07b02f531ce21690da98df090c1268c6e8c5f0b0c163862e98cf186c8b84c6584864f2a50bc27322e118be097810a8013002413a8c650c5e05ec671862f058a002413a8c650c5e05ec34f944919cd0b1616282c322b918be0048c650c5e320c34f8a1718ed18be633824318ca002416282c3049a31bc34f903922e2182c31785b919cd31be16282c3207234da633cc65001231bc6548c830d4a319a637c0090d3e4032633c46100ce0a140ca848280eb11cc78e904900e931960048c5b858a0b0c30d82370486315e352900c957b08f4558c2c50586476254ac3c5117129ae1e2894e8db30f1447d465385d60ba416282c3045e08d430f8272831f063c0c9818b15f1063e55e818f1561151e1088c688a3f10ec28d40098a3e00242a38a6b0ca61b5c36c86cb0daa31e46418a170d0a2a5250bca1723f92a5653a8c848ca72a54016846100c62a543298c55883e436a54accf9199e4e047aa4a75858a0b0c9fb4a6b882e147a50bc41f18e51cc617482ed05860b1c08591612699194e16182c7028605140a58c892076337a2a3c00918de147c20b8ca925e6109464d4417858a0b0c11d91d88013147c004807b18ae326421682c51eaa50dc654408f885a3e12004c0090a3e023c2a38cdf09ee333c03d8c5b0ef6116c0138427082e339c23f84a90aca15e485c8cea8a8f023c03d850b0e62151c3294731a71e3e147aa465399f2032c6334547858a50da047c07b011e316c66e8575199e116c54a408f80f6488c86d40098a3e285c2b7845d00f631540048a6b058a0b0c53a400989ea051c2b7845d0ca64f6c08b8009011e023497193510a8e152439881a325ba49cc1ca87c70f26109c45188690961315603d8c5519162a56213847e94d715bc3298c68942f147c5358a17152a11748b64c5f84ca11cc30a86ab0ced2a5654a8427085a333a54ac07b058a0b0c62f877b18d229d6132903894d70b0c89e4a178a3e4b7403d843118c9147e65a851f083e32c228fccb5142e32fc28f8c59145a4bb465d4a2d8946285228fca17197e147c64a86d505d20b7c17682c3007629ac65d913d190e06040a3859107fa33143d7808919fa28b43e38a3894d7285c65f845d22da3252534c45b084e45b250bd44d0b0a147a50ac02101da4e6228fcc9505d20b7c814851f07ea0ff450a85750ade285c65d4a198dd64b3a50ac2e905be0fd464a8a1506f2295a50aca1f024a045c65d93e5190d147e64a90290a3e32b450a8a19197615d40928a1f14d22a5c1c28a5694d30b0453482ff058629b436582df14ea29ac4414a758dd63e52533c8370599286664a90290a3e285465682c30582142c50c8a6d14d2299c39686eb14ea41144414a758d960b7c535c7b50f9e3f4454a4a67952e1dd43be8cc519821a6c35c8a92943332b42bc856f198a285e65f877509ee404a50accad05860b045358a6714ea15e42ba856f198a) (q (ReplayFast.packedGroup 6 0x28861118a21163b0c5c10f4ad9920a007a544c8fd003d288604e86370446429c6178a8914422b560278cca95a72b4c56c8b2095a72c7456985e115a92c762f785fb163935762239286999707140444cc19c4e176264bc03100dd32067ee921e98870c3c9174afd95a62bf43018b1e987f2a24617cc2f0bfa43da617cb210c0a2b4a60ec019046d2dbe5288a5f0bf22962568c56b0ace3872546c5d915bd227644e921e95132b4457e463796de0eb4102811525a62a2221ac4350c6d2a26544822303920fec3ff8807181e081405183171519306e076821c951b045463f8b9320aa457c86f4a8b887e4d7a544c11516de0eb410280a3062e03a49698c7f256e14ca08cc1191d2a049c0908de095032a04288851318392a0660d8515185d046674a8e4f0232384251cc11515022a22221c43f0886157a517ca8b151a28e429e8a2e987b35747494c399d323a4c2b68612951b14fc2a08a8c96df088c5b74c0f84460c5c1d58b6c981b06c41d6818098130eac10093cc980b06c44454bbb84aa07749458236888b11141194b9d888211342984b9b90063e7a5c9c44528292e1675386128933150c24c4b839e2a44c2545ca991516150c5184b818e221c4c4044b339666383c74a4b338e9e1d347614b1998722c643e887b916352c6659987d71631122e229840909152c0e581942923fe17b43028b8296fb18049024af38c964d848bc488b875a222a578caf10bda2bca245c48b0e861b6a5aac6390b792d4e38983af27992c9e1d5871504064f32581d42923fe310c2f88b8891172d3c0be4435911617d460785f318190cf62d4843506792b4656885fb16052b7e56f919884470c5c16a86c3040a2d5411193cc95bf2b7c2f185fd0bf22e1256fcadf0bda17c45c04adf96fa181461e46378c6e2b7c61d85ff18792b7e2f685e9187d18de6048c050bce301a2fac5f50bf2310a111c31705aa1b1c929915f0c6e0aac14e822300a62e742ec8b9b111617e45da4637813a026c1d6810b062e0b5436392b924a6457c05185d907be2e7c1528b53164e2b7c2d98e950c6e31fa56fcae30bc22b7a5aac31701360284929915f040a32040fc81ff173e0a9414c8d71062e457c9298205190207747124b27964e17842fd8b54964f2eec571834d17252b6659385e515b12d3ea11810a83ff07fc5a74c81803a113c6408291046d320600e80171902081c14c8b9e9903080c550c44f148b007411b44358bf617cc4a1433d928a280c2fb89f4840b0c5c1d4915f05aa494c050809d0d861b149e691b503ba2dbc12a8205088e005c220844d089e3d9c118908f03620a8c14e8aa1040e061419e8434840b077404d80a1062e0b0471281f9206a08145cf82af054a10cc5224b9fa8063c5c61f940d18792dbe18b8b6d81d20fd25a7c2051c492a860ee803927112a1e3a89452950314542898a86948b291454085f10bde2e7a540ca810c0a2a82522ca47148a17b45a74b6b96222e0c2f18b6e962317942fe8c0c961b2c3458885eb0c063012588cb0d16d617a45be4b0d8bbe17dc2fa8b6c95cb1d446604ac99592332c0918ca4959304940948c96958f329c6958c811a22385c6704a97952e2b1c586854316352b1e2a0853f16212a5e5648ac70a7a2b2a50eca89143e143c50e4a89944e2a242888a9695bb2b7473686851cc92b7634f86871d792b6e56e8ae50a1e2b6a712c0a125dd07e60fc94489bc707dc03590b89b3711ac020c04123ed354620f8e7a995b39748618e5a94d3397472d8d51195a29a46f18d9b00623f526f1ce5b1cba35448ed8e5f2236378a656c613083a396c8ed8e5f031232b490c8e951cc2366c96e87651d25385e21592da94d3397472d8e2514d2397c9668d9b00f2385c8ea8612a59b184c2338e5b083e4b328edc6130aea397422d842508fd29a65348e259c4a396a534ca690c2538966a88e5c995f1dc49fc4a699cba396c5348e251d264b5c6574e259cb616247128cafa4323a52534ce17010a116c6578cad1cb605ec20f8a69205a103c2238409089e19fc9a54de3a24a378a730ce5d1c2e4b7474984f70b0a3e3c730846f23b54b5e72e842b25ba385c2c98e258c26107c30990f91c4a397c73d94571b3538960c48e2508aa4bec98287711d2611f474c4e85805a4b5a534c40f112a16a42468a6925ba3a4c6418e609aa33544309842308b63a1220cc02d08ce1062a2cc1250349515e99f9111083a4bb474954559f2219d2a29c61328a3461c212842b1d19513612d83bea89307d400f542b8e761eaa92dc13f281147a687c925aa14707dc1394f4f88e63d3a823c7710a65086e07990a304360864823816d02ce4cb49dc8f14a08f428c079807f278a074c82383df00ae47a478a5175888a45d2061cf91077605fc0c28d1f018604427b8c61b04651d063a090bc9ab3084c10a8d58969b1b147b84b3d96922cf432d8b4ca81b17ac5c05403a80650345bf85e1170550362fd85ef1875500e30085e70be62df27a1c2ef05c20872742cf43081d39ee22d92cc9cdf3a147378e7b21b54ffe0a19156a7ef128c98253f5842a47da81fc15f207d4fa608b9010a7cb051c08b81a0a7973e7c27653bf908e32628aacc5b094604ec2c980db285612e48aa52758d2e49d29ddd1db08a243ea966d2d9205939ee20f8e7a894312848a45203846e2ece00c811290af) (ReplayFast.packedGroup 6 0x1fcc10283dd0f6a134c1af837706860c5c1608a2f17b230a45238b771e42308432b867a948f08141a1837709a61ed45298a2f06be2f643f98c29148e22142228a59184d28be52f8205088a0d7c1bb8a2f17be29543008b6094ab08141bb835f145e26741f483170142026c0fc8c1a945f297c3f9820507ba11141bb8a5518a228bc9e687150bce3122517c20506e60d7c5174a5594be294c3f98807040a0f741f487b506862954442867b088a08141bb865b0cae29846218bcb164e311a530c20506ee0c5c5308bc7170e07dc10e804d154529861608b271e422d5a52ac8471fba295252fca5314761fcc40387b509a61114102835f06ee0d0c5308a5f110a211c7ee8a630a2a313c52a8bdc94c730945eb872f223e487c19880f90a7630345a04a61989614546114a5f94a628ec3f98807040a0f743da84d306be0ddc1a183170582297c5308b2714c6145460f84dd0bda2fea531c807188a13742f68c1494c3298c28a8b8b1792313c5ee8f2114c23112531cb75178a30945eb8f21183e2986330867a94bf08141bb84d30f6a296618784dd0e3e1b8c36f860517f9294e3f98807040a0f743da844506ea0d7c1bb8343062e0b0452c8a5f165a2cbc59886df277e22145308aed0cf619845928f2114a62b5a530c20506ea0fa4403844514be2cb45938b7d15ae07dc58e4a5f85820c5c102837506e611141ee880715c618045668f2109ba17fc57f4a5995ea2bdc3008acf1e4213745784a55840a0ddc1a183a10e5e0cc488f921f0f2603e429d8c0d167a2d245938657168d294e187871e948f1cbc4238fdd0662447c90f8b4301f214ec6064a3b8b22081404d80a107d20dcc18b8a3b03be03b410e88b103f128ee10283e903920dcc076808914751116523820506e6043c051809b099a0d7c22283770e0632ec388837306be0b045798a519c4e1712524c3af0f5d291e160820506ee0dcc08787030e2232ec051809b099a29040508317075630248df4a418812110457985c4946f2c242878b2894530ebc3f683fc944b2c2c58a850f165d287e0169322821f028c0874a13875a0ebc1ee8a368b5716cc761448b900e1ae2087ca41021e077e02682a90441043e2d58a411426490c18b820506ee0dd41b9810f0b56284c52080a1038a30fc50f809b091647b451282d306be0b0404486b9289e0f7451481df1479287e0e28a3123da201c50f4a43875a0eac64b4a41942616ac102837316dd28be0508a40942708141bb83750b56137c5098a1d099a122c087837306be294452a8a5914c229345298a570e1e121c37382bb0e5a102c06b8ec30b5b216c2d6881a94271c44102837306be028404d8a1307b2290a2d5c4e1040a0dd41bb84dd0b56287405085ab09961374102809b06e60d7c1bb8343040228ba2d5c5ab014208141b9809b06be0f6415482af14861c545cf4a4384024f32520c09b040116ae56a820506860ddc1af837309ba132c1ba8a1d0b5628be5a9885f94aa29845268a57148228bc53188910a7a32022d5c20506ee0dd426e8a1d09960dcc1af8343062e0bbc07483fd0f6a296452a8a61149a294c517870f090e1b9c15d872d112e4b9442f85ab092528ee6ac8a3a946b05ec735422f95022c1a100ca3503ba08041174a3195b6290c5188baa948714542898ba294831f343dd8bbc947b2a6c19d90e2946b07749458234946314445d34a2f94c2293452f86df259d289638a943f1a59122e076848a943f0ff435c82ef043e47b20efc40905824f3481a81df003d122e10287550392043c18b82c109ba137c2c88a1f09161ae48f6448b840a0ddc1ba87550392134c545831709ba0d7c26f85850582026c2638591143e0f641698b93144a0bdc56f91ed03fe4684220844d091528969e6871515bd287e50f83d905563c8421a4a1f9e860ff23aac20506ea0ddc0518532808f02140238076821f03b43aa8b53040a0ddc1b9933906ea0d7c51881c9038a06c41ed83eb021e2c8c9e687110e2e28bc6498d35143e2892518c20506ee0dcc32383750146496c51a8a31143a0abc0444a318eaa2d4c102837706e6191c1af8317147a28c45894a3d8c8e201c99c932f148128d651a820501460dcc92d875516a60ddc99c932f0c8e201c51e8a41875a28da51ec20506ee0dcc26e84df0eaa191c9e68b110d9e2a3251ac20506be0ddc1b993391536028c92d875516a64cbc1ba8a35279a1c5c6528c91204a045c6068a971a5528e651a83fc946f4d3c2cc4a3587563aa23aac20506ee0dcc3aa864706be28c614c8f7094534eb47164a2788ba4d223aac755142707148014755964208141bb837316da4cbc323837506be0d0c18b8b9b01da028ca0480a101361d54602803916551d5632382ef1626189450e8d59142629245208a47148628f451486e30f9a0e7c07d8754943b28e450e4a1f946228d407d8a1f0f9a289a51aca730f9a29b2518ca310f9a28da512ca2514e203ec51a4b2b85de0bdc5954b6d8882113c3264b2ba37e01ca591d32f08864cdc2af4b21840a0dcc0fb81f506be08ba589c1c9100e0ff2588c2ab04412c1e5918b070a1e2c4a510c72b0a820e9c9e94331873e0cc231bc541074e4aba112c34d259d088e32d86591655081618b8223040a0bbc5b642058446081418b8c0f0c6e02745108b9b09c203b48af822519822bf45868b1115ad))))) (q (q (q (ReplayFast.packedGroup 6 0x15f62be82cc8aaf4ad409588271099154615783af0fe22ff42ab863f151a154439e87ad0cd20a04389866700ea0f94883866d06f2072c5e5920b0106029c81a803300320bec1038bf91fcd2f7e5ef87a49837301440e8736981f1bdc5584bd98e1e0b7443584b28cdb1fc41d7871305022f5c336928482b303ec0ac4bd7a26a01da31fc2af075e1fc45e5866706f218fc5ec82af0fe21ada3d2c303257d18fe15783af0fe22ff439d4075855e1fc42ab8667010a303433780748aaf155c0d983af055e1fc41fe82e517fa199c1bc8361179618fc3d7855317ae1cec7f7463f8cde1cf43d2863e8aaf0ebc15787f117fa199c1bc8bcb0f5a155c39dc01b0022029a31fc1810222006481c45578e761cf415787f1274a155c31f4c0d847a1ad2602c70d180930263628ab0980b07cc0874bfd838a3cea5fcc05104412f7644492548ccf0abc1d787f10cce3f5c91c81b317ba1adc39e866f0cda2fe4826463f88a618fc35a4667855e0ebc3f88bcb1fae48e40e281b317ba441c3d68667046e003c7924bfb855e1fc435c4bf98c7e416a5efd2c110652f7639f8f911bbe1eb481b850300362f667f78bd78c7e1ae25e5c31306e60fda101c71504060bea5e4c673040619e25e3c5a50bb2102400f4bc5817e30325decc8110dd2eae38b93b8974f096c7c44ba39746351253ac1f714e92e96246841097474c546a14b9b82d607425c9c46109052e1e350820496fb10748c34b7b986230cc3e78be696ef16549554b75884222525b7c3eb19bd28de2468a36800b183421e80051e912d8630d823d25312d7634f82c496b31aac8c94b5785ca0b840c24b538a2232fa5a8c7cd0a1e28625a4d32901512d1e3b9823d242d2d0e1d483ab046d2d063b3864a96532d04594840f1b252d062db8d92967b0da411a4b2d84521d0a595c75f0ed641a2594cd93084236523b3c7670ef241a2593c1dd04ce42da591c77d254e1912590c0c1097105661cf8fe102b220b6416884c963b0e5c8ca4b19878e0a12589c4f124dd086e2c6821a962304d427e9041229e0612585c25721d12c2681e864a960f1fb43d64aff8e5a0cc2043c17b010d2bde19c823503c228f20fec1fd04e5143628691e295e71a7c9a34af19bb2436c6ee84251bb52bbe2b9923e95db11bc354906e9443143c0c987bb14412b8e2898adb86aa1d5a568c3a90ffe0d941fc4acf861606348cf483b8dc6126441d871e959b0c2c3718191233a3e641664a818fb62a02558c31f1fa12a361d78d1e808f011c0444a818616066c7d8922e94eb0edc9c64a73890e125a538c6f3070a190483a85bc8d771aec35f849494db0e0c7d24a63816e0352530c375265522962a183a709324abc43588a494bf1f9c1bb83f694b30ddc3fc83f694ab02d40c9925894a702dc0694a51816e121c2588f9b01a50e761b8839c8eaf1ba416688391032218444d84950d7e1d5a523d42b1f82192a520c431230528ee1be87829473170c3224a378b521042518c42324c11fce306846d0879105e3f985c5082e345430686811e5634523f9c5c50fe628c468e8ce702c20b123f9c5c500121fca518ca750b8928963cf8ea4943b06fc5f84a1389aa133c40947f394ea34723aac5e7119117166588cb724320b122dfcbf521522fe21ecc4710b1205ac82742818502105c68a83d90c1a19fc79543d985020f6436b86cb1a3a002416286250eaa31a403f85c5054216fc979475587b234742188c708b8b0f6468e828100122dec638428185020bac16f821e8503171410982808a8f0b0416385468b8b0f642e2428187b20a042e2c5c5196d0a061ec82810b8b0b1431286b285030f64359867f157a319c5588613048618f414082c305822d7416182c106920d445ac459d919e11163e188ca87b319fc1ec8c6520190f6633f8a75196e3bb465a42238bda27d2102c45d0ada120a100c411091a4ecc31a41f98aaa0eec06287af0da612e2087c3a3016a20f2050c5730aee38aa04dc205021e11140fc859d0142028c04d822304021c5c56a84e2844716740e280a30eaa07e4102837506ee0ef406483e9055e0a5c1ec87f30e2a1c4c6558d310cea0494a2c8d39144a28dc32b822315dd0f662ce8297055e08141ec81c50136028c050875503f21114087837306ea0d7c1bb82010e2a1c4c33a8b191462329408b8c910b8a2d3a42fc6770f591fce10280a101360804087459d840a0dcc1ba80a10136028c0fc8445021e0d7c1bb8343143a1fcc100c70306e60d7c10093cd075616723f9c7170e26217a3aac1f90ea919ee7108ad11c3d188620485c28b3b188411941ff8e8641a20fcc1f907fe043a0fcc20506ee0dd41b981c909a60c5c0fc81ff0b3a19ec9b0932706be284c1fe82911ee11716697877b19ed167615590b107f907fe18b820506e607240fc81ff043a16741af8f708b3b081418b81c903f207fc10e810f0e060d7c52841ff89ba043c38187f30b3a171418b81f9039208142228a3b03fe28e251dc715160507fe102809b05820ddc1b9810f0e06134c1ec84c7279a29040ff87f2945f110432585c48fe71114581467b97264a621eec3ab052e0ff210ec3ab05320ff20fcc1f91476294c1ee851514be0814269844506e62d443008ba483f3201c10283e909a6043c381837306ee0c5c16080a1013603b410e84c705ee29040fc43dd94be) (ReplayFast.packedGroup 6 0x110400e84471cde3064233802d184a30740e081a900c63cbc80c82431e0a4134118836d213611342238e0d1bbe05542af8efe983b309460e8045183200b42338e6f089e1134220801d088e006c0318143021a3cbc80c8e0d04863c140aa904d04623bfc2c6855f25220742612cc19008a35446054c1d808a018491382889833011476e84611cde4d24605404598160a24008801b183239bc60e8dc300f24cd46bb889504220114810848d0192000c12981e4983b302c1448c1d00f24cd460c817b1cde113c2048017088e3d146c08c6d18d6103c9a3845b0b5219fc349847f1c7e36347fb8d82983b306473791eb1b993066605828900fe01f485f8d4095e739bc0bd8dc315e63752605cc19181639ba60ccebf051201fc5b94c07a1f634dc7694289983a3afc60c9363183a3ad46038e6f1d7e3064a2091871da60a247684c218542405a60ecc051832436a144c447089e1aac2048011002e433478782889683113c220823f16810a2633b828925a1306660c8427a66a3ad42138d6a9833004400b90c4982348249b14c07980e302e75f91eb1d69301e98a8c05a1863b72601c409080e33ac6768768980323ec4c5834d13612f0e003800317852ffe05b83111f761c7a5f1c2e51fb121de2bf8877019d2f5600e82348227006c086836d02252f3e19c823d23992f0e0a2929a88fb117423e4ba18d4239ba5bfcbc91f2e19ca5b9cd6b1d3a3ad25b5c71109c5168e2ec85db0b461ea42378678969b02b45a49252967f2dac6038b7f0be230ea582cc1d02212b6e3438fcc94eb09b430f823704620cd41204321864229d255fc7330de61f843c04a858a7a3f747bc92af05b6483a52ac52b217528661d681ab07e9226618d82ab1fc521763db872b23651b961d58297106d15f618886e50af920de0e29066903f1ce43c3475b8dea16f23acc9710f9e25ba3abc6df232a1c7c16d8fac8e7b140c2388cfc817f02fc1dd854f03023e4489e85988de30d3c16688391f26205c4298f2901a11b1e05a83991079125e2438a5310ba125a258c6df0f9a1c7a106c203041a2ac224ac3ab05220ff2106cba10d8e08345428495063e0a8c25883f521622dca106c20d179e0dcc5d0420d841a2afc18188368d8f0d0c24a831f0d8e1fe460c86f1179e0d2c5ea8ba1075230841fa46f18686494a24ac2031562083455f8a8503662cfc05a81bf160a06243fc83eb18320dbc9298bce86df0c0c37583551f3908361b7820d179e037404d420d89be300c1068b7306021cf437887f9106e306483386eb0f6a0c0426684d918022ffc243850f092a1d5c56d885b06962c147bc8ba117aa4b2c59f81e32336302c11d8b4c8de31cf41068b730602137c601831f09b20fe42668bff0686300437882cd107221849009247160a143c1be8c188e7b08345b9830109be300c1d583ad07522f0c59f8bd503de13642668c5117fe3004965870f2745083610686c784062ac2106c31f041a2a1402682a91e860fd2106c7f918321bac3da84df1806133426c8c0117fe121c287849510c2226450c820d17a91aee3fc8ab089633094656436f838a2a12106c3611741080e37a8c0b0df22f3c37b8bff0de630643908203041a2f8c1b7834306962e845ea83a9184e078c5b9420d8df22f3c1018abf06061bdc5ff87210de630641068351235a20cc41c8f7910c212c42628c030a1e1f543ab42038dee2ffc1018b3f0de6306426f8c030a1e133460086dd18a244ca101c7210e461be45e786f717fe1b7410186bb17c60eb40d8908f07fa0d0c16683010e791aee37b8bff04061bcc60c86f9179e1bd460582ff06a2375a101c0bf099a300424386f31832137c601850f0e461bd460586f9179e1b743658711106620e440c884710c2226c9008493160a1b1c35d8bc3040629d460885e516e51b1e39086f9179e1bcc60c83ad07662f8c5ea8c4b14311aee39086f518161be45e786f318321aec5f18351189616c43ac46bba11e0d0c1b18c2886df313c5e186f9179e1bd46058c190dd22afc18182cd106620e440c8f79102e218444d836f09621314601850f01ae1aec2d8875a89632afc374848d1802139424380b7112612c4923856508c613c42a4436f8df22f3c18182b90d8e301452a8c1118061314600870f021e07b42ec420d9f3e2f3c18182b918a20e640c8836f17fe1bdc26884bf0e4e300c6008b730e1e14fc40f8c1906a21f546548f8d10aa0834420481fa3820d0c1a78345160a2f54295942e86df3e7c5e783030de2496440f8f93059a46b41a28c1917422f543798fc506de2dcc32081e31815314605a80bb157e13346004c4f863e2ac436386f5189e2dcc14891c2989f302c2fb85e5182e47146084c4b864a137c7c58c030faa3062623c527188d31260d6806b0109311e3fd8fb2988b19047ff45c78a56171a621c10507660e7261fc5971f3d30be1c0831498533df45ea4c2786360a741fb4c2587f60c7c40183f5182e0eac13c8bc2984706ec8334c2185462a1244bc31b053a0fd241bc7b5100a1fe46018c1917421bac1a1837906c22c145ea8513044a225c41b92be983f0e5c1e74acf86260dcc1fa4a8d87560dec14583f48c7f02ec29f87db159e0c2c42a888910d218fa39ecb7305522a1235ed2950c8d19b637a8cba8ccf0c443e080b7258620744128f79111e18fe25786bd0e3d)) (q (ReplayFast.packedGroup 6 0x113c00e8b2318f20a547c44c6798ce27fa63cc44f16460074008801718f21074904805905363e2263cc23f089e110459182810ece193420485c30dea1aac2ea8c7118f210ca640c95b12ae17bc4974c798502113c00e8011002e08c497a8255053641ac02a4c71926e31b64e08c6b8bde26f2634c9350f9e2512633c9fd0f9e26aa60cd20916e726844e087cf13852c8e13a841716812bce13c8a0714061f0c4d64a9ba1d63cba050c0a11d6e15e47164a6b889e113418f8c7907f106860d08a0514061f3c4d644ff89fe27ac4f687cb13d11496487890b0f96243228ec8cd038227b227fc4ff140a1f5c50444ff8fa21f3450144859372270c3e889be880325f43e48988866f113c00e823b046909e613c87c70fb2282a144c2890f8e1f4c5064289940e1ef4502427993661efc4d741a1834226c43e589ae83431f643e98a0881971f644f5405f91961f2c466404580be01145b98ebe80bf3064022c0cb04f23ad40228eef0b720ffc4aa404584f2011472082890342340c68080cb089e11043b3864b0cfe0a2473780cb089e007402f900c851309e475a82891dde486476e428984f23ad40228e41088e11046808409089e340c14484fb1dca01ec6e18e171db90a2675a80cb089e110432685a9242a3b7213cc33704f20a240d0807b090a116c2008ec70aea11fc21284848803449419b8df70512446c6db433798aa1212144c0450512121213cc485008a09e4144c2891c6a116c065844f088239ec816840f0802366213cc01b286a121419b91d5083e116c02280090196113c2208d3104f2384c88d902d081e3744200c67f0b52192463b4337890a116c0228009003633b419b82791bee50d476384f30aea032c2278441080214643a2843d251a19fc314864b1da1121606580451c963afc6948d25090a22c4a2781a10ece43045b641a19cde032c02281a11d311216065844f003a01ec8408dcc84f3004400d80ed02660cec88a906883430fec53540ef9e1e2312065c27901960684246844d0022006c54d813306ce02ba065c0ef090a31c46348c6704f2113c2208e0d08b6032c81691d5083e351c33f8e13164631da0d0cc67112a31c413c851d266903be0778c6718e209e428e8c67091a4cd444a40ef98ce1214008801b04f22d24064924b089a1104204840701de13fc6368d8718d6068227fc011003609e40768b4883431da4a1840ef81da319c6348c71090a032492581a10aca111c22681170ad613fc812844f003a005c06e80ef15e601dc0a1852521292bce6358d1a8343045c064844d002e111c0d093e5028601dc27f902b01da31ac06e80ef1a3513fe0768d88890b319c13c80110036121427f848d169203b499a44ff98d213fc772812518e209e49ad8eeb15e6380c27985170aea3b72579c175022513fe25184fe8a3b01ec11e817a89ff09e420484071a02340c3b4844d088250c2242cedd18ce103c2d48895091a31c40308c6904f2113c2208c8108fe121421b867f09fe3b9409285190a3a1d143228af289ff319c13c8c69112a123496e8eeb1a06340427f4c819a06340422684410812101c2b28575288e3b92638cc6704f211342208409080e31c46808d031b863b742308c811dca1da4648847f0aca4f9a648cc711dba10ac6334c8198e2370c76e8c691c2e319a638cc7118ce09e411e911d1ba931c66348c6704f2446c8ab8143022608f488e8e14822711340894c69808a39046338c69223a395a634c23d04f1319e13c823d1d6a3b448c68ebe98cb17bc4654c1d889a111c9bf4c03983a24840ce891889ff1104204801b09fd0cde67680451c6a33ac2208125022e31947638df720d2300c253833698cb011471a844f0882111c08a811720f637da628c5e70bd62512627c5df1355302e7878676980f180c95247659e1e24d223cc8c50cae233a13cc045180a002413c84790eca3ad46e18c070cfe302c96d840f1eaa16a46284c0b88563ad2603cc0504f21d946e18461246a3ad23b2c7651dda30123b2cc0504f219fc62a8db7084a113c2238c0688f301147208e35051239ec5944279808a301413c8e411c6a4d1c33f847923d639ba23cc0451c82113c223807b0ef6353c72c8c6525ed09e66028061008a3a64091851d1cde0fec1e288b911f6022423c8af30eca1a4c13c806b1232302c8dd826f1de1302e23d81931342013c46d4279878a22e400b844704f11d9674c83c5008a002400b8447268e49cc1428eeb048601dc0ba8765028111e60228c051d32048c28e83fb1cde0f1445c80890022005c2238eb508f219fc8fe9263050a1074104824300b601dc064915a88f330140228e990246147473783fb078a22e40448017088e302c3498ed304de09e603b8961028609e423c893508f601444d0451d889e111c03d8c4f0a3a3ad46b5877b25ee3b4c632c5c920bd147699a840f1eaa1472627c017088e0a3c15380728a3b16a42278441189e15d48ea851d21b23bba627c045001231440658c6d189d31462278409088e340c7778e3f1dc9313e2278409088e362c71f8d86980b301475f4c4b86e208d261dd141134530a64f9893f0c0227d2613c5e5137930964a78345129530760c98191134d2f562278bd4981709d40228e9907f60f144d64289808a390420f8e34808b0a24022807f1816306699a90da808b0114144844f089a) (ReplayFast.packedGroup 6 0x1f345064ddd9412282c3dd89ea9bb70d7c11a4dd984e608c26ebc011003602b26eac409238937466cc8a0d0f9227b26ccc7d50f7a27ba6cac7d50fb628226c6ccb514121f6c4f64d8b889e11045b6c40916da19126c4c38127f5361e50587bd141135c60228cb50f9e1ef49158a0a9abb356472d83cb1c4535661e383c91c3135461fb8d4786ca0dec11a42039a8a080c4a34d4592860c6c4d64d438382232a6a0c7cd134d32d63e787d513d5217e47587cf11b51c8e03981b300ed19ae1d4823684071f2c4a2405f90be080c335863d00be256a336c9bd1e1e24da02fc85f0cd618f4391805f081219b42fd8cb512ae34e633485d4996b0a0402287650f861c6c65a89411a72357435b4d398636412265ac4090e2a17643b38cb185c63d8a3b2c40914023c3c4a4471b88121d944d5466d8c720a04022840913e21c542ea85d90cd21d9c17182ef13f20fdc3e189a88cd7080c42f872300be0114204866d04121c6c2ea85d90cd219ac38e8ccb086632c42fd89f70f6e27e2658c2ef05c6011400880171412282c3de87bb135e27ac1fe81cb21991c762fe860513e919ae227801d08121c8c42f82030cda1c6c2ea866b0c7608c238dc04513fa27fc38e871b0c0a1f344de89e709ba10cc26784c311ce00ec4e6849713b519b6101885f0e46017c022866d13fa319c4ff89410f6e1f3418d8a0113ce3f8c0e588c48cdb102433685d4995310244f88f0f127d19b62048f0f0cd225144a387b71291080e42f805f008a113c22084090022006c7cf866d0baa3c3c2ec86691f420b8c1778f8b1fa2193437b820319520fdc1bc80ae995326c449a89a9136617f43dd89a109b6269a101cf9f008a32a410189f703c6261a101c0450faa1ef44f789f909b617f41014ca9928e1ef44a4466d90be1c8c336863d12ad19b67cf8723008a004400d89ff0cda28043dd8ca88cdb1c8c4ff885f089e110465889ab0cda19342a888c499633e7c022801100361f54654c9e71927137c26880ac992327f42f989f090bf017c0228cb1008a32a4391805f081227ec78785d905d60b8c1778c91067a35044d683fd07ee1d9c27f81cb11911c8e65a87231926350c022805f10be32c635186a11cc9217e65a8723192631442e4805f13e6280c4d6831b1a7201142278447140a1edc868821f140e0bbc0fb885e9953113c22391f9196131466288ca91405324e6488d45063e26b42f589348e4732d40228d470e2231e46488d450e46324c6a78d510bd61f4c49f8641128d35466a789f3128619042f88a05137e1f5426d89e89a9f177c2f289429a8f32d46a08d438bc2177c5014d41877a01146a08d429a8b0c8c6484d43834234e44fa4d41877a011438c87d9034227cc69cc64125a134d61628cd49a631c4c39990689a5f26bc2f089a89a4b2ebc7af8d5c99fb113c2208767047a193265ac05f19fa088465a8d25044601444618cb78bc2232a111ccb7044626ea65bc5e3196d349602f8cfd196a113c2208f1f0c9a0c8c10f82ef20921c9c37b86c51e3e08842e480450882004400d86b71aba1ebc8a48d251a5e2d3407984df01422792697c5e31a5e237407984df014226e2697c011003603245a64d2d936a178c4e54d258e4e1bdc11080110036014c5a64cfd996a33f431e8d250bca17bc2f889f713ea26ec7cf84d512fe272c18086eb08661324270803b13b2125c4724d25927e178c2f08937128a1354008801b09c22d3267eccb512aa17944974cb5996a33046328cb5198218e420480110036170c86886dd0e061c0467e8cf71a0710cc680c04f015933f62e48045128e251463489390f6e1f342f6871d129224f463883af0f5e152c219804f127600ec24b88d499ef17bc2f889c099db01442194cb580be32d420485c30e021c0c31d844f003a004400d823104d23cf40564ccb9382270c3db89c4996b017c35b47598eb22582445ce6d0b9e398a02fc01d196a332c65a888b0c76102402f85d519823202634cc69128d319663288ae99d710cc26e8054998310245b6c6f50b85222e65a840900be17544458045089e007466089f119d62db481e8231046a477414a8299140225044d587c90f8617f44f389fd09b626f2675c2a5054218f44d5894118ce27fc2fe87d5137a136c4f34ccb852a43a2660c44f0882330411d864c998332d4022844f003a18f4118829b052a0a648d48cc1127e26a44fc85ef0be21f244fa89bb09b62792660c011002e178c2f085e5126e251465fc4331977138402a4cb78bc2270265ac23b25a132c620485d519a233a42e7868913f532ae50189fb195317bc4a14ca592da25bc3e5897080bf017c223844f0d5647e4220840918f2324417187230bb241a433987331471324e2208409080e170c8814c91889e11047c58fd10dea191263cc2df0d963f4202fc4470d56403c02f4b2393820fbe300893680bf222c13a8417088e113c35591f900be0fbc5918b7e87df110435590ee80bf01144458275082e0fbc355844f0882192c0d082a300bd0fbe223844f0d5647e4022840913f63c3c2ec833d05c60bbc5e489f3164613fc0d090d107de16341fc4b23889e1104204844709f61ccc7d7488b808a113c2238b23111633a435591f891173344389871105f21c5422684470036173c4fe8a010f6e1f0c3c689ff135633841f3836506fa40ac3bd888a9647))) (q (q (ReplayFast.packedGroup 6 0x1da440c87db130a078c2d6895b133b0a84120481993d62064431c5fb127920662048f0f0bc2279a36ac6d513de1f0c4f546d58fb61f2450545ad927a1f6c4a2440186fe16ac478805f008a16b429386f308021b5455f8727127a1f244a446ef940e1f244f446d58e2216ac204840718f21da2200c5ad0de623c42d58527167a16a41bf805f008a100436a8781070a50f2200c7110812101c3b48abf03c610022d6cb3d0b5216b44c38cb518521bbc1bf82ff0b56142c47880450812101c6ac852313a6308414484c513c2121c2498863103225745a68f83133a36661a282cc9ab311342208fe50a5d32d62d5844d0882135426d852e8b5b2cf41bf85ab008a113422085ad196a35646cc852f0bca17f469c84d51379356602f88f109b635644a888f9117535662fe8b3c996b1f4c0f189828b5b2cf4373837f008a1f543e985ab0a1623c42d6898313d2131429189dd139e121c2498863103246b426f88e88b5b2cf4373837f008a1f542d5850b11e2017c93f8747184224cc49e82b90a46131449c893b0e1e121c2d684929843017c00e86b918421ac259ec37f0b5623c402f80450022006c59e8d59159a27dc3ea89e50a4632d26acc3ff13ee1f3c4fa4b3d8812149c59e93d513ca1f6c4fa4b3d8812101c3888acd13ca1f743e489f31cf627e247cc1c11ab10dfe02f83ff071e10244d488f9167a26c41bf89351e1e3c7c69789aa86ff0e3c4d48b3d136223c470f838506fe50f270fc38f167a26c447885ab0a4e269c70f838f00be011437f92530f0226bc3998de78f8226ca59ec8f9071e01144a78b3d135e1edc3e689b3134e379c2d588f100be113c00e82a11c4604f41b68d59046e01c4730c3b90cde428a711c38f00be3c3445c4b3d871e017c47c894f0b5623c47118b3d1269388e09f92531c3f078c4bb437f86fe253a6f3c5fb126932d626f80ac91f30e3c70f89ac8b5723c447c844f071e16ac6f389b08b570e3c02f804507fe26a42d5874b24fe26b42ef85f70e352cf615086b896670dfc59e48f991e2011402f88f91666388c1bf836d1cc2388c022805f0f9e1d141c781a1196a3e0415388ca996b011402f87cf196a0f2c6a191aa9cc3011402f8ea50faa1f4c2048acd1cc227a44f98983098a27740f1894309b626fc7878ea7882627ea752ceb10e963ab2730c05f159a01143ea927f0e9639842d589e5127e017c00880171f4e137c10a80551ac5398622782a10646087c82494109c4701143e98e2312b2017c93f8acd1cbf16cc4aa4e23808a1f3c3a2838f089e00740d08d951b0d23e622788f911e2379e02f87851b4b0e1400e8c4a91f323e4478804514121f0c506838f0342113c00e851d1b2b08c4227801d220e1cfc11a4071802e111c03880730cde48aa6acc44f003a356228ec045071e068402f844f003a14744668d59854e090404286b506da43d228ecd950a39243e6ca89ed03420dfc4878d5903822332487c3cb0792243c5344d599c463564487c2a7119923e647888f9121e36941bf92529b4b36943938b4d80be2b344fb86f7169a10242708f0f1386178c4ff4da5930e017c56689f703c6251a5a6c01100362d32566c4090eb5243e4ae88f991e2017c227801d0f0a1bcc3bf8739070a08d247bc4090b7923c61c7805f008a23ec47c88f1121a23dc3ea87c9121e244437987330efd23de478890d1206137c00d801109a202a2478c8f9071e23ec02f8045003a004400b801b0f9e1f6c3e187d9121e240c488890b0f0a46e479187331f920d0c37e86ff11e22b6447f88f7159a234426e85f911f923e61c788fb008a11342048407002e111c00d8e5f1cc224343ed87c30fb2240c488890b0a421c4c8d48f230e660a0447f8077021a23c43b490691bbe1bfc47c88f7068a379c6d28acd028a234445581c71c4539861c788fb1cbe017c0228409080e1c4473089030fba1f2448589111cf70a043b48abe9cc30e3c47d8e5f0022006c29084df0151397e022844d088214d448785370f9e13444864e5d9406281c3db8a049cb71f045014e59808a004400d80a7015e072426c84fe9caf113c00e8d469c9f113c22383ab280d1a6e00e90168d07393c34d86831d79393e75d868f1d9d18ae31589549c83256c3e5895885330a9414c4e3f889e4bc2712c54f1f21387e02f8e1300893846008801b014e134c057438f871e384470bc2a5089e007414cc299046134e62048d389c23017c35c838e9c1f3194462438f808a017c70988c908120e3c70782a31962176402f91611c2227ec227801d1c2e2ebc33590609c2f353c62889f31c2b1bd45584e1185461ae2707c05f1c1e0abc35c4e0f889e0074922805f22c225621c7c44f003a44241c74c29928e270c2fe89f6871f017c008801b071e0abc15483ff067a3e7c55886f7015d0cf619e8c28871f3844707805f089e00748b0838f1c2a32ac1ee823099571024171831b0bb232aa70ac05f0d710e3e7cf831f1f160e3c1d483fc86cb0114227801d046208d41ee866f06ca0c7c6ee4e138d2a1a8475d4e1180be0a8c8b0801b06f60dcc0088e111f4e2814053804509be2ff450183af0f6e281a708c01b06f60a8c1b980450022029c05784d917fa0ebc6ee4e0f8022006c0df81c51c1e0dcc0534e0f8022113c00e801b1bb6029a6f0d0cd182137766ee8de113de1edc4f64de18f82) (ReplayFast.packedGroup 6 0x238c05b925e8513011413c832f1ba106b61da8047008a1f540d68dd104f2259c4908289065f0cbc66089e4865f24f469c85e513cd0a261cb80450faa017c20492951f3e1c9c78789e512fa1bdc4f382b905fe272438681f3081626e4270832f11c506b61da81ad05110cbe8d680b51e650a2602380450fa61024203828912da249c26884c5072e273c4ee870f065e27cc94a86f51286137c7c1830703de09dc474899903220aec1a486c707990cbe02287d300be102c0dec4db137d06b61da804700be007400880170036136c0d688f311fa19b456c840b09a223fa0d6c3b5008e136c00b844700ee017c0de84d1035a0cbc94a8835117a102c46141ad92a206b445d466d8c762b32197c4db0022005c3a39208851f25a4205896484e7248c205891c837b0ed402384db0022005c0de81c100ae017c9ba88ba817f10243364047808a1f3c1de8017088e24340d08d8d0b5602fc023899b0e7e441c03b895b1a86232c0d6c2a70109011e05f8045077a1f3c3968349035a217c02382ff013a2612023c045105a363415d83bd0b5623c449483990342011c959854b13be02ec4ad828f065e212c42082730796303453440479b1a06f41de81a1088e011a416cd8d037a16ac1de81a1088e19bc023c8cb12b60a9c02341ad86921cb415d83bd008a1f3c6c685ab11e202fc494839903420c240c880b5035a210414ac2730cd219bc63381f30eb109ce0f68045034210242eb8c6703e607c43ac8c6907724acc14a853b04e601840ad882d065d23c602281a108121c343878c6713be19a42eb854b05de1ec20d6c0450f9e02fc49483490732212c7bd40bf808a16ac6c683bd03420eec6b8854f234219bc63387590776153c02287cf1c4a266c6b8866f178207e48d08c2b13be06b405f80450f9e07cc1a482bb11d60c2405b8abe876b0454008801b11e22ccc7cf83b4966723c41a980450f9e0ef42048407034236342d58d3918ce1c3425284d309763e0c47589df13360c240cb80b705760e54068881d108e20f457f81f312521d643378d70957f21044258f7c921f0eec96f48f1822a01141de8011003602bc0548f9f1b1a03b426e8c188e8f137c02d4707881627922d6c9f30816273a29bcdd1136626c43dd89a685430dfc4d987c51359017e02f8f9f00be0a8408a85238022006c05783b589b2029a1c7c6f3062f31e4698427984f228143ee89ec84f31f4c3ea89e880bf0e3c02f8045062e09e40d0895b1f4e232a13cc53705420ed418b899b04f2006c08a844d022201142918f23125203ec6448d310dfe2afa18bc3170a6e01143e78279054204541c7805f0342363469c8c670bc227dc28e8e108a6f09e400d82a1022a11341da8111071e017c0228409135e16b40d089b1180249fc69c87470e961f3463389a70a6e24641dd854f0f5e1b142de8d2e8b5b0e3c4d7831785420454008801b062e243a13cc38f008a09e44d789b30f6e26c42d688f1071e09e42d689af008a26cc3db89b10daa0a8408a801100364a0a2d6c045071e09e44d789b30f6e0c5c4d84279808a0e3c13c82a1076a017c2d585ad0f86267c5038347050249fc38394530812101c3b492330e2a27e42f08a008e0f0c5c47845ad808a16ac1c786d505420ed438385ad157f045470847078542045402f801100361e143839282876b0a8408a838f00be0114008801b076a1b545998abf0b552cce022838f076a1b54150811500be004400d89af13661edc4d88abf8e72206455f46d58daa36a21dac38f008a10242038f83076a2ccc6c689af1a8226c2599c2a1022a017c008801b10321bf405743b58e7e0a8408a805f0022006c3778ddf076a0dac55fd22d015d0ed615081150dde377c227801d0e7e0ed43d68ba7071e017c02286b9034114de4c58115089a110407d83311be2213429b88270256062c4cec4d311b51bbe226801b0222389408645ab9b0e1f3c3e18a0c862f017c40c82a1071e011418b85ad0f090c5e16086ff1a62006c08a844f003a004418b89b30f82269c29080a90b56429218bc2c10dfe34c400d811500221b5429080a9062e1bba487c0af094623c247cc7130e660a0483448f185420454008801b015e1bf41c7805f008a1dfc70887330daa379c4d34707808a0a841c789af0a46148402f8819022a004400d87070151206637f873906d61e02383c3170dfe1bbe16a85ad889e00742d5c3810469148e08a801100361b544f587130e66206414090690dfa1bfc057451d88124c2a1bfc6ef0fba1f1c4f742a18b5623c4150837f027e494a1bfc2a106fe16ac478838f00be0114227801d0a3a1f3c3e185230342243c6ca8a0c8a47011429383830b591476150837f0b5623c402f80450a46147429385ad8dfe3ea436a4523889e0074599451d808a017c1c781a106fe3634478844f003a232c0e088f91aba100614d823085430dfc2d588f1071e017c0228409080e2cf42d484010b5a06846c685230e0e14744c28d871f06256c47c807103c631a4227801d054114762008b3d0b5216b447885ab008a0dfc6c685230e0e0e3c0d0805f0812101c3e787c3130e28347c1899d0a3a0e22150c2a11cc208da4cec1e3128e26744ae45ad88020dfc2d588f1008a149c2d680cb9032032c4f448198fba1f6c50145ad808a0dfc20088f10b56149c36a8713167a017c20484070502)) (q (ReplayFast.packedGroup 6 0x1134203844702b20bc417483af075a0ea42d583db13de267c496855f0df212e44c489e306964cca0acc15902560c7c1fb81b70512056411e86b8851306b4227801d046a0a244af41b782b204ac18f83f7089e00740db823506c6113c00e8ddb1cb106de0ac812b063e0fdc1bc8bcb1cb105660ac8045035a385c0d883df02560c7c0088017003606dc58387b105162eec580428b889a111c0b3855a836f113c34d828b148a056602281ad1c2e06c41f3805f089a007400880170036377c7c8915104b61e240b1901721d20434151829d037601540ac8433090906c650387d113dd05660ac874f0e9a36142118ee082b33a54309874b083e10b46b7412b808a06c43e681ad008e05644d989a7025616347c8412b808a06c43e6804702b2269c09581b5117104ae0238159008a06c43e689a7031204ac0e088b88257011c48c898b0e5a01143e689a711f6300419880fb10962134413812b0a2a268c4ce839f057606b402389b3008a068405a82952451056602281b10f9a06b400e8011002e006c0ac8ddd09fe4a5c2a8895282b301143e68355022a1f2c0c4844d003606dc0e581c9021a232445688cf1152056414c88b682b302d41d780450f96232415d872d069a0e7c1988159109614ec91493a5234219bc46281f311650d561aa81c3039622aa1aac01d0022005c00d8903037e4a5a18ec63b07fd0a661448dde83f30ea4189835f07ed06c60d68047089e00744d78a0b075e06c418981f91796376c1fb41f9808e26bc022882d11e213fa0d8c047135e06c414c882d008e39644d741b1930a011c4d781b106aa0c720d8c047135e261447881f903621e94475431d921a0a660df88ca8363011427f89eb008e26bc0d68a0b075e062418e81b103760fdc494890d0a260a244cd839f01f6155a144c44f003a0a220fcc045008e26bc0d68a0b11e213fc1d7844f003a20cc42381f911d60c740d881bb07ee24a44868aff13360a2639f8361220e08c20fcc1ad14160a2405a80b7125207e44ef4289808e26bc4c28189119606fc1b7890c835b011c022878b035a37741448e5d0b361edc4d782990a9a23c60e588ca8a9b01143db882d0a9a0ea4008801b07f60ff41b18f608a9b01143db89850e561c2c227844d003a006c4cd83a1105a0fec5ea8379121a04442a689450636087411b454d97c60d2c375830111e225bc0f7854d07fa0eb4494833114ce212a2a6c2b905c20c7447592bf1066043c2a6883c91e30c041a582b90756375410e89fd063a07c447592bf1066211c41e83310a9b02dc49489df0a9a060214cc1ad008e01142cd87b7135e1e2c1448e5d1bba113c00e8313053208743ea8236905b0abc46547d586260ea41af83f885330c4c02287b7089e00740c481b70392070c49488eb121a02d43ea899b07520d7c14c83f68fab1cac1a6833101f605644268543104e277c095851509762742336c011003602a22d5c44f089a0bcc1d481fe8b37011c4d88045035a1e2c1448e5d1bba16ac2cd866c8b5716ac4ff81ad141217bc4a3466d808e26c402281ad0f160a2472e831b0556087a2d5c1ad008e26c4022878b051239746ee84090bb2166e46682ef05c60abc0e583fc85131efc3dc8a08835b1e2c0228289035a166c26885ab0a6e19b44c3805f098a136c26f89e1138623b4205830313ee4a547d08947007a27fa29bc4d1058214da336c0450f7206b42cd84d10b56017c4c184c509b6137c4ee89bf11d216b418192951f42250c4fd803d807a104c52845ab93a61ee44e7459b8b361ee43dd89e88b3728143e289ec835b004400d81ad09c213547cf80ac835b33042cd81ad1385166e660828105121e2c02287bb076a2794268853709be13446eb45378e22113c22680110036137c37c90690e860ea48d880a8876b16dc02f42898f16011c02f80450a6e13444d182739982136c4d4840b1341011e02f8045077a011c3c587bd0a6e16ac26d84d11982270c0dec9d3081627da023c047037a282402283bd04e62dcc144860518d10cbe0d081f103de319c6ea8758851328240228b7308123c3c13cc5ed18cd09ce02381bd141201141de81a1141a34e463385ef18d233b446641bd9982011c02f804513ee06f41398278837b011c4fb805f037a27b4139c4db1386102c26889d2837b011c5068d3913fe1c347cf898705720bfc0d689c3037a1c9c26484e10d8a27844769087016e06744b89259072e07cc79841bd93ee17944a341ad93ee017c20e840b13a61bdc3938c28808f01143ea83b5008e06b40de8dd104f2441c3628727065d06f60d683b5008e017c2688cc1037a136c6ea83cd098a0ee4337910724561ec436287290e7e14ec26f8727051209cc1cc866d1272273446f89c70b36263a336c40b127e27c447289d9132a166e18381f1016e104c15d8bd8851324dc4da89bb11ba26dc4c689bd060e07c437480b70e1e121c15d83950b3506f666080450fa6017c2d681bc835b0ed4023805f035a0a24268866d105a136c66083cc905b01143e9805f2456136c660882d137e24dc4dd8669184d20b62d68669105a102c42fc93f0be227c2416cd2d139919b602f929509b60f3448786c50e4d0f364e289f908162752144c0450faa017c2048dd112ce07e41cb89d70e1e0a2494a8f9f0e4e3c3c4f2897d0dee279c15c82ff139207cc20589b909c2) (q (ReplayFast.packedGroup 6 0x296216ec2af15a90a962f185f483171f1c0c5429d8f7618da14cc385188d0a2e1a68afe84cb06ac5304251863e28a2106c2931bc5080e37986ba83ff0ebc7bb403d8e8a00f20f7c4672661073621092d883431b4c25a418b8cfe42320acc45f1c0104ae215936a8227049c9b740c398a6073203ac4091e1d01c6466803d82b2011401e807109fe01d415780c280eb01d4022803d00e213fc6ee81590256113c00e83fb02260d948a882348227011401e80710187007400880170036232c3e6929680eb0564022803d00e237741d784ff0256004400d82a525262f2c7b08fe280e3068426e80c302b204ac0d68011003601c410183fb00ea1f541b180a680eb06b4095815903fe01c447780c304062f541fd814325260d8408989110316267a038c1ff028606840618159025607bc1fd8071252601d41b08113115222dc0c588aa80e304ac0ac80c3034207bc0388e3e83df2264008801703dd07fe0d080c302b204ac008801703fe083444c81ef0dde0fec0388363154108360ff81a10186056409581ad00be24b410183fb041a06b40958085119d08360bd8175286616620ffc0c302b204ac0d6805f0022006c0ff892d075a080c5f183fd02fa05ec1068313014d08360d6815902560ff418d894905c600f4505844f08824a4c3268f970bde2802101c2af119d07fe0d080c302b204ac0088017113207bc14c8071154107be15781fe8187068401e8159025606b40228017041a0ebc26182030e121f2c4ee828b04ea0a744c187d52362266429286ef057613744748311016e062c493922b0a9e19440618061201609941548ca5128607bc128418b831603ec578429d8406068402287cb053a1374474429d8406068402281ad007a083426187cb13ba0a2c389805f04ea105c0ac812b075e0a741fc8b410686102405b87a510663de426789cf112614ec52485b70d8a16f44f9429d8406011401e87cb19560562145c0450f9605640d6803d041a0ebc0958cab07f9080e0ac8045035a00f410683af0256080c1fe82e306360a262048c510bb227f2101c03d1196080c0ac8279889e00741664203807a056410182971195080e01e8159008a06b410683af02560ff42048f1913fa0c6c62841a1807a056409581ad008e01140d0820d075e09e44e08a0305120ff418d860304050a2601e81a104f205640228289128a0a747204289807a09e44e08159089e0074104828905160b361518230851700f446542898022005c14b8059241109e602281a10f9626fc13c8605128509e60ac812b008a06b401e820d075e011c3e589bf051209e41fc844f003a12547c44289808a1f2c0ac81ad007a08341d7812b008e0ff413cc6051a89083650587cb140d068601e8159025606b40228409034222647878a0b199617b450041a1807a068469c820d128a24dc2f68940841b34e46368d390c0a17c44fe40719fc60b8c227801d220e19bc39f9321046a01d403841a1807a06b40228a0b199618144a4403d82b204ac0d6805f063e0684268803d1982136c1e68fe3055e06c201ec1a109a2056418f8711025606b402f803d14d60fe417483af20d21bd426d83cc807b068426d803c836f50f4497403d834213440ac81ad00be06dc29b820d079a27544c492951f42131426f89491402278c4778301007906de095815903420c7c514871100be09d420b8b41036e09e42688289159a06c2144c12b02b20c7c0d08017088e0f7404080771812243a13cc011002e1d1a0dbc4d100be4a5415481b1918622ec20588bc834305646078045034206dc242812b02b20c7c0d681b114521c441d783f904ea105c5a08acd00be01142d687d1043b1c1c4e441b789c2135402281a1036e3e7c4be87d1130506de1648dd68343056409581ad0022006c0d081b705920874106827389c209ca10ec31f1fc6226415788bb055e004400b8cbe83ff015421941b782b20c7c0db81ad1f3e26220d0c159063e10740d081b719820a043888159025606b402f844f089a0f344c486f70faa07fa0dbc15902560874227801d075e3f8c7c483f8834310740ac812b198206b402f81a1091a102c1e688991a72217a0d0c159025606b455882c9083a330418f805f0dee0f347f18899054a50f449c4159835a011c02289b302b206844d387d1135a330469c89a91356178c0238159051206dc008801b134209ce26a80ac8343056402384d1134609cc02f4159808e26bc022812b035a26cc0db89770dd6068418287cd134e09e47c8898b06960a2c0ac8b72852b0554578428b898616644d2850b099e268c166924710c220e213cc047008a26bc3e689a7036e25dc18286eb057206b44d9853b0a96153c4d28919017609e44c5834b05162dcc16e889305290b7602389af060a20544334295899e268a145c047135e0ae41828279131602ec3848045051621b4936832f0bda1c6a145c0bb00be108425942798176011c4d78709008a06840d689b30812101c39f8f8322a2441c334875918ce0e8c0f982dd10d6178444989a90e02268a0dbcf9f008e01140d081ad136606dc3818d391a5e319a0dbc713058241a40d08d3918ce434469741599a7209e2095c047025605640db4289998226a402f84d91346102c27089a0836f33041da89a882b304ac0ac81c309a206da0e4c011015106de00d8011039202a20acc12b035a) (ReplayFast.packedGroup 6 0x102420382810cd21b6c46286f318c919ee02984f908f207fc1488209091a19ec46485370cd2383a33dc05309f20ebc23c87330e260a441048409080e19fc33086db0df61bcc19e466180a60b7c20b827507ee0dec45844f988f2011402988cf0cc223243df84f88cc3014c20486610df62d52330c48d08f21454460805f05220824008801719d606c229bc05f1982136c0d84515808a014c3e084f98406232a23cc29100a61ff43fc88c90c02232a17bc4791a650aae42687cc8523014c457829103fe0cbc46788c50556232417b87f90cf50bde02980450f7e3f1446542ab80a60aac3fe86b6852322bc029844f081200741488f0f0ffa351c6924291915e1e9472782910636014c227801d0fce3542148c44f0812111c1558291181503de07b84f9140d03de32d866113f501c643385411225016617b82eb1655015e17483f480a7014c457882d00a63044008801700aa016426e84e100e2015c4068d391c1d015e0298011002e304402a80590996038c07b80f309c2137446680710f6a20b429b87f10136015c4498515089a111c2ac830f0e3e2214443884710f6217444c897b069a262242ec44d088e15644eb89ef114a24841d68bc507ea03e41a1911f10ba264c082890291332b8c5a88899132224041d48363184522667bc92cb069a24b44cf8911020a2f12449c0530022005c608805500b2135c45e486d93ea17bc4f8486b927a17944f248678a7614f42f8893a90c325c46ea89fe90bf39c42e78e829067108c4194857928a178449f484d8a7614f42f888be9073113c220903a9067107c6ab482786f2209a416c8c9105a145628a88ca905b014c30088ae904f113c220864b07fd125624a8946902b31444a089fb0c0227f2144c28918a225023eac9f712fe0d444d447cd8a8222b23d2c44f0022005c223801b17922f1c339451580a61452383cf0f0e0d1e2622784090a9e1c0c51747598812101c160944482af236c4d78bff134903be4a783511295014e029840902ae330446488cb0bce03ba3a3c7110e26202a0abc05302ae07dc46186d31192177c4624709940627745ff88e88ddf1bbc50187078dde27ec2f089f28ddf32442ef85e713e91b4e20485d88d7705ec75d454d8a8630f20abc053088e113c0ab8679065e23242a688c48cf7179c46546598e0618820abc053119a00f40ab87ed1192232c32c844f0812111c60546598cf60cbe2048f1282af233401e80530a6e113c00e8011002e111c00d88b91166232413d8157065e1aec03a87eb0cee231494b86591d0615bc74546bb9166232413d8397089e102422388cb18160c2c86a88b710ae230c983867b8bce2312197c5371172014c464827b0b8a00f43898409080e0cba0abc537116622e402988c904f61714466803d0e2610242038157065f1e7c3cd86db0b1622e402988c904f600f429b844d0882007400880170036204c94b80750dee231429788bd0cb2143c7444157916622e402988c904f600f4223801700e614dc227844d08820074008801b02ae19ec94b80750cee231486a8659116e3a0c74583490ace32b41978e888cf7165c01e4157965214dc7108e191c36014c2268441003a004400b801b1c3a107c45d815710264a5c26a852f0cf5055e70d8e19083e22ec3da87eb099e13748ab88cb117a22a40ab8faa80a7014c466466b889e007433545f1880e031425c4163889a111c0b1855e8b57102436e86df0dce16f44fa455786221c7a209c311061226ba02bc6eb0dbe2612029c03d0f6a007400880170036155c3c585f100ae014c0c48597101a13542649297117a22fc29e850f069a21bc2bf405380ae014c2f885570f1600f42268441003a004400b84470036104c40692970b361354264852f117a22fc2ac850f0a7a3932209c05700a622a4219803b007a1ed440084c3119622fc190c6df17fd015e2ab84091e1e0a043c5844f0022005c22388c51176304402b85ab08260c8433e88b30cc204ac31bceb3084a3af2209c8c50f16101c4568c1d164222fc20985431d5e10ac76b45ab8e2216aa2f8c03d08123c3c40186370be11a6e1118ca9137a17e44fe4637807a201c401831b0aae1cac3da84091e1e0a0429b801d0022005c00d843300a600ec46288cb252e22a418884b1110a22347ee8817053a17d445688b3075a1d7445f853d14c6487c0c48199116e0fd41b188aa8beb19848de4557807a155c01e84091e1e17d446787e90fde166c02985f08b37007400880170036166a029c053086517d6467803d0fd21fbc2fa843300a600ec00e8011002e006c46588b9252e22a418584b1111a18ae40b80ce8beb00f43f484091e1e17c646288bb0b5717b4465459b91724a5c0ce88a88aaf1fc44674551808e101c06284b90b164e1a023c047007a26c20d6c03d035a28322a7c95d0c56256229bc4090a6e3c3c462854b119215362f385df11963304461454b889e0074a0945378a6e232c28acc110022005c28a4537919a00f445785250c022322292c71908121ab42ea8e0e8a2b32ec02c44ff8a7e278a27cc659140112d632b896a89670d441a48974892b24cc1a88934890b27cc2f589f085130a24628860113f5068627c81a0876b151c870439f875e16aa150c56505410dbe08b8bc286cb186c5e7434d8f762a12198cabd19f90cbe09e8b76860b0ebc52f43018632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc36d430583fe014c3f287fb052223120ffc057117207fc029801d0022005c00d929706fe01143b8830486ff014c29087db0f990c160ff805306fe14ac45e8409080e01143b6876107a622d417f8305068a22dc1618c431f061b6c45688cf0e2e1c4445f883b11950c1602981ff0ec21db43ba830486ff07fc029844d088222ac29886fd06fe01143ba87610ee20f4c45a834f060b0c1474a8281082e232434f861287a7014c0ff87610eda102420382c10db60f4c251921287a71134220809d10c90eb64e889cd0bc2272a0ffc05700a6102420381ff04ea22e41d687110de60dfc02287f50fc22324467841707361b6c59587630e521ce445b831524a222d21d6c01d0036004400b929700ae22e413a805311961f6c02283ad116a0b0437f8d311022152c29243ad80ae22e4465830b0fb6014c92a888f1f463c6c44188ad116e310c455819b069e0f4a180c61306020f4a18ac3451106184c180ce9510a21a1495641ff80ae07fc45c42ab903e08d20ffc0570602011415593f103fe014c4588385062a32b430988c90d3e3a541628b2a862b014c0ff88b100ae0c0402282ab27e20c541d68b2b00a60e1445b88c90e72207c62286f3118617cc46543ad858622da18ac0570602011415593f100a60d1418a8b2b058222d218ac2ab1192014c4588345116a30bc28e88af0bee230a155c301008a0eb40ff80530fea1f8c330854d062a015c029844d080e111c1558c4303a6157c04f8b211196233c45688bd0b3622fa155c01d0022005c00d92971196233c45b82ab116a227492a431580a60e0c18a46e387360e544cf459b861620ea2a6c3ad0022005c6f0451588122d52180c0570a2a22e418088c08197032c4d389af0fae26b228ac0530de60dfa1d6c515075a0dfe29088c085430a841bf89a6875b07fc02983ad070a22c21d6c045075a014c2a687f5119515362cd854d1161166e02b85c50012327c54a86128a9b015c02293f100a62cac12043ad8a2a07fc02b80530e320eb4022859b193e34c440886e30a9a254c31e82408dc7113c6d24667870a312a2a6c8b103fe050407c8515075a01142cd8c9f00ae1c640298d3110221534226863d103e1e1c9b387290cce212445b83950665199e18588a1110e48bc333899f07361e5429d853d0be22642333c85311420e541e883450cce0aac90f4667931202944ea454d80a634c402b844d136615340a080f9129e18f440f878726ce262c39483a106662124450921f0a7617c417b454d80ae014c1c2894e875b1c6402b80530daa153469887d70fb60eb22cdc1ff00ae166c04f809d118222e43da80530616065445e88b5245e22b4371888718863e4c6cc88b68a2b014c37985151196230402280570fb622e228ac0530ed61dbc12088b083ff004400d81ff222a199c02b81ff0b36075464f8053089a111c69888c11156233c28a82ab204a329a28ac409080e1d8c28a86da8ccf23040ff8011003602a402280530dfa1482330c0571171153602b89a700a61b544f58d310fb20a044f443ad850226b20ffc1ff00ae00740088017003622e4455929703360eb462c8c9e875b007400d8011002e4a5c1d68521008a015c45c88ab0336014c2268409080e111c3b18d31204a233c15580e9194d148602b88b900a61f743e488c90a2323e446743ad80ae22e4029876f0de60114180c7db119507fe02b8053089a00740088017003607fc07c934d21e622e4455929703360c0445a82ff069e0c1436e86fd16a622f2182c01d0036004400b929700a611342048407088e34c436d88cf204a0aac7494301803a006c0088017252e014c2268409080e111c05186ff117a34c436d8511119e40941558d2a83ff03a40ff42f7934a14f44d9407180e225220ffcc7f115506ee008801b1fd1015e17b81ff00a600740088017003622f402b81890cc220b40518313060a22a446781bb06020fdc46587fd0ffe232494b82ab0cce22fc25e85ff117506ee17b8053105a0c4c18288cf0cc207fc45e80a300ae06ec455844d080e111c17883ad229e4d540e788ad097214842a688be905b06ec27d80568cc3395c02944fb8022006c7e3405780a607fc45e86fd037622ac17b844f003a351c204840707f614541f486db05be015a1f4c2e705e60fd217bc011037607fc029844f089a102400e8407002e111c00d827509f61ff43f387ff07e60fa420b88bd252e233c45588c90dfa0aac28a86db0e2a47e481282f68a2b113400d87390ec2044463f44fb84ea014c20b86610dfa34c4467851509f519ee95c80a689f713ec460466b8cd61f143df89ea8cd7396c4f446698de634c227dc1bb00a64ae470843a986fa113c22684410812111c17983a9075a13ec9b341bb916207fc0dd809f117906ee02981bb0cd2004400b8055182119a61be831b112e2a34335466183fe22f20ddc66103750d5637e8d30837706ac0dd818900a60df408a81ff117a0d5445488ad1192029405a88b506060344412888f0cd21ed43e28a550e66233a334c053008a49543fc88ca8cc3014c1be81ff0ffa22f42958fb3116113e62048407102a0cf438a82910df63e1a23cc7bf0fae27ba148c4090f4a17520ffc29100a6102400e8011080e005c00d8479008a13e43898733075e07fc33d92970cd2232433087d70db61f3637988ca8cd3014c39987130412) (ReplayFast.packedGroup 6 0x10244e287c90736011410189c1101a0c2c04e827d11ba13b40ce86fd07a221545d588891656155c37085bd137509f64dc89c50f920114029844d081200740088407002e111c00d827d136a027c2608a890ab226dc0cd853d0c7e3a4c48d8763035e329a13ec30b07361f2400e8011002e006c9178a81110a223c5448fa32346065448d8c43277e263204ec9b9138a080c4e0830b0f920a042268407088e09f414589b5245e22147bc82cd013a25e41a2898d1886157c48d8f0b093226da166c343089a110400e8011002e006c5448531069e0d1c4bc8951131a1bfc31e881e8517007400880170036027c0518a89069e25e213ec409003a00442038017003613b437e8bab0db61ce44c68345068e0a2a101c7c9008a1fd44e1820306860d44929897884071f2402287f51386080c4538fa3114221ec3958f27136a0b348d2819d04f90b36184827d89b22372101d2a9053a14ec29e81df923617c44db40fb817e268405989b900a6113c22389bf0fba011407d880f138a0e6c0ef827d04f624dc4b1895100ea0b341148c2f0ce626344bc820d0e5e0c1417f891b0f2606547ef41df816626e405f89a1137e1f7402280fb101e204437989c507364fc42048407082e2cac3b186db0e521ce44c6831512f2077c4dd83d306020c1410143d3803a004400b801b03360674544809d11b9077e37988f681f702fc05989b9134226fc3ee8045089e110407d881316da077a145c979014a2a220efc0bf016626e44d089bf0fba011407d881308121d6c4df89bb03be080e2fb893683bf26fc03a85df137903ee07d80bf134202cc4dc89bf0fba01143f089c107a634c207dc0b3137202fc4d089bf0fba01143f089c1082e09f41ee40bf816626e4029801d0022005c00d80bf0182080c1d787e717fa011414589bf03be0b0c16f8417131a0ff41fb86a7036606fc3178c8d123603ec544428b850234c437e86f309d9080e05f80b31372271414587fd008a1f0410189c087bb0f7449b438f80a61dcc1f5944e851702fc4e280b3137226fc3e280450ff20a2c59142cd8812194432b85dd13790a2e4df87c5008a1fe422240c18182014a13cc2970599077e3f38d31008a1bcc3eb89c0817f014c05f80c1852e09e205fc38f138600f405f87ed13821b7c3f883af0f6a014c060883711ba155c442884705160fd4171831b03be0a22145c053089a00740088017003606cc0df891b151204341458ddf1319077e204840705ca0b8c25c879f0bad03064e1803d017e1fb44e083af0f6a0fac06088dd03be2542060c9c3007a02fc3f687f1018226fa1c7c9c3007a02fc3f687f1137e02cc1c780c181822c8a13cc27900a50e3e4e1803d0fda13aa0efc343159e15f44bc40c183be014a05fc9c3007a02cc05f8937036226f467b80c1137906c60d889c3007a0e3c4e289b9136e14f44e1872b007a1ed44e08809061e37542588963110a0e949e741b193862714395803d0f6a26e40d889bd071e2704404830f1baa12c44b18885074a3f743ca829d0a7617c448d438f90060a420d8c9c3007a33dc060c8030bd626fa05fc9c3138a1cac01e87b5016626e4104831b071e26fc1408803017e270436f81b1018222147ee85f5053a258c3ae891a818349542ab897911ba030404d41b193821b7c01e87b5136e14f40d888a3111221a425892550aae0b644bc88dd241e028c4da41b18e5600f43da80530bea06c492b896312361944106438f938600f4059867f101201d41c743cf93820f744df4305868a25e46178950816702cc4df8305079e11164e083dd8812179c78789bc879f02cc1828075137e0e3e4de8cc10bbe26ea182c0b3137e24dc18289c1071e270c01e87eb052217ac4de438f860a270405989bf00a6113c00e87f7008a0e3c4e287c71342072c18f83dd15a208da182c937016618044df41ff882e09d41fe41b1874e150c95740b3816624dc18289c1061e0f3c3da88070ff61fbc4d089c3138a0e6c36f871f111e3e8c89f89bb03fe06c21e7c0b3060a00f44e18057079b270449b85fb13750c160298801060a0a9c4a84305807a270c35c863d12a102ce05989c110023c7c01e89c28167082405f8719016600f44e18057044502ce10480bf00a6101c3da88070ff61fbc2c589a11386271418586df0e560e6c38f88851fba4aa43c985f50ca2258c106891b0a8626dc26384bb097223744da80b303223eaa0ffc057138600f440389a104ee258c6ea8c6a83630f3c1a8895112f218ec28e40578df61452029c30503fe0f340d888bd00ae0a0402986fd1a621984182859d00890f36268853683631234182805f09f207fc1e684df088a06c21e6c4f903fe13a42628511088a1234330830500be011446183cd08161f0c4e04511860a07fc02984070e663f4a222c661060a0114222805700a61bec28844e989f2123418281ff0a6e13a227cc1ff09b61374029852509f21bec46144f98cc2015c182804500a6102427c87c316aa27d227cc0570502014c69884f913f114962048011002e10cc02a8f0f196e2312290c9af1a5e26a42fd871a89f3015c28a805287a7102436586fb0e0e13e202bc305008a07fc02b801100360f4c45c88c90fb2324c46543d380a60b0437f8d31060a011402b88b911921f1c467430587a60c140ff80530ff61d521e9c1ff00a61fdc465437f8582)) (q (ReplayFast.packedGroup 6 0xa6604784db017e133c26e80b300a6004400d80450152070414c831715e50aae6768052817f006c05f8265811e137400884cf015102fe05f87fb07321bfc2938383089e007415582c1089e1104595864905ce457a05fc3990a4e014c0e08383011e1374059844d0022005c223801b008a3e942cc87850e72136c261856304ca2bcc31c843319da00ec1d492b705c60bf45e38c2b0a421b8c20088eb1336277c4fe8a53057602dc05f44018f860ece2fd89f8875325244a287c312690e6604784dd0022006c26780ac872f023c02980110036013c0534385854e10021a7c2e906790cfe38886f320d10c5e1bd9238860330944a642e988124f5215cc2af1fad07c61c282408167014c227801d01661f8c8d482310c7a3e9a059c08f00a633b40f882b901660cf215cc011002e006c1758281043b2f1c14441f18de61f8418b408f813e06bc379808f270234c2047c09f011e4dd205fc1f11e61023e04781af089e004400b8447017e016c78f8075064619cc0d786f30e22027c3a28fd102562caca1d860d0d0218c205fc0f3017d023e05f809f00a6105c047807901e609d414082eb05d2113c0088017088e016c03a8673142d06e60d780bf043a06e40dec13924a506e6029821d017e06f40238301013e06bc38887210812101c9c086db0e52004400b81b900b60c8c03a8209038206a403f803b0f6a0624660821f03da07dc15c8397067e0d3c38689ff130224941a88f8c872f0e641cb8914869f0cfc184834f1256248c48b86e70b620d4495e433f91ca23b446c833f0b6216ec17f92bc869f0c2405a80d525f21b1c40e42b991b625dc4b089ab134e246415c830318350cfe476835111b108760de8047060202fc0d784bb187e3f2c38886f90812101c16086db089e113410e87430766004400b80f300b6014c03c807f003602a425f81ff0e221be4204840705821b6c18c844f0882111c929821f20f60bd40c3421d837a011c1808011002e02fc079805b035e12ec61f8fcb0e221be4204840705821b6c029807900fe113c00e8f8307761e64851823683ff1134223879b0ab106f605f80530022006c0e281bf037a029c05f83eb035e0c7c94e41bd817e014c0df81c5035e3e7c39d40bf835e02fc01e81bd069e25720dec1af0de606f405f8011002e1c9c02d8300837b02fc02284b1035e027c19284d9037a0cfc26f834f0c8218f40ff821d18761f742d6434f80a606b402382a304a10cfe0de81af089e110419f86f30dea19320ffc1ff06fa0ea41fc41bd817e06bc1a781bd008e1bcc19f41bd835e136401e8711013e102420381ff0db62b3437981bc869f1b1419fc1af064a02fc7e8428f80a6113c00e8b2b0e72513c146c28d046d02fe05f8cc1035d03be077895c817f027c0d793810e2202fc5958409080e1c8436d84b1089e1134220864d0c8a1fa43a1836d067e45ac0a040bf835e1c4404f93810812101c39086db26ea014c00e8011002e50ec2de84e3051e1fa43cc879d0a9e1754a27829f051a02fa147c1af0e4a113c223828f09a61acc1a7807509d3412433e44d3813e4dd40298017055a3dfa147c4e3081206bc04f87210b7a50ec9ba80530022005c3d282910a9e04ac07b944f05460a7c146880f00b6134c14744e3813e4dd40298409035e1c842de943b002e1fd43f087a5052204ac07b944f1efe0a4c2d88968898f1894022844d082e07fc1628c9f269a32341e5811711f50cde38886f30812101c36d87390ece0cdc1fd44b1896212ee29181ae8963027c90481af0e220b042048407063212ec25887631f1512c625880ed00a6513c63b809f0022005c02d829f106a1e24a1d44bba4a606ba258c1af0df20c6425882d5035e1c441608409080e1be436d844f08821d9c868864c896306bc38882c10812101c37c86db089e1134929876706e60d9c02387430fd2362a24cce910c2511e635783fe835f06bc1a7c09f002e3dfc9ba41af869e027c9c281af013e0d3c0299375009a004400d8445815a0ff6380862087db0bcc1748b2a87a724e44d1827712c90bb6204840705da0be43b143d18df618820ffc2df05d207fa1e6c66b141611e4503437f8dc22ffa065c0cb102201121a7c09f0447102438e82230d3632a478785f912890c5618289ef09fe24b2182c305124214f448f43058a82150c4eb408f811e0fb2180d209013d0b366b9842d1db10a2e204840706fd09f620486050bda17fc13e894284f709ec60f427d9e1e27ea0d7d0d10eb102fe02d820720d502ce37d8d3081470a04051409f81f60a0405f80b3013a027c051c7e90cd2011a04fc0b3017e03ec04e89a1137227043ed830b008a1f8c4e1820304fa12c44478fa30516027c48d919f06a2028c4bc409f816626e405f89a101f602744e087db008a1f8c4e1820304fa0c2c258828b111a21cc33f8053089a110400e8011002e006c0d7809f0a6a2a242898583268e38e2145c01d0022005c00d819b013e2a2213ec9c11386268418589b90fb626d4287922f111a21cc13e819512361544271427d9372101c2bf853b2499080e27689a1137227043ed80450fc6270c204840704060d441a48979131a1c147c14203937227044d087db008a1f8c4e186df11ba155c4478fa3033a0c2c0298409080e465c58e83d11236258c1ca8ffb131a08347c187010799027614089a11372) (ReplayFast.packedGroup 6 0x11401e80470f6a268c4d289b1114a26ca0ddc923125217ec48941ad808a00f402387b511be23ac46d88ef11c2166c4694119998206bc20485c30e061c0402980110036340a043c9d10a1e2822038c045007a011c3da86df0aae1c7c18588da807b01c40d6803d100606bc20e90f9010d01c60db81c500e2021c08c81b700a606ec0df8045035a00f40e28809075e08741518379112e0fd41718f970511087622784410812192c7b241bb810e06dc26b80450022006c10e8701014e06ec8af844f08120dcc517421d836e01c40e2c4d5010d06b60438045035a282426a81b7808a06e20d6c045010e1c640d782ab128e0ff40bcc5fb13ed046604384d1099e06ba059cf83046d026e27381790be1021e043805302322fec029844f003a09e404d81ad010e0ebc008801700363ee41fa82e30636087204dc44f003a004400d80b301ba026c88480ae823301140b18119035b014c0df801b00220714054416380a6113c22082af0546192a08cc08704a206bc155808704a2011408c87f11a7200f44a38a090bde27fa08cc08704a20ebc022844f088219143258acf0812004400d88150bb20b8c1fa8827015d021e0228053035a021c4028807035e33b414888148223004400d80ad016611da043c0450372014c043810d809e10ca043c0530022006c0438045021a014c0d68809055e11340088407088e006c05680a901660c4c50c83f50abe0bc4814410d808a004400d808f815a1c44227844d05821be4834874306be023a05fc485127d02ce008801b2029023e008801b2801021e0df80a880e310243778f0f0679011602980110036023c05980bf010e01c402286d509aa10cc7cf8d0080e3021c05f80b3011e01c406593f10866043459584d51429043605f80b3010e01c406580c1021a113c00e823500a6113c00e828d03e103061618739067d01c6086844f003a199c0478433011e02fc08680c10166014c227844d003a111c038855f0352310c11a82a7289d01c604780bf0182015c3fa82ab0166004420380170036046408884b905ea2f1c0b18071030321b42fd85e513f9058e4f2886313d504460478053009e021c08680bf09ce0444a298e948233023c0608c77011e19fc20e81191eaa3bea08cd34723de36f2088c053014a171c39c8301054e0902060c2ab05022cac31e863905ce4adc0db4087821a014c1be808701821ff415c4087821a0df402981bf011e0144154831b010e0fec1f683f4818304341be8053037e030413a83fb07d204441f6816316550446029810d037e0df4060827507f61fe41a740c1821a0df402981bf082e03041fd83e90ff22cac1a7410d817e02cc029844f003a044414b80cb04f202fc0598111052e032c227801d168602fc0598111052e032c08c838f021a06ec1fa4119822202fc059808f0022006c02283cd09aa1384054411184ca02cc02984470502044437987f5067e3f4435886b905c60a6c294411184ca043405f80b300a6044402286d5055e513a088c28104ca043405f80b3011e014c22684090022101c223801b0f6a1ff40c08763086600ec0278c77072e1bfc14585150e721d8408880a9097a1564147817f02320c542d885211d260d1c4ca418184ca043404786c30a2a0a8414c8775089a02fc223902505e60be438b8265021a02cc047805300360dac088944f0866060403d8315158d0a8636180bf0d9a09943c384a317390a661558053289e0a9c0db4265821a023c204826505020aac31c829705321dc43b986a9165617545648ad285330a5c0478265002202fc05980530036011436a82dd0cf50a5e047801100a6006c21984d5009e02a2132c10d017e02cc1328297008a131c19b82a0852f1c44086844d0ee21dcc3fc8b2b082e4d3464f800909321b643094265821a02fc0598053089e113422380cb079a01143b8877307da058c5958717204a47e41f48297159223d448889031216240432d853d1a65058e16f841704ea0fd2086c10d02c6006c89041638866023a086c0bf0166023c029810d008a058c0e284e10da9058e05f808f016604340b1826503a2006c008867a84cb0114029844d088e006c0d982a10daa0a047e8833f099210cc17282e10e72156403c8111030d058e05f80b3021a0114029844d088e1bcc36a81b30abe014c05f80b3008a1bcc1e686d5055e1bf420384e709720b9417883f70ef21ae2086c0bf0166023c029844f003a04343fe87f504ca10cc027807f03a20a6436286fd0ede090427385f102c642f214cc10d0ffa02fc047805304ca10cc02781d118ee0a042268409080e111c00d829905da1d8c1799025030e04441b584fa8533006c0478011053212f40544299817e04343fa84e7017e113405984470ab204343fe81d1011e099440f84fb089a006c088843318ee3fac842428f91a22434480837f12090996140877316560b9c95b84fa821b02fc059808f00a6113c2268447021a0a3c132875f0ee60a6406581b30abe0aec59587170e2a47e418a8c3d1a6624444858657120d0aee0088c588533004462c833e851f014c03f8432821b014c226801b269a0444086873903660cfc0654265811e014c7ca8051009e02cc148808f0022006c40a84d5015102fe00d826505320e6405f82c100a6070415d82e7051e0a2a15dc08f0732136c05f838105321fec617915f0679))) (q (q (ReplayFast.packedGroup 6 0xf402f80870e4a03ec90480530022005c063906b01ee016a063c0fb2412005c0fb8f7e810f110407d803d00be0114226809b014a01c489b827d007a031c4f580871d6d029607d803d199e109466a409b8e2e2daa038c0fb00e241a419f86fb044501c6203803d00be10243b18b2b01f6014c00880170d8a1ccc038809b0e4a48242de87a50522029402d81ad019607dc07bc293043d032e07b80cb12d906b601e8636819703dc25a8972814b4824029804d017d026e22380fb008a00f4029844f09da032c50180c714161b9433c896f0cb63af2038c27d01f5011601e805f013626fc02287210e0227042f989ba808b026c02284d1138226fc1e783ee808b01c404d89bf008a41a401e89b9014a0d544e281ad035e3ae429e854103bd06be01e81b700bd06b604d8071137e011483480a5007a017c59589b9035a159c0d781b783fe12fc4e0860107b906be01e86971d91029604d89b900e226fc0229069035a00f404f81af014a159c3458eca814b01c404d89bf008a41a40d781ad1372270c28988fd014a00f402f80531d7215ac71581bf025a04e44d0880f1bbe12cc30941af807a017c0ff879b274d06b604d89bf007a128c75b803d013e1a2c762409b807a026c667807100a61024008801704fa06dc0d78eab241238a406380f300fe1bdc02d8e6320d23c3c35281ad13f63d942f189f2836f00f404d8ccf00e2102426882230e023d940d69068835f00f404d827d199e01c402f8eab018e1bdc25f9069035a07fc7588eaf0d2e15bc4f440c7940611ec4f5409b80a6102404d84d924120134063809f0baa2c0a063c071007a026c90480f3190a1364063906881374824212809a835b00f402f844f088210243af8a388137102425285c301350466008801b07ea2b3c1bc80a6813700f466a8071094a41a4008801700b6017c08c835516563aec3d28209007a3af4197869b0d0212fc04d4119888200f4029844f0c8a3aec2a7829f013e0cbc56e809b13e612fc152409f807a027c02f40c78e02088a04fc7990f4901c601e8cd100e2109466c409b9d4e2772038c9bf007a113c22387150e2647e44de89c50cae33a2022c03d19aa2d7420b403d80a6011401e807100a206e2038c433036d011e1498fec807b0464038809b013e00f426d833c807b011401e804700e21d1c08c84091026203c39080bf0bb21754175879920d102fe05f8d4f13f617dc4a0409b808a10740dc4071808a01c404d84d50371026e04d80c7003603240e440c7808a113c226803d00e2028c1408711008e06e439090690e86200422384c90ab210cc220852f0f6a06bc063820713de27b44eb88a51241031e022803d008e102403880a31002026c22684410a5e06e421984470992156422782810e221c848348743035e031c0e285d50d5a17640f691c5062a06ec0d687b513aa24e44d189c707a625943858307016e32f41ea4207808a00f4023840900e2028c400809b089a110429781b90866111c2648559089e0a04388872120d21d0c0d780c7038a17543568651238a0c540dd8729007606b43da82070f2226cc506894912e6143c13b8e86840f228c41080ce838b24944ff8a01139a28844f340c7808a06e403884c9007a011c40080a3089a11042978433088e156422782810e221c848348743035e0c5400d80170136032406381bb0e5200ec39281ad02321ed400e85c9038a1934114820705f60e4c067881d1fba3de43ca89d513c627bc965892c838b014c02281b9086606ec00d801700e2132404d80c9007a011c400844d088214bc05184470ab2113c14087110e4241a43a181af018e0c5410e807f0b921c940e286b2843b1724022803d008e01c4400844d0146111c0dc84c90ab21c943888281089e38ec2e78e53038b488433e41af82320114029844f088206a40d741bb808a113c226803d00e2028c1408711008e06e439090690e86200422384c90ab210cc220852f013604640c48c03035f04140bf807b02f605041b6864c835b0aac0db417993f2178c500409b808a00f402380711002028c08c87b50372138426484d511da238c47788e511c2237c374850f069a1cac44885b10ea501c608c8053035e0aac219804f037600f408c8521035e0aac0d6803d008a011c4068d39023201c40ce886b13cd01c604d81af023201c425e83ac80e300f420981af086600ec029804f02f20114023880d043a01c40e2888d13ae205c531421d823208720e2c045007a011c3da80710eae22341a1834906a6205c53187371322240448f873f233505e608c804502f1026e0d780530866013c01e8045008e2034246809b007604643da81c5180618ac44692c7043b06044a241c5835e014c219804f023206ea0d6c1af00a610cc02782ab023206b40ddc8eb11ca17ec46a41ad835e01141558119035a05e64a38179141106b60d784cf055604640d689cb13a217ec49c41ad807a104c02981af055610cc01d804f008a011c3f784cf098606b43da81bb135e282c4ef866d14a61cac1cd8053081220747ee91af0ca2256c2ea82a713fa31242fa896e837706bc15584c3023206ec49d85fb13b106ee0d784330dd2011401e804700761ed45ff41ad823206b40dd803d0826011402387b5016a07140c880d5104a223c10e89d11412282c45289de843b011401e80470f6a4b1c03889d2838b) (ReplayFast.packedGroup 6 0x409450089db0a7a3382038c09b00b2015c01e805f0c4a1fec4fd8d351656029434580a280b3015c01e805f00b21b4a00bc057007a017c00b87fd00b201c403a8f97067901c601e805f002e1ff4029807105522052038c03d00be005c3fe844f0fce111c339809b140227ec02b87730ffe01c459585c50d1a339a038c03d00a611342238717204a0fa467081b30609005e02b8045007a017c029816300e21fc400b8bf91029005e0388441089e015c01e805f0fe2191405983af0e26058c2048011002e006c2ea8bc70f320bac83480c70196014c0df882718460442038c04500a6043402b809b007a017c3da8409013a02cc35488070baa01c44fe89ff11ce27344f386df0aae3efc06b40b38626113c220864b06e620e204ecdd700e3015c04d8045007a017c3da8409086600ec26784bd10121aa42ea89fd13fe239c19089da80af011402984090022006c219804f00ae14747b280ac80af0604077804500a600f402b843300be10242ea86ad009e004400d8071013a07c4053409d81de015c38a80711baa113c00e9071051501c604d80ef0cfe0114155803d00ae017c20485d50d5a05e406a807101662182038c07101de19fc02282ab007a015c02f84090baa1ab40bc86511a7237543da85ab013a228c444871f0616148204ec03d00be1ed404e897312c20e6c8d7409d807a017c3da809d0e5646f2038c0ef0cfe0114155803d00ae017c20485d50d5a05e46ea807081ab0604022805301de015c219804f0076004400d8017178e0bbc171803d00be10242ea86ad0ca234e46ea82ab0f6a201c06a8945141223ac4f58a0b12de0c3439591bd1146208439b89290366046206ac045055603544fb85fb128d035602280530866013c01e805f05561ed436f80d50e3e155c18788d481ab03bc01e805f100e060402b8dd50022006c00b8045178e026c029843308121754356804f00760b8c17a86511a7203541d9876481ab223440b88851fba00f402f87b5080e1cac8d79257237a0b5c16d83a70a76259c46b80d5122a12e429e819927162ba20c0c04505560ffc4ad892f0bf625520bcc045083a00f40bc4057807a03bc02280530cfe026c20e8957054e015c0bcce6323fa399202bc09b00ae27fc0778045007a19fc20e805f089a11040bc880713ce060448385350a263ab48fe8eb68303014c4ab82a706f209020bcc09b00ae014c0778957054e01141558941135609dc4b581790cde1aca0bcc09b135627fc4fe8045007a017c500880d073613744738179032e0d4c8ca4179808a1374473805312ae0a9c33f841d007a241c0e08c49124a064471591fd1c51015e077809b008a0aac4a08057030103ee1f5881281df0114077843281ef01ec73140ef808a014c02883ff0679038e0f792ed1cd1026e07183ff0135038e04d85c9008a038c155863b1901038e022805325a2314414f8bf881970114008801b015e135c05340c7889e110437e87010c8902ce4a382771361029601e844f088e47e467440a3807a336204ec94904ee26ca04dc5c9008a06041558856810f00f402f8773198e33245954045808a00f402f80870146026c40188010139026e043809b041201142048f0f0d360c744a840a3810e011404d8053055a00f402f87f10fd21fbc101804d0441021e022840901363c3c1048087007a017c02984072412109402680a30fe21fa43f787e30d3613b418e87010cb23e0c07783891d19028e022805301360ab42048f0f089e111c0518323014a13a435940a5814a00f402f804501461fd4227844d0502021c2128cd10e4241a43a188030136110432680b306ce494a059c03d19a21024787820901660cc474640b38faa178c4ff898106a21c6a052ccc10147026c10484091e1e1a6c0299209009a004400d86590889026e00b809b018e011401e805f0f6a24dc4e08cf70bf626f44dd8dd51a724a044b189c50ca21aa41d282e90a3a270c4bc91af17ba228a04dc045007a017c40180a31002032c04e4087808a00f402f8017013602cc69c808710062004063809c810f026c00b80c7008a02cc69c8dd501360294312803d010e399449b89c112c617ec13b89bb13420ba424581b08167026c0598c710136032e00b80c79efe4822059c09b010e011405286250d6600f466c828100be113c0088017088e200c0518801013a19f4904805b0e4a038c910409b810e011405286250d66026c01e8cd90502017c227844d0812111c1048f0f063a1a6c3fa8803014619f43908b2d20d1029604d803d19b23aac022828100be014c204927f0d5218ec5958ebd0baa173c4de89f113fe482411185fd0dce200c0518801128226ac0bc89e7009a239c184819d25760d0c1a892531301026e01e8eab008a017c204809b24fe1aa475e85d50b9e255a04dc62507fe397a043c03d1d56011402f84090d5a1abc23c8ebd0baa49fc2e785b313e101c64a2896f04ee26ba022c0fb008a09f40388a02808b029402280fb007a017c029844f089a004400b801b0e221c8439284df098a1fac3fb906924120a443d2874300b606b406581f7041a0ec44114071881209f42f4860313fa3c3c4a24045808a00f402f809b014a01c4043872120d202cc3ce839f101d02ce20480450136029401e805f010e1c84834809f0baa03ec0d6844f003a101c06380b30195031e022809b014a)) (q (ReplayFast.packedGroup 6 0x15d4050428f886628fa146c6350e8a4fe2145ce6d023239a2144d3f705034e6c7f593b684fb11c47f8427b82f63b0a13bc4fd04ed09e630d823d281509de09b8364841b08346b342738c2a4372132c49f094e37ea0fdc1fb1cde0f2465642518f7a2aaa0d0c777094106060c081a10c31088e1df823504da09a4111406b867249a411a806b1765088e83593fc843b12dc019420d9b6601ec73542078e1a1c3c20a420388de47ec81241ff801a458a0fec46f033207ba0fdc3c5244507c6137823083df11bc8fc8f4b030107b63a292e6831f11bc0c741df849a315a050c0a1262a38a20e4c23b192907160a18243213100460089420837700447a741b9802245120dbc01124c906c60089050835f00447a341ad802240120ccc0110e6906460089190831f00448a6418d80223d420c0c01108a5007e008801e82f3047c5784163866a09ac11941098022185401884731e9e09bc68981092072169433b867d0d520eec027c553009d02868c680a082af3954728411188b64d1c44a847f081e19fc24685652481028600880a50222028462a8d491c6201ec6c9802d22ae050c8208af1209638bc0ab8c831c65055e0528d4900f63a146c941198022320a050c111014a31546a48e3100f6364c2128e2d08b611fc69b92ed014238cc71780d71c69044621281108123006404893a08223116c86d929f1c3104363568cf881df187c0f740d78c2a1aa40f740d58e8208d2065c235076e07f204ec5b304260272063c61b1611026e008809b1e8e377a060cc5f0b4a50da05fc019207902de27b858681670f1c14340a59eb642fc71440a388624fd204fc1292001027631a81eb06a20a1a04dc46f20a5023e09692d2810f186c11b407580f2325a038c1fb1f2d017e0c7819503220634559405988562bba02bc8331ce210b46aa4053870248c2028cb031eba47b2027c0111a3e4e643d74047886249aa022d1ed1f2e2c0a01ec50d23cd007619c812f267608da00dc23706ce08c200bd0fd0461004601e805f008a005c00887f509aa330400e401180221b7401e80530036189447b8047009e016414887a500a227cc4f880bf0d320a7c4454051803616bc008404f80221b7402280170036189447b84d50039011e00886dd008a005c00d862511ee00f402f87ed0fc2284c00ec011003a27dc37689d2803b004437486e71395006e00b803d00be006c00e87e10f49007600d80110dba005c388803d089e110400e864519c6027c834401b802e1c4401e805f089e110400d8ecf19ce2cac322801d802e0f4400886dd1b1623da00dc0110dba005c3888045007a017c69a9069003600744f988f70ebe135450286e9139d00760088017008a1bb426a89ce8037005c2278441003a2db401e801a803b00f469a80170e22017c595801b8d163aea008c017007a017c00e80110fc21fe43fa8057135a26a41488c4e8023005c022803d00be004400d8047009e1fb426a808e809f00744d8804f002e1c44022803d00be11342208409080e135426d8721099214bc4d189a7101e2694243850f1f061c3c2498ead19ba336c4c5885b20d21cb440d809f0b9a17544d5404f802e011401e805f089a110422384db10061fa44d389b109aa132429789a305ee15642878ec0808f005c2708044803b011400e830706120aac00b804509c2235200ec04f002e03040228053089e00740388051008d01c600b803d00be1f843fa8291077a015c05f4059802e03045ea4057802e1bcc0608711007a017c47b875f010e19041458300809f005c388803d00be113c226804f05821be483480570fd21d0c00b804509c2135400b80110036494c1b480a880af013c16080170e221be48348729077a011401e805f0812101c26d84c9101e07fc04f8f83008a005c26a84db0992015c38784090baa1134220852f007a01647628eb319ca3b2c25584ad00e2159c75e407193ce264c2e985cd1e6d0166022801709aa136c26480570e1e10242ea844d088214bc270803d00b2173c2e585d1199a3abc75680711326238c4e48395016e4e7a038c03d0ace3aaa02cc44d088214bc00b803d13fe27ec4f389cd0d02143c6c58ec280af10242ea844d088214bc01e89e1138e275c4ed850f1d5a173c7624047808e08da027c045002e004400d8272802f011401e805f0f6a113c2208057002e0164038804f0e2a026c26e809d0c8a202c94084c30f3210cc83487590076133c36e81571576028c03a88eb092e274203ac04f0e2a1104227805700b20274322803d00be005c405804525021e643ac809b09ba1ed4219803b098601c483486dd02ae2aec384867100ea1c7c4478fa30c0224c424a827a8147011404d8059002e00f402f809d1016130c0278441089e015c32280710e2a4a043cc90690dba1374219803b0f6a1c2403a893b0c02277a04ec04f00ae00f402f84090d52175204dc04f00b2005c01e805f102634e4406404f80b2005c04d8045007a017c3da805313fa27fc4d586df061602744f384330e3e00ec027888d11ce205c0ce873714c624942a889da813b026c4fe801713560c2c01e805f0f6a01644ff86df008a130c4ed871f110e3ef453984cf139901c602b8625007a34d202cc01700ae026c0438059135601c416082c313020d144cb40718136016403889e700ae00f402f876b089a111c5958d310e2e) (q (ReplayFast.packedGroup 6 0x53c0db42db8092072498a82cb8c2a36ac7568e63054e315c3528eb504862e4c354840d0ace3aba14fd3111bf10a5622e84611b790a2e07991d6843b059c10e41218d521dcc5b740bb82423f6a024c0bb04ea105c03e804884f315c49b641b78d820b2c422410988e6115430a810904de08f45a382791d522c9c0db828a851f3d04003913a8377052c14a40bb817606ec0249427039b164c0e6425d88aa191451b852e849f16a412740bb817644340dd4249a24a37ba0ddc1bb2186012422a80710c2a36b4016819103e106ee05d8049218601c422a81bb09fa18540c88e2b1d7237bc08b913b011650d4084422388aa1df41388a370c8902ee05d90c300e23584111808904220884904828e84470124219859327f2316c07484a30ee24f2a103c15f011d07c671591291d710796049812d2201069e1e585770345041e30a823d0672088a057c071015d02ee03881a680930124904807121b60972024c049020e0724355802d0c2a01c48618e2b1e5e44a41218eb908de19dc2d290fe809301c402480ba834f3d6c6ab4107809201c408381a701820a7a0d3c07100f636b421085b705b5041e03880bba1863992024c071009202be8618eb68093012413a802d00c2185403880af2412108466a8cd904263cbc8ab8243028602ec30980b31d7e0aa475c9207225237bc71580f30b2e035e0108093025a4404053831303a102ee20e823d1d5208c40eb8015001e16940ee81e720d617e42f1805b1d1e2ed2057c04908ce18943288071015e184c0949157246e14e410385cd21b6334c10980b31d7e035c75c84f125c212ac29f85170a321ba40d340af805a119c30a8071068608f486d8cd719a6084c7979157246e090c1248245017608c40eb81e722d207942da828705fe3ed2025d1c715ee0cec28184a5015d0126024920905ce01c42108dad1d6e041c3518ebf110244349c9878b0f3e012a083c0710842084c1738dad241200c42398eb70c2a0a0c17582430cf201cc03b82a90f1601e4025c1431d7238ac23184f10ad61522024c071042e0ba402490db1d6d012603882df08e60b9c30a8031110209bc88693931ff219dc16e85a50f3e1e640f88237047a466c08386130212007c09486430092012ca128afc85cf0b9c03884211b5a1aa433f847305d7108403892091d7e00c4109900d048601cc8b880791c550b9e03882e7042e0ba686d8d6085cf01c4173910d05bd0b9e354807105b90b7e86d8dac85bb436c1098ebf22e238aa16dc40f1b5902be36482d30a12024c09980ae8587024c00f42c1961a2cfa059c6a301650aee30981fb276a3872155d0d11f5d0a8610a82131aad0a7e6d685b700e236b4144d209081d00460088bd684e71a7c240427188aa4c7a127c4550d5209ca116c7251021083613782a8834f1d240d341fd8c3608f4934407d88aa1854355825b047643bc85b8b59192a1bec2d281e100f907ce54f822d1985073622a84a30a0e0a220e4c07f039104462cb905881c7164482340719d3a01c203ec25b289a07f4a2a407181c601c422d8425230e01f408880a122da0734150411180fa038c08890c3084a461c0e68d66822301f4071944100fe044486181f3039210948c3845b24fe4bac764858d057507ce21291871d9e0736016842508b612048b481d715350446071807f00e210948c39441054204440e4c6ab04b608ec80b944d056616941ef83f31eb219d4237873f0f5d04468618ec480fb038c038842508b601f4050916d022201ec86d8d628223116c21280a122da436c6d7407d81c601c42129187058a510422d81c9086604440e6807d218634ec13092eb1ac901f66b18d3f0b6e01f462f8a7f04e23e5a0e6d0c31ad1044622d8425253e461c08841c988b6109494f918700f604440e481cd1dda1a8486186ab1b6e4bb467c8db0839b430c6d741c980f6430c6da411198aa0832071c0712882044422d8425253e461c240867f0d4207347378e6d1cd6399c30d80e28223116c212929f08fe430c6a98e671b3a15d42b380a1222239a2038c11104ea10948c3944108b61014240847f0cfe1a8486180711e5e455c91b853903e614fc1d180bb0b9a093c418882f10d212bc35f8489108610f2038c275058a083403880a10ade072469d8d691ad64d5c6b241c980f636c463a8db51b6e11bc3cf927b0c2a2dfa038c1c91a7631746b48d6b18be49ec0389012839301ec6da81c91b6d0446a208111053e028421292dd230e3bb435281cd055639b214fd441022210948c3845b23de11fc33f86a5039a39ac736861b22ae48dc032853f1cd10446160811101410a2e7cb867c822310948c3845b1dda11fc352856f053e044414542c18b2610948c382c508b6120435286a1053e39bc86187711cda32cc6a98d9d08e600c403c910f00e60fc43928ffa857711bc9dd4259847601f482e943704b20054159807300de0f9c993815f2225044620f845b02221dc4a0d8e6e857333ec44040e181ea03846f542afa24a1154a13933f05110ab63a8851f20110aae73481191cd50196237802d00ca455c12181430cee425c81742a98c2a2bb2153c6a70ae62e4a0e2c02d00ca07148ab426984d2401a152c24114b909ee13d8dce85471ea433c42a1a1863b0a14fca351b41031e30d9299018d0a660c78a2481ab11bc0d8861f01a90a5e1938f708523) (ReplayFast.packedGroup 6 0x2e4a15bc1db1cd906d60288043036a0adc98d8e8b1e0e0a9c6e942b783b606d215acda305571a9c24141b580a2010c1819271154a06d214bc23d0c36473a0dace6d1b6a0a9c762405180a206d40e64293a8561eac7e08f84836b11543be813d047e4d848594051836a0144147ceb921b6078e2108ed680a3078c028878d0f6a010c2db868904762ec41478bb884ef15a40f6c74f206501460da804300a23bda0f1c1b51d6e0146028941d0c2506d60da807f008601440f681e304a21a3c11d8a5c84a34c5476541e380fe078c34792c883c74c540f141ed80fe1ed49d287ab1f824acc36282770e4e0ad20f1cec5283a3a5a028c7b500a1072e1498ef6838f10f432a8f10836b1ed40218051038e06d430981ed03c608ec52e90bf039635e46bd8569175106d602186a1262a06d20e3c7b500a2010c0e3861303c607b42db823b17620944147d0d10f5509463da8b9705562ec20f6ceb705723ae43a784f12065078e1828689217e35fa0e3c1c70f6a010c0f187b10f560bbc7b686d121a2175c5cf41e3838e010c35081b5085610cc18341b58f6a0c2c0da41c780861a843da82ff038e09447e29416838f010c3da82ff04ea105c02892530e220c2c35081c703da3f0c3798f8b0c321e0c17183250da21ce42eb81e3046a006400780a703822ea20f1c7b51f8a494c32081e309b60b020f1cbd116c6078c61641ed851e136c2158308838f010c3da830b0d4206d6938848280a3010c1808fc107ce0a5c09081ed038206d40e3823f0ef2010c30d931722fa133c0288f89002e170421a429787ce08fc1808f9f1f163f1419282b7052e0c0411f83e71f160c947cf8139070e074419c8fea852f134414b430b9b0642fc1814309982a2f843de8c1686030c240218301061609dc9d281c905510c061848043061608f432390d10f5602cc0e581c904f20b9c03890c3057107260e4830086170c2411e80430c8e1bd42e18fd10b42167c17182e11bb10c26021823f07ce191c86887ab01663e7c97e41218c2e048418487db0f923132184c1210c2e2fcc3e08bee860f2f8460987c3182d046608c87d70f8a2cd2182c6891d790c0e2b9856d1d810a4ea0e8efc80a30a4c02843018d121a8c74142ff8f621eac17086c51fa10bc621f918e85cf0b9c76a85691dad013e224804e818f115406340d5835e03520cbc19705e10bf635687a0834311540d042f789464f8217ac70f1e710bc618186f085db0bbc2d142eb86962f7a174c3090d8d0a5614a8ed708d636e2173c5730ada3b7a16fc0a11c6d094e1e38252859737b408e8e8c85873b7475a8eeb144e39ba024c04905860b2ca168e4485bb06eca0c8d9685b70b6c6d88e2f028a37ca16dc1bb1b26051c6c74279986209e4619427784ee0b6c3e987d915590b6e53c87cb14f5012602494431c950b2e2b885691c850b0e2bc8e550ada393215cceb70ad23ae2154caa715561edc554428f986a30cc3de8be684a329dc1288aa884f31edc61a41ed83da09e43ec87c7155d09e655387c3155509de5548aa70f9e29da129cbd3179a0d2c5f8424f96f6093c61b87d917d5093e3e987d10f962fa210ac42722ee3afa106c4a5015507b653b8a790f7e29f20f3d32d258a15545e4418b9fe6184a0abc79f0b1e2042090c6171ede30c43e18be682332c5c3df8b1a81672fd42df8f6b03161f2c5fb40499e12055a021c043016601246b690bf1d55044e5258a4d068a293a060c67f2019028e3a781130792050c79f835a80fb052c0918278808702cc02481e70862010c060845d00fa028a060c04321b6012408c8eae80fb1894162807c814708542409189049e0722023c3f32689010e0248043262a3ab2021d315041a02cc05180c103da11cc0248431042a011c2ba85730142048462b929f0086090c21b802321ca4f2478e8dfd0286047c80d41219cea39bc0b58121113e1aa415c4047808e0124731420d81664e3c0f6c04903cf4c546af40a381664c540f38049014636aa0f3c0491abd04260129126816702cc08481e7009202cc03d8e71221a38dc0f68eab04a601241099171041a3b72129c0491daa01ec738910d1c6e04946fc828f1dad07b603d80491ce200c4755914b029d079e98a80b303da079c024807b1cc602840248c57042645c412182a91d69079e02480b303da079c05041eda21a02ca0f3c0f70d4a49cc757414f80420b0a083cb57254102ce0a78253009238dc67a8cf11b7207b47388085042602cc3098eab0b6e436c0f3841d06de041c6fc40b3842601241e280b304fe3b7412182a91dae44a40018f411d5507b60248cf10d5601f412d823b1daa43a409285a51eb211bc99381ed1dad094e129814f0092021413b93151b5509de16d84612692028416d82dd047a0b2c08c82771d5e05fc0a58a2a85bb118405086a52692084c9318e8c85b74c5473142af878a4dc2129c6ab04b608eca2690e90b4a07847ac867508de4c9c8698f910ed6170a0f4c41103d212341294297838202aa0edc42b08f90766121829683931a945d0414f829e01240e48eab03b2436a0e4c14f0092072498a8dab1cc6118494f81d9883a0aba0dbc0a920c608240ff414f8092072416d8e7119de33cc6dc8ed51d56436c10985b70822079c079848d0922123c00381d903b6008484581eb20c637e408a8139218e477c933832b0652))))) (q (q (q (ReplayFast.packedGroup 6 0xdf41ba836318662f445ed82eb03490146028845500aa00340368e45011a3a4c1e480c702a215942518506818f01540368eb9001a39140468e9302460f240218efd00a2381c078819f019208ec8a380c70b5200640eb800f03d103c672281451b8e1dec76b406d80aa0034021806d02b20942046cb6100a101b6729931b1c5d014600687b50b32012402a8051011a01b4779812501e23a4c3a7851909de024c05140f1824a010c77e81330d122c52036c055011a010c036408d801a015402fc0a11c89014600687b50b32012402a804300be02347498c3d02820f2458a8af9274a046458d831f07f20eac575865b00a23bf2046c043001a015402f87b50b3201240368efd1de64d4c092808d0d121ed402193a5047e2c541be86471c2a09e2046c125008608fc3da808d02be041c3e98518811b04940468be70f7a1462046c7b90a3101b60ac805180a23b2a02fc7b50092394c722868f08be120a02ac10b00da017c02a8571170e00340a3878d01e22d8430981230f6a07ec1fd84fd0086058c04687b507f604d457d41638086058a078cb87001a015402f806d0216051c5b087b503f60fec234878d08aa15c402193a91bca1a44078416397da50ac7e0825c828f010c741937d1c160f2c6908d1d0ae2051c3098151a7624dc20a3c2710936088a085c06d00be01545c3800d008639941e58ebd0d221ed43c693ab01124df4124408da1aa50ac959922b240501b611d805f170e0154046810b00862d84309806d08aa1ed40218a470f1a2d8430983c90ae2048c9d881c1167605cc5cc8ae72362149c0828b91177e0d2c5ca410b96c2010c309806d0ef611a43c68571275237e2046c043170e015402f800d16c2184c036878d079215c43da8689056e042c11d84550086291c9d8808c8217010c5b0861300da1e343da8b8505ba05fc11d8455148e2b2c293931c80db0f242b893710286051c8208e0a80bf01545c3805f0c260f2400687b50b3215c4021806d0f1a1a2415b406d8ae2010c77b84f1024e01b202fcb8700aa00343da859902a2010c02f878d0ae2042c1858c3482171ed42cc805f08d21e342b886911cfa08f42788125008615142a484a90286051c6f2813325622a5a02fc57100863bdc74184f1024a49743a2937d034e322c7058143019204cc049940500be042c1b0936082a300343da859900aa15c45c38043047e05440af878d1dee13c43c68571024a2c5428c87bd0266068c0a38e0a82bf1ed415b8c35077a3f04959824f0d7a0ac20a8c055170e1a24021823f0ae23bdc27881250a321d143e993610346050c0a394051c1501565c3800d0f6a010c724878d02c611540a88e1d0d222d8430983fb05762fcc3d890d5285601520a8c00d170e1ed40218e490f1a058c0af823b08aa010c0a841c1948e2eb20b1c7b50b3201240218e490f1a057c15b8c350f6243547e092b317b630cc1a48ea90c25057e02186891c91041e021830b17d903c61498bf2819b2aac9598a64811b2d2c0838bf280eb0fec0fd8be680db1d3c28c400d801a0a3c006804300e201b498d8ee880db01c4757405988be4c0a028c0591e0d0036006808d019a1a440e587b50086014430982590c260f1c348878d17e62aac0d9939a80ab3f04170903b04a501465b0800d811a033434881cb0f1a01443da80430382058c30983c7060a5074107800d21aa081a006c15f1a1609d45f98bb919623b547a28d79006201e481f8075148608a45d780f100da003402a420f82c6184c1e386910f1a1ed4021820f04b31ec486a93a50f563f0417086c505aa094a107c18b16622fcc0df8aaa82c71a443c687b50086186c11e81630f622ee20e0c08d019a1a440e5878d1d6e0ae40e087df0c2507060e581c1052e047c6f741c1811a0334348878d00a21ed4021861b047a058c3d88b31186a070455540cd819a072c102ce6503b7430c73841cb840a02320dac0711cc505465238bb8811b05440218051011a3af40da8d7f22164cfa0dac0431e8a3b6a0a8c08d0ada1174155408d80a2010c04682591d05023602880430119033612c8050811b076c12c8e6c80a3010c02881b5011a3bf46e38e7f049a1a440668b191d2503361a181b5011a1ed40218efd00a239fc3488dc7049a34346878fcd041e2d8414b823d1de6381c5c782851e924d4c08f92b3078200049518bb90206212c64c408d836a1ed40e5878d06021a44183830916c2184c1e3830f0486092c1238b610c26186c0219043050e083c0468d91026213f48208b0522a22aac0d98bf2811b04740668151011a44e2066cd3d18f631f40c4883d103a033409d80e515690c3e3488b611632184a183c301039606d41878613060e0c56a0e8dc4861f072c18086910f1a1ed4021823d17720c2e3d892b31d510c2618081cb060f0934348900c860b50746834301836a01441808b61195a367c021924f1bca13f423a818c860301440da8d9f1cfa5074309829726ba37920e5c1b500a2010c75e8e831b9611ac0e58b610c26493c70582ffa082050c160d0b500c5072e0218ef70396184c14b935d1c150ad641080d0836b01440da82b500860b0417f8301263636c2180c45f0d1e1ed4126848316322d8461c42ffa63639a2160cecb1d164c946e942b7986a4e945f342b58086014415a82058d1e081215ac45d0ada0ad42b682b70d4e) (ReplayFast.packedGroup 6 0x11bc0d8818f0c3e08742c6820301e601bc09c854701aa07bc02781e1046248841f282cf1f96025c1c840d585a60832027c06f0272151c23781b1031e187c10e858d040607bc0f08a75009e08a491083e5059e3f2c1c580978aa608b43bf404f88de06c430f858d1c4e103433c8361009e3f2a037c18f0c3e08742c6820308de03cc88882410ca603547a981e103de129492482d105f648841514009801201bc03882c28013001403780090ee6165c1f58043101e43543b983eb02720572004c097036a025c352807119a23abc0218879001237b41658481083a404499f8daa812f32bc09b8097008601c473a8e731cf21a2c8bd41378086046643c934880df00146028caf00dd044e73290191b5901be2cb80f3022601bc14740bd88424c8c8828895017a0bd2089ccd924262eac246841d112901be08c806f01af04e4145406f8232035c010859701e6010c309818b02a204dc9448ea30062089c03781d302d2435c0de84d502fe43443d98341101e29c4089406f87e206ac8e1806e82ff008401881ad2512165c07981d302d2435c0de87210e4a087c056924903ee02542d380730db61d7c17841518042165c07980430a8e073c0ea882b07c640d48508875044e10749c19007030e07dc391843f089605447328ebd1d561a342e78b2482a32254207848d0b5202ac95b86448233035c021807902fe045408c815082ff035c2cb8079008604dc1f58773101e43540aec23d071904de0c5813702a337bc8088dac826f062c08cc1c1202237946fc90191c15035e2cb8043025a002438b87131a42342c65c8b810ee6184c346812904923442004c093025a0084079800923ae20ac880400998a6165c079930d2612024c010940f008600240d9815d21ae0c6426a903505f6016c0fa801e80134f7406b4005800a002407dce81013301c473b4097884a10ac731400980120014046c071009b48647314009809a02340028e6f0012025c0788e1d1cfa39942b5812509e205ec6cf851927d2439c6f286290266288a04bd44f1cc9013600280971ce2355c214804c812f00140048e6f011a39940bd8d9f1ce200b48258de50b2e03cc9ff93dc80130014004806d836a3992026cd570542462a004c0090d2e16c40364009a7be00160468119034e00147688ebb08ba0024718856f0d4a120a004c2231d76002471886a524e5002674a8ebb009a37d408e90111b66025c0048ece812f3a5408e90111b661a4c04b8a411acd025e03c82a4809b3aec22e91250d4a3aec93e8d66800b00140f1400984de4ef44404005800a01340d38119011a1174004809703461a7c22e8e3509061dd42b282f6812f1a7c0f840098d3e01e415288c7221a4f040fd8df71da613d48f34005809a1a7c0d381190a1602340028009010a0a9452e834301f603e427e81370456407c19c864f144629bc04c8097030a0bcc1c983b7065a389c105884f0ed21b7444d8225155103ee0bf82db1465001622e824f01f605441118df71b6e3b4c27a800481f7093c11180fa82a34d0412740fb9b6e03cc0a8404d834e023408c8ebf032e36b407d8e2b009a1a6474f404d80620ffc34c85b30426057ca258f2b153a0a1c0268ebd08762b140ce934281f701e407d41fb8b2a0fac7b940fb81f61a640f8c5b300d9065e0d38197047e07c20cbc11907fe1a642d9821302be0a1c0368a9d0c6a07ac026813d0dd62b140cb8b1e834f069c0fd424fa24a0a02124cb15161e14f45984053a7f2128c0294223894646da0fdc08d03f604640bd8dc9044638240aa846b0581088e0bd8dc908d60bfa0fdc22303f508fe0018106813b1a6404e422382321a642d8828c80db0ffc03641c1a18636e208cc08d0232070475d93731d85070608c81c104f64c9477a41c1811a4bfc08c93d6834f289c0464119823202340e0869f08ba01c40d38eac8383486408cc1190382083e88e8ed4838304640bd8403038202341118439041e513c0bd911d1b720b7c7aa9127083a008c7ea420f823202340bd81c1223a36e48ac935d053d04660e0808d02323ada103c4f102de443475e41199d5604646d6802d03e23aac08c8dad25c20074797860b0482090c0a38230803b4d749708f2f22ae37bc305801c8233118c2788031023238ac2b5816f26863af208cc03100f204647fc8ebc8383081c0bd81c1040e02340bd8f950806088c219820e844713c497082950879083e10786270511083e9048a82840f358410b8eaa83f7513c0f4c699278d072e2cb81ca83c708841ff869902bd072e09681ce83833adc6bc90ab1b89069e2b3848282a3187c0a841a38ade479207dc595027a0fac07d90ed236d05ce2d98f3481f716543ba80fa82c73be46e6935d1c19057e2d9921a828f075c08341198d0e18344639142803b090c0a1801c811b02340a3808d00e204620accf2b0c160546230869f1726403408385650486000c0eb8231046e018c120836d02860d840e8414780e23b9a08cd2191d5d042e34f8e9f0905041e109917e81e3164490e40c78d0e1834126846d1e6a2b6c2f28662811b3ae477d85b103c6103a036c241176101563a88241176d014628784108093014402a800d008601b477e8e451cfe1a440248b611d2601d6109926280930154036800d1c8a014473f83cb00863bf434887b5009216647798075056e2f9c092878f162a)) (q (ReplayFast.packedGroup 6 0x3ae2029c7b51b8a36443a5811f26ca18c459785690c1a1dfc6e3818f1b95013e74d8dad017a3712015c0090c260f1c34e80290056184c00487b5007a04ec89291111b2204741208ae08057002430987b50f0a013c015818a809f1d345f88b2f038630cc0279111030d013e173911d057100ae7b48e9b062a371a014c02b1db200a424e8d151a3203cc7b4804f027203546fd846720323c040328096809f3cbc80c82431e0211bc037402b80121a74014858d0a7603cc0c4803b0056013c285805315722ea40c180ce809f115c014802b00c200240598153009e3bda059c1391ed21a742c6874b272e37bc755811f15c22cbc1bd81a680573da4004869d0b1a1ed4309874d00564fdc9fc8c5b087e1bfc3c08733209e05b47db9253024100ae0048613078e1ed43c2818b0172031a014c02900121ed401e8ef50d3a00a400487b5007a3b546828d0901e6062401d802b1e5e284412280cf103a455c174810f061a0a1a01ec02101e64552015c021005203cc0048ed51de600b482591571c0a050ca07803d011e0b24309832706b100a600486a30052142c07980090f6a02cc77d8ed909e215a40168a9303da412c3098e09027203549848093238e00ac26880df1a3e0aa2059c0290a1603cc00487b5031200ec3a580b301e204540c58ff301aa284455480cf0efe20743998739108e2aac64c8a6e81e31d2c28587b5018f288c55481390f0902ce3a5850b0f6a4c242528aa900571e1419d877e805300a42858009007a1a8c079813901aa0d0c285845700c21ed40c4803b00561dfc39481990e661ce423a86510166469c08f8def017b16e485740b3956a2cc457a80cf074220744238fdd1fc240443cb402b82720ffc05991a70e9600aa059c3ff165e2c7c3a585b71d7500f609c80f301aa00843da833b0126503c3bf80df261e1ebc01e8fd1016500f60d981f9011d00a628580090c261d3c0148613078e1d3c28587b50f0a3fcc01e8efb0d3a02e650e8b2e807b142c7f990648053002407980210f6a1e14a078613078e0794351831317e100260148071001200f4021808d9cf24c6c731405d849a1a4c141820900b6008c7a44009801200a401e80432222017405c8071247a370202ec009005201c401e8043222201740ef842b1b5500f601e8029013200f4046802880ab0f941ed82fa807b0154014800900e200f405e8eef00e21a7c072853b031200ec2c68ee500a6054205ec03d005201c4777850b08ae00a401e80090a1601c47b491111c06370c75a84611e9a18340278ef0807b00a40388055007a02f40788ee0817b01c407892191d5900f60048029007a031a05cc461253d00f602a80090b1e04e401480711ed244440bf803d243236aa01ec46100e200f408f92191bd900f634f807112122c54139803d00bb04ac759405580ba00a405e8055017102f60388eee8173017401480091ed2039429d803b1d321a7c03881891c0602e4772811d090604ec43b8ab480ab00a402e80711dde142c3c28e990d3e015202ec05d017a00242c780290a761a9407281890076284443b8a9280bb00a402e8e9500e21a7c74680b924ce120202ec00900520174063c0712222031a02ec02901ca02f43a8869f004204a48048a5d155210e421d84810a36107424690ad00ba30bc05640bd805202f4a288e94817b00a40388009222202f4063ceb1264a36fa05ec009222200a47b48071026e02f4072853b031200ec34f80b9023a47942bf88711042033c55a813b08ae36ec08980c71dc505465d48877157104de2858457005201c40048f692222044c09b8e951d1a369c6f48ea10806059a089c21d022504de35280b900e204dc9a48eb0826f01c43a8934927da3aca089c58f1ed211bc101815100de0a642a38268817b37b490c8dfe80571a642d98c408053081409b800900520454015887d09ee184c8228196805700a409b80090346444483c80430056057408f815280573bdc08f8190805304dc0049111005200ac0218168805713dc09d90448053002409b80432222061408991110a76062420182bd036202f40a984f3005210f428d8411112a145c30786110b0221bc7ee802b049a454c14e868d0bc619920a9ced520323712014d111017a100c2798491091e00a421e40bd88da11946dc4029a22214ec3078611005200ae05e8db880531844307824d20323d248a98cf3005600a40a9887f0d1a4a3c41f41b1808606ae8618eda834f119c01680e5027244b40e841a39ed2062a0cbc11d1ed238320c8cf691c1506167b4815c82273af40898eaa82bf1a649cb41578f3e163c233861f038904de09b8e811ce244747324137826e0024888818502ae061c3438f3515b616a4104815e830f36e488e8dac830b3c0476d911d1d7905a67828edd203237320b3c4f30fe505767058df9203236420abcdc920323b6209bc15d0012187c0b38157026e21640c881ab0a5a337a0b3c15d0012444477c8edd1b9a119c03241578c3e11bc888879f113e10340bf8bc904da059c42c80b7145a055a0b3c79f0b1a341c76a8dc502d24ffc221415782ce1634101846f03ce401c392815682ff187c2c6820308de1e7c20683eb0ce62f247e581570bb2059c39286d7244105a62c682030f3e0a641f893f305f50576285813682a306fc14c41378012025e22b804e80df187c912905a809f) (q (ReplayFast.packedGroup 6 0xc6b041758006334a0b8c00319ad05b60018eba82d3000c755416780063ada0b1c0031d7105760018ebe82b3000c7154157800636b20a9c00319a905460018cd8826f000c75e412b80063bf2090c0031afd04760018ef68233000c73f411380063872088c0031c95043e0018e42821b000c6f7410b8006382207fc0031c1503de0018e0681e3000c70640df800637e2063c0031db502e60018ed68167000c6b640a180063b5204cc0031ce1025e0018cf480e3000c76e406b800635e2032c0031b0101760018d4c80a7000c6ab404f80063712026c0031b7100ae69e8003809e000c021805d005601ec029842b00ca01c4035804d0d4a1584771406b809e000c021802b00ba01ec029807119fe10ac73c81190006115431282c5008611c40d084f723d20602032c0df00b9014e02780030086014a015c04f0056000c02193151b69013e98d806500ba01ec000868b08be01ac063804e80d7017403d8001014201c4345845f0006120c2b781b91d5d019698d8071005636aa02cc2352196007a015d3150006010c029868b005500ce25b8171006501360388003008639e2015c02b00e21184001804300b23aca015d31b00ca00ac0388e63009a2e4a032d23b005601c4230928d1d5a000c22a8071013202ca015c0a100564c54038800300861a2c759402b80ca48ec01540598006010c0958480805700ac02c8b93012e03c4760402b80ba000403080030c4a0b1435791ef083a086c015406580ba03cc000405980ba00040018625058a086c20e91ee80570174000859707e64fc4088909d000601fc31282c5008608ec035916f05663fac10c8257206a0bec86b81bd10ea135493b4003a62a019490c80f7000602e4015805d006201c434f944b1d66042c02c8c570426041c795856f0af2013c121800708763abc75a885904fa0a1c0a18ded033603fa07bc0b900ba09d406f40b9800601c402e80f71b5501361269153032a0a12001c04d08c2479402e827500021a7c00180a0809b01c40268417021a02e490c80711d5a49d475740b9821e028434b921900e202e4757410d8226028434b944b243201c4759810d0165044e02e8b7d0435043e02e80f380fe3dd2078c3030ace3b1a072c26305da0bf2001c1070426000c143819500c5037e00080a0818f0a4424140978ace3b3202ec05d00e231cc063804318e6025a067c1f717ad025e98d8096818f4cf46b940bf823a2e8a035c23b07e61abc2cb93f10566095412b80d900d641cc0e9404b80960ce48fa40bd80861adc024409f88aa0262035c2e305ca165c392809e80bb01ac02e40b98ade2e4a035c0b9008601c403540b980e2290475940998ee21abc04c40b3972615e475a409f8d5e50e204ec10d1aed025e0388d74801304bc1f382390672025c1c386ff0efe188c00440998c36507a04bc12f26ed023627890e680f34354037c23b1ee101ae90491871d6101760388d5e80b31a5c2d991852519014e0388eb280a33d5c281806a805300c40ba81f3029d0076804843b013d000600e800100d9007698a800103b500268e590f280030004004801d0d6632bc006401d803a000430f859305ee50d462d80191b11007600080430482187c0109125273a02fc9fc400180020074027800100520074888807126e63aba027c0711d5900a600e802900560002014c029003a0004004867f01ca0084038805d1d6500a6000801d005200ae0388daa80530024000801d008619fc93f80e502b1007698a8001801200043da800d8d72010c35b40018012003400e8eb70052010c33f82131d7a3aac2e791111d723afc2cb80f300764cfc68b8e9b083a089c6f786090c0e441484186e117fe0004561853f23bd00a60218ebd001219fc8ec8dac803b003402180090d6e165c00e8009008606ac0159111008621e403c84030cfe4cfc68b8e9b083a0824113889500520a0a015d0c31da900a69a9843d0cba2a4452d850f0c7a2a8a00ec00d0086002433f804f0381003600486b3221a00740068ebf1d56055c6d6400d803a16340798009007619fc35c83ff001a0d0c1f58028803b03cc00e8ebf1e063bfc0b1812d005500761ff859701e6002433f803b001a0d0c1f580291d563adc6d6801d1d7100a69ec820f0b62104424686350e8a00a45608be5151e3e3411781a9168900a62d880510c690036309800d1d763adc2d993c2801b184c014800d00a64f0ca1d840e80a7102c86d4029813a3bd2006c129112a0ab4a1d400980520024021800d00e20232006c205001300a4004800d00a611549fb405380a601c400486a700520034888804300de36ec02c8dc080df014c00480290086008407280710d4e01bc02ed1ef083a0172037c2a71dc5014e0148009001a444402187b50392013c0e08dac809f476475e803d8256436a014c029009e0264027803d036a00a2027c04f0052014c032c0711d61014e98a8028809f00a401e8009009e01c435383ff1b5601e48c0404f8052002407986a702b100f690c8029805200f47328e8102720394015403d805200247408695001200a474086130e9a4e5c732402b80423d548ac841d091a06da014c02900561aec6e4402b805200243da869d0056013c09e859301e64fe462d8377007a2e6c6d685b90401013e014802b08ae002434e80f302720354027805302f6444475b8eab040e) (ReplayFast.packedGroup 6 0x194409780e923ae032c08080048013012c06b865100c201940a1806700a61e342b4806f025e4c5c004406f8102166419d87ab1531019e03081f3025e011e074804680cb321c0254053a5d204440d493128097060406b80610096017402981c500ce01f4046806500d616442519041162204d42998b5701ba02ac3b682d480a70604025805d00c203bc02981f327d22e8a033c04b00ba07140c0814b0135012e0bf80ef00a607440e7818103ce186c11d80670096509c5d1935d00d5019e0c081c500ce2e8c05f901080cf0714077805303ce06040838061025a019c0e6806a80cf100c07780530302035c236865102522c4c033941d0486195432f806500de1abc86a8b30820f03a40e7814302aa2e8c09693132082426c02381c500d613bc13b806481df035c80c80b281af035c00e90bf026d035e00e8120811b11b404640cd8e1a1c3c20d81c2811b15ac278814b011a4c648b24005803a1ad400280fb032a09347e780cc818b05fc0b48211004e00fa05dcf45014102de9f193c8816308f402c40a984fe1954143409d9eb6028204dc46b249e039c5d1408f808605b200ec01d02d2023c7ad817e811f026c00e808f008649fc33f80010d5a03cc0ae81670e96415a04dc01d013605fc90493f4813700740ac81690086026c22b911b021a455c0d7814b02c5026e00e80b702b100768618043032e00740b08099000242ac059401d803a021690490da803b430c16f808f0086065c33f8061004203b400e80b901360284092809d01320214105858b0b623d540af841127861074287848d038a42b45a48a56813b010c0cb86ad00e216c422c843b03c1026e861808f0cfe010c0cb82df003a02e403091250b0a037c1b7809b020e026204dc4a301da008486d86ad083a4f447cf80ad215a20d40ff401d81da00849f480df01264494050935b0ad6123400e81fb0151023e021809b011e105c13a809c8137023c50a848d02a6105c20885b1041d023e030808f013602c40418433241201b49088a828163023c000809b011e01b40ac816d01ca449422b8167035e3314002409b811e026c04ec43300c24824058409b811e000404d808f00c2021404e819705be02640508cc502be1a642d8820b000a10442c58e3c813b44749ec409b811e018404280c5223a07a404c408f813a026c0778433241205a405d8167011e11bc7b482030219023e0479156817703a409d8c5b0b26128c9fc917520da13b420c87e11f3d026e04e80ef00fe05b40a880c3021a03cc22b8167023e035c0e280bb08de096c04d8f590b4a40e205dc10d02c6096c2d9941d02ba424405d82092111035e0b6807f0272035c1ff85b304322c7a077c16127b10276084809d02fa0184904821d01de05a20bec09d021205640b480b708ae446c10240b7a24a039204ec10900c2436c05b818b21860b340f8817d013a10bc6a5409d824a10bc2d88d5b15ca15dc04e41f1885e35ba0c5c061021202dc86d841d01da50ec9c2817d038a075421082df014216c45438ae5082218cc2b28577091a182c2728071096e081a0bec46f040102de86d841d0b0a128c904802101da44949e880b71f3e492405681ff27de42b2084c18b241205f486d815902c604240bf418b8316087c0e2822302b205a40f881628447436ca1d911d05be02e48f080a0843f03b4010818b043e05640b4816302ce446c9ad810d091a4de210fc06121b650ec88e82df01724fa40f980de8317062c904817d21b6058c0bf81bb01cd062e892818b22ae0b7c05c93e901bd087621992090102436c54182199c2605720bcc12502f1083e0308c6f23e108365de819a84170b7c0508cc500e103160c880c50215023e0a180e900c2074c086812d011e426c0238f910892414a0bec06108ce0a52061c12d01d201fc1da80c321264c2206ac0ed026603540be42078f3e1ab423786791792097c1f08725272908160d7810c83db0f143a8835a8317062c0f6420389e6119c202843d0c1643ea0fcc00100a507de09c91d083c31d2c34a862c82fb024c09991d30e620ce40fb92d30d9e078471383b703f10396086911b02d10316820814322ae065a05bc0b710b20314072817c8403096c30f8f890b4a3d620fdc1330389032e30d823d067207f4065931683f340d40a741f7812604cc19c8731147a0be41798b4e831705140c541f5a13e044a0f9c2390672471c09984510e6208d400782390126471c9f5833b02660ce4228850504ae2d3c969823505f2459a0f8c14b22ad042e0cb911b021507be04b90c302a10776a25816c83b33d6c06f4069a4f201a2093c1dd222d028e09380a280974d040254091858e0242080d0cf020103363c680cc820341dc7374035804200d2034c06903b204020ddc143208206ea058c1e3016107b60dd805e83cf06640b0817e83cb056486182de8317052c07b40038006062a0f1c0030541077e001885e83b7000c5c241d580064da20e9c003240d07460018c60839f000c63141c98006323a0e2c0030c25070e0018cf28383000c67841bf800639220dec0031a3906de0018c9c836b000c65041b18006348a0d5c0031a4d06a60018d28834f000c65141a3800615ea0cdc0030b0106660018d7c832f000c76c419580063bea0c8c0031c8d063e0018e82830f000c73e418580063bd20c1c0031dfd06060018d7a82ff)))) (q (q (ReplayFast.packedGroup 6 0x3240f6835b06ae059c3a282c90a6604140868021015a022c07e4007809a013c0238031003201ec00080070282053c0eb80171e82056200bc04700620064026807b0002001c0a08029038a013c049802101da02b4164803b002e04541e2835706ba1cb400f804b0255007e19383c5028203e408a856b055e06940a1814d02924d9c1998449109601dc410824301a60c3413f4007809a071400c8115009e011c03d8001005e007c0ac81bf00be100c09a846915e24b8c27a82131e8216dc00381eb02060d14054401f8032007c028813501fd007e027802f003e014409593db000e3d02028c04d00a6013a00fc0470062013400c8021038a013c1e2802f022a058c89d93af0116032402c801e805f142c02681c500320454027804700f60004018853b037231dc0b6815902ea05c409b8add24c60f14010828523c6090c123824b0e9a330c0a182af033e3ff4186841d034621c40b48841005e420a026c019027e006408a804f009a0144086802101da017402cc21300b1017601d801709e6011c0188063009205b2028c04f0032045402681370076005c0ee8339008e01ec00081590c3608f4028823502c6075c973874500ba16a430e405d847a07f412180c10c8d01360238c77009a03b400c804f0062442c7bf8209047a186c02c90b7046a090c1b882830cfe191a02cc1d722564922026c04718ee08f42d4803b002e006408a8133081e011c63b842101da0084023803101be186c279935900b1012609b803b002e13cc0b781688033011c018802101b606b48918019012a01240a8805d01da02ac1698dfb00990176024804f038a011c03d800102b2016e0258136809b0b3c02e4049808e012407680ab0076005c63b9123003240740188021035a036c026805b059e0184279804718ee00c401080638c3602c2030c1c90c36017668d801a80b700ec0248017038a013c023804d01da02ac06d901d22460064045805b078a31dc1648357064e021c1218285180e09fa02dc0ed008e31dc018802100f600040d38af1218e0c9c043826b04ce016a024c04718ee448c0458019203a00c401081ad01b601ec00081b90092069c02f8af100ba13d40ed8103064e021c13582671a3603ac055805b87ae442c02d405d8c3608f49c880908093011c63b807b203a448c04581b900924f6c07180bd01e10126027804718ee008480e91230372186c00c812b01ee0174545877d0ee240f431e80490305017608b80470c3600c40c684ef00b208f4029c04b0389013e023807b00da430c04c404d808e01ec000817903aa4dec0e2404b8d1a01d2023c00502ae0014861804c802f005c08e404180f600f60428033804a3d6c0b4402d8026002c053402582fe430c059401d8b6e104200bc017030e0014035807b009d005e0b9806b030a1a3400b823d201a090c85b81d71e82059a00bc68d04ea00040e28075021d003e00a8086800b007400b846d001e0014019802500d613dc22a8585094641f4059850700ba00b488c8ba2804b00940078005003a005c236803d08aa161425193f70a0e3d6c06f911905bd00f604e8033801e00cc0bf800f0166287c00b4033802e11b4012804b0082018c0a18061001e001400e803d008e07642819405038a024c0408033082e028c85f815102ba186c11d812702ee44bc2c58a0f0326295a025c047001e00147b481d8808306dc0da801708da01040ac842305bd011e00b846d057e00940318145001e03349048040807b00cc00b803582ca0262019d0cf002d007600e80172896003c0cc401d802e00740b28196803b512c00bc01d018e003c00e8f5b0241003e00e800f026e007401e800f809600d4057803500ca005c046804703ca03b400781ef0065011e01a802d083a420a01ac04b002e11b400780a102d2025c278808d05be030c0b080df032e047c0aa823b00d1005e00b804b015e028200bc017001e09d420b8035083a086c05c90c302c500d686d8f8f02d100ce03f8275082e00d49fe8b0a802f014c007823b0c36049c076802108da007413a841700c2176c033816903ca07bc05c85b7081e107408d80df012603540198177008e3c5417d8b8324a60b4456f8b030536005a033c61b001e08ec13a8417218605640a881632236043401981771e5e3e3c78a8243083a08c400a8f7e80a7014c032d44b218605b2029d44b032d012e892800f01e60794072944b001e03cc0f2912501da008423690c30b6e042c06f814527d2027c20780630172107401181a10b0a016c39393d0801f003c861801d018e47cc04c4047974a02b2007c00f00da09347978168801f007409b4009822e0494086912502cd0016002804b03b2018406b846d0096039c00481d2800b001402590bf02c500160258005001e06ec643400f81ae19440308593026213f404984a3227a410462d8f7527f2453c9ce907d22ea06cc98080831032003c1c290d6800b00140b38009a17e012a002c04b01ae11b4328806109e24ba400281c501ce050c87890cf283a090c00480470102044403287f300a601e40c84065880a0b7a029c46d0fe610f40e381910cbe1abc555404780964ba4a0e8047036206ac10a8d9a808f018402592e901ae11b40738143219e5074004812d08da039c0a180468013020c0898e6f01d2072a002c04b25d2035c236800903ea035c02580610106) (ReplayFast.packedGroup 5 0x16342ae84b7005e0454016803105de000c26584cd0089000e08a83d902d616342ae84b70e7a4f140158b9b00aa000a018c02f006605ac2c6855d096e4f140158030806704541ec858d0e7a03d45cd83e5000500b60b5858d278a4b54015911108e23d0c01680f506362e6a017c3d902d6163486485010e7a4b548888005031214ec346822116722de456b8b8d005e2e2c5368b5b0066066c106887116be22241ce925505c23e2c5c440338f821f245c48b650de628ea017c7bb053a48340cd4005800a00ae88881d1005200aa016c0cf05f500168888005005a14ec0c4816b0f6a163c26084bd097e4b540f1822124122dc459b8ab716d20c4405a819b056a21c2002d2d50b1e1ed4888816b031214ec01781e3044210cc9048b71166e2da45b3819b10e221bc4448829245e0b5c16c8004805f4b54016816b0b1e1ed488881890a76132426681e304424824017403188e237aa017cb37156e2da405a819b10e221bc4108829000a0b5c068402d82d6163c9e28471005a15743d19111006e00bc3928dea805f10cc275402d82d6163c2ae87a308e24f14070402b837a05940e04029a0fe4444021817b005500761089043007e0ef41e380c900660712000c01d0001008e10b8024803f085c038401d80f6011a00cc019000d006e0128189000e005400cc48d0039005600a82750079005600a824300da007c806802f00d9005603681590052007c010848d002e0054228861b02da2b7400c8031018a05fc82191c7033a0434251917302cd006600a861b02da11442258029003e00840a88153002e01cc04491c7021a099402440158052007c09b8015003208cc11e81dc80330564014804b002e0c9c19c810d26a2058c238807300ee02240a18018802b01b400b8013001600540188231046e006c062836d2061007e03680290042056400b826f0c3e007c0bf821101123fe400a80230786457400d803f06da0324016401f803e012e08b8125021a4d040b3401f802e4e4c0a184a3003e059c1938339212a0432014c029007b005c020806c80530714010848d02b2005c09184a302ce3cb40b1804b021a00a401e404b82b2059c0918021091a13cc28d8751011e016a01dc69d0d22023c09b4033827a2e6a015c17f005601b2017c68d026d00ae10b81688043001c0194005800a056a00bc00502ad0026002802a800f011c003804318ee01ec00081590012011c003804318ee4e4c0a18017038a007c19383390032043200fc04700f6010c63b806d02da051c8ae4019a12a03f40b3808b2869005e02380072726050c137804318ee01ec036816d000205641a183c5055e416c0cf8565064e)) (q (ReplayFast.packedGroup 3 0x264036846503be28c2001d111004a00140018691003d000e0069111004a00a400292d5003a16340018713005605ac238821700e2009c2ad800f0f4e002c10880b68017004c0058039002203640fb8a1b0389003e8a887ad20460ee4007402780520014001915108a214043d690230772409a00ec17b02da057409b868319350036006801d25aa061a00ec01d005244447fa84a925aa063c04c806d00ae472200ec02b04c207e2006d111004a003405d8166801b09d40028589037205ec0ae81690076009c00e4003800a4b54006802925aa44440128003006a063a001c0290006031c888802280074b5488881e302d6) (q (ReplayFast.packedGroup 2 0xc003800b0852118c004800d0086003c93040098002009421480092315001e0008022800b00540028007091a2dd2004c00903c5003e00481de801b002407d400b823200260208046800b029401240038006005c00090bf0011000e0149111004a4b54001818f018e3d1409b4003a222009401492d50006) (ReplayFast.packedGroup 1 0x8015217e000400a8019004900060008003010a0082001c001091a000c0b492091129000e00180051eb6006a001c001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32644 : (runProg 6 (evenMask 217) (s32644,get4 s32644 0) p32644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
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
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h38 h52 h74 h82 h85 h98 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s32644 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3307,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1659,Z5767,Z1659,Z1659⟩,⟨(R u52 Z2665 52),(R Z7368 u99 99),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3837,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1223 u22 22) u152 152),(R Z4863 u8 8),(R (R Z1223 u22 22) u152 152),(R (R Z1223 u22 22) u152 152)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),Z6152,(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,⟨(R u52 Z2860 52),(R Z7664 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4160,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1396 27),Z5153,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R Z6598 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R Z7815 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨Z1544,Z5405,Z1544,Z1544⟩,⟨(R Z2460 u44 44),(R Z6862 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3206⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3434,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4762 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u52 Z1821 52),Z5809,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7429,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z499 74),Z3882,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1240,(R Z4895 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2155 108),(R Z6319 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u52 Z2876 52),(R Z7703 u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z681,Z4228,Z681,Z681⟩,⟨(R u91 Z1428 91),Z5180,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z6624 u104 104),Z2367,Z2367⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4516,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u27 Z1566 27),(R Z5472 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),Z7115,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3246⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z3575,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R (R Z1147 u70 70) u82 82),(R Z4790 u8 8),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1890 101),Z5858,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,(R Z7460 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),(R Z4024 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5036,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z6482,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2929 57),(R Z7754 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z721 u70 70),Z4296,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1496,Z5281,Z1496,Z1496⟩,⟨Z2392,Z6747,Z2392,Z2392⟩,(R u121 Z3150 121)⟩,⟨⟨Z818,Z4580,Z818,Z818⟩,⟨Z1615,Z5529,Z1615,Z1615⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z7143 u99 99),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3270⟩⟩,⟨⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1182,(R (R Z4811 u8 8) u22 22),Z1182,Z1182⟩,⟨(R u37 Z1962 37),(R Z5998 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z7641,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z598 108),Z4092,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),(R Z5098 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),(R Z6552 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2948 57),(R Z7784 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z753,Z4380,Z753,Z753⟩,⟨Z1528,Z5361,Z1528,Z1528⟩,⟨Z2433,(R (R Z6840 u98 98) u104 104),Z2433,Z2433⟩,Z3187⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4644,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1641,Z5713,Z1641,Z1641⟩,⟨(R u52 Z2649 52),Z7304,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3311,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5776,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u52 Z2672 52) u180 180),(R Z7374 u104 104),(R (R u52 Z2672 52) u180 180),(R (R u52 Z2672 52) u180 180)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3860,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1228,(R Z4874 u8 8),Z1228,Z1228⟩,⟨(R u57 Z2076 57),(R Z6254 u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u52 Z2864 52),Z7676,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z660,Z4175,Z660,Z660⟩,⟨(R u27 Z1400 27),Z5160,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,(R Z6607 u104 104),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7836,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4468,Z777,Z777⟩,⟨Z1548,Z5412,Z1548,Z1548⟩,⟨Z2465,Z6877,Z2465,Z2465⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),(R Z4768 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1828 52),Z5816,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2755,(R (R Z7444 u98 98) u99 99),Z2755,Z2755⟩⟩,⟨⟨(R u74 Z507 74),(R Z3976 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1244,(R Z4899 u8 8),Z1244,Z1244⟩,⟨Z2170,Z6338,Z2170,Z2170⟩,⟨Z2887,(R Z7711 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u6 Z691 6),Z4244,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1450,Z5185,Z1450,Z1450⟩,⟨Z2373,(R Z6628 u104 104),Z2373,Z2373⟩,Z3105⟩,⟨⟨Z805,Z4532,Z805,Z805⟩,⟨(R u91 Z1580 91),(R Z5490 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z7120 u104 104),Z2541,Z2541⟩,Z3257⟩⟩,⟨⟨⟨Z179,Z3591,Z179,Z179⟩,⟨Z1156,(R Z4797 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1895 101),Z5868,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,(R Z7466 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z565,(R Z4036 u8 8),Z565,Z565⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u108 Z2257 108),(R Z6496 u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2933 121),(R Z7760 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z731,Z4312,Z731,Z731⟩,⟨Z1504,Z5308,Z1504,Z1504⟩,⟨(R Z2406 u175 175),(R Z6783 u98 98),(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3168⟩,⟨⟨Z822,Z4596,Z822,Z822⟩,⟨Z1622,Z5582,Z1622,Z1622⟩,⟨Z2594,(R Z7149 u104 104),Z2594,Z2594⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),Z3719,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R u85 Z1187 85),(R Z4831 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),Z6022,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,(R Z7647 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4108,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1383 91),Z5107,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),(R Z6564 u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2952 57),(R Z7789 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4400,Z758,Z758⟩,⟨Z1532,Z5375,Z1532,Z1532⟩,⟨Z2438,(R Z6846 u98 98),Z2438,Z2438⟩,Z3194⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),Z4660,(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,⟨Z1647,Z5735,Z1647,Z1647⟩,⟨(R u52 Z2653 52),(R Z7344 u99 99),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1001 18),(R Z4747 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z5782,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u37 Z2714 37),Z7385,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3873,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1232,(R Z4884 u8 8),Z1232,Z1232⟩,⟨Z2134,Z6272,Z2134,Z2134⟩,⟨Z2868,(R Z7691 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z669 u69 69),Z4188,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z5171,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,(R Z6612 u104 104),Z2342,Z2342⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z783,Z4484,Z783,Z783⟩,⟨Z1552,(R Z5442 u22 22),Z1552,Z1552⟩,⟨(R u108 Z2473 108),(R Z7060 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4777 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u52 Z1837 52),Z5847,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),(R Z7450 u98 98),(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3992 u8 8) u22 22),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1249,Z4910,Z1249,Z1249⟩,⟨(R Z2194 u44 44),(R Z6454 u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7738 u98 98) u99 99),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z701,Z4260,Z701,Z701⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2377,Z6672,Z2377,Z2377⟩,(R u57 Z3123 57)⟩,⟨⟨Z809,Z4548,Z809,Z809⟩,⟨(R u91 Z1590 91),(R Z5495 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2553 52),(R Z7132 u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3262⟩⟩,⟨⟨⟨Z186,Z3614,Z186,Z186⟩,⟨Z1173,(R (R Z4803 u8 8) u22 22),Z1173,Z1173⟩,⟨(R u101 Z1901 101),Z5872,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7478,Z2806,Z2806⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4052,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u74 Z1349 74),Z5078,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2261 108),(R (R Z6536 u98 98) u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2939 121),(R Z7767 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z737,(R Z4332 u22 22),Z737,Z737⟩,⟨Z1513,(R Z5318 u22 22),Z1513,Z1513⟩,⟨Z2420,Z6818,Z2420,Z2420⟩,Z3178⟩,⟨⟨Z826,Z4612,Z826,Z826⟩,⟨Z1629,Z5634,Z1629,Z1629⟩,⟨(R u52 Z2601 52),Z7162,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3278⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3760,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1193,(R Z4846 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1999 101),Z6122,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2850,(R (R Z7652 u99 99) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z608,Z4124,Z608,Z608⟩,⟨(R u91 Z1388 91),Z5128,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),(R (R Z6570 u99 99) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),(R Z7796 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z763,Z4416,Z763,Z763⟩,⟨Z1536,Z5379,Z1536,Z1536⟩,⟨Z2445,(R Z6851 u99 99),Z2445,Z2445⟩,Z3198⟩,⟨⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z5748,Z1651,Z1651⟩,⟨(R u52 Z2657 52),(R Z7356 u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R Z4757 u8 8),Z1021,Z1021⟩,⟨(R Z1788 u163 163),Z5788,(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u101 Z2734 101),(R Z7424 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,(R Z4888 u8 8),Z1236,Z1236⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6310 u98 98),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u52 Z2872 52),(R Z7696 u98 98),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z674,Z4212,Z674,Z674⟩,⟨(R u91 Z1424 91),Z5176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z6620 u104 104),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3052⟩,⟨⟨Z790,Z4500,Z790,Z790⟩,⟨(R u27 Z1559 27),(R Z5463 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2485 u104 104),Z7081,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1123 85),(R Z4783 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1880 37),Z5851,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,(R Z7455 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z524 27),(R Z4008 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4962 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2222 u99 99),(R Z6464 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7743 u98 98) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z709 74),Z4280,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u85 Z1481 85),Z5204,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2381,Z6712,Z2381,Z2381⟩,(R u121 Z3138 121)⟩,⟨⟨Z814,Z4564,Z814,Z814⟩,⟨(R u91 Z1597 91),(R Z5505 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u18 Z2560 18),(R (R Z7137 u99 99) u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3266⟩⟩,⟨⟨⟨Z190,Z3620,Z190,Z190⟩,⟨(R u85 Z1177 85),(R (R Z4807 u8 8) u22 22),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1958,Z5982,Z1958,Z1958⟩,⟨Z2813,Z7488,Z2813,Z2813⟩⟩,⟨⟨(R u74 Z592 74),Z4072,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1365 27),Z5085,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2265 108),(R (R Z6540 u98 98) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2944 121),(R (R Z7773 u99 99) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z747,(R Z4356 u22 22),Z747,Z747⟩,⟨(R (R Z1522 u22 22) u158 158),Z5340,(R (R Z1522 u22 22) u158 158),(R (R Z1522 u22 22) u158 158)⟩,⟨Z2429,Z6823,Z2429,Z2429⟩,Z3182⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4628,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1634,Z5678,Z1634,Z1634⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7297 u98 98),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3282⟩⟩,⟨⟨⟨Z384,Z3803,Z384,Z384⟩,⟨Z1208,(R Z4856 u8 8),Z1208,Z1208⟩,⟨Z2019,(R Z6136 u99 99),Z2019,Z2019⟩,⟨Z2856,(R Z7658 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,⟨(R u91 Z1392 91),Z5141,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),(R Z6590 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),(R Z7807 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4432,Z768,Z768⟩,⟨Z1540,Z5399,Z1540,Z1540⟩,⟨Z2455,(R Z6857 u104 104),Z2455,Z2455⟩,Z3202⟩,⟨⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,Z5752,Z1655,Z1655⟩,⟨(R u52 Z2661 52),(R (R Z7362 u99 99) u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3308,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4712,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5773,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2666 52),(R Z7369 u99 99),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3841,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),(R Z4864 u8 8),(R (R (R Z1224 u8 8) u22 22) u152 152),(R (R (R Z1224 u8 8) u22 22) u152 152)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6158,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2861,(R Z7665 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4164,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1397 27),Z5154,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R Z6600 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R Z7816 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4456,Z774,Z774⟩,⟨Z1545,Z5408,Z1545,Z1545⟩,⟨(R Z2461 u44 44),Z6869,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3207⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4764 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1822,Z5811,Z1822,Z1822⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7434 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z501 74),Z3883,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1241,(R Z4896 u8 8),Z1241,Z1241⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6320 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u52 Z2877 52),(R Z7704 u99 99),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u6 Z685 6),Z4232,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u91 Z1429 91),Z5181,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R Z6625 u104 104),Z2368,Z2368⟩,(R u108 Z3094 108)⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z4520,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u27 Z1570 27),(R Z5474 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),Z7116,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3247⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z3578,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1148,(R Z4792 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z5863,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2798,(R Z7462 u104 104),Z2798,Z2798⟩⟩,⟨⟨(R u91 Z550 91),(R Z4028 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5037,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),Z6486,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2930 121),(R Z7756 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨Z2401,(R Z6769 u98 98),Z2401,Z2401⟩,Z3155⟩,⟨⟨Z819,Z4584,Z819,Z819⟩,⟨Z1617,Z5550,Z1617,Z1617⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R Z7144 u99 99),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3271⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z3715,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1183,(R (R Z4812 u8 8) u22 22),Z1183,Z1183⟩,⟨(R u37 Z1969 37),(R Z6000 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u183 183),(R (R Z7643 u98 98) u99 99),(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u108 Z600 108),Z4096,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),(R Z5099 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),(R Z6558 u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2949 57),(R Z7785 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z754,Z4384,Z754,Z754⟩,⟨Z1529,Z5366,Z1529,Z1529⟩,⟨Z2434,(R Z6842 u98 98),Z2434,Z2434⟩,Z3188⟩,⟨⟨(R u18 Z898 18),Z4648,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1642,Z5716,Z1642,Z1642⟩,⟨(R u52 Z2650 52),Z7332,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z4728,Z995,Z995⟩,⟨Z1726,Z5778,Z1726,Z1726⟩,⟨Z2700,(R Z7375 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1229,(R Z4876 u8 8),Z1229,Z1229⟩,⟨Z2112,(R Z6258 u99 99),Z2112,Z2112⟩,⟨(R u52 Z2865 52),Z7680,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4176,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),Z5161,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R Z6608 u104 104),Z2329,Z2329⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z778,Z4472,Z778,Z778⟩,⟨Z1549,Z5413,Z1549,Z1549⟩,⟨(R u108 Z2467 108),Z6882,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1073 85),(R (R Z4769 u8 8) u22 22),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u52 Z1830 52),Z5829,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2764,(R (R Z7445 u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z508 74),(R Z3980 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1245,(R Z4900 u8 8),Z1245,Z1245⟩,⟨Z2181,Z6348,Z2181,Z2181⟩,⟨Z2889,(R (R (R Z7733 u98 98) u99 99) u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z694 u10 10),Z4248,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1457,Z5186,Z1457,Z1457⟩,⟨Z2374,Z6656,Z2374,Z2374⟩,(R u57 Z3106 57)⟩,⟨⟨Z806,Z4536,Z806,Z806⟩,⟨(R u91 Z1584 91),(R Z5492 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2544 52),(R (R Z7128 u98 98) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3258⟩⟩,⟨⟨⟨Z180,Z3593,Z180,Z180⟩,⟨Z1157,(R (R Z4800 u8 8) u22 22),Z1157,Z1157⟩,⟨(R u101 Z1896 101),Z5869,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,(R Z7467 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z570,(R Z4040 u8 8),Z570,Z570⟩,⟨(R u18 Z1318 18),Z5072,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u108 Z2258 108),Z6512,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2934 121),(R Z7761 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,(R Z4320 u22 22),Z733,Z733⟩,⟨Z1507,Z5309,Z1507,Z1507⟩,⟨Z2414,(R Z6784 u99 99),Z2414,Z2414⟩,Z3172⟩,⟨⟨Z823,Z4600,Z823,Z823⟩,⟨Z1626,Z5584,Z1626,Z1626⟩,⟨(R u52 Z2595 52),(R Z7150 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3275⟩⟩,⟨⟨⟨Z334,Z3722,Z334,Z334⟩,⟨(R u85 Z1188 85),(R Z4838 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1973 37),Z6026,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,(R Z7649 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z605 74),Z4112,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1384 91),Z5108,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),(R Z6566 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2953 57),(R Z7790 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z759,Z4404,Z759,Z759⟩,⟨Z1533,Z5376,Z1533,Z1533⟩,⟨Z2439,(R Z6847 u98 98),Z2439,Z2439⟩,Z3195⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),Z4664,(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨Z1648,Z5736,Z1648,Z1648⟩,⟨(R u52 Z2654 52),Z7347,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4752 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1773,Z5783,Z1773,Z1773⟩,⟨(R Z2722 u21 21),Z7387,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3874,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1233,(R Z4885 u8 8),Z1233,Z1233⟩,⟨(R Z2138 u44 44),Z6276,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2869,(R Z7692 u98 98),Z2869,Z2869⟩⟩,⟨⟨(R Z670 u69 69),Z4192,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),Z5172,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,(R Z6617 u104 104),Z2345,Z2345⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z784,Z4488,Z784,Z784⟩,⟨Z1553,(R Z5451 u22 22),Z1553,Z1553⟩,⟨(R u108 Z2474 108),(R Z7072 u98 98),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4780 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z5848,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7451 u98 98),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩⟩,⟨⟨Z512,(R Z3996 u8 8),Z512,Z512⟩,⟨Z1251,Z4914,Z1251,Z1251⟩,⟨(R Z2195 u44 44),(R Z6456 u98 98),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7739 u98 98) u99 99),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z703 74),Z4264,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1473 u21 21),Z5190,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2378,Z6684,Z2378,Z2378⟩,(R u121 Z3132 121)⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨(R u91 Z1591 91),(R Z5496 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R Z7134 u98 98),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3263⟩⟩,⟨⟨⟨Z187,Z3615,Z187,Z187⟩,⟨(R Z1174 u21 21),(R (R Z4804 u8 8) u22 22),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5958,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2808,Z7481,Z2808,Z2808⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4056,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u74 Z1352 74),Z5082,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2262 108),(R (R Z6537 u98 98) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2940 121),(R Z7768 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z738,(R Z4344 u22 22),Z738,Z738⟩,⟨Z1516,(R Z5321 u22 22),Z1516,Z1516⟩,⟨Z2424,(R Z6819 u98 98),Z2424,Z2424⟩,Z3179⟩,⟨⟨Z828,Z4616,Z828,Z828⟩,⟨Z1630,Z5659,Z1630,Z1630⟩,⟨(R u52 Z2604 52),Z7165,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3279⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3762,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1199,(R Z4847 u8 8),Z1199,Z1199⟩,⟨(R u101 Z2000 101),(R Z6130 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,(R Z7654 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z609 108),(R Z4132 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1389 91),Z5133,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R (R Z6571 u99 99) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),(R Z7803 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4420,Z764,Z764⟩,⟨Z1537,Z5381,Z1537,Z1537⟩,⟨Z2449,(R Z6853 u99 99),Z2449,Z2449⟩,Z3199⟩,⟨⟨(R u27 Z954 27),Z4680,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z5749,Z1652,Z1652⟩,⟨(R u52 Z2658 52),(R Z7357 u98 98),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4758 u8 8),Z1032,Z1032⟩,⟨(R Z1791 u163 163),Z5796,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7425 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3879,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1237,(R Z4889 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2144 108),(R Z6314 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2873,(R (R Z7697 u99 99) u104 104),Z2873,Z2873⟩⟩,⟨⟨Z675,Z4216,Z675,Z675⟩,⟨(R u91 Z1425 91),Z5177,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2354 u38 38) u174 174),(R Z6621 u104 104),(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,(R u52 Z3063 52)⟩,⟨⟨Z793,Z4504,Z793,Z793⟩,⟨(R u27 Z1560 27),(R Z5467 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z7107,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3240⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R u85 Z1125 85),(R (R Z4784 u8 8) u22 22),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1885 37),Z5853,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2792,(R Z7456 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z531 27),(R Z4012 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4988,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),Z6470,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2915 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4284,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1483,(R Z5221 u22 22),Z1483,Z1483⟩,⟨Z2382,(R Z6738 u98 98),Z2382,Z2382⟩,(R u121 Z3142 121)⟩,⟨⟨Z815,Z4568,Z815,Z815⟩,⟨(R u91 Z1598 91),(R Z5506 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u18 Z2561 18),(R Z7139 u99 99),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3267⟩⟩,⟨⟨⟨Z191,Z3707,Z191,Z191⟩,⟨(R u85 Z1178 85),(R (R Z4808 u8 8) u22 22),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1959 37),(R Z5990 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2815,(R Z7633 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u74 Z593 74),Z4080,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1372 27),(R Z5093 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2266 108),(R Z6545 u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2945 121),(R (R Z7774 u99 99) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z749,(R Z4360 u22 22),Z749,Z749⟩,⟨(R (R Z1524 u22 22) u158 158),Z5348,(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2430,(R Z6830 u99 99),Z2430,Z2430⟩,Z3183⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4632,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1635,Z5689,Z1635,Z1635⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7298 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3283⟩⟩,⟨⟨⟨Z385,Z3805,Z385,Z385⟩,⟨Z1210,(R Z4857 u8 8),Z1210,Z1210⟩,⟨Z2028,(R Z6137 u104 104),Z2028,Z2028⟩,⟨Z2857,(R Z7659 u99 99),Z2857,Z2857⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨(R u91 Z1393 91),Z5147,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),(R Z6593 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),(R Z7809 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4440,Z770,Z770⟩,⟨Z1541,Z5402,Z1541,Z1541⟩,⟨(R Z2456 u44 44),(R Z6858 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3203⟩,⟨⟨(R u91 Z971 91),Z4696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z5757,Z1656,Z1656⟩,⟨(R u52 Z2662 52),(R Z7364 u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3309,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5774,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2667 52),(R Z7371 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3858,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),(R Z4867 u8 8),(R (R (R Z1225 u8 8) u22 22) u152 152),(R (R (R Z1225 u8 8) u22 22) u152 152)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),Z6162,(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,⟨Z2862,(R Z7666 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z647,Z4168,Z647,Z647⟩,⟨(R u27 Z1398 27),Z5156,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R Z6605 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7817 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,Z4460,Z775,Z775⟩,⟨Z1546,Z5409,Z1546,Z1546⟩,⟨(R u108 Z2462 108),Z6871,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),(R Z4765 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1824 52),Z5813,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2753,(R Z7435 u99 99),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z504 74),Z3885,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1242,(R Z4897 u8 8),Z1242,Z1242⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6328,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u52 Z2878 52),(R Z7707 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u6 Z686 6),Z4236,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1430 91),Z5183,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2370,(R Z6626 u104 104),Z2370,Z2370⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4524,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u27 Z1571 27),(R Z5478 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R Z7118 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3251⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z3579,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1154,(R Z4794 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1892 101),Z5864,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2800,(R Z7463 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z557 91),(R Z4032 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5043,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2255 108),Z6490,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2931 121),(R Z7757 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4304,Z726,Z726⟩,⟨Z1501,Z5292,Z1501,Z1501⟩,⟨(R Z2403 u175 175),(R Z6771 u104 104),(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3158⟩,⟨⟨Z820,Z4588,Z820,Z820⟩,⟨Z1620,Z5555,Z1620,Z1620⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z7146 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3272⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z3716,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1184,(R Z4822 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1970 37),Z6006,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u183 183),(R (R Z7644 u98 98) u104 104),(R Z2831 u183 183),(R Z2831 u183 183)⟩⟩,⟨⟨(R u74 Z602 74),Z4100,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1381 91),(R Z5100 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),(R Z6561 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2950 57),(R Z7786 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z755,Z4388,Z755,Z755⟩,⟨Z1530,Z5369,Z1530,Z1530⟩,⟨Z2435,(R Z6843 u98 98),Z2435,Z2435⟩,Z3192⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),Z4652,(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,⟨Z1644,Z5732,Z1644,Z1644⟩,⟨(R u52 Z2651 52),(R Z7335 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3313,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z999 52),Z4732,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z5779,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u37 Z2703 37),(R Z7376 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1230,(R Z4882 u8 8),Z1230,Z1230⟩,⟨Z2117,(R Z6262 u104 104),Z2117,Z2117⟩,⟨(R u52 Z2866 52),(R (R Z7688 u98 98) u99 99),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z666 u69 69),Z4180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),Z5165,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,(R Z6609 u104 104),Z2332,Z2332⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z780,Z4476,Z780,Z780⟩,⟨Z1550,Z5414,Z1550,Z1550⟩,⟨(R u108 Z2468 108),Z6883,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1079 85),(R Z4773 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1831,Z5839,Z1831,Z1831⟩,⟨(R (R Z2774 u38 38) u182 182),(R Z7447 u98 98),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨(R u74 Z509 74),(R Z3984 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1246,(R Z4901 u8 8),Z1246,Z1246⟩,⟨Z2188,Z6450,Z2188,Z2188⟩,⟨Z2894,(R (R Z7735 u98 98) u99 99),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z698 74),Z4252,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1468 u21 21),Z5187,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2375,Z6664,Z2375,Z2375⟩,(R u57 Z3112 57)⟩,⟨⟨Z807,Z4540,Z807,Z807⟩,⟨(R u91 Z1585 91),(R Z5493 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u18 Z2548 18),(R (R Z7129 u98 98) u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3259⟩⟩,⟨⟨⟨Z184,Z3595,Z184,Z184⟩,⟨Z1158,(R (R Z4801 u8 8) u22 22),Z1158,Z1158⟩,⟨(R u101 Z1898 101),Z5870,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z7474,Z2804,Z2804⟩⟩,⟨⟨(R Z586 u10 10),(R Z4044 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1330 u10 10),(R Z5073 u22 22),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2259 108),(R (R Z6533 u98 98) u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2935 121),(R Z7762 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z734,(R Z4324 u22 22),Z734,Z734⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,⟨Z2415,(R Z6785 u104 104),Z2415,Z2415⟩,Z3173⟩,⟨⟨Z824,Z4604,Z824,Z824⟩,⟨Z1627,Z5604,Z1627,Z1627⟩,⟨(R u52 Z2597 52),(R Z7151 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3276⟩⟩,⟨⟨⟨Z346,Z3724,Z346,Z346⟩,⟨(R u85 Z1189 85),(R Z4842 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1974 37),Z6028,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2840,(R Z7650 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4116,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1385 91),Z5111,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),(R Z6568 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2954 57),(R Z7794 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,Z4408,Z760,Z760⟩,⟨Z1534,Z5377,Z1534,Z1534⟩,⟨Z2443,(R (R Z6848 u99 99) u104 104),Z2443,Z2443⟩,Z3196⟩,⟨⟨Z936,Z4668,Z936,Z936⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨(R u52 Z2655 52),(R (R Z7353 u98 98) u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4755 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R Z1786 u163 163),Z5784,(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u101 Z2729 101),Z7396,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3875,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1234,(R Z4886 u8 8),Z1234,Z1234⟩,⟨(R (R Z2140 u10 10) u44 44),Z6302,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u52 Z2870 52),(R Z7694 u98 98),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z671,Z4200,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5174,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R Z6618 u104 104),Z2348,Z2348⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z787,Z4492,Z787,Z787⟩,⟨(R u27 Z1554 27),(R Z5453 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,(R Z7073 u99 99),Z2477,Z2477⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4781 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z5849,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),(R Z7452 u98 98),(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1252,Z4917,Z1252,Z1252⟩,⟨(R u108 Z2197 108),(R Z6458 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z2909 u104 104),(R (R Z7740 u98 98) u99 99),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z704 74),Z4272,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1475 85),Z5191,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2379,Z6688,Z2379,Z2379⟩,(R u121 Z3136 121)⟩,⟨⟨Z812,Z4556,Z812,Z812⟩,⟨(R u91 Z1592 91),(R Z5500 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 (R u18 Z2556 18) 52),(R Z7135 u98 98),(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,Z3264⟩⟩,⟨⟨⟨Z188,Z3616,Z188,Z188⟩,⟨(R u85 Z1175 85),(R (R Z4805 u8 8) u22 22),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1939 101),Z5966,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2810,Z7482,Z2810,Z2810⟩⟩,⟨⟨(R Z590 u44 44),Z4060,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1355 u82 82),Z5083,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2263 108),(R (R Z6538 u98 98) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2941 121),(R (R Z7770 u99 99) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,(R Z4348 u22 22),Z739,Z739⟩,⟨Z1519,(R Z5322 u22 22),Z1519,Z1519⟩,⟨Z2427,(R Z6820 u99 99),Z2427,Z2427⟩,Z3180⟩,⟨⟨Z829,Z4620,Z829,Z829⟩,⟨Z1631,Z5671,Z1631,Z1631⟩,⟨(R (R Z2641 u99 99) u116 116),Z7171,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3280⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3763,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1201,(R Z4852 u8 8),Z1201,Z1201⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6132 u98 98),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2854,(R Z7655 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z610 108),Z4136,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),Z5134,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R (R Z6572 u99 99) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),(R Z7805 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4424,Z765,Z765⟩,⟨Z1538,Z5386,Z1538,Z1538⟩,⟨Z2450,(R Z6854 u99 99),Z2450,Z2450⟩,Z3200⟩,⟨⟨(R u91 Z964 91),Z4684,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z5750,Z1653,Z1653⟩,⟨(R u52 Z2659 52),(R Z7359 u98 98),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1036 u82 82),(R Z4759 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R Z7426 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z497 74),Z3880,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1238,(R Z4890 u8 8),Z1238,Z1238⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6317 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2874,(R Z7700 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u6 Z679 6),Z4220,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1426 91),Z5178,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2355 u38 38) u174 174),(R Z6622 u104 104),(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,(R u52 Z3070 52)⟩,⟨⟨Z796,Z4508,Z796,Z796⟩,⟨(R u27 Z1564 27),(R Z5469 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R Z7108 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3241⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨(R u85 Z1130 85),(R Z4787 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z5854,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2794,(R Z7458 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z532 27),(R Z4016 u8 8),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5005,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),Z6473,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2917 57),(R (R Z7746 u98 98) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z713,Z4288,Z713,Z713⟩,⟨(R u85 Z1487 85),Z5233,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,(R Z6740 u104 104),Z2388,Z2388⟩,(R u121 Z3143 121)⟩,⟨⟨Z816,Z4572,Z816,Z816⟩,⟨Z1606,(R Z5507 u22 22),Z1606,Z1606⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7140 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3268⟩⟩,⟨⟨⟨Z192,Z3708,Z192,Z192⟩,⟨Z1180,(R (R Z4809 u8 8) u22 22),Z1180,Z1180⟩,⟨(R u37 Z1960 37),(R Z5992 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2819,(R Z7634 u99 99),Z2819,Z2819⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4084,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1377 27),(R Z5095 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),(R Z6546 u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2946,(R (R Z7775 u99 99) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z751,(R Z4364 u22 22),Z751,Z751⟩,⟨(R (R Z1526 u22 22) u158 158),Z5350,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2431,(R Z6831 u104 104),Z2431,Z2431⟩,Z3184⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4636,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,Z5703,Z1636,Z1636⟩,⟨(R Z2646 u99 99),(R Z7299 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3284⟩⟩,⟨⟨⟨Z387,Z3833,Z387,Z387⟩,⟨Z1219,(R Z4858 u8 8),Z1219,Z1219⟩,⟨(R (R Z2032 u38 38) u168 168),(R Z6139 u104 104),(R (R Z2032 u38 38) u168 168),(R (R Z2032 u38 38) u168 168)⟩,⟨Z2858,(R Z7661 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4152,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R Z6595 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R Z7810 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4444,Z771,Z771⟩,⟨Z1542,Z5403,Z1542,Z1542⟩,⟨(R Z2457 u44 44),(R Z6860 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3204⟩,⟨⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z5759,Z1657,Z1657⟩,⟨(R u52 Z2663 52),(R Z7365 u99 99),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,Z4720,Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5775,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 Z2670 52) u180 180),(R Z7372 u104 104),(R (R u52 Z2670 52) u180 180),(R (R u52 Z2670 52) u180 180)⟩⟩,⟨⟨(R Z404 u104 104),Z3859,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u152 152),(R Z4869 u8 8),(R (R (R Z1227 u8 8) u22 22) u152 152),(R (R (R Z1227 u8 8) u22 22) u152 152)⟩,⟨(R u57 Z2067 57),Z6246,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2863,Z7673,Z2863,Z2863⟩⟩,⟨⟨Z656,Z4172,Z656,Z656⟩,⟨(R u27 Z1399 27),Z5159,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z6606 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z7835,Z2998,Z2998⟩⟩,⟨⟨Z776,Z4464,Z776,Z776⟩,⟨Z1547,Z5410,Z1547,Z1547⟩,⟨Z2464,Z6873,Z2464,Z2464⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4766 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1825,Z5814,Z1825,Z1825⟩,⟨Z2754,Z7438,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z506 74),Z3886,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1243,(R Z4898 u8 8),Z1243,Z1243⟩,⟨(R u74 Z2162 74),Z6332,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2879,(R Z7709 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z687,Z4240,Z687,Z687⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨Z2371,(R Z6627 u104 104),Z2371,Z2371⟩,(R Z3100 u116 116)⟩,⟨⟨Z804,Z4528,Z804,Z804⟩,⟨(R u27 Z1572 27),(R Z5479 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R Z7119 u99 99),Z2537,Z2537⟩,Z3253⟩⟩,⟨⟨⟨Z172,Z3589,Z172,Z172⟩,⟨Z1155,(R Z4796 u8 8),Z1155,Z1155⟩,⟨(R u101 Z1894 101),Z5866,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2801,(R Z7465 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z560,(R Z4035 u8 8),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5065,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2256 108),(R Z6494 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2932 121),(R Z7758 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,Z4308,Z728,Z728⟩,⟨Z1503,Z5305,Z1503,Z1503⟩,⟨(R Z2404 u175 175),Z6778,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3160⟩,⟨⟨Z821,Z4592,Z821,Z821⟩,⟨Z1621,Z5579,Z1621,Z1621⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z7147 u104 104),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3273⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z3718,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u85 Z1186 85),(R Z4827 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1971 37),Z6018,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2834,(R Z7646 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z603 74),Z4104,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1382 91),(R Z5101 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),(R Z6562 u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2951 57),(R Z7788 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z757,Z4396,Z757,Z757⟩,⟨Z1531,Z5373,Z1531,Z1531⟩,⟨Z2437,(R Z6845 u98 98),Z2437,Z2437⟩,Z3193⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),Z4656,(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,⟨Z1646,Z5734,Z1646,Z1646⟩,⟨(R u52 Z2652 52),(R Z7343 u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1000 18),(R (R Z4736 u8 8) u22 22),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),Z5780,(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u37 Z2712 37),Z7383,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1231,(R Z4883 u8 8),Z1231,Z1231⟩,⟨Z2122,(R Z6264 u104 104),Z2122,Z2122⟩,⟨Z2867,(R (R Z7689 u98 98) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z668 u69 69),Z4184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z5168,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,(R Z6611 u104 104),Z2341,Z2341⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z781,Z4480,Z781,Z781⟩,⟨Z1551,(R Z5427 u22 22),Z1551,Z1551⟩,⟨Z2471,(R Z7058 u98 98),Z2471,Z2471⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4776 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u52 Z1834 52),Z5841,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),(R Z7448 u98 98),(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u74 Z510 74),(R Z3988 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1247,(R Z4902 u8 8),Z1247,Z1247⟩,⟨(R Z2193 u44 44),Z6452,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2900,(R (R Z7736 u98 98) u99 99),Z2900,Z2900⟩⟩,⟨⟨Z700,(R Z4256 u22 22),Z700,Z700⟩,⟨(R Z1469 u21 21),Z5188,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2376,Z6668,Z2376,Z2376⟩,(R u57 Z3118 57)⟩,⟨⟨Z808,Z4544,Z808,Z808⟩,⟨(R u91 Z1586 91),(R Z5494 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2552 52),(R Z7131 u98 98),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3260⟩⟩,⟨⟨⟨Z185,Z3596,Z185,Z185⟩,⟨(R Z1170 u21 21),(R (R Z4802 u8 8) u22 22),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1899 101),Z5871,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,Z7476,Z2805,Z2805⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4048 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u74 Z1345 74),Z5076,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2260 108),(R (R Z6534 u98 98) u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2936 121),(R Z7766 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z735,(R Z4328 u22 22),Z735,Z735⟩,⟨Z1512,(R Z5317 u22 22),Z1512,Z1512⟩,⟨Z2418,Z6792,Z2418,Z2418⟩,Z3174⟩,⟨⟨Z825,Z4608,Z825,Z825⟩,⟨Z1628,Z5616,Z1628,Z1628⟩,⟨(R u52 Z2600 52),Z7160,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3277⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3758,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1190 85),(R Z4845 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1998 101),Z6110,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z7651 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4120,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1387 91),Z5114,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R (R Z6569 u99 99) u104 104),Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R Z7795 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨Z1535,Z5378,Z1535,Z1535⟩,⟨Z2444,(R Z6850 u99 99),Z2444,Z2444⟩,Z3197⟩,⟨⟨(R u27 Z941 27),Z4672,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z5747,Z1650,Z1650⟩,⟨(R u52 Z2656 52),(R (R Z7354 u98 98) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1008 52),(R Z4756 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1787 u163 163),Z5785,(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u101 Z2732 101),Z7423,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1235,(R Z4887 u8 8),Z1235,Z1235⟩,⟨(R (R Z2141 u10 10) u44 44),Z6308,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u52 Z2871 52),(R Z7695 u98 98),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u6 Z673 6),Z4204,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1423 91),Z5175,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2351 u38 38) u174 174),(R Z6619 u104 104),(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z789,Z4496,Z789,Z789⟩,⟨(R u27 Z1558 27),(R Z5460 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2480 108),(R Z7074 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4782 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5850,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,(R (R Z7453 u99 99) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u27 Z522 27),(R Z4004 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1253,Z4942,Z1253,Z1253⟩,⟨(R u108 Z2203 108),(R Z6462 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7742 u98 98) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z707,Z4276,Z707,Z707⟩,⟨Z1476,Z5198,Z1476,Z1476⟩,⟨Z2380,Z6702,Z2380,Z2380⟩,(R u121 Z3137 121)⟩,⟨⟨Z813,Z4560,Z813,Z813⟩,⟨(R u91 Z1596 91),(R Z5504 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u18 Z2557 18) 52),(R Z7136 u98 98),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3265⟩⟩,⟨⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R u85 Z1176 85),(R (R Z4806 u8 8) u22 22),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5970,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2811,Z7487,Z2811,Z2811⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4068,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),Z5084,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2264 108),(R (R Z6539 u98 98) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2943 121),(R (R Z7771 u99 99) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z742,(R Z4352 u22 22),Z742,Z742⟩,⟨(R (R Z1521 u22 22) u158 158),Z5338,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨Z2428,(R Z6821 u104 104),Z2428,Z2428⟩,Z3181⟩,⟨⟨Z830,Z4624,Z830,Z830⟩,⟨Z1632,Z5676,Z1632,Z1632⟩,⟨(R Z2642 u116 116),Z7296,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3281⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3764,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1206,(R Z4855 u8 8),Z1206,Z1206⟩,⟨Z2016,(R Z6134 u99 99),Z2016,Z2016⟩,⟨Z2855,(R Z7657 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z611 108),Z4140,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),Z5135,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),(R Z6580 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),(R Z7806 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨Z1539,Z5388,Z1539,Z1539⟩,⟨Z2451,(R Z6855 u99 99),Z2451,Z2451⟩,Z3201⟩,⟨⟨(R u91 Z967 91),Z4688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z5751,Z1654,Z1654⟩,⟨(R u52 Z2660 52),(R Z7361 u98 98),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4761 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1819,Z5807,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7428,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 Z498 74),Z3881,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1239,(R Z4894 u8 8),Z1239,Z1239⟩,⟨(R u74 Z2150 74),(R Z6318 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2875,(R Z7702 u99 99),Z2875,Z2875⟩⟩,⟨⟨(R u6 Z680 6),Z4224,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1427 91),Z5179,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,(R Z6623 u104 104),Z2365,Z2365⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z4512,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u27 Z1565 27),(R Z5470 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R Z7110 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3245⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3574,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1136,(R Z4789 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1889 101),Z5857,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2795,(R Z7459 u99 99),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z544 91),(R Z4020 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5020,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z6474,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2924 57),(R (R Z7747 u98 98) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4292,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1493 85),Z5276,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,Z6742,Z2389,Z2389⟩,(R u121 Z3144 121)⟩,⟨⟨Z817,Z4576,Z817,Z817⟩,⟨Z1608,(R Z5508 u22 22),Z1608,Z1608⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7142 u99 99),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3269⟩⟩,⟨⟨⟨Z193,Z3710,Z193,Z193⟩,⟨Z1181,(R (R Z4810 u8 8) u22 22),Z1181,Z1181⟩,⟨(R u37 Z1961 37),(R Z5994 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2821,Z7637,Z2821,Z2821⟩⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,⟨(R u91 Z1378 91),(R Z5097 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R Z6550 u98 98),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2947 57),(R Z7782 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z752,(R Z4368 u22 22),Z752,Z752⟩,⟨Z1527,Z5359,Z1527,Z1527⟩,⟨Z2432,(R (R Z6839 u98 98) u99 99),Z2432,Z2432⟩,Z3186⟩,⟨⟨(R u65 Z872 65),Z4640,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,Z5705,Z1640,Z1640⟩,⟨(R u52 Z2648 52),Z7301,(R u52 Z2648 52),(R u52 Z2648 52)⟩,(R Z3288 u192 192)⟩⟩,⟨⟨⟨Z396,Z3835,Z396,Z396⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),(R Z4862 u8 8),(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z6140 u104 104),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨Z2859,(R Z7662 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4156,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1395 27),Z5152,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R Z6596 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R Z7811 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4448,Z772,Z772⟩,⟨Z1543,Z5404,Z1543,Z1543⟩,⟨(R Z2458 u44 44),(R Z6861 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3205⟩,⟨⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,Z5760,Z1658,Z1658⟩,⟨(R u52 Z2664 52),(R Z7367 u99 99),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32644 ok32644)
