import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 1062926486464200716) (lf 57349)) (node (lf 99517413531813) (lf 1135014320024813612) (lf 11812208688) (lf 99517413531813)) (node (lf 96716463925156082222497824) (lf 1135017068803883052) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930162520133) (lf 1062946276330856496) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 6198790635083801870468) (lf 3391803) (lf 1071964470836232206) (lf 6198790635083801870468)) (node (lf 59927477723149) (lf 1135030264486920288) (lf 882808889648119868) (lf 59927477723149)) (node (lf 1794255) (lf 16576544819) (lf 1794255) (lf 1794255)) (node (lf 8389501035) (lf 76974940848136) (lf 8389501035) (lf 8389501035))) (node (node (lf 14429642899) (lf 3359083) (lf 8117459189826991996954) (lf 14429642899)) (node (lf 11363716799950966136882) (lf 1008905282241953844) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470535) (lf 90167939727374) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 7231970428395444469768) (lf 2007267) (lf 2007267))) (node (node (lf 86441664369572614550798358) (lf 139647641542782) (lf 8707863089876363362336) (lf 86441664369572614550798358)) (node (lf 855787295844221082) (lf 1008905279020367900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492374438441861148) (lf 792723702357032996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 8117288045344570212364) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3375385) (lf 846764694902669326) (lf 1597575)) (node (lf 6912598055) (lf 1116999922052169780) (lf 13288210502) (lf 6912598055)) (node (lf 581699) (lf 9298185928430976794668) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 107764152664132) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3342661) (lf 1071986461069115406) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 94567664025628) (lf 1071964470836330564) (lf 8707709976289488437388)) (node (lf 1695823) (lf 891811141637423112) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 74772159512584) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 88520954929289) (lf 3424633) (lf 1062934183045595162) (lf 88520954929289)) (node (lf 516147) (lf 125357748519012) (lf 516147) (lf 516147)) (node (lf 16711950551) (lf 129749620252686) (lf 16711950551) (lf 16711950551)) (node (lf 8121131061) (lf 990866690986868744) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749213) (lf 107215269134364) (lf 6936768495413189017636) (lf 35736342749213)) (node (lf 68723839311925) (lf 1117009263874179100) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 1112518861339328548) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067049149) (lf 103363488743436) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122437) (lf 3490079) (lf 999889283538255886) (lf 1122437)) (node (lf 31339370061833) (lf 954868683447631936) (lf 130856782774366) (lf 31339370061833)) (node (lf 1630279) (lf 963880284305670208) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1062958370958917683) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96766755176584) (lf 3424597) (lf 8117306067439661121562) (lf 96766755176584)) (node (lf 3288719401) (lf 864777999537930270) (lf 108860241739846) (lf 3288719401)) (node (lf 5839167571) (lf 720652914179440652) (lf 5839167571) (lf 5839167571)) (node (lf 140203773255855) (lf 6936696422425988169736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50029859659795) (lf 3441023) (lf 122056528871456) (lf 50029859659795)) (node (lf 1564823) (lf 1144050654458658936) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 84667764465690) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 991351) (lf 720652908340822028) (lf 991351) (lf 991351))) (node (node (lf 123708011454623) (lf 963857191004717086) (lf 8191237164420267802660) (lf 123708011454623)) (node (lf 106115557138605) (lf 7895981169550786134046) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 13288128563) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824383) (lf 792710508821479436) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 96762392346638) (lf 10134560903)) (node (lf 11342749833) (lf 138551888011388) (lf 8707755012281399296048) (lf 11342749833)) (node (lf 1646791) (lf 1026943873765376096) (lf 1646791) (lf 1646791)) (node (lf 136354878521512) (lf 8590590003) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 14295670937) (lf 3162463) (lf 8117360110635189665818) (lf 14295670937)) (node (lf 797232803100295312) (lf 864785696119324716) (lf 122054381387856) (lf 797232803100295312)) (node (lf 1531287651155091524) (lf 1112510063635562508) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8657707057) (lf 103363220307976) (lf 8657707057) (lf 8657707057))) (node (node (lf 33537319477261) (lf 105562781081664) (lf 8191237162221244547104) (lf 33537319477261)) (node (lf 12953526453) (lf 1008898681950502940) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 87968916832288) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 6493947545257412608012) (lf 8523849851) (lf 8523849851))) (node (node (lf 1017911383462019235) (lf 1116985075893731368) (lf 8781641061171104284708) (lf 1017911383462019235)) (node (lf 12953575599) (lf 1144024267790204968) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 15838666860) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590849) (lf 8707754992490189996044) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 792718200033984526) (lf 548871)) (node (lf 125906229502117) (lf 1116988374428614702) (lf 120958896275516) (lf 125906229502117)) (node (lf 106115691323553) (lf 9150539918246993887276) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328208785445) (lf 1112519961656279088) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454317793767399558) (lf 3522875) (lf 999907975236206606) (lf 7379454317793767399558)) (node (lf 130304007577765) (lf 1117018061242564708) (lf 8191345264005464424508) (lf 130304007577765)) (node (lf 1925315) (lf 1112466082901360648) (lf 1925315) (lf 1925315)) (node (lf 8389501029) (lf 8117197971152999383048) (lf 8389501029) (lf 8389501029))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 990876586591518746) (lf 7895918115861830975622)) (node (lf 12685090997) (lf 1008908580776837178) (lf 12685090997) (lf 12685090997)) (node (lf 14430134471) (lf 2023438) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 8781496930589865377800) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 1116976279800709144) (lf 1062937481580478496) (lf 122606352326807)) (node (lf 1126004372998078618) (lf 109964048203804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 90165322604580) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 720652914783420428) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335443) (lf 3490073) (lf 990879885126008846) (lf 1335443)) (node (lf 15503532199) (lf 864793392365174842) (lf 130855172161606) (lf 15503532199)) (node (lf 1859779) (lf 9371954891426951331886) (lf 1859779) (lf 1859779)) (node (lf 130307497435301) (lf 1062957271447273523) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 87971265249306) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 13422952476) (lf 8781641078763290329156) (lf 61026049777679)) (node (lf 5436465167) (lf 990866690986631176) (lf 5436465167) (lf 5436465167)) (node (lf 7449960551) (lf 1071931485486956552) (lf 7449960551) (lf 7449960551))) (node (node (lf 12416458905) (lf 3539321) (lf 7231862355198526914592) (lf 12416458905)) (node (lf 319511) (lf 1008922874427998292) (lf 319511) (lf 319511)) (node (lf 16711868569) (lf 130853897093134) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 74775381278728) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 123154631229468) (lf 8117360116132747804708) (lf 53330676293663)) (node (lf 95507501207548606221221916) (lf 1026943867054456860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664121374) (lf 98417297588260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104127525053) (lf 120955675049996) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 11811553294) (lf 11074117765)) (node (lf 10920724719606218145800) (lf 1026926277485690944) (lf 15972958318) (lf 10920724719606218145800)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504023721) (lf 108863664685126) (lf 15504023721) (lf 15504023721))) (node (node (lf 1204243) (lf 3359063) (lf 96767358402586) (lf 1204243)) (node (lf 97318524526761) (lf 1008893187614048286) (lf 8707863110767084290118) (lf 97318524526761)) (node (lf 14430150867) (lf 792710503654096908) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696787118) (lf 8781370829800298774536) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85232590957988797898440714) (lf 9664815132) (lf 7231916398394055458848) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 1144024266716463128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 98416626499610) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2040055) (lf 846753699786244108) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454609) (lf 1116999920575774750) (lf 891802891542118436) (lf 123708011454609)) (node (lf 864795044787683500) (lf 8265006123018195828766) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 53332690051153) (lf 1466448) (lf 53332690051153) (lf 53332690051153)) (node (lf 1148555360443547838) (lf 8707709956493916209164) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 1071953475719790606) (lf 13356032135)) (node (lf 12416524425) (lf 1008922874092453972) (lf 1062946276331094064) (lf 12416524425)) (node (lf 13490495625) (lf 1144039663100477540) (lf 13490495625) (lf 13490495625)) (node (lf 7315742819) (lf 1062970466325332060) (lf 7315742819) (lf 7315742819))) (node (node (lf 954862087250788484) (lf 3342687) (lf 7231970438291049119770) (lf 954862087250788484)) (node (lf 1466419) (lf 1008900884195442732) (lf 8707863122861712195676) (lf 1466419)) (node (lf 14832804051) (lf 1062947927746248716) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 120955406614536) (lf 958547) (lf 958547))) (node (node (lf 10478164998020239958042) (lf 116561319952468) (lf 891800692518862880) (lf 10478164998020239958042)) (node (lf 12953526441) (lf 810742494416699420) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 999887086193197088) (lf 16846119067) (lf 16846119067)) (node (lf 8255266875) (lf 693631313797922828) (lf 8255266875) (lf 8255266875))) (node (node (lf 29140078370853) (lf 1144006673658003496) (lf 999889285820432420) (lf 29140078370853)) (node (lf 12819325087) (lf 8264925065921484406828) (lf 12819325087) (lf 12819325087)) (node (lf 123709958095008) (lf 1048627) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 999876089399083020) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 84667764260878) (lf 1106053)) (node (lf 8412490009117514285188) (lf 864790093830291508) (lf 12617515068) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 8412679162496524402732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789605) (lf 891816085010481203) (lf 15369789605) (lf 15369789605))) (node (node (lf 221195) (lf 3350935) (lf 122052099571726) (lf 221195)) (node (lf 103915460010125) (lf 1117019164512288870) (lf 891820483728162884) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 720650710592782344) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788191944845590572) (lf 630578723212591112) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1261025489527685128) (lf 3482023) (lf 84670985928730) (lf 1261025489527685128)) (node (lf 134702859460773) (lf 109964048859200) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 107764152565774) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 8191237149027105013768) (lf 1859795) (lf 1859795))) (node (node (lf 855771900802187414) (lf 107212987154460) (lf 107763145932836) (lf 855771900802187414)) (node (lf 68723839311931) (lf 116561655005212) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703500) (lf 990890335318802468) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 114852675792889672658419804) (lf 7305649320498383061004) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3277083) (lf 87969520418830) (lf 1089541)) (node (lf 15503581351) (lf 1116994971498381370) (lf 15838576720) (lf 15503581351)) (node (lf 1459212463387459588) (lf 8265006135112823734324) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13208400242012121219110) (lf 108857020432435) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9961593097067773902854) (lf 3342667) (lf 8707583863400931000346) (lf 9961593097067773902854)) (node (lf 104465417232550) (lf 125353990062108) (lf 999906878006476868) (lf 104465417232550)) (node (lf 7449862223) (lf 1062947927477813256) (lf 7449862223) (lf 7449862223)) (node (lf 8523735087) (lf 6936669400828223897608) (lf 8523735087) (lf 8523735087))) (node (node (lf 1515673) (lf 3391869) (lf 8781388857392947822624) (lf 1515673)) (node (lf 1564857) (lf 1144031962760986710) (lf 1564857) (lf 1564857)) (node (lf 16711852233) (lf 1112479278249050138) (lf 16711852233) (lf 16711852233)) (node (lf 16712114357) (lf 990866693402886152) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756950164884652056) (lf 136352529055772) (lf 7231970443788607258660) (lf 10625756950164884652056)) (node (lf 95509714816837451367415836) (lf 1117018059967332380) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862863) (lf 12013928496) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548160517701820) (lf 9396289548) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 655374) (lf 13221798021)) (node (lf 97318121824393) (lf 1135014321366990912) (lf 882802289357127728) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 9372062987713613070400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983305) (lf 135804450734160) (lf 16711983305) (lf 16711983305))) (node (node (lf 1237139) (lf 3490135) (lf 10335420442) (lf 1237139)) (node (lf 97318524493969) (lf 774711504548495400) (lf 1062958372301406278) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 882782497342382092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976913) (lf 7305649318299359805448) (lf 7449976913) (lf 7449976913))) (node (node (lf 981886983751221386) (lf 107212988088350) (lf 8707655924293503942688) (lf 981886983751221386)) (node (lf 3825639449) (lf 954849988058529820) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 10737836064) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 990868890009583628) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079184) (lf 1144021518340046878) (lf 891802894763343908) (lf 1008911880453079184)) (node (lf 1564735) (lf 6862963506918730334248) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 14765416540) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658083965) (lf 8117450174931155845132) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1188963496369373188) (lf 3522869) (lf 999902477677985806) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 1117010364661170262) (lf 8707863098672456384560) (lf 26941055082509)) (node (lf 876635) (lf 9150593983432754987092) (lf 876635) (lf 876635)) (node (lf 13355992209000642732130) (lf 135804451029084) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1677910035) (lf 3391845) (lf 8781496940485470027802) (lf 1677910035)) (node (lf 417811) (lf 1144008873016803372) (lf 1062970466929311836) (lf 417811)) (node (lf 1810645) (lf 1071933685114978316) (lf 1810645) (lf 1810645)) (node (lf 974931) (lf 9127854088) (lf 974931) (lf 974931))) (node (node (lf 18144022421519) (lf 125353990381668) (lf 999887084515360800) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 954857684640038940) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555816989) (lf 1071955128343183392) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8781343810401557757964) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528894341157) (lf 878307491996762156) (lf 103365904662576) (lf 55528894341157)) (node (lf 17114325151) (lf 7822257251347178405932) (lf 17114325151) (lf 17114325151)) (node (lf 6778806307) (lf 891809491229130800) (lf 6778806307) (lf 6778806307)) (node (lf 3195139) (lf 8191345237617185357836) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 84670985486350) (lf 1597573)) (node (lf 1368103) (lf 1008913530995081268) (lf 122058944790596) (lf 1368103)) (node (lf 869299194036617376) (lf 9150593961442522431532) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443613413) (lf 1062952878165819452) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 3178821) (lf 1071977664975962126) (lf 1206980094170578948)) (node (lf 846773498580074636) (lf 1144050657881211000) (lf 891820486949388356) (lf 846773498580074636)) (node (lf 15906611405) (lf 16577003528) (lf 15906611405) (lf 15906611405)) (node (lf 139104127393965) (lf 9126920200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038684137005064) (lf 3473779) (lf 990876589007536154) (lf 1261038684137005064)) (node (lf 466995) (lf 1144019868133081152) (lf 466995) (lf 466995)) (node (lf 14430150857) (lf 7986610190) (lf 14430150857) (lf 14430150857)) (node (lf 2007157) (lf 8117459179931387346952) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619609750) (lf 107214061027356) (lf 122056797306916) (lf 999903581619609750)) (node (lf 33539064438813) (lf 138551887888412) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 1112511164757819428) (lf 53332690034719) (lf 53332690034719)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 882795691481792526) (lf 2483134469)) (node (lf 22542605918217) (lf 1144016569262653498) (lf 129757136912476) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 8265006138411358617658) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 990900775847247923) (lf 15504007335) (lf 15504007335))) (node (node (lf 97316510998665) (lf 3260753) (lf 6936714446720102334490) (lf 97316510998665)) (node (lf 1450033) (lf 774706006990356510) (lf 990900775847329862) (lf 1450033)) (node (lf 16040714439) (lf 135799081385996) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 8707556831907562078216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416393353) (lf 3539325) (lf 107762877497376) (lf 12416393353)) (node (lf 1564851) (lf 1117018061578109028) (lf 1564851) (lf 1564851)) (node (lf 15101141145) (lf 792718204798894106) (lf 15101141145) (lf 15101141145)) (node (lf 16443547861) (lf 8781713103371979554824) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357598865) (lf 139651063988252) (lf 8781496945983028166692) (lf 88521357598865)) (node (lf 139101174472891) (lf 1144052852273938460) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 12617932860) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 8117360102938608271372) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3506473) (lf 15972810766) (lf 1543626759)) (node (lf 97318121808009) (lf 123158725681248) (lf 8781532981377116962864) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 1135023667752697940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354878750920) (lf 129754385449040) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 14161207443) (lf 3244381) (lf 10335813658) (lf 14161207443)) (node (lf 106114751766673) (lf 1134999474738790440) (lf 1071977664975962192) (lf 106114751766673)) (node (lf 1531274456545771588) (lf 891811141905858572) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7449747505) (lf 8707601867903835865096) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521691) (lf 107213927612460) (lf 8707709967489032486944) (lf 51129505521691)) (node (lf 8120705081) (lf 1144001175226662940) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 792721503333777440) (lf 14967087323) (lf 14967087323)) (node (lf 1693423836756623416) (lf 76974403993612) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2617548835) (lf 878307491728326696) (lf 1071946878650286116) (lf 2617548835)) (node (lf 8523341883) (lf 9371720700947792756776) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 14899142750) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658083937) (lf 882782501369053196) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 110511187370119) (lf 3473719) (lf 107757508788238) (lf 110511187370119)) (node (lf 59926672416781) (lf 1026943869671735392) (lf 7305793462074738245692) (lf 59926672416781)) (node (lf 1794253) (lf 9298276029010826690656) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 135805658988654) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 3424615) (lf 8707745992987516633114) (lf 5838725143)) (node (lf 1466515) (lf 1144009972528431150) (lf 1071978765695696990) (lf 1466515)) (node (lf 134705007206597) (lf 76974404853772) (lf 134705007206597) (lf 134705007206597)) (node (lf 811059) (lf 8117360100739585015816) (lf 811059) (lf 811059))) (node (node (lf 34636696870927) (lf 136349106659448) (lf 8191345248612301635616) (lf 34636696870927)) (node (lf 11585104751532957909018) (lf 1135001672419213340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 11006271524) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 6493974566855176880140) (lf 17114816699) (lf 17114816699))) (node (node (lf 95119098552483) (lf 1026927928967725100) (lf 120958090969136) (lf 95119098552483)) (node (lf 35738221944865) (lf 9150422824656682041388) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 135801497845808) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 8707863078881247084556) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 1071933685718958092) (lf 155653)) (node (lf 95119098552453) (lf 1144008872681259052) (lf 107764756545596) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 1144024268058640428) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 55531981545509) (lf 1062946277069520944) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7379382255801213173892) (lf 3440955) (lf 107760730013710) (lf 7379382255801213173892)) (node (lf 11068532865974057410596) (lf 1144037459110920203) (lf 8117459208518689669180) (lf 11068532865974057410596)) (node (lf 1925327) (lf 630578718045208584) (lf 1925327) (lf 1925327)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671546503) (lf 3391851) (lf 8191246166121964421146) (lf 10671546503)) (node (lf 11363716797751741530148) (lf 1135006071808557108) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104422856248672278) (lf 417806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 7305757404690416893960) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615255) (lf 139651064135806) (lf 8781650066171335786528) (lf 88521357615255)) (node (lf 1126004373065261234) (lf 1116991671687872540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492372788973043740) (lf 846766897885577252) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889607261) (lf 8191075021639542636556) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1204363) (lf 3408153) (lf 882793492458504206) (lf 1204363)) (node (lf 11342766243) (lf 1135006071473012788) (lf 120959567364166) (lf 11342766243)) (node (lf 1614019) (lf 9150620983040286703660) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 990899682174271556) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3162439) (lf 129750962896910) (lf 112711552868493)) (node (lf 1433647) (lf 95667175669788) (lf 107760730112068) (lf 1433647)) (node (lf 5436465223) (lf 74772159815688) (lf 5436465223) (lf 5436465223)) (node (lf 9298226494919463764140) (lf 990866690986328072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780631) (lf 3449251) (lf 1071941382300352538) (lf 10805780631)) (node (lf 417831) (lf 136352864796792) (lf 417831) (lf 417831)) (node (lf 15101255833) (lf 129754385448974) (lf 15101255833) (lf 15101255833)) (node (lf 8389566565) (lf 999873890375827464) (lf 8389566565) (lf 8389566565))) (node (node (lf 53328528793629) (lf 13422911516) (lf 7231916400593078714404) (lf 53328528793629)) (node (lf 33538661785629) (lf 1008923970718318620) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 1071946878650048548) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 107761535320076) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 1062939679260966926) (lf 11074084997)) (node (lf 10920724719606218145828) (lf 963875882702389312) (lf 14899216478) (lf 10920724719606218145828)) (node (lf 12027736550504854511682) (lf 1008916280579457088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870067985174806694) (lf 1062958371697426502) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96767761850508) (lf 3473749) (lf 8191093043734633545754) (lf 96767761850508)) (node (lf 4362477615) (lf 109961767157790) (lf 8191345269503022563398) (lf 4362477615)) (node (lf 6107603027) (lf 1112477078286237708) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712696983758) (lf 720650712538939400) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85231410240267290920763402) (lf 3506559) (lf 129753110380576) (lf 85231410240267290920763402)) (node (lf 2023615) (lf 109961363554328) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227672) (lf 135800021450778) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1040503) (lf 738667307118739468) (lf 1040503) (lf 1040503))) (node (node (lf 106113677861009) (lf 1008893187278503966) (lf 8707745998485074772004) (lf 106113677861009)) (node (lf 139101174472885) (lf 8264916051025648255006) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 13289021510) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 7231970430594467725324) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 990888681219162126) (lf 11208302727)) (node (lf 101716705222793) (lf 138551888470140) (lf 8781541988576371720240) (lf 101716705222793)) (node (lf 13490512009) (lf 1135030264822464608) (lf 13490512009) (lf 13490512009)) (node (lf 136354744303784) (lf 8590909520) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 98966248243332) (lf 3211615) (lf 8191147086930162090010) (lf 98966248243332)) (node (lf 864788446912544912) (lf 109962706681900) (lf 1071986461069115472) (lf 864788446912544912)) (node (lf 14832804051) (lf 999876089398845452) (lf 14832804051) (lf 14832804051)) (node (lf 1657395038999380016) (lf 107761266884616) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 51129505521677) (lf 107215269789760) (lf 8707745996286051516448) (lf 51129505521677)) (node (lf 12416622761) (lf 1116985074618007580) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 135800424103968) (lf 16846151899) (lf 16846151899)) (node (lf 8389615723) (lf 6936669403027247153164) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 990882086565675044) (lf 1351717)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 16577822828) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658067553) (lf 8781541968785162420236) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 846761396367736846) (lf 286739)) (node (lf 125906229436549) (lf 1116999921649516590) (lf 122058407919676) (lf 125906229436549)) (node (lf 106115557171377) (lf 9298113870836938735660) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382426148) (lf 882808885621522483) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454317793767399556) (lf 3178813) (lf 1071965570347876366) (lf 7379454317793767399556)) (node (lf 103915728511117) (lf 1135032459752079460) (lf 8707854098070271393852) (lf 103915728511117)) (node (lf 1925339) (lf 98415417606152) (lf 1925339) (lf 1925339)) (node (lf 7315693613) (lf 8190984947447971807240) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3285391) (lf 999883785980477466) (lf 1253401)) (node (lf 12416622757) (lf 1026922979286351930) (lf 12416622757) (lf 12416622757)) (node (lf 14967038151) (lf 103366105989134) (lf 14967038151) (lf 14967038151)) (node (lf 2056419) (lf 7305793433487435923464) (lf 2056419) (lf 2056419))) (node (node (lf 122608365609119) (lf 1116999920173121560) (lf 1071944680835235872) (lf 122608365609119)) (node (lf 1548349) (lf 1008911876090232860) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329612) (lf 98417297195044) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 70926889361469) (lf 90169349013516) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597587) (lf 3522841) (lf 999887084514967566) (lf 1597587)) (node (lf 11745419427) (lf 878307492936286266) (lf 13288603718) (lf 11745419427)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1062957272185798724) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891648401546) (lf 3195211) (lf 6936696432321592819738) (lf 918828891648401546)) (node (lf 11142328850567662002214) (lf 116557896908828) (lf 990899678751719492) (lf 11142328850567662002214)) (node (lf 6375989319) (lf 990890333439754248) (lf 6375989319) (lf 6375989319)) (node (lf 7449960495) (lf 74775380738056) (lf 7449960495) (lf 7449960495))) (node (node (lf 1319065) (lf 3187075) (lf 738678305187987488) (lf 1319065)) (node (lf 974871) (lf 1026937272937513044) (lf 974871) (lf 974871)) (node (lf 15101239497) (lf 12013535246) (lf 15101239497) (lf 15101239497)) (node (lf 7852564533) (lf 8191345235418162102280) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528777241) (lf 125353654517788) (lf 8191147092427720228900) (lf 53328528777241)) (node (lf 95509714830349899919687724) (lf 1117015860944044060) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025195735) (lf 90168544387108) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054703836) (lf 122055186694156) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 12616957966) (lf 13221601413)) (node (lf 10920724719606218129416) (lf 1116998270033264704) (lf 7231970450385677025328) (lf 10920724719606218129416)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999689) (lf 108860242059334) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812127763) (lf 3408215) (lf 103364428267546) (lf 1812127763)) (node (lf 106114751783085) (lf 1116979578671136798) (lf 8781650087062056714310) (lf 106114751783085)) (node (lf 14295916691) (lf 792710508217499660) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712428351662) (lf 720650715760164872) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 837756402512576650) (lf 13087408156) (lf 792721500716531744) (lf 837756402512576650)) (node (lf 1515577) (lf 774706000279355420) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 738678303241830432) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 882782497342078988) (lf 2089207) (lf 2089207))) (node (node (lf 864779649745617040) (lf 1134993976845107230) (lf 8117459195324550135844) (lf 864779649745617040)) (node (lf 1135012671898730668) (lf 9150449838557864919070) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 70925010329693) (lf 974928) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148553160883421374) (lf 8781496932788888633356) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 891803995751907463) (lf 3391797) (lf 882808885621522446) (lf 891803995751907463)) (node (lf 6789194545579406164104) (lf 1135023663659057236) (lf 8191345257408394657840) (lf 6789194545579406164104)) (node (lf 13490495625) (lf 1144040762612105318) (lf 13490495625) (lf 13490495625)) (node (lf 8255283307) (lf 1112518865097424988) (lf 8255283307) (lf 8255283307))) (node (node (lf 116560313335940) (lf 3490145) (lf 7305757414586021543962) (lf 116560313335940)) (node (lf 434227) (lf 1026915282704957484) (lf 8781650099156684619868) (lf 434227)) (node (lf 14295916741) (lf 1062926485860220940) (lf 14295916741) (lf 14295916741)) (node (lf 958515) (lf 122054918258696) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 117660831580246) (lf 8707755003485306273824) (lf 1302559)) (node (lf 12953526425) (lf 837764092583575580) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1062937480237834272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 8117261023746805940236) (lf 8255135803) (lf 8255135803))) (node (node (lf 24741763391493) (lf 810742500255236140) (lf 8781713118765142343716) (lf 24741763391493)) (node (lf 17114325179) (lf 9150368781461153497132) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 1466496) (lf 1859683) (lf 1859683)) (node (lf 8658034753) (lf 1062926485121794060) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 999883785980035086) (lf 1138821)) (node (lf 8412526037914533249156) (lf 109963243511860) (lf 108864805060676) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 9150548925446248644652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681093) (lf 103359462211635) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1155211) (lf 3375425) (lf 8590589966) (lf 1155211)) (node (lf 130304812884133) (lf 1135043454868357240) (lf 8117459212916736180292) (lf 130304812884133)) (node (lf 14832738501) (lf 806234502379896840) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 693629111150690312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1261038684137005078) (lf 3359091) (lf 8191345245313766752282) (lf 1261038684137005078)) (node (lf 16443220149) (lf 1008911879311720512) (lf 16443220149) (lf 16443220149)) (node (lf 122609976533143) (lf 135802839924750) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8707745983091911983112) (lf 1859763) (lf 1859763))) (node (node (lf 999887088878043286) (lf 92368305192988) (lf 108862657576996) (lf 999887088878043286)) (node (lf 33539064504365) (lf 123158724870172) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471756) (lf 990882085961695268) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 114852675792889672658419772) (lf 738667310071709708) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3326235) (lf 11006148622) (lf 872488965)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15972810832) (lf 15503515783)) (node (lf 1459221259480481796) (lf 9150449850652492824628) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13208400242012120989734) (lf 108863664291910) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9961593105863866925062) (lf 3178833) (lf 720660611364814874) (lf 9961593105863866925062)) (node (lf 130853696299174) (lf 136349106503708) (lf 8781713136357328388164) (lf 130853696299174)) (node (lf 6375989263) (lf 74775381041160) (lf 6375989263) (lf 6375989263)) (node (lf 61030076833839) (lf 7305604282303086018568) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715631349897) (lf 3416479) (lf 738678308409212960) (lf 101715631349897)) (node (lf 1515687) (lf 1117015862554853472) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 10335182874) (lf 14295834777) (lf 14295834777)) (node (lf 16980549861) (lf 8707863076682223829000) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756967207516225564) (lf 138547794247708) (lf 7305757420083579682852) (lf 10625756967207516225564)) (node (lf 95509714830349899516968988) (lf 1135032458745249820) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025097375) (lf 11812134960) (lf 123710025097375) (lf 123710025097375)) (node (lf 9335178535360133824700) (lf 7231916387398939181068) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3408169) (lf 14764703758) (lf 1105927)) (node (lf 11879653543) (lf 1144019867797536832) (lf 8117450194722365145136) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 9372081002112122585152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983273) (lf 122057803939920) (lf 16711983273) (lf 16711983273))) (node (node (lf 1269907) (lf 3539287) (lf 120956614574106) (lf 1269907)) (node (lf 106114751783057) (lf 783718703803252776) (lf 1071965571556163654) (lf 106114751783057)) (node (lf 1744981) (lf 882803942651101196) (lf 1744981) (lf 1744981)) (node (lf 7449976881) (lf 738665111048454152) (lf 7449976881) (lf 7449976881))) (node (node (lf 8043618172539877081226) (lf 92368641548328) (lf 8781442900588476366880) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 963857187447488540) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 12013797408) (lf 6241869851) (lf 6241869851)) (node (lf 1693423836756623476) (lf 999876089398542348) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8265006124671624741008) (lf 878296496611885096) (lf 990882084149657636) (lf 8265006124671624741008)) (node (lf 4362592303) (lf 7822194198753371848744) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 16577691740) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 8191237151226128269324) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188972292462395396) (lf 3359031) (lf 1062952873400696846) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 1135024763170685014) (lf 8781650074967428808752) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 9298185950421209350228) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040960235) (lf 1071986461673111660) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3457381) (lf 7305793443383040573466) (lf 2080579607)) (node (lf 1482931) (lf 864786795630952494) (lf 1071977666184069212) (lf 1482931)) (node (lf 16443416773) (lf 1112519959240359948) (lf 16443416773) (lf 16443416773)) (node (lf 1007699) (lf 7231916385199915925512) (lf 1007699) (lf 1007699))) (node (node (lf 34636831121423) (lf 125357412974692) (lf 1062937480238071840) (lf 34636831121423)) (node (lf 1531963) (lf 963864884028997660) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 1071944680231256096) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 693631317019148300) (lf 16980598971) (lf 16980598971))) (node (node (lf 88253503491431971867082756) (lf 1008900883859898412) (lf 107763951239216) (lf 88253503491431971867082756)) (node (lf 9371810785588751483038) (lf 7896044227642150830124) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181492323) (lf 1112497971423395888) (lf 7181492323) (lf 7181492323)) (node (lf 3227907) (lf 8707854071681992327180) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 738678302235164686) (lf 1138823)) (node (lf 2751782947) (lf 1026919680415924276) (lf 129755526299716) (lf 2751782947)) (node (lf 869298094524989600) (lf 9298167914032467279916) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676933) (lf 1062952874139287612) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988890263601156) (lf 3195205) (lf 120954869743630) (lf 1206988890263601156)) (node (lf 1062946280693858444) (lf 1144052856904466556) (lf 990899676335702084) (lf 1062946280693858444)) (node (lf 14832738445) (lf 806241099449761800) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930598604) (lf 792708304429236232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10805780631) (lf 3252619) (lf 8707863086577828479002) (lf 10805780631)) (node (lf 516153) (lf 116561655496788) (lf 516153) (lf 516153)) (node (lf 16711868629) (lf 120958292295694) (lf 16711868629) (lf 16711868629)) (node (lf 8389599349) (lf 8191246156226359771144) (lf 8389599349) (lf 8389599349))) (node (node (lf 999903581552459926) (lf 107214463729692) (lf 129753378816036) (lf 999903581552459926)) (node (lf 68723570860077) (lf 139651399532572) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 1062939679261089828) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792886373586534460) (lf 8781388846397831544844) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 891802890870751246) (lf 4630618117)) (node (lf 26940786663433) (lf 1144021520219095098) (lf 130856648556636) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 990900781685899334) (lf 16040911047) (lf 16040911047))) (node (node (lf 97317584773261) (lf 3342673) (lf 7231862351899992031258) (lf 97317584773261)) (node (lf 26941189365801) (lf 783713206245113886) (lf 999907975236288582) (lf 26941189365801)) (node (lf 16040845519) (lf 806229005090111500) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 8781343808202534502408) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 3359103) (lf 108862389141536) (lf 1269787)) (node (lf 1466535) (lf 1135032460087623780) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 1112485875318915098) (lf 16711950489) (lf 16711950489)) (node (lf 16443547829) (lf 1062924287440945160) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 783713201077731358) (lf 7305793448880598712356) (lf 106113677910169)) (node (lf 103916399665325) (lf 6346436652957855711262) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 12617441340) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 8191147079233580695564) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 1048590) (lf 2617368583)) (node (lf 11879653541) (lf 125357748478052) (lf 891809488611885104) (lf 11879653541)) (node (lf 13490512069) (lf 1144030867007455316) (lf 13490512069) (lf 13490512069)) (node (lf 136354878750888) (lf 129750358917200) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161240211) (lf 3277149) (lf 7231916395095520575514) (lf 14161240211)) (node (lf 106114751733905) (lf 783720902826508332) (lf 120954869743696) (lf 106114751733905)) (node (lf 1531287651155091538) (lf 98415686582284) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8657936465) (lf 8781388844198808289288) (lf 8657936465) (lf 8657936465))) (node (node (lf 33537051025421) (lf 107214464483380) (lf 8781496943784004911136) (lf 33537051025421)) (node (lf 3825541145) (lf 774711497837576220) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 846764694902824992) (lf 14832853203) (lf 14832853203)) (node (lf 2040053) (lf 5903651734897633214476) (lf 2040053) (lf 2040053))) (node (node (lf 6644080675) (lf 1008898684836642856) (lf 90168544067620) (lf 6644080675)) (node (lf 4228243487) (lf 8264952085320225423400) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 16577708126) (lf 70925010214945) (lf 70925010214945)) (node (lf 8658083905) (lf 891789697402585100) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 92919001391241) (lf 3506487) (lf 990899676335603726) (lf 92919001391241)) (node (lf 33538124849165) (lf 1117015862219309152) (lf 8117450201319434911804) (lf 33538124849165)) (node (lf 1925325) (lf 9372063005305799114848) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 630578715562180616) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3457383) (lf 8781532969282489057306) (lf 10268893331)) (node (lf 1482805) (lf 837768496401563700) (lf 1071986462277091436) (lf 1482805)) (node (lf 14832804037) (lf 135799082319884) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 8191147077034557440008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 136352529252472) (lf 8707854082677108604960) (lf 52228882915343)) (node (lf 105016045559963) (lf 1144008871808172060) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 12013830180) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 6936696424625011425292) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517145063587) (lf 1116987274916986924) (lf 122057602613296) (lf 99517145063587)) (node (lf 70922862567473) (lf 9371783753541599313964) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 990888681219186736) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 8781650055176219508748) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 738675003700232206) (lf 155655)) (node (lf 125906229469349) (lf 864786795295408174) (lf 108864268189756) (lf 125906229469349)) (node (lf 106115691421873) (lf 8265096202707324796972) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918533) (lf 1071953475719815216) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7379454313395251101828) (lf 3473723) (lf 108857020432398) (lf 7379454313395251101828)) (node (lf 103915728511141) (lf 1144037459983581280) (lf 8707755018878469062716) (lf 103915728511141)) (node (lf 1695883) (lf 806221308240166920) (lf 1695883) (lf 1695883)) (node (lf 68726792478821) (lf 7231754255613330292744) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429708439) (lf 3441003) (lf 8707755000186771390490) (lf 14429708439)) (node (lf 11363716799950764785700) (lf 864793392700719162) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12618104422856248573974) (lf 1466382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 8117414143935113560072) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 107212584484888) (lf 999887086797176864) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 109963645501468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 882803944261713956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727731888189) (lf 8707583855704349605900) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1335435) (lf 3424537) (lf 891800691847462926) (lf 1335435)) (node (lf 11745435815) (lf 1135014320561684532) (lf 122059079008326) (lf 11745435815)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 134706081079493) (lf 1112510067393658948) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 774698310208405636) (lf 3211591) (lf 130850474541070) (lf 774698310208405636)) (node (lf 26941189316623) (lf 102264245534748) (lf 8191345268403510935620) (lf 26941189316623)) (node (lf 6376005711) (lf 98415418146824) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413527748780) (lf 999873890375286792) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893321) (lf 3473785) (lf 90170691190816) (lf 10268893321)) (node (lf 417815) (lf 138551888052348) (lf 417815) (lf 417815)) (node (lf 16711868617) (lf 129750358917134) (lf 16711868617) (lf 16711868617)) (node (lf 8389566549) (lf 1062924286098538504) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749209) (lf 116557561364508) (lf 7305703376888051138596) (lf 35736342749209)) (node (lf 68723570810909) (lf 1117010363385823260) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 1071946879254511652) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 108861046964236) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 1071946878649925646) (lf 13221568645)) (node (lf 10920688686960707141640) (lf 1008911878976176192) (lf 130857722298476) (lf 10920688686960707141640)) (node (lf 12027664488512300269574) (lf 1117002671636545600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16711999717) (lf 1071965570952183878) (lf 16711999717) (lf 16711999717))) (node (node (lf 96767761850504) (lf 3490133) (lf 8707601877799440515098) (lf 96767761850504)) (node (lf 3288703017) (lf 954849992085504030) (lf 8707854103567829532742) (lf 3288703017)) (node (lf 5704933395) (lf 12013633548) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712696983726) (lf 8117288043145546956808) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85232590831888008332066826) (lf 83572548526104) (lf 130852622024736) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 900814493674995736) (lf 1368215) (lf 1368215)) (node (lf 1117010369560772760) (lf 990876586591281178) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974951) (lf 9395355660) (lf 974951) (lf 974951))) (node (node (lf 123705863905425) (lf 1026907585788018718) (lf 8781532974780047196196) (lf 123705863905425)) (node (lf 139101174472877) (lf 9150359766565317345310) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 13288529990) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148555360443678942) (lf 7305757406889440149516) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 999895880608120846) (lf 13355786375)) (node (lf 12416589993) (lf 139651399639166) (lf 990888681219424304) (lf 12416589993)) (node (lf 13490512009) (lf 1144037464077221984) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 16576938064) (lf 1925227) (lf 1925227))) (node (node (lf 116558434287748) (lf 3277151) (lf 8707655920994969059354) (lf 116558434287748)) (node (lf 864788446912512144) (lf 954857688666898476) (lf 129750962896976) (lf 864788446912512144)) (node (lf 14295916741) (lf 999897532962947084) (lf 14295916741) (lf 14295916741)) (node (lf 974965) (lf 108860778528776) (lf 974965) (lf 974965))) (node (node (lf 51131384602653) (lf 13422952587) (lf 8781532972581023940640) (lf 51131384602653)) (node (lf 12416622745) (lf 1134999473395925020) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 990879885126164512) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 7231817308207136849932) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528088969251) (lf 1134999474403246120) (lf 8707863092075386617892) (lf 55528088969251)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 15101321377) (lf 15972810803) (lf 15101321377) (lf 15101321377)) (node (lf 8658067521) (lf 891789700623810572) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 882790193923571726) (lf 548883)) (node (lf 6641602578041397330052) (lf 1135002772938129454) (lf 129754989428796) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 9371900847131911159852) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676963) (lf 882808889044140092) (lf 15906676963) (lf 15906676963))) (node (node (lf 106507) (lf 3195197) (lf 108860241657870) (lf 106507)) (node (lf 130304812916909) (lf 1135032463510175844) (lf 8781641074365243818044) (lf 130304812916909)) (node (lf 1794187) (lf 135798812950536) (lf 1794187) (lf 1794187)) (node (lf 8389500973) (lf 8707493781512778776584) (lf 8389500973) (lf 8389500973))) (node (node (lf 18143619768329) (lf 3441009) (lf 1062934181703188506) (lf 18143619768329)) (node (lf 16443187381) (lf 1116994971833925690) (lf 16443187381) (lf 16443187381)) (node (lf 14967038103) (lf 103362079457294) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 882780299124572168) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 1134990678310223896) (lf 96768029491236) (lf 122606218076311)) (node (lf 35738222026805) (lf 1116998268757737500) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520916) (lf 90167940087844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366109) (lf 6493992581253686394892) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597603) (lf 3162395) (lf 1062937480237678606) (lf 1597603)) (node (lf 15503515811) (lf 1008908580441292858) (lf 14764703824) (lf 15503515811)) (node (lf 55531042021381) (lf 9150422829054728552500) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074083391570215076) (lf 107764153057348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3244363) (lf 720660608143589402) (lf 918828891447050372)) (node (lf 131403519221927) (lf 117657408552988) (lf 8707863109667572662340) (lf 131403519221927)) (node (lf 7449731143) (lf 999873890375589896) (lf 7449731143) (lf 7449731143)) (node (lf 8523735143) (lf 6051225685288554807304) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393353) (lf 3219847) (lf 8117306070738196004896) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 1135023663994601556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 16576937998) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 8707854069482969071624) (lf 7852433461) (lf 7852433461))) (node (node (lf 53330676293661) (lf 126456924258332) (lf 8707655926492527198244) (lf 53330676293661)) (node (lf 95509714830349899919687708) (lf 1135030259721961500) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862875) (lf 135800692932644) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054703804) (lf 129751768203276) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1351813) (lf 3227941) (lf 13153894414) (lf 1351813)) (node (lf 92919941079177) (lf 1116999922857476160) (lf 8707709976285125509168) (lf 92919941079177)) (node (lf 127007083520135) (lf 9298167925027583557696) (lf 127007083520135) (lf 127007083520135)) (node (lf 16711999657) (lf 135802974634054) (lf 16711999657) (lf 16711999657))) (node (node (lf 5570256915) (lf 3424599) (lf 107762474844186) (lf 5570256915)) (node (lf 97318524526737) (lf 1134993977180651550) (lf 999907977518104646) (lf 97318524526737)) (node (lf 14698602707) (lf 1112485874379390988) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 90169080578056) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981871590588432522) (lf 86871083409438) (lf 8117360113933724549152) (lf 981871590588432522)) (node (lf 4362543157) (lf 783713199668314140) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 738678307805233184) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 891789696731037708) (lf 2023655) (lf 2023655))) (node (node (lf 1008894837821472912) (lf 1135014319085289502) (lf 8191246171619522560036) (lf 1008894837821472912)) (node (lf 1135011022429913260) (lf 1008916278297755678) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690051105) (lf 2023504) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 7305793435686459179020) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3473717) (lf 891816085010481166) (lf 1122313)) (node (lf 1417261) (lf 1135023667417153620) (lf 8707854091473201627184) (lf 1417261)) (node (lf 1646729) (lf 1144052857240010876) (lf 1646729) (lf 1646729)) (node (lf 7449960547) (lf 1071977665580089436) (lf 7449960547) (lf 7449960547))) (node (node (lf 116560313385092) (lf 3514795) (lf 8117414153830718210074) (lf 116560313385092)) (node (lf 483379) (lf 1116987275252531244) (lf 999920072146010204) (lf 483379)) (node (lf 14832804037) (lf 1112518859728715788) (lf 14832804037) (lf 14832804037)) (node (lf 1007735) (lf 129751499767816) (lf 1007735) (lf 1007735))) (node (node (lf 18144022454287) (lf 123154967126112) (lf 891800695740088352) (lf 18144022454287)) (node (lf 16711688377) (lf 864785690750451740) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1062937480976498720) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 8191048000041778364428) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528357437477) (lf 878300894926897196) (lf 1062939680603734052) (lf 55528357437477)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 1112496871911751728) (lf 6913040483) (lf 6913040483)) (node (lf 8657838145) (lf 1071933684510752780) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1062934181702746126) (lf 1204357)) (node (lf 8412526040113556504708) (lf 109964250480692) (lf 13153992772) (lf 8412526040113556504708)) (node (lf 869299194305118368) (lf 9371909854331165917228) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497681061) (lf 990895284127760444) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1269899) (lf 3440961) (lf 999920069864292366) (lf 1269899)) (node (lf 130303739076749) (lf 1135043458626453624) (lf 8191246189211708604484) (lf 130303739076749)) (node (lf 15906480325) (lf 9127223304) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 720650709317566472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261038683667218440) (lf 3391859) (lf 8707854079378573721626) (lf 1261038683667218440)) (node (lf 16443154597) (lf 1116998270368809024) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 108863664209934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8781532959386884407304) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104918) (lf 107213658325020) (lf 11006509092) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 125357748158492) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1112510065246175268) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 8117306059743079727116) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 792723697592205326) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 1048656) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 1144024268595511348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911075) (lf 108859637760070) (lf 16040911075) (lf 16040911075))) (node (node (lf 9961593105864873598986) (lf 3211601) (lf 90170288537626) (lf 9961593105864873598986)) (node (lf 130854635831471) (lf 138548129792028) (lf 1062957272789778500) (lf 130854635831471)) (node (lf 7449731087) (lf 74775381598216) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324271) (lf 693629114774667272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805780617) (lf 3441021) (lf 96767761055776) (lf 10805780617)) (node (lf 1515671) (lf 1135030261064368224) (lf 1515671) (lf 1515671)) (node (lf 16711852185) (lf 12013748250) (lf 16711852185) (lf 16711852185)) (node (lf 16980549845) (lf 8781650052977196253192) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625756967207516225560) (lf 138551552344092) (lf 8117414159328276348964) (lf 10625756967207516225560)) (node (lf 106115557187765) (lf 1135043453861691420) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 16577331248) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139544861982818492) (lf 7305703363693911605260) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1006706695) (lf 3424553) (lf 14898937870) (lf 1006706695)) (node (lf 11342766217) (lf 1144021520621748288) (lf 8191237171017337569328) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 1008922878186094676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369576617) (lf 135804584968272) (lf 15369576617) (lf 15369576617))) (node (node (lf 1728659) (lf 3178845) (lf 122056126218266) (lf 1728659)) (node (lf 106114751766697) (lf 864783497096069160) (lf 999920069864292432) (lf 106114751766697)) (node (lf 51132995625029) (lf 882782500765073420) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657952849) (lf 8117306057544056471560) (lf 8657952849) (lf 8657952849))) (node (node (lf 18143888236557) (lf 107213659177000) (lf 7231970441589584003104) (lf 18143888236557)) (node (lf 4362543145) (lf 1008893184392282140) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 10738393120) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515448) (lf 1062926485121253388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1008911880453030032) (lf 878300894658461736) (lf 999889283538616356) (lf 1008911880453030032)) (node (lf 4228341807) (lf 8264916056523206393896) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313297) (lf 14898937907) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 8707745985290935238668) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188972293469052934) (lf 3408183) (lf 1071960072789655566) (lf 1188972293469052934)) (node (lf 33538393350157) (lf 1144031962425442390) (lf 8781713125362212110384) (lf 33538393350157)) (node (lf 1695949) (lf 9298276022413756923988) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 129750962987116) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3359079) (lf 882790194729222170) (lf 5838675991)) (node (lf 1532083) (lf 109962840899630) (lf 8781713150650979549278) (lf 1532083)) (node (lf 1745093) (lf 76974404296716) (lf 1745093) (lf 1745093)) (node (lf 1007667) (lf 7305703361494888349704) (lf 1007667) (lf 1007667))) (node (node (lf 52229017165839) (lf 126453502009446) (lf 1071944679627030560) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 1008900880973791260) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 1112519960582537248) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 6051252709085342334988) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 108863462883376) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 8264979109117012951084) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 96762392371248) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 8781641047976964751372) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 10737680398) (lf 1204359)) (node (lf 3154452519) (lf 1026927929504596020) (lf 130855037943876) (lf 3154452519)) (node (lf 1597507) (lf 9371954890327439704108) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 891820490371940420) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206988891270258698) (lf 3227973) (lf 1071978764487606286) (lf 1206988891270258698)) (node (lf 1062952877965025420) (lf 86871082516508) (lf 999906875724660804) (lf 1062952877965025420)) (node (lf 15906480269) (lf 882803942382665736) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598572) (lf 882780298318823432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268893321) (lf 3375481) (lf 8781650062872800903194) (lf 10268893321)) (node (lf 466983) (lf 117661167124566) (lf 466983) (lf 466983)) (node (lf 14430150809) (lf 122057803939854) (lf 14430150809) (lf 14430150809)) (node (lf 8121131109) (lf 8707754990291166740488) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 107214866432028) (lf 130852890460196) (lf 1318945)) (node (lf 68723570860061) (lf 1008922871206674460) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 1062947929356861476) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 738667313292935180) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 90165322481678) (lf 4630814725)) (node (lf 26940786647049) (lf 109964048818240) (lf 14764998748) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 1144024268998164538) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 999907975236206643) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 3375445) (lf 7305649328194964455450) (lf 97317584773257)) (node (lf 3288719405) (lf 810734804009386014) (lf 1062958370958999622) (lf 3288719405)) (node (lf 130856783569094) (lf 1112473779751305228) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203773452463) (lf 6051252706886319079432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044376608787) (lf 3383707) (lf 10738073632) (lf 17044376608787)) (node (lf 1466519) (lf 1144039659342381156) (lf 1466519) (lf 1466519)) (node (lf 16711753881) (lf 882803943590625306) (lf 16711753881) (lf 16711753881)) (node (lf 16443416757) (lf 1071931486695702536) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910161) (lf 864777999202385950) (lf 882795692287361060) (lf 106113677910161)) (node (lf 139100906021045) (lf 7084324430306089467934) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 16577429564) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634616894) (lf 8707655913298387664908) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 882802288551657486) (lf 4764852231)) (node (lf 101716168319113) (lf 136352864755832) (lf 8117459201921619902512) (lf 101716168319113)) (node (lf 13490512069) (lf 1008923977697722454) (lf 13490512069) (lf 13490512069)) (node (lf 126459139653800) (lf 135805524607056) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 12147957907) (lf 3293533) (lf 7305703371390492999706) (lf 12147957907)) (node (lf 7084346957107568115856) (lf 810742500590780460) (lf 1062971565098647632) (lf 7084346957107568115856)) (node (lf 1531287650685304900) (lf 135799081926668) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8657936433) (lf 738665114269679624) (lf 8657936433) (lf 8657936433))) (node (node (lf 51129237069837) (lf 102264246198330) (lf 882793493264105504) (lf 51129237069837)) (node (lf 8120639529) (lf 109962437394460) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 891800691847618592) (lf 16846135515) (lf 16846135515)) (node (lf 2039993) (lf 6051225687487578062860) (lf 2039993) (lf 2039993))) (node (node (lf 11208532131) (lf 1008913530189774888) (lf 8191345250811324891172) (lf 11208532131)) (node (lf 8523341871) (lf 9298023796645367906344) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695200) (lf 15838576691) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 8117459182130410602508) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 110511187435657) (lf 3522871) (lf 999906875724562446) (lf 110511187435657)) (node (lf 59927477723173) (lf 1117015865977405536) (lf 8707746011679214305340) (lf 59927477723173)) (node (lf 1679499) (lf 9372081019704308629600) (lf 1679499) (lf 1679499)) (node (lf 1941613) (lf 5682227753418909384712) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3506535) (lf 882790197950447642) (lf 10671562903)) (node (lf 11363464596172608782372) (lf 864790094165835828) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443482325) (lf 98416625664014) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 8707655911099364409352) (lf 2023669) (lf 2023669))) (node (node (lf 52228882882575) (lf 138548129915004) (lf 8781641058972081029152) (lf 52228882882575)) (node (lf 138001394393243) (lf 864786790262095900) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 11006828580) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 7231844329804901122060) (lf 16846119099) (lf 16846119099))) (node (node (lf 99517413499043) (lf 1116999921515298860) (lf 129754184122416) (lf 99517413499043)) (node (lf 70922862567457) (lf 9298023798844391161900) (lf 70922862567457) (lf 70922862567457)) (node (lf 8634112179769926238370) (lf 990888683031461936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3383707) (lf 999876091680899084) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 10334978062) (lf 286727)) (node (lf 99517413499013) (lf 878307492130979886) (lf 12617121852) (lf 99517413499013)) (node (lf 106115691421857) (lf 8412670155297269645356) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930162274341) (lf 1071953476324278320) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793297612932) (lf 3506491) (lf 990900775847247886) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 1144037463741677664) (lf 8781541995173441486908) (lf 97318390243469)) (node (lf 1794243) (lf 630578722608611336) (lf 1794243) (lf 1794243)) (node (lf 59930565189677) (lf 630578719991365640) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14429642887) (lf 3244397) (lf 891797397205205018) (lf 14429642887)) (node (lf 103916265447589) (lf 109963646206010) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 974862) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 8707709954294892953608) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326811) (lf 864774700667502616) (lf 8781713116566119088160) (lf 122606352326811)) (node (lf 1126003273486450842) (lf 1116994970222805020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218709) (lf 891802890870874148) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 8781370831999322030092) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597579) (lf 3473689) (lf 87966299193358) (lf 1597579)) (node (lf 11342766215) (lf 1144021519816441908) (lf 129755660517446) (lf 11342766215)) (node (lf 1728707) (lf 1144024268192858158) (lf 1728707) (lf 1728707)) (node (lf 134706081079461) (lf 999906881429028932) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 918813498284261508) (lf 3227975) (lf 6051252716781923729434) (lf 918813498284261508)) (node (lf 61026184060943) (lf 105562780467228) (lf 8707854102468317904964) (lf 61026184060943)) (node (lf 7449747535) (lf 135798813491208) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1062924286097997832) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 3506553) (lf 6493992592248802672672) (lf 10805780617)) (node (lf 516119) (lf 139651399680126) (lf 516119) (lf 516119)) (node (lf 14430052505) (lf 135805524606990) (lf 14430052505) (lf 14430052505)) (node (lf 8389566517) (lf 1071931485487497224) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 116561319460892) (lf 792723699739787300) (lf 53328528793625)) (node (lf 68723570745373) (lf 1144031961552699420) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 90168543830052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 9395896332) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1155205) (lf 3277089) (lf 90168543707150) (lf 1155205)) (node (lf 10920724715757726105608) (lf 1008913531800387648) (lf 15838740588) (lf 10920724715757726105608)) (node (lf 12027736546106338197510) (lf 8265096213702441074752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023753) (lf 108860241657907) (lf 15504023753) (lf 15504023753))) (node (node (lf 792721505079361672) (lf 3539285) (lf 8781388854094412939290) (lf 792721505079361672)) (node (lf 4362477609) (lf 963857191340261406) (lf 990900778263347270) (lf 4362477609)) (node (lf 6107619411) (lf 16577036300) (lf 6107619411) (lf 6107619411)) (node (lf 1076488969238724782) (lf 8707583853505326350344) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957989897477251082) (lf 107212585435160) (lf 10738466848) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 9298023787849274884120) (lf 2023591) (lf 2023591)) (node (lf 1117015867253129368) (lf 1062947928685772826) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 974935) (lf 792710503452491788) (lf 974935) (lf 974935))) (node (node (lf 123708011454617) (lf 1116979578335592478) (lf 882795695508586532) (lf 123708011454617)) (node (lf 139100905971885) (lf 9371720695450234617886) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 655411) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 8117414146134136815628) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 1062946276330831886) (lf 13355901063)) (node (lf 11879653513) (lf 139651400097918) (lf 999895880608383024) (lf 11879653513)) (node (lf 1646789) (lf 1135032463845720164) (lf 1646789) (lf 1646789)) (node (lf 7449976939) (lf 1062970470351863900) (lf 7449976939) (lf 7449976939))) (node (node (lf 116560313385106) (lf 3318163) (lf 8781442897289941483546) (lf 116560313385106)) (node (lf 864788446778294416) (lf 963864887921655852) (lf 130850474541136) (lf 864788446778294416)) (node (lf 1745107) (lf 1062926485121556492) (lf 1745107) (lf 1745107)) (node (lf 1007733) (lf 9127460872) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569869) (lf 13423370384) (lf 882793496485330976) (lf 51131384569869)) (node (lf 16711622837) (lf 783720896249823260) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1112510064977739808) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 7305604284502109274124) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528357404707) (lf 1135014319756378152) (lf 8781650068370359042084) (lf 55528357404707)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 15972884590) (lf 15101304993) (lf 15101304993)) (node (lf 70926889394241) (lf 990868890010124300) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 891797393312530446) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 130854501072956) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 8265105209906579554348) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 1112496872717058108) (lf 15369789637) (lf 15369789637))) (node (node (lf 122891) (lf 3309885) (lf 120952453726222) (lf 122891)) (node (lf 130304007577741) (lf 1144039659006836836) (lf 8707863105269526151228) (lf 130304007577741)) (node (lf 1925259) (lf 693629112828510216) (lf 1925259) (lf 1925259)) (node (lf 68726792429613) (lf 8781280757807751200776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188937) (lf 3457393) (lf 1071941381092147226) (lf 31338296188937)) (node (lf 12685058213) (lf 1135009370343440442) (lf 12685058213) (lf 12685058213)) (node (lf 14430036119) (lf 135802302988302) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 8117450172732132589576) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 1135014318682636312) (lf 103365099356196) (lf 122608365592731)) (node (lf 35738222026781) (lf 1135012667535654940) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520908) (lf 135800692539428) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68726792364093) (lf 7231862344203410636812) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 1071944679626637326) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 1026922978950807610) (lf 14898937936) (lf 11745419399)) (node (lf 1459221260487139394) (lf 900825490670485556) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 135802840416324) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3293515) (lf 8117288053041151606810) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 123154966773788) (lf 8781650085962545086532) (lf 131404458762415)) (node (lf 5302181903) (lf 999897532694511624) (lf 5302181903) (lf 5302181903)) (node (lf 7449927727) (lf 84671522357256) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253513) (lf 3375485) (lf 8707601881097975398432) (lf 1253513)) (node (lf 1515699) (lf 1008923973939626070) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 806234503587856410) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 8781641045777941495816) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293657) (lf 136348770959388) (lf 8781442902787499622436) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 1144037459110920220) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862871) (lf 11811577904) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054572732) (lf 130851279847436) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1613957) (lf 3309861) (lf 13288128526) (lf 1613957)) (node (lf 11342766245) (lf 1135012668542779456) (lf 7305793455477668479024) (lf 11342766245)) (node (lf 127008023044231) (lf 9371954901322555981888) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503794345) (lf 120952453726259) (lf 15503794345) (lf 15503794345))) (node (node (lf 10109185075051814371347) (lf 3473751) (lf 108861986488346) (lf 10109185075051814371347)) (node (lf 106114751783081) (lf 1144001176435408926) (lf 8781713137456840015942) (lf 106114751783081)) (node (lf 14430134419) (lf 1112492471449255948) (lf 14430134419) (lf 14430134419)) (node (lf 8657952877) (lf 6493992579054663139336) (lf 8657952877) (lf 8657952877))) (node (node (lf 981886983952621706) (lf 86871082819614) (lf 8191147090228696973344) (lf 981886983952621706)) (node (lf 3825639465) (lf 864777994168942620) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 1112479278651703328) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 76971182768140) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079192) (lf 1144001176099864606) (lf 8707755005684329529380) (lf 1008911880453079192)) (node (lf 1135012671898681516) (lf 1144024267119116318) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 70925010329681) (lf 14764703795) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 882782498147827724) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3506485) (lf 990895278289027086) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 1008923973604081750) (lf 8781641067768174051376) (lf 33538393350181)) (node (lf 745551) (lf 8412724220483030745172) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 120958292590684) (lf 8255299691) (lf 8255299691))) (node (node (lf 1237015) (lf 3375461) (lf 8707709964190497603610) (lf 1237015)) (node (lf 417827) (lf 1135001673762045996) (lf 8781713149551467921500) (lf 417827)) (node (lf 16443482325) (lf 1071933684510515212) (lf 16443482325) (lf 16443482325)) (node (lf 974947) (lf 130851011411976) (lf 974947) (lf 974947))) (node (node (lf 52229017165851) (lf 123158389719136) (lf 990879885126402080) (lf 52229017165851)) (node (lf 16711622825) (lf 109962705862684) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 1071944679626792992) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8707556834106585333772) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528894308389) (lf 864785695783780396) (lf 1071946879858491428) (lf 55528894308389)) (node (lf 17114325167) (lf 9150395803058917769260) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 891809487940640816) (lf 7181475939) (lf 7181475939)) (node (lf 3162371) (lf 76974404534284) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1071941381091704846) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1008905281906409524) (lf 120959433146436) (lf 8412526040113757855876)) (node (lf 869299194305052832) (lf 8412724198492798189612) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 125909316706469) (lf 1062952873400696883) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3547567) (lf 1062970465587003406) (lf 1155085)) (node (lf 130304812884109) (lf 1144050654123114616) (lf 8781541999571487998020) (lf 130304812884109)) (node (lf 13758931085) (lf 12013600776) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 738665108095483912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428900450345598984) (lf 3424627) (lf 8781641055673546145818) (lf 10330428900450345598984)) (node (lf 9002857885867424759972) (lf 1135012668878323776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 135802974158862) (lf 15101255893) (lf 15101255893)) (node (lf 9224480056518695862450) (lf 882780302345797640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619609754) (lf 95666840125468) (lf 120957285662756) (lf 999903581619609754)) (node (lf 68723570860085) (lf 136352864600092) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 999897534573559844) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792889672121417788) (lf 8191093036038052151308) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 846766893925957646) (lf 4630585349)) (node (lf 1384489) (lf 1135014320964337722) (lf 122060555403356) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9150593965840568942644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007367) (lf 135802974240838) (lf 15504007367) (lf 15504007367))) (node (node (lf 88520417976457) (lf 3244369) (lf 6493992588950267789338) (lf 88520417976457)) (node (lf 130854635823270) (lf 139647641436188) (lf 1071964472044535876) (lf 130854635823270)) (node (lf 14966972615) (lf 98415686041612) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 8117261021547782684680) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416458905) (lf 3506557) (lf 103364830920736) (lf 12416458905)) (node (lf 2023609) (lf 1144037460319125600) (lf 2023609) (lf 2023609)) (node (lf 16711950537) (lf 792718200235491354) (lf 16711950537) (lf 16711950537)) (node (lf 16980549813) (lf 999873892657643528) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756967207516209176) (lf 139647305891868) (lf 8707709969688055742500) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 1144050653250650140) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 12616958003) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 792710505600253964) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 15838576654) (lf 4764803079)) (node (lf 101716705222821) (lf 123158725222496) (lf 8707746005082144538672) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 1026937276695609428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711753897) (lf 129749620490291) (lf 16711753897) (lf 16711753897))) (node (node (lf 10403111059) (lf 3195229) (lf 129752707727386) (lf 10403111059)) (node (lf 97318390276241) (lf 109962438246440) (lf 1062970465587003472) (lf 97318390276241)) (node (lf 64327672045637) (lf 1112496869495832588) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657952817) (lf 8191093033839028895752) (lf 8657952817) (lf 8657952817))) (node (node (lf 33537319477275) (lf 94567664803884) (lf 8117414157129253093408) (lf 33537319477275)) (node (lf 4362543129) (lf 1116979577059786780) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 792721498770374688) (lf 6376087579) (lf 6376087579)) (node (lf 1693419988264583224) (lf 1071933684510212108) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1335331) (lf 864783496760524840) (lf 1062939679261327396) (lf 1335331)) (node (lf 4228341791) (lf 8412490009113151242280) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 14899634270) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658083961) (lf 8781532961585907662860) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1188972293469052932) (lf 3424567) (lf 891820483057057806) (lf 1188972293469052932)) (node (lf 59927477755949) (lf 1144031966183538774) (lf 1062946277673500720) (lf 59927477755949)) (node (lf 1679555) (lf 9298185957018279116896) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 130850474614894) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3408231) (lf 8117450182627737239578) (lf 2080563219)) (node (lf 1466531) (lf 1135002773273673774) (lf 1062971566440939614) (lf 1466531)) (node (lf 2007253) (lf 98415686975500) (lf 2007253) (lf 2007253)) (node (lf 811091) (lf 792708306576998408) (lf 811091) (lf 811091))) (node (node (lf 17044242358287) (lf 126456924602470) (lf 87969520812064) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 1116987273641295900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 135800424497184) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 87970325725196) (lf 17114816731) (lf 17114816731))) (node (node (lf 88255274414894044026257412) (lf 1026915282369413164) (lf 11811815472) (lf 88255274414894044026257412)) (node (lf 35738222010401) (lf 8412553061706957799468) (lf 35738222010401) (lf 35738222010401)) (node (lf 15772459235) (lf 98418102501424) (lf 15772459235) (lf 15772459235)) (node (lf 3449251) (lf 990868892426141708) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3391763) (lf 792721498568917006) (lf 1335431)) (node (lf 6912548903) (lf 1116991672963498036) (lf 13154385988) (lf 6912548903)) (node (lf 565315) (lf 9150611975841031946284) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 891820486345408580) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3260741) (lf 122054381387790) (lf 9887652997285959254020)) (node (lf 1062952877763625100) (lf 92368640737308) (lf 1062957271447371844) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 891787497708085256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1067481769849749676) (lf 891787497707782152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253527) (lf 3408249) (lf 8781713113267584204826) (lf 1253527)) (node (lf 466967) (lf 123158725263456) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 122053777408014) (lf 15101255881) (lf 15101255881)) (node (lf 8121131093) (lf 891787501600555016) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022470681) (lf 105562444922908) (lf 11006902308) (lf 18144022470681)) (node (lf 35738221977629) (lf 1026937269984591900) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 1062939679999754276) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 96766418878476) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 990882084149297166) (lf 9463472261)) (node (lf 31338833158153) (lf 109964250579008) (lf 129757271130206) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 954873085050912832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 999907976914124870) (lf 15503777959) (lf 15503777959))) (node (node (lf 87970662154376) (lf 3391829) (lf 738675006653104154) (lf 87970662154376)) (node (lf 35737416622121) (lf 837756401773658142) (lf 1071965570347958342) (lf 35737416622121)) (node (lf 184724396580942) (lf 720652909616037900) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407143362735) (lf 87970057289736) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 32437673631771) (lf 3408255) (lf 120957017227296) (lf 32437673631771)) (node (lf 1564839) (lf 1135043455203901560) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227720) (lf 891797393312735258) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298276040562678857908) (lf 693631310173945868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863954577) (lf 109961767116830) (lf 8117450188125295378468) (lf 123705863954577)) (node (lf 139100906021037) (lf 7822194193255813709854) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 13154803780) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 8781442889593360089100) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 891809487940616206) (lf 4765048839)) (node (lf 12416524453) (lf 136352865214584) (lf 8191246178216592326704) (lf 12416524453)) (node (lf 110514274869385) (lf 1144031966519083094) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117019166727536808) (lf 130853897093200) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 12147957893) (lf 3342685) (lf 792718202181648410) (lf 12147957893)) (node (lf 864788446912544936) (lf 837764098355052588) (lf 1071978764487606352) (lf 864788446912544936)) (node (lf 12544308438262509879364) (lf 990890333708189708) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7315529777) (lf 96766150443016) (lf 7315529777) (lf 7315529777))) (node (node (lf 51131384569883) (lf 107214867136570) (lf 8117450185926272122912) (lf 51131384569883)) (node (lf 8120639513) (lf 954855485616750620) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 87966299349024) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 84671790792716) (lf 2056315) (lf 2056315))) (node (node (lf 15235063971) (lf 1026927928699289640) (lf 8707854084876131860516) (lf 15235063971)) (node (lf 12953575611) (lf 1008916278968844328) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 15839158380) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889590881) (lf 8191246158425383026700) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261177481) (lf 3359035) (lf 1062957271447273486) (lf 110512261177481)) (node (lf 59926403915789) (lf 1135030260728823904) (lf 8781532987974186729532) (lf 59926403915789)) (node (lf 1695939) (lf 2023475) (lf 1695939) (lf 1695939)) (node (lf 7315742821) (lf 6051162634893771505672) (lf 7315742821) (lf 7315742821))) (node (node (lf 10671546515) (lf 3539303) (lf 891797393983979546) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 109963243552820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 90163376324622) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8781442887394336833544) (lf 2056437) (lf 2056437))) (node (node (lf 52231030431759) (lf 138551552508028) (lf 990879887542419488) (lf 52231030431759)) (node (lf 138001528610971) (lf 109962840096796) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839366271999406669852) (lf 792723697793630244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 720652911562194956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229436579) (lf 1135001673426501676) (lf 130853695766576) (lf 125906229436579)) (node (lf 70922862469153) (lf 963880282963492908) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 1112511165563125808) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8781713105571002810380) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p39744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1984331836b0a5e148c21c84d108a64d9242ec023002621744c489eb0fb6224c52249eb8046004c54288938a76224a4c4c7ed0fb2294a42ec85d0a7614f44c489b793021f644b64989a6be4d8a42ec09501264d4c42e8989017e06f416c84090392103420d89b70fb226a44e189f314c228b24dbc095136e273c5018a61147126264c087d9270625b242ec093018226043ec937312d91006247848d08fa024c20083e513124dbc9a989eb10ba03044bc896d0eba1d6c32885310fc6104c4be83c50eda162c34f87aa90bb27ac9b79353131210041f2809510ba284c206841b146225e40de82d9135e271c4fd8a61827e0e648654a13812629c242ed35307ca123c2468093004e0094011875d0eb6192c32885310a4a17f42688a130fc6298420a80bf26ea1d2c2468485012a21742de8191067a0d1438b87bf056d29861f2848f08fa10345308c9b05961a7c246847d0b161ec44be4c9b8e96123c242802500361b1c11a87cb0f8e296c649c70f069129861f2874b091e12342428a6094270f943a5848f091a1214509896d14c306f416985bd0d8e1f2a08bc35b0492045c52bc8571222209a4f5d36f1312100452e89eb14ad284e04980bf12d927ae3f189eb0eda29824f5d35307ca1d2c3e389eb091e12143638a13012603044b24a5b8046006c286937a94270b4c4b249eb8e960f943e487c70eb61d749a980250026191431a86bd0c7a4ddc9c282f30426324c5098d8b047a27ac4b282d91bed284e179848f08fa024c36d896514b6284c06081ef05b21a7c6ce4c9385e6324c65289eb0dc2259416c8c9aa70b008c00d87170692141c9bdc18902114dde3f180930832105405f937585c20f144be53538036004c9a9536f931210041f280950036004c1b5937726de049409a80850322106420a82d905a64e149ba8a7b0fc64dea9c2c74b091e12143e487cb0e1e2824363537b804a004c4e389fb15260f0c50f820d135e07a40d19124a6ef0f943a5853d0a4e29ec07d87e30f921db4549536f88024d8c4c483e50e9625e429480fb0f921db44b687e312f94d8e04981c3017d03ee2468485012a009c012801b002616f407d81bb032126262008093131214e40e3853b26be29c605f8978941318f41a449898036004c9a984010126282405f8988941307244c4d38312f1224e29680e488031d2c247848d090a009c011936f033a4ddc9b185e526f64e1429b851f0a56292c4c48a7109a20b1c3f283550e8e03d4549876d0f921f1419c83d107de0fac3638635141228c438b821d05da1cdc1968a1f10e60e343fe889308014e169b7937726c64dec52e93838a5a4e06011801301c94dfe3a583ef0f921f2c387937d855a0d229bdc1c526f314ec4bc53778036004c236936b826a021a9b1d36b0eda4d9c3ad936f0e96123c246848508fa4ddc9b182df26d24de43e487c506721b1c31a871709c6162a9bcc48d090a4de41f885bd0a4a4dc29bcd36b0eda1d2c24784850f8e1b1c3259371947a1fb452b5363a6d61db43a583ef0f8e1f2435e82ad26e21d742468485059a4de49b187ed26f616f42928a56a6f7008c009818906920bcc07153638eb6123c246847d004e0094011801313de28f432885310a4a084434f85fd14924d8c268868b1b3a1c5a9bcc48d090a06e429485bca6ef024c0609370a6eb123424280950036004c2368087024a14a40c885bc90bb0fbc3a587c90e1e21729b7d36f26e225e49b9c53712c94dc64b087ed12d94dbe04980bf26db11b49af536ba6d61fb43f18a4ea6d729143f28a7ea6d31db43d5828d0f5d4d9e52587ed14f54d9639985f50e9a123c242802500260b4c16c86c90c860cec19f8717082a1e7c1e1820d0c59217604a802300360fbc3e58197055a04241a448298ffa217415547f98ff220a250dc5b9033527ae4f581ed03d2286a4f5c9f703de27aa9b1ca4903da27ba9b0c2f3062d4d7e00d801326bb04bc043535b81264d668c691fd04fe3e7a9abc28123e14d561ea876506eb0bb41ba535388da021a9a8c8f5127a20829a7c8f5127a21429a6c93d11910ad63b687c685670acc19f82b4a697179c9a4c12b03a94d1e0ee8234a68b157c0a647b5830a060c0a882f507061c1c1a447b18f6a1bfc3d8534385ea1dcc1c3441b85ea0e0220bc41b0662105a27dc4fb0b154d061f287c8a673024c99c533f8a16114a483c907113b246c44e533d867e104a282c7470a094cee24d9339808e029a982c04b26094cde1968861124621da22ac42508a9218e488886281f703f407d85bd091a00ba3fac09b10161fd444e8432a66b0d8420a5333901a4cc648588daa65f107c3038432a65b107c303803d08654cae116822b0d8d4ca609380e2909f239c42753278ac21c5a992c2a726394c8e2b2849083eb00e40fa809b811a026a990c03d263f08f402b8072a63b023c059531b84ce021298cc36b08314c5e28186fb119624cc48a48a39256228a98ac93d10e54c4e1f082b6a6230174059530f84c20212984c3f10eda4c22986c807109b24ac409412182420d22416c92b105907d60fa880b12362132475c8ed11d54c2e2608502a6131d2c2da87c884531d341148348a60f1ca434592fea60b125c21d53038e961af41188642a6031abc11082aaa5ff17b430552fd84ca094c1a442038bda18c20fcc1f9040600ba3a9c7410ea5) (ReplayFast.packedGroup 6 0x9410a848501261d2432b864d136e293c20389650182095415886c7056a326c9ad89f30fb2280a64dc6e10dba1b5c9714a93826a020a527c013004a085420083690126006c20c80c3067e09ac522c12f010526de242864d0e92123c20282cf05b61b1c15a89b693ff0bac39089fe946b142c2de4a29826a073a511c4e30e2d25e60de8978943707c44ffc74106a64dca4edc0230026275e09580e2931b04bc2a349898e1a1eba3fbc4010fee0bcc1b18737062e0814100848f08fa1a7c3d6876d13191fde200848f091a121423e8027004a008c3fb89d706de1cbc32b86531436276c4ff898894371cbc3a4864d0eda1eb44d484d10a0e28363e4899f07df0fbc36349ff81260b5414c841307ca26324edc01308fa02549a1848f004a1a7c10a87ad13fe1db43ec8a6493af10044f7836913b629ec3ec89d7152d276e20089ef06d200940099397141a0f9420982d5042a276a4f7d38b26cd276e04a9343080227bc5068a7b0fb2276c54b4a0d8802123c24293970fd61fa43a5876d148a0da41f287c708260b3c502c6490d8d27be502847d091e1a7c5188a1f151227bc4fd4a058fd227fe23e848f0d3e28b450b8a7913e627be0f883930d1646da464d397119126264c48a450fb62a124c6c09304c2096c06089b68fef1cd4200848f090a11f401380250fee26343b687af0f5a138c4d489dba6ce0da44ebc3e508260b6c4bc49a98e96193432985fd0d3e1c5c19c833b0f8e1b1c16482b0931b008c00980e30a6a232653d87d9152d1fde3fb876d272d1fde39a938b0f5a4e5c2008369091e121423e874b07ca1f1c20982cf05aa1b1c324869e880310043f487f690af1d0438f930b0eae215c46447f793ae26a44c687f70802276c4f7939506d60f9420a838b078a0f0c9bd89f293df10044c6938493af263420089d727252796121832d262a21424ebc7f70386263420087e912d926a64c6938f080121c61f58f5e8ff71fec438430185d60c024c6c7f7080226340e381c50fd625824c6c7f70a7204bc4c6499f8e961db43e2498d812602fc4b2498789b6247c42ec933117d1fde3fb89a90802008c00980e50a5621724aec5c50bd121763eb8a648fef26a401180130fee21742c380e490e7008c00983c301c5217620089a90fee21cc2f285b50fd6257442e93a1130e02544c68a11077a267c51489cb833e4dfa4c6c02300260bec071495d8eda008c00993811526038a439c76d0e964d043e483d107d60fc41f7885d12ba21cc3f5898692bb1fac4eb487381e60d7c43987330f561a5c16f87eb140a27bc9d1899e90e71d043f58a29140a2924176821d0e3a4e1a42ec7eb1379215e49e891c8fef1fdc20087dd0fd6293a3fec91110ad1fde2008a230fee1f744ff47f787ca26a420087f71436072450682d308320ccc15847f787ca3d7c200898d06be1d2c4d4874112ba1f7415e8a3513ca272c17683d5043a0cb443988770ffa1fdc428886104920aac03686a710ba1f2a4aec3e51ebe0d7c3a0897d12ba1c6c1cd876507aa0dd464d887ea71302542da81929ebf025417a8779071126364c6840094e73ddc7d481591ebd288e51183c114e54e1e196887319371ff448e875694e7004c01180e2944710044c68a230fba27924c6c7dd1319288e20083e5193626a4511836114e61052511ca0d043a288c3ee89ca99370b2c1588333082528363ee8a0c94470d7464d8741146a0bb41ea832d10e61ff448e835d0e821f7451187210ead29ce0e48a1b8fba25f24d4c401273626a49c8938f13e64e543b69385078a1ec43d7873727124e1a4e5c0f501e629cc50d89ca935310044d49392912b2254490c923124126a620089a9271d4e8e04a8093057647e4864815d1f3d4e3e3ee87e914fd28d63ee8a34935310049cd89a907160f0c9c793750fd2285a9c7d38f080126a63f489a8a743008c009876d0f5e1cd439b80e8a73f1a7c9cec7330f5d26a664d8a2d13b626a41cc87d70fba2a1453f93750eda367450b539b891a11f49ccc4f10b154e5e3f493958fae2a129c9d38527231fa4200538f8fd2276a64dc09505ea326a9c6c76d0f594e2e3f49384a7130b644b6492590ae244449253878126009400982990d2e084a9c2c7eb14894e0e3088210a6ff04fc854537ba6ea285a9bbd125228609fc7bb537586ba1d04175872103d24dce3ab82ff26df21ac48f536587e206420cbc4f101d5064e0c98341032d4d8e0d89353901237de496884494370fc450d4d9d8e6e1eba6c5c7370eda1eba652c3e508312096491882499370f7c1c04a938e7a0f0c2c387ae943702540828a1a94e3233c47dc91111f529865098112947324cc41149138ffa244c37d4a13904621ae499886a93d71de43e449e98ffa21cc19648559246215247ac93d11e92786089832d262a208242ec0930bca02fa200c40113c221744f589e912a5243e488890e93d71d2429d852913b61fb43f189d713ca0f943b680fb0f9127a642e875b0eba123c23e809326a602fc06089e913b61fb43f189d713ca0f9416982d9081a1db464d87ad0c8a1a7a4f4c023003614840e485e70bca06fc4eb81090fca4dfc4f2936905bd217604989e90fb21f6c4ed89d70a764d4c4a981c9017d1006200885d152e1f643ed87d114f6292c5498979091a121423e8093004e008c00d8013039202fc061846d26a6)) (q (ReplayFast.packedGroup 6 0x2ce02e808f0842200440a88a500e201cc05880b3088a03d41ed821d13c9502e01d827f0c0e1fd2a04c08f1002205403880b1021605ac0e6540380c2500aa03c409055e0b92a02c62f0cb94fee05b93faa807018c1a453fda7fa0392a00c0930176126c05349e5a72601c41ad89e4a7ff12ec2ac85e30b794ff600e8080a69f4d3c12153fb8126126c01f80a6900b224440253f9826a022e13380898112004404553f78e661eb29fac78f0b01097e02b9392842f097c1a4420f842e005c107441188220d841b580e2a7e7156c38b53f188da020a9e5c269069142b68568161279542b67bf815b215921f6196889710f920be496882ea7df4fbc0af816521594fbe8b7815722114fb601480e89bef24843a948d79bee235a9f5c6630cc217d432153e98e5e1eb27e3c04304c2085a7bdc6dd0dbe4b0250dc423092611ac0228a1a9ec742ac7bd8f6302b23f1a855d0ab02aa058c87650aba2ae057485553e784f23e829f2c801101324b440453e387fe1e1c58b53e1884e1242940c279241949ee93d87872501236e46d890b113d4f7e9ef8ff102be3db29efc15b02ce444a9eec77707010e1617a83e907093d6e7ad816102ae05947b54f5ba7ba059c0af8f5aa7bb3e040ad90aea7b711bc3c593d98bb216029ebc2f507094f5638b93c50852124247cc92311f14f4e2648716a73317849cc4915922a1bea9e8c04701a603aa9e7c0fd07da06429e6c01f042121064768840a797055c7b453c9a76222d203bc4d30b2101d603b800100e94f1e4068847036d233649188cc87070bd41c14a658ab22992424c89110914f1633d86790e2d4f0e1fc81b294730a7457048bf947222fa9e0c02b09214efe08580e4a77b1f0c2e044fb892613ea9ddc77307054ee624893b788521c5a446c92d11194ed62e585809023224440853b3824e0392423c90b108d4ec649688d6a75f4cc42c053ad8bc6126c2ac85c10b16163c3df87350f594eae21184970096188c21d53a9812a034c9a253a78066026a9d2c74f0e9617129d1c47908ea4e863a7874b0b754e6e23d8475272f18ec363539584ba021a9c9c03300e520c64858830a7230114043538f85621b329c5c63b0d854e26095938789ea03929c2c4f501a6013c072538185f20bdc017537f8c76117422a4a0d807628329bdc023002a12740565379a6e609541a4537384d204b40435371809e124c50d536f843e080a484c8e712114d9e24b80ac8b87014421e45bf8b8612042df49eb8906122c2de47c98e960fac4f543818e961f2218bc2f507760c5c1c0804d03fa4d6e069802ea6870114234843ca62b1d843a187d10d621eea7afc12b039d326e0388813902624ac3ff4a979ef205748a64a8989e2164253dc3350662066a532c5e30b1d22c6458847294bb226c45a4a538076290e04d84bf1483204444888ba942f179c2c749f386da25161f28412900701543f3c09b101601cc3f0c91b10051f5690087d5033a1f843fb897c8fc3024c06147d58faa067404980c312da1f9c4f98945034e1f8452049f393e61f9c3ea8093033a030c07d852712c903ee246848501f60f942dd49f3833a02540c98a4314811f9e3ea8093033a030c4b689610fce48023eac19d01261f544f98a53033a285c52e80930186252252ec19d0126067c0618944942f285c2468a53148612140ce8a5d08320f94530c5230b89297690083690801294e50b8a40949f058c870437785da04fc1bb4a4b85da0dda50bc19d0faa024c3f089f3818625824c0c335066206423f0c095142d1f560ce809324021f543f09389018626023f0c7e1148124ee49e893a8fc348043f0816b033a024c061937913e529060ce80931481290e04a8a4321c605b48324a43812a05bc0ba90089483030c4a64a3d8aae05ec0a24a3186821062516ca050135287e40a889b925a226a50dc4ed0871285e1f18419066a0642508c82d100d283604c8431140b204444888a09407229c48d881693e725340d2894490ff24f443f47598e821d624f7c3ed056126f61de93429353008c0098873825603923fbc7f70802123c23e8023002626a44de87350a5e161c43987af0f621c3c4f780e292f30f844bc49ef86d227bc18b82010d3d27be399836905e60f0c1028316937b10044d483690fee008c0099381038e03ac179873707860c5c12d8416935326a43fb840113de26f49848a530fae27ca4f7c9a9080227bc4f9ca4b0cae28f24f7c9a90fee10043eb8a5313de14ac51e49ef8eda1d2c247848d08fa009c0118a4113e6290c26880f913de16542f0885706a6284439b87af0f560f1c34f82f313f7183438b49ef93de193c51e49f38a3e28f24dbd36f060126a63fb84010fd626dc4d486530caa29724d4c9a90a5614e49c049ef8eda1d2c2478485141926a6247848d090a11f40138025004626a43268a5c938f298418049a98eda1d2c2fe86590e5e14b429084d113521c5c3d583390bc21f224dbc7db0fd6100454b865714c91fde20087f713de195c9b847f788021fdc32988c9091e12143a583e5056a28144bcc225059e0ac23fbc7f708fa123c1e2869f00260f0c012821507720e2c04a89b713e627ec53d8a31135e287c54481f10d1643148eb813f0bb6271c4bc912e93f71fa45168a1714f20bb43908a1a93e727ec3f489f2936f10043fb847d091e0f1434f80130786) (q (ReplayFast.packedGroup 6 0x2dc05354d38c761972a68c49d052a0124056541b8ce6506a055c49d01760a3c05554cf8c7e115aa66c2710135532ea609310811702f404554c9896605ec05a41fb812a034c07181fb005d1cf6071873d01c9531e1b19360a98b026ca61ca050865530640a8809013552fe33b94bd8cea1c5aa5dc0e301ca1cf49b054b9830e0532a5bc447054618bc36354b58f0215f2a59d3f30e2e19dc24854a18ce61874a5054b189a6179c2c554af846e01ca9c3c04f270d52b615194ab8ce64e5aa3fc4b328fd52a606a84d0a94f00a410854a584e208f4a43d48704bd528e22380ed94064c42073c0ed002a039aa50d33f292d527e138823d293b4e9c9f29392a91f12643138615291d526e2b38716a93317b410f86310e5223dc470860aa92f126434d93e18f461e749f993e10e2d5256144825b29270134108802901c9524624c86190c1a523e9f9858f0b161e74511548d87ce2302a45c67305121a7aa44c2712642521e9f293a6a90b20249d35483902a205c404948191361f84a2fd45f274d4e260279388a8ff05ec058547da61a4c423bec0450ef951ee1288080a6ff0a249bf54798c36119c98254778f021a6aa3ac0510c5210fa3e6c3eb0ef21f324fdc61913f551aea358432a8e7118447648ad8c1623cc456547188ea120c34f487591f621d2a37c04f0c3651b6233843aa87712d4a1d546b8bfe1a7aa34c6730d3d519ea2a86770cea139627284f30e2d51962a98148a6ff010c05e825905c2501c17382ad02424dfa099c54d0afd04860998120a8c7204404c54618a1e0422a2fc03b04be51760f68432a8b7187434f5449808a13d4a245459914a202404c54578e6a1ebaa2ac4950c361a7aa29c049050e02923bec45f00ca020a1c2c77d070903fe07f8103005d514642680b0906320c440c80b0a89f18ec32c54118096126ca08544d803a020aa25c63b08a14c8e25d9322a89311a421c544780ca00baa22c51d08a5510e2858450a883507c219543f81ca1cec104836526c14eb625d93aca87b125c02580a6a8770154992533f83be4cfaa1cc8f111ed50de05e826705c950d6317943389fe112aa18c54d116150be0ee802e828f154c0a3542d809e10faa15c4710b0150860269420a85320b42a994290289250640f8940a853003443b542788d60222a12c04304b20202a07c0d30299502e204940ea7b700cc04c53bd8926013ca08539789724e5a9ddc05501614dfea078080a6f309e49d35373823604a41a4536f8972114a99fc6110c6a17f2985c055263928f606980e48c2f156c2ae86170e2d2836130808693cb1de41f58382927b0a9c988493382f6240c498c005016124b601480e284c718ec22a425184a2098c1a4492b80aa201c426931c924700cc4f2491b80824de23dac0950f6924660468a0c8feb00ec3fa4917883e502a48ac16527b524460209372920b12ec9de4903812228f2480c74526dd23b625b933e84071d1410146338e8a18ca318c7450c6110c620f8430886b107c21a442f883e10ba219c41f08650de617683788a071d1c28147bd8e8e4c2a3aac7410ea91d5e3a087568e871d0c3de47bb8e861eea225c4210895050e0488142829302440a441478122051a221c421088511262108448888f108422341458122051205ac08f01690c16175830485fb0bac17e42ff85d60bfa181c2eb060502be04780ae8163023c05844458842111204cc08d01310276046809c813f023404f48c185ea4eea44bc4b926fd222644b888890cf225c433482b912e20aa37dc9230df5207e491881e9123248c4604833912220ca40dc891103521ee496887a801f24b4007484b925a212a468c8ed11a1231647688c4907323b441c48f3922223ca478c933122922a649988a88fe324cc3f848e7926624c2470c93311e12206499888090b724cc42d4837926620da338c93d0ce1033e49e80ce907724f441d488f91ce223a3f9c91b0fe5229e48d88a690ef24ac43b47ef92561fba457c92b11c11bee48b86fa915b246437d4671920219c2455c9050ce122a6481867088e722b4239487b915611ca43cc8af08e521de4548472865b21ec196487590f20cb240fc8770659207643a832c819f207406747f1903e033a007c7f1001d1fce3f9800e8fdf1fbc0075311895e023c9885367808a10ea9a1c42326854c56049936694b70f7498a42b58e960ad22e1c4230b85048e0918a5aa6831d2c9a05345812a4d120a7c095029d052e04a814a82a302540a84153812a054a22cc42508b1114621284508f8b1d2c3e2438985ea0e221c3c2f5070d1f363a587cc8f8f1d2c3e3414d812a0532268c42709a102ae04980aa815b024c05640a58126029221cc42308711f2e3a587ca8c871d343214457884a115a229c42508a517f621485fc886f108c21b443f884610fa21ec423087910ee211843a83c30bdc0f040a9812602a2053c093014d14563a7851489f3108c27c537188464dc299dc09326754c1621193049217134c2c548e592162392a11c0bd00ca049c0208463010550861a481290616038aa0fc89b100118ae12d821089f3014424984f90c5610faa0ec5e709f5506e25c8490a7e715749f95419884a116c9b854178bc628d625b8a34a82b11d4240858aa827183c30f8716a823108c276843ea7fb049c9fe540f881e500a9fcc0bd08da4fe2a06c04d0421) (ReplayFast.packedGroup 6 0x11e42c9563982aa09e404e561f90122134b0f8098ac6f00ecae754fb807e53eab1ac7b90b5158ce00a80a6ac630174222562f8316074a094c129081e0752b16c43111b615fab15c12700821024206840f2976500c068947aac53127499c56278066015498580b1272601c41ed80f3057608744915625916612fab11c12d2c430c24071547b817a51eab0fc001016158761de80e6ac371a142c0561980ae1112b0bc15d2c2b00ec04c43bf802200742af8151268a02b42c783e9077e2302a7dc49d29f5284e23180870a52114a38ec30314260452352c71d0ea51a7634e847b0d49584e3b685af268158462b2814e845700bc9c0822b06911dbe3b787710921583e027951388b6544a3ddc3dd0f755836008801f0429582e24d858a8feb107c3fa56098e421d5ab03c76714954f5e1ef93d6ac0b1c942bd8794ac071d843dd558b8ce61a829dac76d07014cbe2a693b49f43023c0bd85572b1602c242dc80b101222749978fa108650a0e121828310b6214ab00c55909761242affc03904fe026aafec001013157d62e4854d0b4956ee25f823901ea57d26dcd2072b7636e4770485590aa24d2ad0c1632b4256a2afdc4d1297957de02e80b09b7357dc6dc55f98cca1e0435055f7abe647c4906828f2bad57d62e485d52bdd57ce36d9210abe31344a5f55ef8dc62434af6c8f9119a18c437b8502abc327ac2dd83f10f8d5476024828701593e8602b8801114a01c4039844706b654726dccdb92b3657847d055eb8fc255d2af4d439120155ce02b854d2ae5579e29c858aabcb1ff443655e1aba657849045555aaaa503aaf0c0372bc1238612188e10c15578e02b8037083e200445288b500e2111425f810d0ba206ac04c89191016232c44e87290865578627895e1101202640aa94e12195578645a84bf2bbf176c9084db9a3e2566c9028db91f42023401b841f2412577c404889b0132026c219843104da17fc2b9887b0cca1a1c34f920cabbf22d425f94838baa48426dcc4f100ae00dc7d08dbd1b7244dc2f3812b0b16164c073904b0abe15742ac855b0e6e432c905871702f602c440a94831012463c04d804d04b618440ef826d04215776245869eabb7157c2c548e191c2214aaecc48b0b15575e02380acabab1594a0755d3aba22904ad455d18066573e0b18098ab9b569c25f55cb8abe0542ae4d4510ffd571e2a9857eab8b061ca0754958c3a5252ae1c7490cb552f6352869f0ede52f2ae0c61b277952e62b294b8ab7f096c14482e6ab7b1fcc40555bb88ce480aadcd451116556de2eb95b582da56ce25495ad097d56c640d88baab5f02ec99c55ad916621349dd55ab82da02c2ad4c5d7097d569e40288ba903b003c3f8c7f110395696064800eab3712a4acd55a3914e22daad0ca410131567e9e48584ab3b154c43d559b894641b29cac105005e05442fd822d07d207841a4812d2729566625981750169565e4269578ab2b007404355938aca0662ac8c0b928a5563e44d8430ab1b19cc364558b903622c2ac4c037095e4eec50fca1f086550fe025943eaadb1cecab65581806e5602ac3c3830ef612429f8c12f27e156162339512ab0708dc1705581a642181ca20557f808e125ca884879921221e2abec563092155ee01e8607086955e602e84af016155de2878452aaeb00dc21893bf00e155ce2a8854f006e111403880f52ae54efe26993beaae710c42198445088e135c2f69316aae311b4044556f886a134ca9453998ab24e62a1fc0d327a250fc98a556d84124d82a88c4672a2155ae2339370aad3169c27f8452aacf0a9c05a54df82a2537c0a6556580ca109423188ecaa870194aa15325896a4c92ab1c3530ea9215642a8248aac30044a39555f915e2352aaec58f0b161cd43b78716aab711841315473884a51caaacc4d30861555e3bc83eb0f8d55561f48150a9f702e4054c28f015118960ba85cd29f5184e30986250e2d554e09994f32aa3206c46f554f82d602d2aa6c4af2a9705b49dd554989da116c21c55478096125c27684670871551611685fb03c1550e2328262aa8317842c4553f8a9621daa9ec2fb03e54f2e12a93ca827304e40928348a773156424c85e10b16163c27784e30f3a52fc9dc553ba986027aa9cc4e9297d54de2ac95358bc2162a099c5cd026554ce0698150aa6312440a8877b070554be400880927b554b6408809aaa5710e421d860f09c954a6064800b01d60bec0fb4793925e1e4aa93c1ff005d54960b785570289548e22384490956140aa6ec49529b9548626085ed09b6182ca8fc8f31185547610f934f1201232e260850309b62174465551b892a5122a8cc7310eba4d82a8bc0832a16021aa8ac04f2a271254a88c4f50871543e43e88d30a061ef42a7857eaa1b154c0b688310289542e13380c2aa1304b4a015507803e084aa82c9e910a20922a81d3c526455406098811f069153fe087887d11a5506e212941aa9fb05ac05854fba9e606c4a7cc847103153de0978a3ca6bb01049ae54f580d20d22a79c4b302ea02c2a78c0d329df0104a76c4f1025e0392a75c50709a153a602e84af02da0554a73c0b1261a0262a72c4990f4613f42c854e38ce64c8e04a9322a9c3157ca0780d30b220544a6fc3e9118152a6a548716a9bb18a4a4554db80aa01c2a6cd4c30131098e25c8262a9af172c2be54d5807e)))) (q (q (ReplayFast.packedGroup 6 0xf1c4d5815502ba451c50b923cade726ac04a90d901263ec40aa89db228d5bc60498fb1012a4364908815b135518ae0498025002609b47d896f1233e0854315920104ea0c3c908462b84da004c01296f10c56467ab78c0931f6209b4247847d04fe1a7c92356ef9f6209fc92356ed921e1b8ab75c3e705615ba638d8754adcf087412156e58e4e0c02b71c3612dc31cdc9b053cf812a4f3ab6fc27f23295b7612c8210adb7024c7404a4b8eca292ab6cc3e70d915b5e2549451a8a24f6ab6ac8e7123d5a862a996a114220272b69c5910bfe134c21a47678ece1d0aa97c03300aa54bc03956d185460b7ab67c3e308295b3625794b6ad970f1c2c84a7f903e21841554a6985460b924d9c9b314fe15ec5344a6b8f521a824d9c9b30aee15e453549b3934a15d44d949c18b36167c4e056c992de25b401756c780060512522c04114895ab6b5685a691d3206c47456c5a7621602a76c0412b2a53b2b61c16301395b0601c94ccad7f1e9c38b40cb819603cc0a2568589665a12b5ec049052202b2a21c4b728855aee2858c2aad73019404253c9a7921602b5bc1cb0a720742b5ac489005d5ace02c817101615ac60978088ab93572403856af82d6042c0e753cd80224f32b56c8e9103602c2b55c28b01495aa606b818302995a9e0b293c2ad4b0c3c10656a182ba0512b4fd3330139189e31386150e2d578e25195e2abbb11e4aee569d808a10f2181c35306055a6e17683d710f959161e287b0ac6305d4b3b560982e64eea9e0c0950ad20df49e055cd895e4932ab4c6670cde22b2a7ac673093258049ee8490a99f187424e829528d152de02e884d114652dc98e54638aa605640a2544f82ca17342a693f4a87300dc21853ed807610c29ebc5ed0cd650e4101527d8a9a22bc42685cd29e605d40299568a49b228c426805d2c6202c427f9644a2c70154b1381ed27253f2602b844698a309e404d48db8862236c2be4c4b8c3a1a72624c163188f1604a3188de8dd3109422d88ec89c3109447644d98816095c173431f89c21ba426c411981f21ef2088c119063e044261dc033173930e603494ce986f019ca7a4c33892e10e2618c3f102a530b649988069857156425b85ba979701542548807101621343f0931d016201ccb3680f307b608741ad89e080f71cd439b8bcb00f52fd60ad893297df012c21f4bcb8256039a5cec05509522e0eae6807096c7015c0384987894612fa3abc25b041d1c6602693ed04290e8e121839f924a1d5a1c2c21d2d4101ee03d96830e6e1e8c39a87330f4e15b4073810b2d4a162c2ac855f277a458c1c29159251e43bc2e9816f130e05547e4839f036a211c45c969d240d0e7e8ac924d01723c1cb4d9206870b1cdc39a872f0dfe2d8c5c18b9d070a1fac618968f27ae2fb41cc8c2a870b1bfc38c839f072a0e8c5e58c4718720e143e48c431792313c293969718912f2eb4793d717e92e7661b839f0746312cb478c1897071cdc39786ff0fd22e0c5ce87ed18652e76b4793d717de0e646164b83873e0e541d18b832d1e4f5c5fc4b8398760e143e48bcb18a2068c2cf918096c71cdc397898716c61fa45c14b638e661cbc5b187ed0e5e1bfc38c8b9d171a5a3c9eb8b7707262e1a5cec353060621ac93e4b6396c61fa45d84b6383de07c43f48b7716c65a3c16b8b8d07fa5a7a5c0c4c109b5261e39b87350e5e1c645d58b9d17020d4c5c98527174613044c3527d923e58228b1d27d22c64ab487c944f07fa174c0b78b8b16aa0f8cb4a56a58e6a1cdc073849b2d4704bc05f56a184865794181569f87f64542926d15907fe493203dc7350e6e01ec073569d894a12fab4dc1a120e65a6602a84a92776204cb36544f82c2055c7ea93d121f101ee29c807a987f0554b0a407b8e5e1e9c39987a30e6e5a0c39a807b038a513c08585c70ada17842918c3f07fa481c783928f0cc6129411b84bf2b4e01d2b4bc5a3289703e44654c458972512a61fc719187e105c620c2db0cc530fe6208c45185e30fc2608353130f261cb04569586d61052a27c1c522e607147638539038a042c2e38663046e01d43f088b7097e1b542519187289e45aa03dc07d00f6198ab49c1ed03de0eca9e0d3c102a15a460089506ad1f0b6420b568d809a03a4b45c02904255a262579630ad0f12a425f568582f64eeab41c7a3248d5a0613d809eacff1c7c3aa567d8b0e1cd43d5567b893602b2b39c2812ce559e6144958aacef0154ae48072832f0bcc17c8196aceb09d49ab91fcace709ec8cd56718b3a232ab37c037288259b2433c86711fd59b601b8070acd700ec04d566989524c72b33c4a91937015464d931c926720b442684b312652816502809ea9b300eca6c4101820200bab32c6350d8d4686140827f2341598eb31924d04f646b2b31c27504e246dab01c055015d24fe3b096030f2a239c49f5661895202d2ab1c7212ac5597e43f892e945b00ec5168430acbb122c240965b8e9a1d2c361565980ba015477a5657806a595602a8072aca7056c04e565180ce1152b27c04d01c5593606880e2ac97121c246833d00d64e02b24c84d2621591ea018086a8a30154a288806869b0ec41d7834d060559160b585bcac8724c40a25641807e02dc041563f8a9a129443d563d9016202444e88b5086212fc26985c70b1958ee02e84468b27589c9d3458d8b1a) (q (ReplayFast.packedGroup 6 0x10ca2d861d291608440ee81df090611b400f865d0cc6284c3214d5d864a099c69f8d5d1af1361e2328dc09abb12646db81f70bfe51a46adcde50daa37a20fbc03b04f607dc04d4d3f811638e469bc0652e850c961928dc6995b0f84b4a4c9faa9e503a0a4c0fd0331050e0a1815b1b6d050e65682f105da5854403882d1266050c0a4816b0a96327c6ea808b282e373a64fc2f105da5854403882d0292152c0a1816b1266203c447808f083e56f402a805d195a022c1758e111c72327c71e84990bc6049c0e7858f07ea1e041d64cad85e20bb46568d51142305b4b0a8a11028532b60aa815b1ab5328e0458dce992b157ca584c918f525cda192c2ef0076023c20f82f100ba003c45287f3102e1fbc4598899095e022c19286eb2bee10c4b4396710889323ea66827103ef203c42781f695271fbc48dc05519291be613080888b4f15342d346b58d6a16a2338c807115e16a2190c6ab2639022e0458a930642379425a803b083e023c17882ef025e19c4718805d0fe656f440b816702c64c940588e131abe37d40b5840d017a072a338c12f29ee3504020809705d2019423181fb2a2d022e5498041012e023c338812f011606740b186f92e9e545a045c12f0ce253dc1908de512363574236808b0db237ba48dc06508c64d7409780410106025c174950b017a07ec36c8d3683f70194231935d084a04bc02080d30e7a07ec071891126c25cd448d850f0306042248dc0651222246c114874f08ad2a4e64a8c911b8d23b62e59634915301049f8485fae6a588ca01479382625882239c2752e790c86a7b8dc711da19c419095431a7d0c866e3867111da023c19084730df3107c02980652b7a058c6ae4671895200ec20f808f05e20bbc02e87ef2b7a22644598cad086111ce47680411946025c0979516864323b46e384a919461a9c01d841f011e1bd437586f9024e5d34ae284d30642014c02e8a93017a11cc42f880b101a204444e9331086a22a42e4854d0afa22c42bf867f0dc219c40b387929153098c71e485f8082021c23994cd04c609846c3447384c637ba190c4a90076107c04782f10dea0c8c19086eb0df20bbc3f787f3100e226440b809b086a4c74058816b281e152c23986870ce222a4477885f0c16533415548ed9b8e3244a7b88ed2e36323a648c4a90076107c04782f105de01543f795bd113222ccba448ed9b8e12a401d841f011e0bc417788ed0fde56f444c88b302c63244ba4d439195b15dc25f48ed9b8e12a4651805300ba015464f8c91084a12e4b1b88ed100e49f4656571b9b8e328c01d971b00a6017402a8263193d5c6eae284a9083e023c17882ef0fde22ccb8d8dd4a9ef0574b0b8a1128c9328eba48ca302c6057401d841f011e0bc41778dc72ea24fb426985772d0e22d4007805d2e960104a7b5751811e0bc41778899113a1fbc45b805d2e3a5d2c06984631aba52e471e4ca382ba00ec20f808f05e20bbcba887ef100e1ffc44c88b301364fb421985772d0e350465180d32aea01cc02681ed1b115d4602e805508c2327aba4c41f011e5d24ade961500aa201c4048ca3105a22d4254971d2b5251946568c912b8a323aba4d7492e9f5d3cb1b8809116a5bdc2318e30ae9f107c48c961509a6201c41694652e965d342318d5cae9b01040938a3cae97118c69f546585e20bb4a325749883e023c02e95bd85e20bbc01d95bd2c290fbe1f786c2adbb010cb6e5747913210ca9cac4530082109404a80d30abe4e549a257458bc6162aa3dc0d302a2503c1f48041024e5aa4a3d574388c64d72b52c04d2d495d069b9964e83ef0bbc175803903ed242e48593ecae7f107c48c531580964c529b3c45f26cd5cf617682eb02c25cf2309c55d0c255cf61fc83a8ae77015cb36573989463f22aa0c5592a815cde2af8590ae6b0dec0c2814aae6715940a657318ce61b1a549c04115255cbe0939424a86718bca1985bcae5b190c32e54ed8272021a98dc12f29d911ae022846b26355cae14c9468ae5319fc43b5727896e1242b92c899114221344029626ae474c34b42540980aa5022b90c3db043a03cc491571f81ba00bab8ec4a52e37172425f571989a628b2b8bc50b08c23112b7dc4a52df55c5602a94f2ae2715342c0571191820e0c33b86a0ae1f12449dbc427276d538624d94e0ae1b034caba53ab88ce4eaab85d6cd0ffd560e1519582ae1310842a684ab10ed51b6027946cab8b1594ae257078abe5072b82c4bb2b995c0e30d8436a8eb1254a3a5701808a117c21c554989265522ad6c4a92b5a56a2b7fc89911422134402931d058201cab7ec49b2bb55bee2e884bead5b05d425985cd0a9a5ab2b7cc50b0a815bde25495a8adeb12cc05846cb83765a52362c6cb09061b12b79c49d01595bc6069814aa85f1094034942e9ec714342de4df78f961f241f283ca8d731ae43608490951f1d943ca472b8e560c024e2c72b07262712545cf5b1ec529e62ce8118949315dc5c04a2f84421abc10149c583e20bfa4d5c35d0eb125c66fb893490e34d34497462b8c561fdc54588710fa22a3a438c62b0fee10044388a2f14920da41f296f1083225c4545848d08fa02540de81c91356271453c858f027e15e486956f18c56100452482db12e1292631587f715161f9452449f781ea044a315d6f3012a43640498fb10c5627dc246847d2de2) (ReplayFast.packedGroup 6 0x5ef613f918caf7717fc3fa52778daa49da987c043261d5ee63ae8546af6f09c48cd57b5acba4e92bd9c12f14195ec62f1855912095ebe3ae8660af5b13dc18a80e88d7b1af432d57aba796048404457a991a620ac08957a782565d0a9a8d35102255dde02b9776af4b4f141f75777806e5ddc039574f97025d3c48057a38eba0d22bd0c0f50f795ddeb0c84472e7603d4bbb55698cda55a2bcfc3e108255e76b7080e6af371b8480057998866241e4838690af2f0fec8bb579582d64ea2bc9c10b01cd5e4620f88a32ae621dabc7c67f10f55b8e18796e32f1b00a4b2744ad8cce12b443b578b91a2046298bc4d709aa4c5abc4c8d10a055e1e0388073021608dcb46577989ce5de2bc2c4f12e855e0e36891fea69f240410f810f269d5e0615186c4aeff5dccbbec6db24011dee2838716870f1dec1c3577b894612fca4cc057094600dc45a88b3116e226c45187e1287210cc7e4949900e55de606a86f4aeef1ef45388900aeeb5a6c46957738dbe5d92bb8d47324815dbe2e89240aedb1b8436c92faaed75c5c96257698e525d72bb3c4d32d195d963709246aebb08ec477404980925d72bb1c1f70e2d5d863df877eaebf03ac0148214ae9f231447e52ff913650e2477d2ff040623d4477412d825a5d3a506c04308da2832baec29101495d6e2eb926a823b010408e80d101c95d661ff8c42aeaf11b4331425d84ba09341a45755a78a1b22ba9c46d26b90eae1fd878907555d4646887bcae9f0c2cb2754ed88da53b2ba5c11d01a20422ba4c4d3085d5a86021825d2d415d0e18780e6ae7b055c9e156cb8aa65cf2a94c6df0da23efaa92c82f109654a4a9254e1a7a2126c2af86792d965382b9ec1590afd5c6e07e80d726895ba61ff85d303655b8e14896a4842f093c10b56a186160832b3ac0d32c9d59c62af814eaca71b7c776555daaba1242b25c6df1f5958ee2af9532ac631764a93c3fd0365529e1059526a1570054a53425784ae0c2c1074f5b812e3d6c855562382c2059c8b7562184f64652b03c03b02ba570cafbd333013d570e2a9815d0b01553e23c848b0d4143c6878815b02ce445a878d0f102ba4a328add15b02ce45f2907d20f233954ae2e485d51e6d545e2069210a41f09ec9075511881e0994173550d851a0ea2a85cecb0baa3b12764cec90daa3b2a2dcc5b50b72150a99fc4990f524cfca6654f78b9217548c254eb8e9a1162a66c28d064552ce24c94b28267058c09954b189321a6c2458588828711d40a1549b895a5862a3dca932df501d6085823700e951de2a9854d2215516e2c0846f097d50fe2eb85db247950a62eb9398a82f0bcc17a83cca7e30be417a8150a14f44b40ae90a6a73317442ed92eca72b1994a3b4d038abe285a03bc0771a054d6e069804d061e03aa9abc56929354cfe245858ea34304acb274fa188f2122c3514e3daa7216424dec7730e6e26f49d487ae9c730064016820c860f0c1c1074e1387be2302708c73b26c137de45b971c9beb1d3c08283489bd31d34ae14dd58fde1ffa532c4990f5229926e7c40b05cd371eb8488b29b6f10cc6c3ca5d2e3935e6187820e8e3b0d4438e4d6589663e826aec4672a55356e0ac950c9aa30244a144d45933e37da524c72d149135060ae96a09a7f12ccb1843bf89360efa699c4a32b51284e0328a12995350fc1744ca38512373a647c7dd2dd13206140965298ff0e2cb3a4c3384f246825f7c27926ad2da6020962294d70cecb254a118512516a067c2f1019d1b2e1f186ca923702ecb554855895e58ea3b3c3d90ecd0c0e39083028fe7013ca88479187b2581a37ac56129d51bae24d93988cf3126caeb447389365af21d8c3c32dc50c960258c3285d3125c5f741f78cf24cfa0a1c4830d4101de01d841f011e0bc417781f7064a07dc0a1808f076217fc65184990f521a84245891b00ed07de01d841f011e0bc417781f705d209b404d88070fde01746e095431bca36bc36b8de885d307dc17483b18286328c1d4c7a90d390ba62ff861d1af20ea46d741f7811e0ec423d848b1946050c3d4828d0d3a17fc03b805d00a6120c133831905d231fc6a88dc103ee1194699939508a901de01d841f05e20bbc3f7889900ee10d21d8c143051a0c8c65143a98076323a191c49914d50c6605e840d05cd07de17882ed02aa28420a1cdb70076107c04782f105de07dc13a809b100e1fbc0a1891a83ef07dc6d7414399521fcc6e0806502861194130935c828701b465487f303ee36dc0a1867d01162da418c8d331b8232046a843198076026c407888f109e0c6437a83230dd60bb417782eb02c211cc1d883a91afe0ff40f988550f2132a60fb8db70286022c01d841f011e0bc41778d451bf609d404d880f100e223c3f7847300ba01546b28e391952320617481fa96d309ec6bc4a9394ba10ca3f9c1430076107c04782f105de017425787f3102e02c40b593a91a650c96136832483ef07dc6db8dc7194612645498d790c3a522c6ad4a938076107c04782f105de09ec192c09b1526201a0fbc32504ce2da413682891b0e107c01d808f05e20bbc04d88070fde014c6db8d7903ee17fc0a1865d1b82109431b863f00820784699809526b52da613383251b6e050c17482eb1a7e373c6ae8c811a8238c46c4855f00ca119413d891129ca51ec9b08d5f02c22da26e7c49904ce))) (q (ReplayFast.packedGroup 6 0x600cbf78e5ea21f01d4401910f2fde02f46d3510f84b601d4140826d240e103488782de9c8b0c3c72252e7877a0542887c26d0502481c206825b2e8143c69109717245d3cde44d88b3116e10cc42687e122c53c9e014801701d539de40088152c4d397e48b91949b4f1b6c7784075922e01d46d3903d0db6411a6d3d81d00eb200c01d809b10161f843fa85ff122e02f415c80751b4e1b6c7698d891b1a01549c99809124608dc659d4d310b6472203ac7f50bfe096cbfd80748c7f179c2c64075900600ec04d8809116a201c51687f5122e02f415c841f00ea32cc72f863f1cc212a436884bf2fee15bc9794e5f8076026c40488b50b2e3ca465ac5c72d0d32ce40180bd00ea00ec04d880f10161f844478a2d09a61fd42ff86db1e4e481c02a8e630f1232cc085804d2f0e1b3c51e82fb25b243c488783b30fda581a03ac03b100602f448b809b10161f84403884d0572179c2cb80551cc64e4c03a863f1cc212a4368930b0162379473b97208c7f00ec12d809b0fea17fc15c86a729a6216c91540758076200c05e809b0bce165c731810b00aa096c3fa85ff1bd2202c3f08807109a28b426982b9083e1b6c65986cf0cfe216c72f92bf08c2150403a865d0a1e1424285875d0eb618fc31b83490e2e4b7c2598d650162443c0b5837f2ce132ce01d86db04b6026c3fa85ff05721a9ca69885b2441165e01d809b04b6201c3fa85ff083e3c9c7948cb5196612a436897f71e7a152ca698f1f0b2e5c1479b4f278db63b9a56cd75111f9200e401827f25ce2b649fc980e95b34b9c40193f915b136ae17982f507912b6612d8281298a481cbf7980c94d34e9c4048a6890072b6497388031b4f067401d93f9300e026c48b8edd1b56369c5e5480395b24b9c15c86db100660249fc8f26940b05acb38480380764b9c36d8ad90d4e4fe40958a05240e10340e5816b2e5208dc40197dcae530b941519729274e4c34b0157298db65f72502d3f90db60ae41c58789140a4d2ca10c40f280d28161c5867d0f6228149d3885b122e2c9423091c8940b00ec7698f21140a4cb2a03c12b09e25e74be8537d81a65082722d78d2d492b6612d81e325ce067415c867d007653149fc937d280e1ec456c8e6101365ca43688de51cee2f2a56cc25b03c60ae401d86db240e1e2479393a71cc62c9456c86cf08c2216c7225407a6fa4fe40f192e7033a0ae401d94071cc2026c3688de51cee2f2c79e54078bce096ca6292e700761b6c9038789025601349a584f12f8a28f40e6941501ce0fd4204801d01a2066c17d855928e6026c4078807111e57341d9815b21fd216e01d885aa6fb4fe412d92e7057200ec046841f0d4e4df4a039235013612a44038a530fea28b433f85ff10ee534c2b792c72f823cc2a03c25b298a19f49be87b10d4e4fe497382b900761b6c9038789280e026c773885b2441501e2308b24a6fb096c33e85e7280e5314095804d26965f4427897c501ce07340cb840f147a5054068831503361eb438387bf0cf64df436452e7b0165fe4828980b0db64b9ac05d80b303b4fe4828981b84b60ae4c0cc6db00763aacc0b87f50d4e026c2ff97c129a64232c0bc6d12149534e23094d2b02b0fb40cd58138f6a4ea2c08d5c520e1603e8ca827f1d9a5fbe14086db2a2e5fbaba0c30f2d4a37246e683c9005207741f39740b01b0a04a628ee0b017096c14094c520953c9e3678f26b01300ec9d389171b12363449191d8b00f245c8ed53e585c2103414f52e7a08e181c3fa485b895e216a731d3a727ca536a730cf291cc2398c973980592464e9abfdc2851af1531620697fa83a717fca6240af83a609b417382e3046e0a8c0574923896a0154403880b109a1f84058931d124601c20e8c05500e608dc16f82a3263a12cc91740af80aa4e4c3ff81d1109a02ba9bed40726f9074e01d93a700aa201c405884d0fc201c4039810b046e074ac01c9171d9960069ab8152afff19743178854affb05ac0e856b988ca5ae2b94c03b011a107c254809b0fea28b43688a53100e3cbc2b79728940b059c50257fb850a0b9abfcc27f20655fde04684a92e515fd6187978cafe712d491957f18c421cdc10757ef80aa09b401d8a1f05460b7c11b80730d16510250fc03b09524c2c3458a1eafdb134cac757eb8cc619842fa862c83a7074c17297e982d60a8cb0157e782d6073a722c05510161f84403884d1c6212a436880b12616379472297209c63015440587e1100e21347188e35257e12d4058930b124703cc1ed82a912455f0601d97c0afcb181c348490b9136242a534c055100220549c9930b046e29a2057c16b015d288e2778a22afc7058c9ec56e982aa05bcb7453d98f0e4f62bf0c55f0b1d59d61879674afbf1d6c18a84f70e7d5d9e01d843327da17fcbb357dd922e3b4abedc5e30b195f66aa191c8afaf122c26893c4ae271734b8957d582b605548ac57d38946294abe8c5e72f9f13c42c657cd87be0ee446057cb8256179c2c681cf2f930ec407357c78eba0dc2be2c12b09e20392bc1c2f301d11556337855510ed54f6a9e80e8a4ef5e0c93b9274af871ccc3165499825e5e1203ac54900ea198a2cbc6d10076023420f87f5013628b452986050c0219fc40388771146130c2aa859711e2111422188f700be18c2a40c8b5116e5204a4c57c18946216abdfc3610691) (q (ReplayFast.packedGroup 6 0x397e0ba95789bcf01040429509011132b61708cad05cd36f642a862f1a0f11b432e4a1f8c5e5e0245ec8552d1255e4988822104061dae5388a788b2f1b6cc0b434d807636f43b58a1f069a481c0b0809f101622742198431100e228c42688bd0d4e165c828805d10aa5a24abc931129e6231e11082032f1623f22cbc34d0b2e22f4aa19220917b0d342cb97bb117a48cc6de803b0136201c451884d069a5efc82848bda4420194bd9485986925fcc17287fb87ca1b223b5c34d1cbd166623696b0869b36f42cb97bb143e216401d809b101222d44069331100e228c426880f111e1fd43008605145a078c20f808d2be605847308de7094612fc33f868910ee130c2cc84db117a231c3fd834d05da1dac68389129bcf1b6c0f18de72a86422c254908ca1171fd401d809b101a4cc440488b502c23984403880f111e18043028a2d083e023433f868910ee130c26d88bd118e1fec1a682ed0ed637144894de78076026c40488b52df61b440f18de70952422cab2909c9bcf00ec3688de50fea026c4069331101222d40b08e61100e203c44786010c0a28b420f808d0cfe1a2443b84c309b622f446387fb069a1dac6f389128b3315bcabc96890b32512a946c3e9033136f650f8281240e602c6de88b5102a0a042cb8a1f0d165364946954320964814b4381a32af14a362cb846d251936f6c0585972f76010c133826d300e0a0450f803b1012226cb1b8099086610c40aa85ff09a6095c10890ab023a07746de90cb24120d242af9554a51b602c140859704ce287c34594d902c61b4498d928cb01b10cc21885ff09a6524ac05c281143e01d489b57d98db647babddc9170b2e11b4c06980b2f76165c133803b01361fd440385ff2fb240f445197feb01b245cc05980cb01f40f442a91c8b01b476436791dab0175eec2cb82670076245c04d87f50da2201c2ff88a30db647bcaa1846d0cba18bc8e88855208d52de25784bb296d6016a8c80e8afe70ab4bf9578385f25e0aa1bc16b0295287ea1b859704b2601450f58098e9a1d243305437922e50dc8ca580785e60bdc1065805af76165c12c826d2ff35a9400f97b2afe70abc1a457bb84fe01d4bdd9125206646548cb97c1adee29065209636af77165c13f97bb2f820554a7890b4af831a2ca6c57bfa6221abc42a57bb80ea09fc892576781ea232abaac2f32f7d45d601d97fb061e5a942ff80290866593c450810b100a536a730c5d70f1e516a718c09b101222d4403884d0952398c6d3d3bb1b1b069cb434d6189fe1122659c313061232ca6afc8a3100d32ce495834894d314e42c64a1faf765fea495c7c32ef25d5242dc6db2455216603a87e78db6451a2eec6d12289165e2cb8ee70b2e287c04b8075017e0ae401d905100aa245c2ee8e63274e1fd4085880f101617fc44787e1113a01cc11b87e710b224ac534885b2ff65d9c90382fb02c2369c9604a69900e228c4268e6305721a9c25a8e311f921abc985492ba74e245c03a82b90076357c6b09169300a216a42cc597012e01d405f8a1f20a217743f3803b00aa4e9c40587e100e608dc44e880f111e1fd42ff8e630216245c15c885912560b84142920714d2398264dcdcb300929a60b08da705f65d9a495cd5f1ac260148ba48598c760b8417286c50cb60a141f2836d08291f9e01d8055274e202c3f08073046e1fd42ff8917057236246c69809300a32ca2eec26d14d25b7a2cbca1f012e01d405f803b011a107c2ee89170fce12a442c86d10fea026c5298807102219fc2e388b10a96165c2e38ebd1db6174476b84bb2e2e57347684859922e09b45348ecc8fcf3a642eec2b90076023420f8917193612a402a892b2f821fd473193a7145a1b6c52987e706b6201c408867f043a090c42688b110b202c42b788eb0b32069c2ee57c184da287c04b8075017e29a4a1bc91721e31b6c8cf4d2d895222d445988b7101221343f093db2776067ca6d4c9b943e025c03a80bf057200ec64d86d101365f046968c9b303600ec04d8809116a1b4448b807520364114b7d97172081326e13697f914d3096c1704a1f943e29a477382a320a2326c9d38807109a4c449104c9ba0a20a8c01d8281240e5b7c72f922129d212bc8688c9b021659d272fc0752279369e3c483fd076529a65348da69a5b1b6c8464a69854624ac8874a1f943e3b9c50f84610882025c03a80bf057200ec82889171cbe096c69687f515c617fc165828529a629a458892071cc212d41fe91749a5b0a8c01d868b08662264426930b096643c4bf94a1f943e369a695c6db1db9287e23082a3012e01d405f82b91256287c57182c93031287e151892b286e096c36d86d11a5a34ac1b890a4925700ec2548a1f1256026aa1bc2a3143e5fe29f2d3e5286d600e0b3815b22110e8e1ae83a2afef09fc8ce57998c0e5e62bf7c6d123295fa6368919cafbb12cc43b43718c76556c25c8c4529a6198428486210eba4f14bee41378eba04dc33197eb0e760dc2beec3ef186d5e769fc8da6af1b12cc96f5787a7f23bbaba8c62d0cbd5d060328456ae5f062c2de57298bfe42aab90d3f91d99248e49180988a2730dc2898458ae0b02f4b975425a8165092b03c05529b64e4c085823703965fa416e55c980aa5722401c74b0d8915f62a6857c80eb200c03a910f8db6416a401d05100eb01d440180bd221e) (ReplayFast.packedGroup 6 0x1b549074359895209b41a6803b057246dc70d8f071c2e01541ac84332cde2264450884d100a4c2c0589655054608741ed80f3046e08fc40f82df10c2545c351c6d505550d66254803b083e02340f381ed2a5e59546ea80f70fc243bc45b95c52e3a4a3a171c03b083e10c448c889d02ba22dc805971d302102be057830f03c609b41a6803b04b6083c2ff861d08662264450884d100a0b8c1ac86a31ada3b1c8b98d6b0952589a351c25b29890d6612d834d298a40b2171c30f04b601341068029012e468405f42658b8e5f9a0e8c7a909321a8a057c0af03a209941ac82e3007610cc44e88b71142201444c884d04da44f401d84a92d0e171c99f950b0eab5954ac1930a85c70744136840d05c60a8c01d84331142201444c884d2c0e227445b8ee709525a1c05a85c72ff90d6601d84331142201444c884d04da0d341ac8ec722e60f2e02a96550952560c98e4359807610cc450880511322134136834d081a581c5538f2484cb00ec219889d116e4e2ca6c901d04da0d643aa905083a300ec21988a1100a2264426826d012e02fca6c840d106a327c13283cb245a05748688ee72b8a07421e5c89d116e2284402826d00765a1c1e582a305be08dcb2a8ee91b37175477843cb913a22dcb4385c70952226442680b502d63d7a132c40d299a1ea499f82650cee0f2c0df834327520e2264fc26d069a48c4553c40d113a22dc4508805113221341a6803b2d0e171c77694db2d5e422a44ad1d70952366a41ad4d9007610cc44e88b704da4e2c8288097017e0d643aad05302ba5c7480395c520a9100e84c86d521350d666848265881a36ac1d494cd0f52126430c848b1c7902be13685ff106a5eec05782650d3a0ea43c08bdb03da1824a97803b0132202445a83591d963b14c0b8ec286b30ae42068aa9153e2a9c32b8ab306b21fac3aa889508052f6e01d8099101222d45ed912b2266605c8964bdb881a602a132c34d00766084254809910122f6c6cd40af906a5eec2ff826d1bee1a74aee83a928e202bc0f881e703da5e549f880d3281e05441bd83b9077a0b9c1718aff04a6099415b864f0ce6596cbf986c3031a4ed2057c0af225644cc8538ebd225a12a42ea940f00aa144eb43816b2b7102be20695111b560b9c1718237054602bc76e8ed31daa1754254968702ba22cc756884d193d02be151803b00aa02bc03985c70ffe1f8442688b726164c44b4384b50966363c8e491d923aa18ec15785132fe537de1a69143303a07b40f3834d007602346fb92311dda15b425480f6af7717fc136834d2f764e2c1d4977aaf7717fc9c5901d04da0ea4aee840d1b560b9c8298d0902ba401c06996a92e6a4bf241ac5ff04da0d3404b80bf106a51c4c0c981f2f75366e6cf8d9b1cee3b62c10d1d71e4a07b4a97581f84da17fca3884a1069a00ec046981d03ce07b46fb8eed0ada03de20f805501ee01cc400889b001e1314218581d869a466ac0cc26d0bfe51c49c5c34d20ad20d604b80bf081a17fc136834d007620d404c8809116a4e2cbbd97bb0d3a1e04c0581ed2a5e3b9c77498171de1602e01d8099101222d4c058edd1da63b54c0bc5d52d0d602e01d8099101222d4406933110161f84403884d2a5e536c8458237021605ac16f81cf0546171c985968708de16048e957bb807602645ed8d9f1b363b645e591d6aef700ec04c8809116a203499885ff04da415c34e878120a64144a84d05b0baa516a9c5c5ff04da0d341d4905723362f6e0f6952f1dd920d604b80bf081a17fc136834d0076542441a8bdb1bee1a74aee977b03ce07b4bca95c501a6503c0a8816b03720ef407384d308622264450889d109a201445b908b1dce4e2c7745795b03200ec20f808d00aa01cc40087e11136003c45b8431098a5e540ae85772d0e4342bcad22d095203dabbdc03b069a37dc2ff826d0d3a577420697bb2b8a034ca07815102d606e41de80e709a610c444c88a1113a213440288b721163b4c76a938baa565a1a845c0552c0601cc151823705bd37de8cd81ed247248c4776815d00aa435c03995c50fc237dc91f4bdb84da025c05f840d1b5617fc1a690570d3a577484581f103da3424828905320b617540ae900701a6503cb54973502a206fc97e8bdaa117025c05f90451d2e40f481f9047211619cc2ea95c501a65decb9a903b276a4e2aa25d7790e2d20d604b80bf0bfe09b41a6803b083e02341d49057106a079c0f692311dda12a4a25483584da10346d5834d0076367c6cd8ed923ae47ac2548e77113610c426991ed106a0b7c11b96771b4305acbe548358952368420682a3055a0abc9859373109a039c4598309097e5fcc2e385cf039e06248f240f780aa01cc400800f2cee375407b8169019e20d2bc0c7ff04bd54261368097017e17fc1a6803b2a125e0425a97950d3a5774c0581e703da605ca07816b2cee3b9cc0dc6d51de1605e01d841f011a605cc0cceaf02ba3ba2c0bc4b51baa436436a90d0b01712d401d97bb01a6503c0a8816b03720ef407384d30862226442680b100aa3b32bddd19702ba42d2bcad2312f171b549235781a0a258d636a905aaa1317fc136834d0076107c04683a920ae12d48cd81e703da3bb4a25cdd52cee5e5486b4d939daa364c73b508ba00a057481f4e61896a155c0bd96349bab0154b3b8073027a37525edc3bd17b5))))) (q (q (q (ReplayFast.packedGroup 6 0x201c45194d9083e2464394808d00aa54bca6d87ef06b6131407881131042209c9a680cf11e624cc30587bd0dde5a244918bcb2442534c91947b584b6187412b838b012e056c0b387b503cf02fcadf81e705c11ed6026861d0422077485595dd06b2434c3da940e86b301341ac4d0f815e09ec13680f70a2601dc01d8d0f01322024b108ecd1afa12a473b4d0f84f60e2c136815b02ce42d48cb963b275212641f497108a27025c687819d02c202fc819804d04b6187462598072b7e0b84a388de904221e041f0802503ba414474c82b727b65284406880920a64cc445a85129a1f40cc026825b0c3a312cc0394712bba37a410890ab04ae1e0401281dd20a2407474c8d0f27b620344049331116a348ca8490529ad7175482d4d23a94258d482c4d0f8716056c0b390073026414a07bc0af04f609b41a6803b083e03dc1338d2302c24e2c48c94d901321ca42ff8807101248c442688a3116a12a4be096b32df6232cb448d0f23ca55948e74d23869a09b469182672462450c25480809a47099c020902d1a46349c6b540f7815e36ec0b080f69b774e2c1a6803b29b20264403880b109a1f849188eed1bba3784254916281ef02bc1a690571dda09ec136834d007659cc91891431bba377c6f18de104b612a4b9280f6993f4ea48864a5d8966572244ac0d301c50ea60ae90a885c75774afd40af815e0b8c1d488948c3305b4a3143a9869a099c1d492070c325f04136803b14ba375404c880b1012227445a8c9f2df643b494494e91b753756be0819d00763d6c64f8899113a213445b96fb2d0e4a240d195791b7755949414c9f81a610cc2ff95dd29be1a7252ec26d0076107c24c8a5d2196055448c94d90132134c2ff88092bba22d465a858a94bb09b49d4963b07d229742ff8433113a22dc64f4a5d91821a7230cd7c1251600eca7890ef29d2375494243a99b76099c020841f14ba0ea430c891909a63af609780e5003a5d4a30cc16324590ea613683a90f521264a66860d0c32505caa78143091e12242c884e91b9a52ca52ec26d007612a452e8ebd29b202642ff8807101251c4aee88b52dee5a1c9cc85c70bb64934ab292c69d7b00ec1368a5d0952099c020815502c6434c75e8899113a213445b96870346364c0584ebd81a610cc21885ff09a6577434e8151077a03aa70bc5db25e136ee1a69231069a00ec6dd8e170132202445a8e3dadee48e270bc34d02c648e26fbc12f2ce936ee133834d007636eca7492271bab119498d4dbb869a53c486b4dab88da4c6a44ac2e3112a02ba6c1d7bf117922561368267112a481c25491370103010401d80bd024e0b8404082a300a64c7440a889b0862134c9fe489584ce09b444a831922792256133826d0076225418c8d8329b202642ff8809075222d4b438dbb227d360e133826d112a0c64254803b14ba44fc0ae8d831b5622d4b438dbb8baa451a6d5c26704da0c6444d84330bfe577434e8dab05460b7c85483b92a6536ae98e8d9380a65d4a52ec3a9267e17fc2e3843314ba5a1a6c1c815109a226c45984310aee5a1a44ac26d04ce0c641a6914285c72254171904a9adb1874687d3cd2f65342e30e97fa912b02bc020826d04ce22548108d0f1a1635ae05e81270102502c173489584da099c18c901c83cf0f8420a40af815e079c903803b2096225404c8809116a327eaef9686912b3b8426cc4a9007634b441a84be83cf09b41a6803b03ce096cbfd85ff0c3a10cc44e88b709b245d47928f3b0bb65a1a26cc03b04b65fec2ff84331142204430e804d061e0834012801f005238e404b819d017e0d347538d272ba24f6c84b815509b20b9c17080e3202a1014b8d822a83cf025c0ce80bf069a0b8c0f392311dce09b401d841f112a536404c89192a5e17fc40584d3046e1a743f082e729b60f0cbc9489582c648b41368aa683cf09b401d889503ce327ca6c80990bfe20241d488b52dee5a1c684c5db1e61327e13681631dd22a9e3d484992a9e2a220f3c26d00ee12a401d8d2d2ba6079cb438433106a17fc04c952f075220240f68d92912b0d3477684a904da0d3401d8d2d2d0e079c2198835013254bc40481ed112920d60d181ab2b9120a60d385808a27175ca2d42e384da0d3482b82e329b25dec2ff83a885c709b40aa816320a63414684900707521ea424c94cd0c3254e4b9b40f7886617fc026980d0422077441440af815e481c136834d0076025c07b825b05c6408405f91591d8212a417081e7054610c4b3384d302165252171c25b240e00ec1718513106a0134136861d2156481cbe28f050256603444e88b729065a1a41ac25b009a09b490385130c3a08440ee8de9300e00ec414826d00ee078c903803b106a6032414d3731052102417348358952226c6dd8e769053042c0e196d12ccd144e1a6920c85c7096c1a690730a2641bc17184d302565252289c04d04da0d6630e90ab2f8903de05780f7226d079e44c88a1109a20143aa40f7815e481c82583591dc209b4254803b0572015407b84332cde2264450884d100a4c2c0589655054608741ed80f3046e0d6c16f95170daa044c414882081ef09b42ff95dd00ee12a401d808d106a144c0f381ed2a5e59dc07b815d02d6503c865451380aa12a401d8d83236a39dc404889b0132585c21890b90aee144ca0748358bfe09b424c94692422) (q (ReplayFast.packedGroup 6 0x15c0ce85952b8a40442a9815d0196044c41088f5269a548c3de821f2936080a5b6cd15033a28b401d809b1016227421987290fc2201c4518b4303ce2db474f84a314a617547554b6d8076026c40488b52e3a04ac405889d08661f8440388a3145a01dc0468b6d1a1a422468f8b449a1b00ec04d8809116a5c74405889d0866203499887e1100e28b403b808d2b8a345c6868d6120320234516803b0136201c40587e1113a10cc40488b52e3a228c408841f0aa6413c25197392eee1aa44584d618baa1e2ca2d4d0d914620b48368d0d2b36402cb9d97392ae65864bc89777019617b4337931696db00ec04d880b113a10cc2ff8a2d09a60a3420695dd0d3a039c1de95330076026c405889d086617fc34e8781101222d440693311a2e2db4a2d87ed20b5345e516815d0aee5f4c80741e79d46421c251825f2e7658641ad8b8101ea079a68ac12b0076026c405889d086617fc4069331145a134c5a18461193e3454848908f1a2e481c0b390931a471e2c9974d17851a577434e8b6f01ce05741de9533202134565a18a2d09a604ac2308c9f0076026c40488b51a1e5c7482a4d0fa12a129425f85cf2135327e2f296f8968b128cb9c97770d525e425a1c56d0076026c40488b516862d1464f8d0f1a2a4144b7d95e31d49278624c963b27520fa44f04d15a10a5bec8444d0fa04e409481584a3097e173c8184c9f8ada00ec04d880b113a10cc3f08807114628b42ca8c8d209e327c7508eab0946176c5294c9f8076026c40495e320a132368138e95204a40c425186d52eed2d1604b8b43017e00ec04d880b113a10cc2ff950d101222d45a28461203a32340b08aa8991b481c81096fb20e12d16212803b0136202c44e84330bfe28b426984990ab212dc23085e112ca2b8ca58869309212d0e01d809b1016227421985ff2a1a1f8440388a3145a134c5a18b45193e32346458ea11d56128c2f389a914a650542e793b91d49327ea86803b00ae097c03882370216525407395190cb618bc2f38d610a852d1624c8d151a2e04ac2f389a9292a50542c597cb280e4ee42af8a7a9687543409585e708c2525407395190a912786a868383118219dc34d49239a2a345c38b4919afe61b1a3f8c48b0b21144e253909c80b3020402c851327151ed609394252c5517c62ff94048a27099c1a6803b0136201c40588090a26228c44e88b5086617fc2f88e3d08da5d4c03297ff257917c61a682e50be21bbc9fc91728ddf00ec04d880b113a10cc40488b5100e228c4268a2d1b065a1a2f8d3f922d5144e1338daa85cb099c69b429f909a228c6c1421b808202f49fe405980b202049c5821b069a3bb210dc34d0572013401d8e63021628b4269841f011a4e9c403805503c6202c3f09655113a10cc1ad8729026e1fbc06480e4826f086c2f888e0822f4e9c01d8e31179503deaa596090fe1022e07983db13c101669c58081069a00ec04b8059017e022c7928ec7013612a452997c1100e202c51685d1109a228c44e8f332d6610cc39488cb2d123c74230850b1639022e1a6803b012e398c9d3810b100e202c516884d0fc222742699655086608dc2ff80f705460b9417080e707820a7a02cc34d01163c942548a5300b23cb4057c5d51e75016615c834d026e28b4269803b0136201c426880f109e3b640ce812b2f96039c0b582fb015e55e4003805b00b23c740f9811708c22d0a09bca2d09a600ec04d8807109a203c42784a914a63b640ce842b0aee3cb4b1e812b2f96039c0b582fb015e0ec4abc800700b6016478e81f3022e118411b8137168a0f1ca03408b833a0d3401d841f011a398c9d38055100e202c516884d105a1f8444e9655086608dc1ad85ff011656f428980f7043a1bbc8eb8e5b25ae079426a87ef01e2044c41089e9019e0f541ed81468ddf202445a819d2d0e2f2c73485d51ce9144e405889d08661ca41ad84d3100e042c0ce841f0ada039c05791d703ca1fbc1acc4c501e2136c0f3c8bf022502be40488b5100e21340f3408b80764e9c7318a2d09a6202445a8807109a042c02a819d069a039c057808b081a48c4132c4a92d0e0994058408b8076202c44e84330bfe1f84b2a8237100e228ca8c865b0cc618bc42a835902ce022c70d8bcb240d0d6623092c481ef4c2c98884a9096a4af4a6992e2815f134c08580e70076202c44e84330fc2595440488b5100e213402a834d083e03dc05781e789525a1cb1e80b10b8e0ec4bf340af909a025c04691d703ca1fbc05780b109664b7414f83c72fb503de40584d30fc2201c42680f7081a508207bc03b1b42422a057c16b027a327a040c0f7015e09b40f382671ada099c13d826d0076107c819808102c22464a6c80990e5217fc403880d10121a7442688a3266222d43c0851306b21264a34919f233a1b54b104513adee5c4c8ea956508da5014c074359a3a612a4b7d96b311964774b44956523950206136827b224a099c02080bd01025ae425784a92391095ebb8922883cf343c12d826d01ee187412b80af0716025c1ac819d03cd0d6613680af01ee343c3da825b0c3a51c413d8513069a00ec04b82b90132201c405884d0fc20d6405f913d07963afa1acc03b0132202445a8807009a09b430e821103ae57749e680770dde3b9c25496870b8e0d64774971d1dd64934a398ee48ddf00ec04c880b0fc2) (ReplayFast.packedGroup 6 0x5d22973c62325c7013c27a846708794a3e36a921ea50b0134142825b061e4a12945c49528dd4a26314849528d94a1607580292d494936019830f009a015c12f8071046e042c496c92d2d49483e02396aa9a17096c68551d9806e026c40495e2a36f1b5491e51b5aa8e3c4a8d0c4d32df945d61479470a2d71b548c451638daa4bc28acc5c10a2e1712877c4830bc2141caf050d38daa3fda85cc6d5228d16163c08584a163188c9de50a78daa3e72848c6d1211f1b54800508b80ae22d445988b71136228c3f084332e7201cc2ff862f046e196a71ec4991c7941ce36a8edca0e3519c813504b88ce1972309c55b0c2540b61b98152a04f12542339702a04b1b547ec40a9893a02a2810c55302b24f626b0c7891ac1403e1ae8242a00f1e3c2c24941a97e07421fbc3f712813d7e211804527013d6e0ad8f3780725a024fcd19104fe3e8a4f6c9ed03de27e278ed20304f646426e7c28d1b9d32f665e8cbb0691331e6638cc506913c1e02198069e0b175c2e48f829d971b547d84ec184ce55c24c4c0fd29751a4e3ce87a30d265c3a381c70313113af63a785429d4305540b190d29d2b00ec44d8d0e9cef1264a9b4e759c225b8434e4e69893215643d485e10b1d29065208d329c7b1ea4bf047a18f425afa70dc7490e9a1bf438497509bab176496a4c938e0e324a1e4c30f0791372e27480d501c9345e187804d1a2d36ee3d497d09b4336840ad816722293686877815d251535f6bea90ef02c242c26b0c3fd075d3556ac981509a3f083c85592e69a33156451a493182da24c4a314d17886610c42ff84d32ebd345685595749a1f10cc2ff869c993f176c4c34c9b845608bc1a44c8db0363bba0f3c33303cd2f6e37a8716850707b41414b6d80763cdc45a4b4389322456aa7858e9053128c25f84a30076023445a88b3116e202444d87e128be520421984312f221ca426a9568870b176c79d413783ca04da195c15d126502062a8887680b30164040891484cb0a34a8c41e786620ada02cc05903ce020404b838504ca02fc1958ee7065601dc01d82b91cc64e9c02a8807101628b442688a30fc22274b2a84330e522db4144828d240e588c5ed8b43191a20a43c29221095e5a247e4808b01ea17b4a79931690534e9c4069331101622743f088071146213491084af2ae655e4414808a991b01548b792b929e60434465968897b700ec9d3880b113a10cc2ff87e12caa08dc23094d30cc6546457f81ef193647625b6c03b274e202c44e84330bfe1f84b2a8237101a4cc4403884d1cc61d5434e8ae305c211bc257878108c20a8c8b492b92c06058c414432b80ee0d3401d82b90136202445a832b1dd25bdc75f432b807638c4195426580b2079c04082651dce067403b803b1cc64e9c403880b145a213445187e1113a134cb2a84330bfe2db45a1808b095e48825b6c237021606744f094d31b96022c25a978c81170d6c02a930b016208740454b438e8a215471a490f8e5e1eba132c19d070a01640f3807701020d3401d82b9013612a4377880d1012294c5169331116a134c195826502561bc44f0890f1e0527862308c9e921f3c7c78c81671ac11bc6a958f2b0b9e3cc2132c03b0136202c44e84330bfe28b426984a914a6171c40488b5100e2134407884f033a0a34206869d0f0204ac0738265039e0bec003816b016a0a8c16f823703e6525476a857717b50cae516803b0136202c44e84330e521f84403884d0952294c20f808d1cc6595408b930b06b60cac3788113104e208c487885d09b617542b786e30d5621da1c2c1e700b2020401d809716da02fc0e98b430076278464692071a1e203c403880b111e213445187e1113a10cc2188ee709a600ec02a9655070a52c489e94f30bc248ba1c2c03b1cc60d6c02a8729240e025c856856d05721e0489e810d29e6232cb448d171a2a069c0d796032d260e141d94d178bc22aa423092ba9a2b2ba458f9235051211841fe96932391323603b84a914a6323475f85db1de1323601d81171c6235525b6c0810076074c0408059168600ec4f08c8d240e343c405889d0862134c5b64d0f80764e9c04f815b1d692db624c8913025652545b64d0d893253942c8879d2951323602c89e10102079c5a18499095228b452984d30b8e244c2c5848b14222db6a038a7b2f952d0e24c828d0f52553cb8c859083cf020448a81e68633099c1468318922b28b4269826700823af2489c5592e89155601d81672bee348a0f3c08100b22d0c2aa891320a228b401d809b10162274219872910121f8440388a303ce00ec04d8809116a5c74405889d086617fc406933116da56a469985d702c6516c3c0869d051a423448a906c96db00ec04d880b113a10cc3f088071146323451641e79d46421caf181e69227414404b80bf145a00ec04d880b113a10cc3948809116a1f845a189131a1a2db474a97172b52129c7544d0dae3a40ac23085d70bd22c7a5b6c03b0136202c3f08a2d09a61184285947315c60074008805305120a34038810b300a1512489cea320521184b7d8d0f09c2142c0298b1d2ece01c22aac081145a00ec04d880b113a10cc39487e1100e228c4168059168601dc20f808d033a34545b68ea11a324214847805704be1354038835b1a1a424425597092c323f242f780f5043e044c41088f5122615541014d0d86b6))) (q (ReplayFast.packedGroup 6 0x118c522545d8b3a482aa2dc6c90d860a8c31794a2a89b17fc11b94d2a88b12cc047884d10ee0024a7944ad884212b26a8c15d096a05b46a888072b9e00040018d5aa86f2fbc90650e9ab8a43a2a15c45f00ca09843119391284b4d9cb4e847528891be609a846d0df1365e45a8d971165508601a823d00e5476668291d8a7e308f4b2b53d98cf63572994c0370fc22274a2e96549b1b01540588d8d29b5492e44b80112a252e0e2518b82a3630a5434f508b87de0ac2825c63b28363f1e36183ef27b93d7e1ff921085a3120c34d426384c618ec9cb806705a25ebcbf94105896a559a06bc06701ae114c08293449e0f0054a264e6f84f25eda733caef0d122baa71dca032d1138c686d925502f64172713c015003a0212619cc332cc5388e138827923bd387613f82792345386609981632aa6237c00088112b9d0df62b4837c9c2b4d2c67283b12fa137ae26994b49bbf23a42d24dd78ab213b4a9a4dd189761b1a6e1c565012a1094b934dbf852e59ea6cbc82f109a24c26bdc0931af619e26c8c06508aa192404248ad902a2294bdf47638dd20044aa44685901234422f7c5ef0d0a1d8c4564d8582ba4f6a6bdc6930b1d24260b695788d230274407880d12124cc4a158690848f0bfcaf282469aa71d142f695e89a93352413a827123613526925827b2345351e0a186c89a7b0d0c19c94bc9a6b09ec8f84d2f809a0c3c10a4d298cea17f21b7c36f186d347620b85db2eb1346e21184932c0116c60219507010d16b62d885ad092134460ae80988e0b00cc382826d1c61341625195d295ab0154b7a42c395aa0b0c5694cfd8ce64872674c94f0db637aa672c12b198905164178144993b010417982f92651253e64e894f1b7d337e17982f913ad3366254930a998b13c4073494f9bbe253c02c8cc501560bd2669c28904b61874107494f929e36c265dc4611975331e17982f9008e038a65dc63b0cc132de33984992c0132be09a846d0a812c1e5848b01072e2cd257fcb0715fe0e345884ca18c5e321264ec04f2b0a377a64bc28d28a9322e11b8c858c36412a582c03b2c7a026a57ec03721152afe24a861b0d3526fe149861d1f8d0bd617a894f8dc237aa4a6c46d12cd248e1fc89f086eb2bf45828397162d0bd66d88d5306ea0bd4682475589ea0c922bfd30d2c290bd625482f50afe05b40aa894f0eaa09b4b6b8339067a04ec0c8809700b25bdc4a6844129d200c401c89231e0e361450d8d9092470cec19e80bf00d6248a4a6c94d017e328464e845b1585253e45a961f11652536b7d96f7129a3874ab28e268eab0ce419e857f0276064417a815502da12a404e8807101221344168933116a02c4abc8931000a05142a58755097e01642e3894d1c3a28d4713494d937e286c71d492392a225349c047558afe05b417a8155100e12a442680b100a655e449996d7195e3282387c0331c611c1604b84a900da00cc05f8d2d0eaa12fc41a93da8aff1c5469a42f585ea1c546a386db1a910bde24b944885eb12a449182f519d2337c0ac8553190a23549ec8cf685eb0ce419e813b0322325c049816d09521c3c38282f705ea0bcc17c857f017200fc4a8894f157e2af401780530162205465596ab0f66322c70a4caba76212a404785d702b2154c43d86810b0115fe0b684a9008e32dc65585d702b2154c642884311aa06c42bf810b09a65e0a65bccb10db639ba658c4a902da4eec40a93b100aa023c2eb81590aa6356c2c0800d0d0221ea64bc16d1cce325c05c95b71961325e023870f0e0a0bd41798abf157a5aac70c87b319170e5c56649239246011c0cb43759aa636c419d8339065e0cf469e8375198e322c68249bf80ca3d7c22f89be991705540b68c8b192e09b404e8807109a24ccabc8dd72aca370a64bc1551e0e35ec01c94e90132370c40389332aca375a645c15502da5b5c64b4c85909a20b449843759a7a36c41ba8d5292470ce4197833d0676331a38ac339067a0bd417c814b2b264fc2389c2891e0d0dd617a83752c7634d226cd597100d0dd626c87131a0a1c541ba8cab2a36388a1bac4a92dee058c45a88b31012213404c809d000200c401c826d29e602c40b5837512460bdc17986290429248e17a8d2f2c22365a38ac4a905ea321465d8cdf19a60254b7b8f5f1166014c42687148e270bd438984a900b2321465d8cdf012a5bdca1088b319b2213402e8715a9e602c4672816b2c211c4e389870f0e0a1c546458cfd1a3632dc02080951482509449144d980da02fc688803709b209b4a1b8d1d1c62337a688cd111a3a516c7114d1d89520bd4ad695d31ba134466888cfd1a3632dc21184952ba6129c2528d2929c6347226cc4d9286f016465b44d9806e50dc66f84d90eaa0262a1bc2f52f8256b46e8ccbb02d605d4b088ce49a7b36c46a982f505f20a3ca7d8c971a0a34f469a94051ba250dcad64d3dab6e19e46e8437585ea0be40b5816d02ea34f41ba8e26a8cf19cca2a545f88c201aa3aac0330952201c405884d0fc21d52783c2591e0d516e02782f305f213d40754cafa8e632baa23c5e90a81509617b82f9084a511aa10c42505ee0be4020944686eb15940a9431b86360dd2a0bc2972de550162af93f0a7fb03941b280eaa7731264a5e87a30d394e6642181b086fb034c1be8150a00f0594803538ba5c2173496d533f8bfe) (q (ReplayFast.packedGroup 6 0x198c16d82d50d3a2e4c5cb8b99abe648325cbcb97161e0e645774b97874e0e7456f4b93a15a481a5aed33b05b219e2241c1a30e761cc4620848293570b54331448383461cec06f87310dfa2e8c179866305aa4bf40529693155109461288de6834704ac1b29361090626ac5ae8b930a5214ec0d14b9384b6198c33082092d5e0b820d1c36526c20384acb94150b1a096cc04856d05e61b2cb4a87ad067e0f941f0855d195a21642dd820917262e5c5618b270346167c8a04b9798c231545e68c5d18ca1ca4b4b4b2f966e2cbc2d18ac897272d4c55b8aa3155e1ac4aeb4b5d890604bc16c8679017d26ae1b2848301ba4d8407082f3051212644d595dd0b165a5429184d11a7926ae30a969506864fccb7c948e890704bc24149258c3a198a241c9ab2d2a0f841f2833f06860d949b081e305722e8c5ae9693090624925bfc7b116fe2e445c9927b24192e4e3c58789254d2e465da87d717712dfe3d8921125564ad45d38fd896df18dc3f187d1175d18de5da87e91759170e140921a89072e8cb4a836506860cfc1f283e113562d74b4986cb2de2037406f936101c2042c294853b16a65bd42df8483051202fc170448387ca0d0c17987b10b8611d4240848308725afc0ef86110bfa18dc108826d0e223cac8bc92c325aa3fc48ec92a48b870f841f2834305e6170cbeb86c88b870f9419f83430b8611ec21c871125d23fc41a692a48e232e445cc85751725170e17985c316fe1c445cb820916dd2e5e32e864308a64f341368b971e5642547318ff0972f4504921878b0bb22eb25bfc49108525afa2e1c4792d7e18442e1849e96bb0d9406e80df26c20384179951d29a20a1c23a847708f211ec3d886c916ba14a4b5f81df27052d769b082f30cc619849f596570c22113cb5f492596ba2dfc5cb8b9b043a1f5c49249ab86ca096c9b04925972e2d744d58925201d5c0eb0f8660970b514c0a58a8a96df2e645c2839b16dd5bf6b37915eadf3148c68655f18d42553caf856ab87c65aaab7ac5bf16a6482a4aec43926e211d423c895cada3114403556bf89a21dfc38b56b98e960f94baa56af87c21d341189754ad57052c0c8569387c61024b788a8a9aab3dbc0ab8f84829735540a5561f845a587ab40c36505e6109461b8226ac3f08cc113447182ca09f43c784709cc700cc7314ba387be2e8cb4a4b298af615e45944ba785021e3c5bc469185021e3c3484ba383760f7c5ac940f08352d6624084872c3d2d561ef838296a72d4c5aa8ba30b462eba5aac59f0b3a2e9a5a9cb5516a6166c5ac5673965a2abc2ba8aaa965b2ad459685771669215e1ae8856accf1abc477566396ea2de42ba8b70acaf529c708422781be5c7a111c2270445558e0ae9562a84f04d4a13563d826a01942319640a73305b449993989a5b00cc69656359c2203a2b15d3cb2c8d58863409712a65f1e1c997561f88f2561a8d0d1a1086130e628584e1146a062c61c5607852a0842b01c81b2e2929760ba8a5ca98300eca6094f2abfb1aa47e455fb894600dc02b8987170622d445988b71136228c3f084312c3201cc26a80f506b65ea428155f787de4ed2af5c03729864e9aa2dc05d095e516a9e3d5d102c64f1a61ccc39186e57a69b997b8995712a40b68d5b016200346558814abc705d408255e18216151aaefc4a91132227442688a3116e55e4b44859d097d022e42687e101164e4aaecc2010f35088e111802eabaf267c55b87d925f156e63ba87c4ab3f09842cc553b8076059ca9d53658bae567cad44c2b8bc2156428584e1146a30ac0339364ab37005400e83df2796021aacbc47b2bb14ebe2fc81e08e231c44385856a88e34cb4acb889f08e24ebaacbc03d2f311bfe37f870b0c59564e2da8194ab0f106c1c180d30ad252a2ac2c33f066209aaac1d4cf226555f62b2940f2a66063cb5e9586aae312a46cb96f693c3142c25b812b0bca5de4230947313c2510c2a384f70c6e1d7438b8c370ac65cbaab1c03b1a220a7eb9f94d910120a7cab15567aaf256c44c35563916a261aaaac4f112255166019945910a94a3644d95eaa4fb13fc259816324f9035e9d4963b01ae4a3261fc1551266201c61f553789e25382a9ac5432a630a5ca8c80e6a7b304ac67297d10bce4d2c0e683c306c229d61f184128097012c5378497097629d268dc057170530769e28d1a982b5734607c48b2d992f1e20393ca853f0a7c40344ef89de55025e1c47914e92a1628685c494eb108cabe8d5c94df11ec9ec49cf893a0a5caeb49c39a2226de0ae8c2c868b1c2c3868515068a190a3cdc3632dc11e5e3cb86e70f351c8639089b72ac527064e08a8514de168c4e149c1938229d42ce89ce97832f046078bc30b4630725e0cc151782166c5e34c158b3a167c60a552b80ca117c022877d010a14743249740aa470174a1bd6fb2b6253ca98fc035263d31fe63f94369a6b09c469a55138c425f7aa88c04d2f59543613c97bcaa1713c4be554f78bae53da0fdcc9d03f554260699554aa0f062cbd854b589765ed2a59c0612e9552c61448c4a991f0d746474e59929e3962059c4af01654f5e30293d6a9530254a9854a39482578aa4dc7750921525640496c0a6a74d4cb0a527da4fa5ab440395fc88d702f42355483809e04ac27a8a3ca903213445188bca8df00eca74546d81a615940b5814c948b) (ReplayFast.packedGroup 6 0x1b406e91f90aea18440f682e304d626940569358974314e48d491ad0aea1a2c3084b9f861e01e25ccc53908da3be40628acc96ff14e459789af00f20f0c0e19201159a49b45b2c6db24c92d7e8cb89a784fe48e2308c611134d15d6b31857516fe306a2bac57b0af23012171cb6505c615e42ba8b5e96cb2f945f3857716c92e1e3ef87d318492d867118ff304e63e52171c2e316c12dfe2bb8c0a96e32bbc56f8aed0e362a3a5b7c48f2d6912362468487005d2cbe0978b2e845308a43314b5780f20c3cb0f9755080a4d62598ce6f26b12cbe179836500f22ca40e38539061e14ec3318b2d080a08a61148658965b561420c4b2980f20f0c070858c849b09341054b0d807e5bca567c30f03c2089a565d3cd261d2a8e5658aa294c329842f44acd889a59ca565cacb159a04fc55787df15692b3658787df16112b2e56487df15992a8e5598b0d027e2b2a545caaf0fbe2aca534d1791fe20554889443f892a10fa4d7c07907860f0434e49ad86ca10624d3cbb3173e15d45d449a588fa11dc1114995891e1224111437787ae0dda4c9c39d151d2596555871f156525269f3920c928724ec3b3485985762ee23f8c35d2cfd1eb62e685c922951b2e5f48bd5180a0e7c60c4637893a1a6a308c6110aee15e4639461198de15ec63b459f83be1c5a03cc0790256105a226cb2916590b8e5f1857b17cd07fe23a84790b81068e59781a3159e166c56341bba7be482a0d1c59d0b3e2cc203cc36503460b8c23e847701ba14f403c96570376264c4b28ba301ba26ac0d1852703fe5ae45a9861105c611e423a85bd0a7a03841b2863705aa113412d8fab076239d402c858d08ce2dfa31bd6b905c611ec23a86c901ba068c23b847d06ca01e4b2b853d044e196c2fdc5fb08c2190a308c2e308ee11f41b280dd00f2595c0d1853d0a4e11ec23c8ba301c20bcc0e182db00fa02fc113849b093a196c3a6822d0bf65514b5c83150f625afa0ddc2cf2d5e196a0cac1bb07c6065203cc12b10b2068c03c945e8b870f84117975485c703841b282e31c2250b41d895190f5a07fc0d186cb0a72149c095969507ca2dbc5a985bf1ffa016495843a38fba18da171c6cb0c2204bc0d185270a72170c3a8831503c603743d681ff057203841b282f304b60e8c2308db912861fc4113965703fa07744d296b916a616fc7d582811bb60b8c91f494385a65abc32d8949294d184612d85c30ea2078c0ff82b901c2250c9e682d90c21250e09583652ada250c1698cac928703840ff81e30b8604bc09587510f5a02fc15c8aa2874726544d389430e3e5abc1d1821f135926965ad8b71073e2d9a4cbc4092ea9250e4cc8995073e269a2e1c7ad03fe068c07083650a72149c095853d1742264cb5c89430e522ec4ab68b772d2a2ec45d58ba5176e166c1f196f50b7e3eac311861d29b2170a4a1c1ff034614f429c8bab0a4e2e944c996b9176e166c5d18b8701c22e84095899707c62d5c2df80f914f2450446588d10bb2250c3b3499782565a524c9c12b10b30cfcb4a47f1934a26bc4c9839f132d1eb699c82d901be02b2308c2cb1545113606f80a48417077410841ff90b22e8c1b2844d1c22187431181ff0686082c36596952de2070ca2986110f5a01d46d047ad9c1e059c7124611868e0d0c6708cbd02be333a105c36510b21134708873b03fe2594383861d01c21eb42c6420988ee121c2c541ff86ca2164226873b1c2218440ff82090fe2068c07082f304164fcc53482e107c25d54117822708ee579a534c36510b21134708820b16ba2e8cb1d86230346191c30e80e103860b4c29c94152b2e2e4c3638b9914d235f46aa4a698db61b4495b834d2005082e1b28859089a0374708820b04121fc40d18ba314d201f42308a8b067e5a4c056847700d6529a545c1a310b20d942268e110c4629a403e81c308c2149c29c8ba304120b4c06e86470ca2082c2ff810b2eaa02fc9a380ad00a611d423c96ab029616f4545920724163174620913698bb4a0c8ab952320dd3106a1b8bcd82b2402a545d3ef15162e160b2815f21512a2e54581572dfa3b12545d101215e43dc75b911315fa5bea534c0dd04122e8c17083e102562e1242cc20903462e8c070836505e60b6c12d879b26c214e406f86fd0b1a0294b4992fc889b068c226853d0cb5113610487f103465abc17081c300fa118406f80bf015a11d423b847b2c3e5ae403586c9044e17ec321420982562e8c5348479041203740a8420994d211ec23b847505aa0b643f881a306ca0bcc1048a8b28a638449b095191bd21c0432d961f2a8a2164113844d0c850826534847705aa1fc40d180e106ca25942c696e1041207f411380790a7a118432d961f00d529a616c8c4126722a2c5e681a301c229a2620cba301ba2e5a5e6cba306ca1cdcb70828901ba2f34b1d81510ad21eca5e6c2d906ca5b84a29896505121cdc0708a8b0b161dc43d649658a72068a3f8c0e10346123423e8095012614e42c587f0834725940e181a301265a8a4b2c96503452ee610e83a295472a7c5558aa315660e7e10e900f06ba1c7c1cf4ba78e921d3432f4b97ade226ae0dd96aa8fe304ac545448388f61fc20d1cba301c2068c39b87310e76120cb1d8b5d172e26ac33182db05aa2a84552839b156926ae4d5869d241a198c16d8e670d162ac25cbc58d038e)))) (q (q (ReplayFast.packedGroup 6 0x3ea2dfcfa923f20ea6138919681f701e418780dd01c2037c03e83c1076a0f0c085812b025e14a42e180fb0aea26acb78865305c60ea44e780ad08ea11e42de81eb02b2436486886db21ad07ae892901d22823afc854913d03d605ec4d343a9878616341138a728457273c98a862c844f058c1d440fb80f203741da89ab01f6170c179807907860f0403e873b0e92038406e830f0a5224dc097812b0b1a037c29e83b506ca5bc42df847508fa11e42de9237044e5bcc05f81a32d72329411182e0844f01e41e0807d0a7a037c18783c301c2163409585290b860ed4b7880dd01f616fc23a84790b7a11ec91b86450d8e089c1158d451781089e03e853d00f2037c07080dd061e04ac29485c301f60ed4b7885bf0e760bcc1e083c30b1a04bc23e8749126e17fc08593150c5a17e4113805315723cb4b3792a68b7f0f0c2c6873b0e920f0417980ad2be210e4322862d0dfe17dc115863914d216fc1f28dd10f8d18e62ca9341178108ae5af8fa881f7170c179807907860f0403e873b0e92038406e830f0a5224dc095858d01be14f41b283e10456024c04a847d01f626cc9e78a692be210e44e086ff0701170e179807907860f0403e873b0e92038406e830f0a5224dc097812b01be14f41b288cd0c72170c4d1822a8b87170c1e1858d078202fc4e780ad0c8a11d423c847b0b7a1b1c6a28b5325d24b5436892ea8b870f0c54e8aab156a2ab455780f90b3a1c94465422b87c2170c1154937884610a423b95f10c5918e603c83c301c214f431c48cd80f20ed406e89aa907b19cc6a347df84f247e23e9c6dd16c901f6070807c8e233f043c38fbc8d1f172c0c0426b81f216740c0883f107a233444085030de60dda126c043049908a63ef8ae880fb08a403e81c3025e031203ec0790782037c13580ad08ee024c114807d087a0c3c4d782db1c362b9a31cc7d30e2118ae1f183e514c109ae11481c32d4508a6135807d01be01e406e8229135e0f041da83c3014a18ac49b8b970c722c94554868f02b23dba49bc07904d60f0c5588b2b0af62cea315c93701be01e41e080a504d601f421e830f045226bc1e1862b172a315c2bd8c66926f01e413583c3038e2b32315cf851efa181c7ba426b80fa24dc5908079061e037c1148b2f135e0f041da810b038609ac31591df1fe645ec01e80ad08f2425ca9992d7135a44524a1c6db1fcd18ae5978ab884d724dc315807d01be10f403c830f01ba08a459789af07820d947e892a71c4a02b423b812f15ce3c3c8df862b24a609cc11e8bd7044609aa49bc07d01be10f403c830f04522cbc4d783c1076a24dc04980a5015a11dc23c953312864a9c712929b15ce1b7c9294ae780fa01e420282db2eaa587c32e4943814a070c085894323be45ec96b9115212e00f44d6c16d134e04bc79649a7895257224a1c1c30216181c89691d3218240fc254816d025e3b5401b95c8926f3fcc7e886071f2921c69ac82731f151f4e3e9857b0aee318a3e9cc590af231523cac03f01491b2e8fc8273232d123691e913f0ba648da18dcc790aee31d2119c9932c0a1d845fd422980fa01e4119836505e608a418d81c3012e030a114c40504510c6e03e89af00f20f041e1831b038e123431c80df061e10f45548163228609e413f9127069a44a231ccaef154215ec572448d846601e41e083b507860e2c2468aed15d62bbc3ee8936863708cc03c83c1076a0f0c1c5831b0aea2bb45758aef15d21f7c31c8b70863701e41e18acd063518e6b6a86a4863708cc03e8079076a0f0c1c58b1f15522c9431c868f16722cac58587df0e361d944c98935125e248443f831b2cfd18e659789af2471166e3b283772cbe264a119c079078601f429d8233159a0f04571848d965e26bc91c827f0b3508ce03e85290a761cc43a4807907820ed41e182f301be0374365840505b65d5432e863d0c7208b41198b6f091a5afc6a280fb2c3e11fc4d585bc8d9701e40e1830f0a5214ec04b8b2f135e0f041da83c3135a0f8c1f296f10b7e2cc42ba8bc114d215d45ba8b7916f61f4c976407d8a7a01e41e1853900fa2b3406f807d0a4e14e42cd807901ba0f0459789af076a0f0c1c580a5135621c44d38fa88b3701e41878b2f232d01f603c859b081a037c15c8539165e26bc1e0807d05b60b4c187894315ce1e5489691e30d96176c8e9479587160f0c1da83c10a72149c3ca8b610c0e2dfc23392aa96ff181c23386db25352d86085917b1e5a4bc401a8461258a4b5c02b85db17052b9e03c8405165e0b6c6f49755135e2ae497884010cb601e41878b2f135e0f045af8ff3015a11dcb0f4ab9a47a1b6c916494380f2103416d840507822ae404980ad08ee250c6f49754957301e41e18611078215d417181ed061e26bc1fa810b15721a2c8f685d9225d2ae65738ab91d992b9e3458f9895734f1c892459b8b36070c03e80c49287587c32d459b80f20e2c1e183b5078214e42938acd15725ae42cd8b7f165e26bc06f80a5061e2d822cdcae715de2b7c5748b8716e22bc4497859b12852ae61b2833f0256106249bcaef15da2dc4391897090e32b9c5778adf15da2a845728ae915721d943ef960510e229e23cacc21180e2fdc60f8c1718221d9438f8b810fbe1e54462893697332facb578c2296ff2dfc06f8079078614e459789af07820d945cf8ba11732) (q (ReplayFast.packedGroup 6 0x1d4a3d6c36d17211e661388a528f23157c9d4950903311dd60328465010d1d9e02a84a9006e5bfa2dbc0d3008e4a322b5d71d11462d12266c4cd0b6e15aa3b0c76506ed05160a288148ea7226444e95cd0e8322dc2e389868e37451c370913c8e13122ca7295388bdf1c8c2f746ff80aa4ca440b96688df700dca2096548c9301a432084548c731b6447797388c570154b2a8813264917e633994cc8bef09fc9d345f580ae5c2c03945eb807605742a9962c8b771e7c38b45a7811e5f722cdc3e527b915d620a96cf07be053a293c71f098223c2291c04d2a31041e2b185ba8203041c08044df8786104a264c0f50229123eadc899f0d4104863d48914810b021403180612f550216041808504aa0482246c84d15a90c6e33384b51161052e0a593f91b610b8e9868ad484a733a46e4422b82aa05b454e422784b202f4a13419180aa06420f5c5cd0b4d0646426966882970bd46e440fb96060e3458740df912e004422e8c4508f619ec21c843b0992504a06ec3db01e627a203ec0552cdd01e609782290386031403c8523247a04bc11481c300f201f41fa810b01ba48d42eb914681bb3bc49e3914680f301f41148079080a070c291819101f60f0c0a58253044e166a03ec22900f2070c18780e10a46064407d807d0e760f041e180dd0e121d2c3a9822b19c233ec2ec831b04a5037611482db00f204bc0e1830f01ba038406f819101f601f439d83c1076a0f0c24681eb0802094c17193152de602b4bf5847508f226ac29384df0b7a0c6c2ec85d50b9645c218dc48f063615ec63842e380f21014097822907860ed41e0807d0e7603ec0c881c301be038406e830f091a07ac0a582530a4629ca0a5c2290386037403c83b5029507ae16d82e30aea10147d882db0386042c98a96f3015a5fac23a84791356052c29385bd0bd648d482d90d903d632c477845eba5ca428c8c491212b6e3cea246c523247a08a40e18523091a44fca1f922c891b01e40c885230452037c06e830f00fa17ac1e183b507821cec07d848d05b6100424789ab09bd17ae1e083c308ea050c05689431fe5137e03c84052eaa08a416982db061e064407d807d0e760f041e185eb0a4e17d4bbc85f70f8e1c2c3ba84df2e0517de17987bf278a4edcb0f86c68beb01e42029755078235149a0867b26561c34b4085148bd70c3c06e80e10e760bcc49b961f0bd6122c3bb86c70f8d17ae26885bd1a8a4f14363448f8fba1f5c63e448d85a60b6c20281c31f524c54b7980ad04561bfcbf5847508f211ec4d585f50a4e1b1c2de87c7091a31e43e88c7a8453148c0c880fb00f20f041da83c30256037c07080dd014a2b342478b97045226ac7b58aa31fed123e3a58d671ce239442ed8b33166a1f3c59b422980f20f0c1da80fb0322148c09580dd045203845668b97091e166e750913e891f10141da83c307160bcc97e848e845301e41e080df014a0c3c0708523032203ec1da83c3159a16fc5728aa115de2b7c57682290e3e25c44c9422995de08a4576448f891e2a2c55a452383222ca2247cacd15562a7c55a896515662a9454796d50fe1113e8a787ad22990e8e8f982791f45094e12983a31755094e3f487e3176906563bf93b6832304bc03e819506ca08140e38b2d04a60d940ca807900fa08140e38b2d080a037c29183b50a72123c227852f0e765ae4baa87090c5a06444ae448fac760d742f4444f80f20f041da83c32a9e54cc03c83c30782071c29781950466553c0a180dd01be113c4d2862b0bd25ae429181910b89113e03c83c3078201f40ca814301ba037c29c86a1091e12242fb89950c92148c09796d1159d0d762b29532832b14e403c830f01be071c297807d0e760d940ca841907c60f941ae85f5089e18b4291895c889f01f41b281c700f20f0c1e0873b0a5e0c3cc04819508320f841ae85f507ca0f8c19f80dd01be0bcc2cd883d275e1a84af88643089e2dba0cac079076a037415c85231356037c0ca81c70a5e01e41e085eb08464c5421c895d08fa1d2c1ae849516ad17ae03c830f01ba14bc07d807d0e760f041e182f32fd6166cc0495f08b3701e41e083c32a9e050c03e873b01f6071c297830f0b3611f423b8a612d72587c1ae459b89064dc419197ea89bf108c23b86a10c590d7607d86608467120c1914195838e03ec03c83c1076a0f0c1b2823316ee2de45b58b5b0e820d7455083d916ce18e40ca891c87b30f841698418832b24ec1768a5b07aa08745bd89e90a4606545b980f9169508ce29780fb00f20f041da838b0f221d9c1198bd318122fc4647871b0fba5b544c9423380f20e2c1da83c101f614bc3c887670e4a08cc291819507b21f7426f8c8f123e2174473899317022fca26fcbd10b362eea1ecc72501f601f403c83c1076a0e2c5fc8c1305da1d943a384c1178a0ddc441888911221bec49c85eb0f3219f439d830f09be10ac316419587ca16d41c0837d032908ce39280fb00f20f041da838b04662fe461287d107b224fc35886ad173108ce3ee8233126a24bc490887f1276323c5ec8bd10ec217e41bb8bba8f2301e41e183c10a7230023b3c56d038e15ec5e98c0917e2323c3ee8765123a21fc49d8377177e17e460685b50bd11d4e39d870919860c3c115463996ee323c5bc45f98f221d9c09d85950329170e38f875284671c9411940fb8a76) (ReplayFast.packedGroup 6 0x64010802b084a2554120823d01de47448f1830301ea044c410882b269a24a43ac897b0a6e14c4b6489690b921ef2181c4a312ce00b400c8021005625acb0c851f0a322294b648969101215dc9ed40ef928e109c01584252a2213244bd8759123a247c493893b10d61fe418189f70226256c4b580ef064e03cc179874f0a3214544a893b70b2a16e43af8743130513764a682b9033a108c0168019004200ac21292a325823ca4a44896723b604ac4a3850512aa132426e824112f65b243ac851f124e25ac3fc89f68a0b08dc32a948704da34bc17644dd928e109c2128955048213244bd8759124e1fe447589f70226177c4b580ef0b2a1452264c019005614c407243d9a61a4e9a1ebc4290846109c7168e2f0f410e764d08a2b073a29421e8c27723ed0e9e02080b901490e9619a8a3087331b6c36a9274872b061cb084393902a226c21a4379895601740ba80b106a353e49e1434f809a0c3c149892c8603059469142f9806e36da06dc2f901b6189a17fca230de903b67ac8fe501da5a2217ec7490a7d0bb6908827524010bae56882c115b50b567fb8f7302b23e22167c76d27d10aee1fa82c705850a0e3b987b282d3130426488bf09b903761b680dd050605a461383e1059610620b4c28302d203741a78b4906da0aec5f0821d05822a941ad83c5076e0f046368b9b187a30d454f886910da21fc3fe876104862f3c1f18b271572106215dc28301ba0d3c5a4836d05aa194c3268417083231a463583b707820f8c3a28221145e30f461a8bcf11fe0d44539428382d203741a78b4906da300c17582830ca619346348c6b059e309c51782bb11ee31b443583c3077230d461e835113890b3e1f082cf08310aee391868b044228bcb3388f703e2220461a935506010a0e593834f16922f841ad836d01ba05a41758c0307b2309c1768c6d05060aec61a83b5173630f40d5935518ca220c29685211122316c62f87250af62e0215dc72703d20aec17f42ed86b60f0c61a81e905fa0aeeaf282ba85072f841b680dd07b2309c10e8c03058a0d3c5a4835b02d231b434682ed050631a2180c3b518790bb66018c6d0d1a0db406e83d9184e1d243228c6b0d8a1abc8c591871ae21f8caa7860d18ca14b42908c5b173634342bd917c85d7221c20a416982d20e2c06e834f16920db4b678bcf033e2e6a0b4c38b01ba0d3c5a4836d082e5b3c20a82b9179e0f840798c2702d230d4a8c81e304b62f841ad821d04d7044c52b824282d30db41c580dd082a0f7c61e8393154a300a06ec34f16920db40ce8b27037a0e940b4838b01ba384c61e40dd87162f3c0798b9b05da0e541cc83d7027e30d46018aab05b22f84bcf835b184e044c10e882110fe0374376837882d30e941a78b49164e06f45e780f3039231945cd819d0e920e9c90882eb186a0bcc1d88523137a30f4b7883d7027e09ac0b48c5f0226146c1ad8c5b01ca2f842bb80d5040a080412d90ed2772300c8f88679129105a64108823107620dc347816885d70d3c5a4819d164e2e6c0de8bcf074a0e9c079836d05d60d440898821104621ac18082fd0e561b9455c8c6907a2292a1d3c0f307860ee461a8c3d06a2044c410882310fe21ac37343a5869e2d2459381bd179e03cc0e48c65173606741b68c6d0af20e9461a83a711a20ed461e83d7027e1412468c36d164e2e6c63683a7039231943f19210874f0e2c1d3839d180630f416c83df08250e961a88727074a271a3b5c2212ccd0f46209979f07a2309c10e89e8869f2ac41a78c35023e01e21a7c8d10ed62f841a7853b18ca0db429a84150a52316c1c58c5f0e5a0c0443788c514922e6a468c76b17c20d3c29d8c6507c20f8c1ef8c27179e30f410e85350a522ab462d8c5f14f21d1cbba476b8a7631941b685350ca619342948c5b18d231ac62f876b11a210623b5c3e107c6309c5e7876b145d2ae616d82d917c207a46014ab183862c9a556c0f301f22d242948c5e95570f1caec4aa986d20b5420946e786021b9c1bb4aa5ad1e2c9a525c65317c1234616d8b26910f0f7c1f18c3d179e2e6c09f96f121950aee15d96e6907315642c74505949605a441c8886865b1d1c19688d10a092a8e2e585c922212a7e1a896e4951f087406e4a8b83864c62539c0f32d3529a61b083c1082508a608d822884631b0c11886c887a700e413d809a86ab0f4c10e83552a09298633986c28ef715242a0875b0ef5296e27484fd27a92706153921c90e321c45988fac90e32cc4438461785261a7227cd3bd09f613e430b49b380763142119c7a90465250614989408abb15743b7859084670c8c3848232935f15742c84629861e3c9c390459f8f3e1e94a3a862909d6167c390463f89da18fa4d6c6d5240126ae9f9955c934f1d3c3a684508c27184c7d049a5a61a4c924d1c6e1242126562f385591871264e19a8331033125c61b08369042525962448477052e257649f86a08e430a4c697435386a61c824a1c53b010d24fe3cf87a5276d24e62a6878729ad24de3b3946a926b08f401a862a925f1274023933911120312490c28b2629074e01d87a906461a6c13681d2922b12a405895b12ded0efe2f08c2b077e51ca1e5c8a1100a226442683ca919b099c2cc48b1a76221ecafc858091130a3cb79483d8176514a409d33111725c723f8c4bb24151f3e25d8899181e))) (q (ReplayFast.packedGroup 6 0x3b401583d706be53bc8bf435fa46a044407683d71f12108c8b38d7705ea0d7c854956320610f5e91a84a301da044417a83d719f610747fb8d33116a22cc1af882f109a3dcc4988f58883b00aca7743d7805653bc91a83d7148200ec07682f51ce20d7c88c94e921350f5e91a84a301da0bd42118021005638bc1eb835f21fa53bc9558553083a00e4bd991c6883b175c04682d5091211dc211841d0132311c403878110ee1a0435092b48653480416a80ed065248421afc019005604bc1be873d276d0ca620b892285ab13f408885271fee10947f280ed1f120ca400c802b05aa3fbc69980e5116e042c09787e12e763a4216ac4d309fa04442938ff7084a3f9467d8cf701da3e241af8fef0bae34cc27b88b5276e4ec41be8f7305aa571a293c35f0852109c08884fd19f633dc3d0848708ee2a2227ec4fd065209b4b8c44fd803200ac072832904da59ac282803b10161f840858b63025e3bc21ebc42302223f6471780ed22ce38b423b816302aa149c95590fd276e0f5c27e97368a4f108c0888fd901da459c244847708fe05549e090fc89bb213445197be871f0174a60435f871e03b4088826d09ba0d7c9008423004214947ec90830e0a3c5c13397528a4b0164291c1111f61137608880ed084610947c4916d22ce1bbc80e438f82223fbc21192a301da45dc1c6c35f00b248021afd211022203b415c83f9082e030c4b14111822248d2120c79b06c655b431b41a1902a4a3440b4111803204449008889034106b644c88a1113a213440288b71b190686088920108ee5474088920108ee00640d0828b0159068623b8019015a0d7c12081112402122423f82cd13ca1b240d0899913721ac41c792fa83431494088920104820b3416c835f13ca0e3423f84890d9210940d681a1071e4b44ab390a2871f1b44924438d88fe12243648a0714aa1ac4924435fa422090429280ed090e00ac1af815109ba0e344d0815721b10e361c78391071a26d44cd96e113020d944c881a513091376015848702a21094515899d02ae06b40d091072ace40621cec477003202b21afc0ed08ee0064b4780ac86071d341a183470e964e3a088c6d902221b7c15c80ed05ea122424384770852108c013847f0606459c95b92b512ca148c908841704de0fe44f8839d147d0c0e212922b0dbe1b6415c80ed0606148c8c491ed25f61374239835f2422105c01b83f91e7611b451f452381da0ae417a86d90222259420b92110a4e0fe451f8489090e11dc214802708fe15e48f7857b073b148ca4b86930c8e0e744f28a608af7122423b869f13e2195416289d88af3122423b861d2361149eac1918a86070c0c26e85230a4b03b48a3452381da0ae417a86d90222259420b92110912121c23f802b07f228fc4d0815702ca4464979815129be279431b864714c1137625186df0db203b4244847f23124bec97890a32b521306b6688b286071b6436f84c106064bea260c03d06060d7e36c81110dbe03b417a848908ee11fc8c490a32d9a0174a2d8899286e10c497b84d30f7e5504b4193b6860700f436c811101da0bd42448429004e11fca4b85ff0866227445b847708fe121c4c385c71af50446244847f060503b682d81111f620ca491a84c106be48040768489003211fc01580b709ba141402e85230a4a1d9c29391ef2d9a1ffcaba4527806e122423b8295126d149679e94cf1db9148e91a835f2402146636f92468a0b109491544dd884a48ac1af920101da48d419486df007a02dc260848908fe137479d92fb047a17d226ed23506be480436f894f09ba130492444dd865200f424484290032009c23f802b2d9a516cb2d889912ca10cc21885ff09a618dca4b876d1b3a03aa260c35f24020ca407684c100da00dc49a80c10c5608dc36c91db09ba1b4c97244dd805a006430e960689830d7c900811101da1b6479480b71fdd0d7e08880ed01763ec2088c32900b20d7c088920120b60ca400c802b073e134c072439f807610c45168899057a592214fc29f2c290d7e04b80ed026a0302088c09701da030409a8111012e03b406080211419044621292c124020ca407691d104e2393472480970182122423b8019004200ac36f87f5145a4b442ff84d30d3624fc09397530f3603a2077c26d0c3a51a2076c423243e48d40779201091211dc00c805901da02a45088f591f3a00f4088835f0861084e2448477051a2572088c4d3003200ac43940ed88ee4ce40779201246a0164129900127f2480402c8f5919f600b400c8e91006e259c1af8431265a10cc0768f9d0bfe1d7c12d821302224eda1afc4251fca121c23f95df0ea63ff2076d2010c0e3e7412d89550c0a180467a842501da25ec292864b12d625dc26086d11aa503b667a8cf90b860e7c48f852701d9044639b868912fd03be23b811101de4ce47f740ef88ee4ce40774327826a11b4b2040ef822203bc01088a91d2103be4b38111033a03bc1208f9d047a04ac4aa8327128d090623b933881df078c4b3819d0256251c1938955048203ba194c423243d0c0eb2d8e788223253426e8967033a00b400c802100565f140958947064e2554181835b02223cc4410882b269a24a43ac897b0a6e149429896c912d625a42e497a0864f195432b864f12e625ec4bb86a506be1b6448e892711ea1fe4101832902250c0e4a38967005a) (q (ReplayFast.packedGroup 6 0x29c3a18a5e814f1d4433180ed02221f5c5318a670e661c8a010c0ed014e008400c802b032a258c3f5897b0a5a15ea0cac19505e61cdc291862c85ab0bcc39b871683771d2475e413f8eda243a053c0a701d9038616a8a470fd22932053c96f00421fb44b1402187620ee4197836108260ec40ca832f06c2137c4c183b9004225a4070813f129611dc00c80a7090e109c23f842506820f8ca849159039a254428a8587037625aa197c32f027d0ee609f819507860cbe00c802b13ad04fe0ca802112d21cd44a583b108ee00640538487084e11fc0158425082e0f0c1dc83c502a2257c4ac832f0a460e94346841907c645644a88515027e0c740d190d48d1b0f141e1833706d224fc71c8870865f0ec41978339083119263ec87d714f90ec632483b101da1f644b7464984a6065432487350a46260a1d8c02112d2065424484770b0e0c741e183b114221ec2324c02112d1180639a8522805b1f5c3f48a8680430654214802d0032109c010802b01da18b43a5876d0c025b2412987e90e2e1cbc4bd4601832a18b498489512c2625ac07c83e5276a16543b6874b0c0210a421382530e2e1cbc42b897a8c5b03b44c1860d12de1f5c4bd853712cd18363ec80ec8c0306544aa8601056a260c07687d712f6195c4b3460192aa122423f89790d8e193c4b341bb8b4606ea2fdd1f7054e4142194c329022229422efc1110d4a2a6a2e1c1e30c59156e0ce87048493156c1244247993a091a1ccc6e10731137e1f284de8b8300ec2194229838608a2116c22d0bf513f62f08d188993011c51e44078972192215ac3e5056904463c0811087ab11bcab940f785e203da1cdc2f3196502ce01980b286ef0d0c4954371806e2f2a1afd80906e10d2e33393d684931c348774247817a1ed211ac41f2b7908760b2963083d31c4c9bf419592fe0446076835f07ae03b43ee80ed06be07a427e821d04920d7c0ca811101d908761af897b057203b41af81e909fa1a942038235091211dc16c82db0bbe1a844f1868d073608741c584c914660f549aa88852462218c35141e986be08d40f482d312f507a61af80ed032a07a4088c06d018a04420f4c35f046a03b4352840707ca065420c836114421c9c212842926062a441b48527043e0dac4c5834b082e0e2c1d2802b048e07a430083b7136228cc3b28a9f10d221fc1bb96ab139109261af823501da1a9420383e5032a10641b08a2106d6262c1b485270696105c1c582c1043a0924429886b153d13261f287790dce0e221cdc9e5241a0e6c51944078fba2a621afc35f0a6e101a0f8c5c313be27540f889d2880f08d435280dd046a0db40ca8ca50c1a065411a835f06da329420384c912ce065405f44c9803200844a1440785b6259a1afc0ed06be14f4264439d82f642a21cbcb81118a21ba11ac6ed065203b43f18a470a6e28fa0cac32901da065439d819506521abc29686e5041b006401580e4832b1abc0ca802b0a5a00640e380e4832b1abc3528487084e11fc212820d06820ce41f283e307be06542038a87147627442e087310a2a289c53b839728b9083611a86af06da104c349839d01da1e6c24484770d4221c4187820c8f371f8c4fa4693846a29a4349423581da1a943fc825308121abc1b687490f661f1c3e5882b25fa324c3cd80ed005a008416587fb046920ae243847f03123d8a3d9c6af10561e6e3d9879a905703b4244847f05961b1c3fdc64b06bd1fe63f18a868f671abc076802d04b65034328835e8f37103435795190d251abe35787dd01d91d861ef8361076a104a357c329149a03b43b083d68d4b03b435286ae8ec307244bd441586c20f7c1da8414832b1224243834307be06523acc1c908311abe3eb87d115291a9607686a50eb21f4407646a58fa21f64540432981da0fd419486af01da1a943acc53714c51d4e42088648e87006401588928e771f8c523472b8e5e1c8e12985228d4b1f9435246ed865203b2373c487005605441d1814c8dcb07144b1420d805a0064106821485ab1fb416a46af8fca03b2316c429084607a40f68a25151a1cec31646a58fda2a02349c0ed003200ac07180eb038e14d41eb468fa7ee196a340c9f50fd227f232ac3c32669191e4fc921a8c570f843fd460d88ee006405382d90159180650085df8fba27f22daca2526ea2a521d1c5b50f910c7600c802b01c614bc075424b8746486a122c24b063a09122e1c9ed03d207b450e457b8a7603a22bcd04d138247ca293c9e70fba278a292c3332679148e3a5876d276d14166a48fc31f6609bc7c7420d8ca6083227eca0b0fba283a20ec033274e202405943d787ae29f43ee8a8087af1f8c3f48a9486bf29643f18a6286530ca452887dd14990ca63f587e515290b563f58a7c822325ec3ee897e81db108c90f81110a0a0d7c16a80ed005a148c1eb8f3b23121494900832929120e2c8f68d2f2d4a0c3c32a8653142a0d4c52f43d78a4600ec16a848908ee1a7c2ff94c30a461494900848905aa11dc34f861d0d4200ecb60809b1b5236b449f82ec8223108c90f8523069a04421c6c17529cd04460888fb124020d7c16a811101da09e4063895886bf109491581111f62108c1af921e86530bb4194435f87ae0d7c1c643d786be484408880ed1f120f5c0ad90b302ce53c48bf43d7822203b47c492350846459c14f903086bf) (ReplayFast.packedGroup 6 0x52748ad823719425162357c61b05ea0ad46ba90708d5b00d42518a432d0e330465f85df1f011a9625184bb2d9a201c45993a7097e3e042ea8f888d4714b421a8f770d27016489c42b5806a015c34e84dd0ffe01cc11b82e105ce0a8c15a9669102e229cb9c86ad15e207b459e468d9f0e01648b246819e820164811462d8bc25732296c52d0c5a450a324c2cd0b16565ca0a966527e518e63e795592a8116ce21986fb113208dc2c396cd0d8216ca316c489086918362ce96188beb137445945df811e00d402b84a3084222d445988b7109a228c3f093112af25ce4b0c807304420f6c07c823f103e21f441f88ff0c6217cc43d963f0aa60602296c52d227610d420e85c322861a9c04980350572128c147849d2b1651a433985ff0bbe17d48118601097e17548b346018032015c45988b72d9a161c3f0848109761ae43b68073046e16ca2fac03500ae128c219966f1132228444e88a3100a22dcb9c96192b7601ca2efc28f093a51a42ff915f086640a43e795df22f1170e85c91448b6b0a3ca3345b3a6820b7a296d4792285121e1f293b4883b14b497384870a5a10d415c913b1a9635347ba901b083a09b42d9913128ce4dda2d9c4871eea44ec6a68d4b086a0ae480d841d04da14b417a85b30da244ba2d9cd4f20e1161e02b884d114659a450f97388af722cc4269669044222dc3f0807300e24c041ad93368a5b44e4243852d086a450c1a68f768a5b14b42438435227615ec2d9861d086a1264a4591448af701b42c3857b0b671b5402c8f888b0f0a2430e94712962096c33980bf00b20b847a08d0b28b604fc35e457b8cfa3e1c8be8d6f1ae620a42ea918a8a5b121c21a80591ee9121e24387e7228512261478678890f53448924435a26a122489a8487227652947bb852d086a186ca08452d890e14b489d4533803232dc8b085cf22cd14b698f87ff11461f8445b884d1002226c01a84a30db212fc3709139086610c445e9030890f10d489d871b0a5a3de424391270c3a35646ab849928d209b420e901e8a5b449ca678486886b10d489a84898dbe1b848c44435a51644ec21a84890e363de48a48d591aae19f4291882889131c6c8a64487935a454a23fc23b0c7110d6a3c8435227611fc01a86a700ae128c24384892292149c45a88b3116e226c45187e108665ce4b0c973b00e6240407a823f26a1149e25f85238baa4802244c47f006a128c98f88010ffe1f8444d88b70dc212fc8b386a7086610c4a409030890f4534370917e88ff533c89386e1226511de21984dd113110d621a86d9226910d68a986e1231510a6108822d924a08b432d4423ab4e5c721e2c16727e90ec627a8ca8820f143408343a58aa642a21c6c0bf15410bc630e872085df0bbc17887ee865f0f1cb70432982f612cc0ae94e6863b1ce49e943178cf2024c2af80fc85fb00dc21a410389a65a7207ec01901a6011ca99814d2a1206644c980fd02061cf418b80e285e7572c1de97e085b705ac0ba973323310b6602e84af1ab6000ca7442d58032157c06994df2a124ea499d849b008e52a42c785b3037e264c4c4819884275bc4a07856916a908161b182051c21083600c93dd29360e02104c20902aa293a104ca97215107c6b9c8d5f274d0656075853301c5044601985f481db058c1c640218e9e0bf200cc01900420ca2053c5c92acd01ee25189872b46111a016c4a315fa12fa015c05d2d5900860888021003200ac54a8531014d00ae3a88195004214ac05340218032008401583e503e200b410481c900f61d6420b80ed022228041b083690a4e0e2c2da420983e2065600c82f2805b07c400c802105b60b4c16c8195022200b454a41f1841a14f405341958042122423b82d90d4101ee1978416805b279c5368a0f1402170c38f8858805700642ef40279d723cb476395711d4d006603d8027014e006401580ed005a14c429e80e481c30cdc1a1841280f700ac0538539003214ac0724027804e1db403d967d0e960b5429180a680f7029c03d8657004201fc0ca80e105b60ec2070c02108ee006405680c080f71cac03d80ed071606543a5876d05aa009c71c821303e211dc00c80e10d0202b4438840d26ee08242ed919480f7009c18e83a5004201ec3d843a5832a009c3a5876d05aa38e410981f101da1b6c8ca431d804e4e32109c42908465f0a104c9f5143227749ba8a7c832b009c3b680a7032a1cbc3d585310a6e08220cac0a708da009c0ca876d004203140608213037a0ad49a09645078a4eb2109c0ed0e961db416a831d01c10656076874b0eda0b540538021003200ac16c825301c2180424340278e961db416a80a70042122423b8429004e11fc1d28253042618040ca93e1027e1a7c07682d901c2148e00c802b090f14e407443a5874a029c243853d0a72008407680e107ca2a2a243c02b0e961db416a801901d1109e9f79206884b0a9c1ebc03b29950ee602e8279298100b6324802d15310ede9e586628763038407642d58852109c16a43a584a61802197c111004207241f282d9076e2a2c1d289b50dce28dc4c789cb2b262732179c3d701d906563998522814f029c52c8195065e094c179432f94ce029c3068a5885e7148c076872f0fd2297a053c74314be029c53387d701d9029e053874314be008407687eb147e0b6c0e48369194906560888a62814f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3ca14442f825e12742368433086217fc26994692a621522216c05d286e00f425188b51166226c42688a3086610c4b5996890c12232a197c673065e34cc459842d206a0174a1b96cd097646aa216c5ef1a6622cc45184a30002111427f88bb109222d444d93b10bae11b40368673025e273c2169037286e1fc4b66442d87f20594b5381b701e610b421784d309ae151438e9519082e30ba216c5ff085a161431b45ef9a6622d444d86a7086610c43919032865f46a437091e2818f020415a85ef018e1a9c42c803d10de175c69988b5116622dc44d88a30fc210cc21885ff0c1213544398e831992015c016973900e61d74317823703da07bc6a992010cba1e0c29b8b0115d20cbc59a48739a6622dc3f093211d0121be7dc86e11fed216673f83d51f291a062ed920087ab00dc1ea45ef8d020ad44e7849d012619cc2f791f123f2175c6998165116a4ec444d8433086217fc26986370f020d94b8985810a96154c24884bb21c517be4e786730d4e17bc42c85d71a6622d445b93b111361f842198431264217fc39184d30c6e1e041b2886f0b02154c749486f82ca0564758485990b221b6a1f898686cb13249e883652dc1216645b87e126423ba22f7c6a7232e34cc45a889b086610c43918e9707ab34cc45a889b086210cc39488b70fc222cc45185d70cfa21a2040c081007a463436c919c81030ad41ea85ef10b234cc45a889b086610c443680811f3e0ad41ea88591a6622d444d843308621b6443640819a6622d444d843109a610cc301812f09921b648248d33116a226c21888b3114621342518421011e55c402e94372d664c4442a968905de34e43598081262d21b64368fbf0dc2400a436c4d31a66128c09784c910da439c6cb906890db134c09784c9139e127469988b50e4617fc9d885d70946108483a901702ca154c43293950b011c8e69988b31146213402e9437122a4c4442a87232d1121ae0b5816d2baa445a2f7c4a3084221042eb8d33116a226c219843109a6135c26a85ef0db234cc45a84a31f1a21ac0979571099242da435c421025e132467f8d01200a55a443245efa7623e6c6d18da5025e273c26491b9218e05942a988650bde16021eac3d50d0300dc01e8ecc87ab19f415a88590bae34cc45a88b3116e226c45187e1086610c42ff84d710d60f5476f84d31a6622ec42488b52762175c25184210db23a3c4e78f0902ca0fe40db810b09923aec2a988650b02199434043d5856a34cc45a889b086210cc45b87e10bae015c68d932100e6042c08689ad056a34cc45b87e1264222cc451973907aa3efa435c8691d9e1b6476d486980ae346cb9c8073021e17b410f88ef0db223821eac2b51a6622cc45184a30e8a22dc3f093210c06135426b84d3116a226c9d885d7139e13248f8816507aa21a4691920090d322cc4519619116a10846d790c9262e19bc43243d58e8a38146a983d50f0a1602432c0912b39218e79786d91df121668fc88538db248ea420d1e10db246a241dc67309765de4ac686c70f7e1f0c31a89fb0e2e1d6c1db47e78976128c04d8a43100e171c60a42b58fce0ad22aec469025e3c1c9c340198032157241bc019135503fe00c80fe9063006464d410180320402415c0192af9088e00c822290070064ac347fb8032538a2d6c0190b591fe600c8cb68f8f0064a7a47b580324e023b7c0190edd1ece00c96008f370064a5447658032540a351c0192645124600c849083f300640fc402f803200ba15ac6a305691d663d487428ea353dc8bf474389461d0c1368b048e873a5445a89870b8e2d0a3a0c2931895049614682671d82373c17081252fe51cee44d85c08e671264508471f84c2030c2cc46af803e5a822eec25905121874adf82e1049a4c4a15ac2b522710e9eb6685d51166261a15ac6af00b23ddc15a82f7074e44ea242c6db22fd0e9e89c8733056a407435785dd0e7600fc05483a7050e449438f872709091cee01f80a92285177639982b50d5e00fc05485dd22851ce6bfd933f25091cce35780b905691cc62e795668e5722743a047278f9e4cb2391c119054a29c4101471fa272450c389d32d22491c1601f80d3025e2444a5d46ed807e034c09796f1132652ea373d5b12e391b9609784c88d8324cc45946af8d5e44d235cc78b0baa4f24b4346af8dc2451a356c17b014d051e41881468d4b15342e48580856b0ad475f46a3856a3afca8d91428d1b57dc53046818f0218da15ac7e7056914ce01a8057084222cc177852d9166177c45187452e711216aef9140886b1d34401441d851659ea15ad1430d4614b420e843522760ad433994cd0d1a016434095c10ce600d4251915504f60f4c52188070a661214b66468d8a5a1a8c15a8f412b8214b420e803522763df434685ff08661f3caef8f828d1b006429686730d46126434d8f890d1a3e0c3fb8cb68d1b173cad9816b02f64ea485442b58d4614b420e843522763ddc34682b5274e201c26e8681ab821a0215ac68d1eee016403680bf04da407415a861b22711a36ae0868c8d47450c296841d086a44ec02b86a30c361abc35394670ce609b41468abf0d721a9435686c1274e527440382370b0e5b3435d813f0cb51b067828f808d7300d42518f412052290c2ea90308d5f10d420e913b00da02fc80e86af04da0a3435c8f77290a22b235cc0571f0e) (q (ReplayFast.packedGroup 6 0x50dc0b5889110fa2344368889100ba56b4a1b95b711a6034c16d48d381260bd48638d310096430a468d0bb2baa4702448cd331166213498888a32e7208843a284a32c3222dc3f088b5276256b40b8817300ba50dc04785d7084200d4b2a94db05de08fc0cf950e90fb4314aea91e490e743e4aea92ac90db1d143a3844290c70204431486b8f621e2c59a4863aafe41323cdc0d32a121e6a42cd57f2435131eabf9256885b020415a842d232e3ba402e82f50bde50dc26386db0da25a1c2e392f325564bb4049804b108312ecb2e93a0898f0174a1b8035011e128c21088b3116e213445182ef0fc24c44b5996092e725864b2a8745044208fc43e88ff11a6140c37b84c7095a18c22f7d57f254d10b684b81ed8db648f2040c4a3056a10b42eb8d33116a22cc44d884d11460204047805d286e55c448a93112d662154b44816b02e608843a285510bde4cb401395d51e65020615a842d010207b469988b511364cb482b41ed9a6622dc3f088b3114622d444d85d7057207b43538ecd0fe3015c01b8d1b2e7201cc9a784328e3b56240d3807c8ddb55e4337c8cb1c7518064539688885b0ad48cb886d116a226c996923884cb1b4491d4081894602042eb8d33116a22cc45b889b109a228c3f08265085a023c02e94372ae2245498896b310aa5a240b5817304421d142a885ef9dae57547564551884200dc68d943905de53fc08c442d9136128c21090351d2e410c6808cff00ae00dc68d94392e7201cc219810b09a6135411d834b0992219480242659a6622cc451884d116a226c25184210be200f4996860308620994047805d286e4c44b5988552d120bbc3de874504424c5c467855111f621ec337863084cb3a9c439906683db41143689042810307b4216808100ba50dc13285ef25d21b7c93545ef930e020401e86a70e4e1f3c796926d287210cc98f94810ffd10b68d486df23bd07b60f6884084cb22d4463889b265a3cb20f6c08100ba50dc251842d130e218c13281a703da59bc30392e884cb00f4ac496770c0e08f493641ed834e21ac462973a8103425c36f9062805b02042f7802d056a07b41324447802a5652132d51b29f63e8a0f7c46d03dd07b669984a304ce11b40f6803d03df364c22341eda9f63e2a016c5ef125e0ad401681ed25163a120f6c0571a6622cc45b88a30fc25ce438e862f006a01cc11b8c851f4500b615a85ef1a6622cc040892f0bae21642f881ed0ce600b473d805d286e5b3425d8e8a805b00f445b87e1005907b615a8d33116a226c01e84310be2180c45988a3109a128c21081ed1906321c7478e7b011e0174a1b93112d662154b4493170d66154443d41ed856a34cc01e85f1116e1f842eb802d8946015c016860100e614dc0f681ef017e2ba41328b008c0322dc3f08057006e52bc22345f19a6600f454945ef81020ad430094fb0dda17ba223c8b51166226c45184330be2111a300c0810c023ea2376c6731ea21bb445989870bb63fda300c2b9056a0a3c24e889128d217fc468849d051e562c339809328f21fc48df8f0f20f600d43009686900712ec3b7880291a319cc33e84a311a20174a1b8901130e176c79888eb006e5d1a480c8b51166226cb668433097600f48ee48d19d4640fc01b947b118e327c84d4891912251e490b4891856a0a3c480889111a25bec91b48d187160ad4459884d121e0174a7988d0921f22dc3f082b51d4640fc84a8057006e2bf403985d128f654642f481ef03da2fb2480c28f057219f425185951122100c46889870bb6478c01e88eb0ffe222c44c84330bfe1a743c08ee9007a5954b9d81ef03da06bc0d583b291d7213445184dd26225acc42a9689044257ba468c8b311a2231c77448d189ba4782463c037094622d445988b71136228c3f0943908665864b9d86092ecd231626e87fe9123273c90447838c6a34a2376c05d286e5b3425d8ff0865f21ac97540c787f23d7a040c081065e0ad406386ed2a363e8a376c46d2a361e0c376905d1122273c8f8489180ba059444892552d5a22fe312955309fe134c45ec10b288d224624e87fb21b64804484816d110b53e410e48038976596c99384908ddb1e0c339803f093a024ca8d812f139e22044488165117a221445f86a301a61bb458694bb01fa0cc42408802917f1b8487e48bdaa364132449c6e1210522464e79202910f134caa9488580ba023c2eb84a30842154c6ad890902da03240058003102a20649d8884b1162211cb65826d0366134c163953c91031b848e347f18bb64aaa063c0c710de1fc4945888091071b8474848819d0a21cc7c7487fa4a61b8495548739a66569c98f432f81020cbca8d91f32a361b6490e4783aa36485a197c081056a0cbc2f78d330f061fc69458fb28f0722dc3f0871d263e1b64747471da5163e3a2f7d0d31fe90cbe15a80c7a8f2485c699947923e6464445b87e1263e3b8a040c2b50102031c33986a7065e3e2c01e8fa91a6622d4459889b086610c42f78f4700ba50dcb6684bb1f7517be39185858dc23d62217cf4300ba50dcb6684bb1f2d0cbe33986a7093a0cbc01e842f0bae34cc45a88b32762226c42688a3086610c42ff84d30c6e51a414b858500ba50dc48a931110aa231cb4445858f02024c1b285850b02152c2a9849109765c4c809458582ca2f32217c03d20a610b44c385c7085e) (ReplayFast.packedGroup 6 0x1b64ab3957128da4392013c5d71d4e559c0b595d5004d224644890a09127534491c48698b2a078c15a805710d2175c0f794d110e721cc83f486990d253448b1486983c60ad443485d703de53449594869a9a24bba41cd2891f591ff60f78fd28f7b00dca3d46ed916a22cc45b889b11461f843f8442fa5ce00b216dc49d092e4a9a0f7c987116e1f8445988a3116a226c01b8119287210cc26b8868805b0ad4016801905b610bc15a802d00320b6c0f7956b09df1b6c7ec442f83de13bcab58fd483df07bc21786ec8e4f1c9c7ac46ed930e22d4459889b11464cb47a1805d286e559cb448f9702d613fc2ac84bb0bc216f20f7c1ef085f176c7d841ef885e00f4353856d0946261c3de88bf116a226c21985ff1cf63d5424c867308da1a6c7ac87a91e920ff42d7826703dd16be06185ae885f3e643398f9d0bb6261c21788b285b7006421682da8d031b6c80142db80323eb4016801909de0b6c00c82b50d023b2c3de85db20051a068538f9a89df57047d14385ab823f5a16dc0191e89092636c8fbc84831b547ac4031893213bc1244019805a006416d82b50062090437583848ca71b7cbbe4385aa8e0e1415a447789e211b4097811d198a372c28a95190a890e1602e943724310c7e36f91f285b70ad401883850483090416d90f084831bac819803d0c0e51ec36d909e806300c435382b5048211dc18f88ea88ef1bac02384f100ba0ad4a1b831f1e664794097811d0f7a11b46e585c70a2a150218fc6eb0cf24cec02384f111120314097811d1b9654c428a846d0a89090637584f129c2064c33c933b0d4e15b403680c505722d74147828b241a090423b816d02ae2d445a7831f07fa5bb4461424180da0314147805d048250dc8f2403180620e12324c89320b90e16aa3904c80630e1401845fda0ce163637090a2870b0ad4278933b0cf2090437586792676011c278849b05ea0e14236812f29de047498d8cc51b9600a428a8aab0a8a164424187490eb6194c32685fd27e50e1606288891d4d0906353856d00da22fc2e385db0b1a5a0c24d858b2cba0bd432480c480634cec33c8031018a410c236812f0ce6273c98d8241198900c614790428033006401680310da21ff2018c019005a0ad401886d12fb20b6e36f82da80631b448ce803d0c0e51ec375909c803300b417a8031070a006223bd54721f1006624d809309e2011c37584bd0032486c6f18d5c870b234415a883923361a041c280b926750e162b68477007a0174a1b8f330bc20e14ab3898702da22d43768eb88d030ad44688839233600f436c805d286e49c42f086812ace261c0b688b521ca1bb644d91a088ef11dc304805d286e231c4c384dd0ffe2264b9d9439021a069c3764839a3d61ef42ed92fa806300c401645af882e2c42018c8d10b5e00c4aa3928f0ffb551c90e4031856a00c402e82f5286e1ff4a7d88d308ee17fca7d828f28e21a743d188391dd511de01e847691a71ef42ed8f3c8ffb0ad4467803111a61ef602e9437007a559c4c3807b02e222d4459889b109a228c218843326225a2430182210f7a29c43184031aa8e464401894fb20e63b6a018c05d286e1ff436c91ab1d9e48042f0803108da176c20b872b18851ff676d91af23ce47bc23685e1006234722d7c8d1056a0bd447d85af0ffa51e494745af80ba15b4a1b88c7130e176c38e85ff2486126c277883922ea16ba47dc2f52a8e23ec8e286d5238d23ee02e856d023250dc2ed871d0bfe47bc36c9201051e45d434e91e90f4620e2475d1b51436486a468c8d120ad234e2ed92488e57031c90083fd23e1012e0c98bc88063012c395803091a3122446888cf8daa233a468d1ff0dc24292467c6d9240122fe01a8057094601ec4c388b5116622dc463889b11461f84a3d94392c3201cc304974e89df1e8c27748398bc2156424d809327421244124c249297d1ff6a3c921c8e47176c90f45afa4021b6492440318f520a5c6df80311a1d046602b84a3006e261c03d88b51166226c45194390866111439495208097126c3d48838805b00b4025811909cb1b6c7d8402b917e00aa09cc4e5268612ec36386c90c7a19143e181390a8a16bc2a445f1825e4e12216c6d11f5d0bde36d8f58823300b47d6804b85ee1c8c15a842d009617c436f8119119a09123cac8d108f24ce2122c6db243d046602e8cab0bae01b46999567286e22d4459816b2762228cb4488d311d602e41338795231e401c08c88cf08da1ff41228ad691d757548d548d390c242da443c50d296517c636f85f1110d234606994df15691e5605c87948be3413430385f0910f218481a47238e460bde17b804a8e470ad42169057110e012c39188cd10c2495a3cac28b0f2921ceab8891502d621ca466c05d0bae17c401e8d332ace01eca1b88b5116605c444d884d114610c4988968915b228ba391c2b5110e486c36c85f1007a34cc45a87232b1d224602e85d72ace50dcab8816b25ea575488f488780ba175cab394372ae221f60b5887c89d713ac1be941290c7419c430c0b9119910b60f6923885b71b4402e84a3265a50dc44c884d114655e498896b310aa5a240b98221260257b44304081a86e48da025c2b5010210b443182db1dda3b8c3688891056a0bd4770816500ba3bbc64c809308ce012c19288871dd5224649080c528790b6e02e95ad2b6e))) (q (ReplayFast.packedGroup 6 0x261c2ea85c7006e01744a780470f9e2104a1c843309a617fca4087ff2cda55d4b2a810b01aa08dc31091ed264210b2310c0e7012607dca4983150b3f1c5c05183e08af700dc04788b5116614cc44d884d114650e4219931110aa135c3b544c1825a48e2217c1ef0492025c2208027033a10bc26094cf0af63b8c353859f2d0e17be2ea921e8b3f023c29991908af751e4260c12d10b110fe299971c885f07bc09680970882009c16d84c1087e1fcc217443f849204b421f87ff299e0b6c3f99253263e46fa21fc047139e19cc42688a32622215415192170c5e186c21f8abf0d8a1db4a2b44c1825a17ba0f7c57b025a092404b8441004e167c4c390532e3a17548518eab0256011cb7994cf03de1304820932120c91306a6784c12642411a2cfc0970882009c2bd812d0492011c2fe94cf2de604ac74c8581916a226ca1c8afd09a654c22bdd57f0c9115461f087ae825b025c2208027025a4fe4329412d8492025c2208027025a20f405d943d0aa215ecad7847b08ea02eca1e883d09461084b668899116612fc36d921f265a3b342e3808f006e50e421994090ade5e3a2bdc0970882009c124812d107a02eca1e95af08ea11ec2a896cd11321b6c90b932d23c515468298e99209a154481990551b0e4cb22a8c19d0b2a35acafd412d912204b4abf86df1dbe47cc2a8803700ba36cc6d791fb0b925c74053807b173a05fc079857a8aa3025c220802709830674216c5950a4657ea1f5cdc72e390f8625d842c8493025c220802707d6130412494d5093a4912124c4c107d609241f08f3889830fac12480970882009c26080ab0a774fe477644c1812e110401384c129aa12741f586d923f913061f5824907c21b6477e442f85b6535478743eb87d6025c22080270da25e1c124c0970882009c124957f085e1b4491d80bb033a128c6f2921d006e4164260932d0a5a226c4c3852f8b8e5022260c83d233910be12483eb8da21b7c8ff424984925e2c124924487c3011c44482491dde1b6476f4249a8f2092436c8047111226b2124c0970882009c09580472de62224a6891ff243a07bc98f919c83df128c40087ff0fc2226c45188b7287258644c384d309fe171ca9a416f84923ffa028c4170e562c42013c051056a05bc01683e1004e07ba1eac2931af107be69981ef05723d14459884d2af205ac98884a32d66397c4518d970bae0bd4b4488550e8e18bc15186c50e9609840fb804300da11b432e86610c421d741ea9347010e53b429d87c307ca2f7c6218ce306a90f563a5801d28061f0c1f598011ed907be7a280c31166213425196b31cbe228c13085d72d1211b40448b1f15ae14ec2978b2310ae2c6a028c2b502de34cc45983d5005a078c1f0802703de188c0288467087611d423d96cc83df01742eb81ef195610bc73e9567286e05acaea8e8a885f017404785d7094634ccad69437116a22cc0b5817102e6226c42688a326225864b9c82210e8e15447b295d51fa507be02e842f1d1a55c4a1b86731cfa3a2c0f786a2885f01742eb86a71a66224ca1b88b31faa1ff433994b687ab0ad40b784a32b520ad401683e1004e05bc1ea842f116e1f8445988a3116a226c2eb86a703c639ec7a586df0fe10f560b7802d07c2009c0f184a3056a0bd465c8e7b1eaa0f543398f4b157e51d43c0859f09a64d940b28f4883db3ecc3708fd882df00b41f08fa9004f009c0b782b503da54740f7c47b08ea1304699402782de0ad401381ed00ba32ac36f81ef109a22cc69941ef9cbe55e40b591fb2baa43220f6c16f056a07b4ac893ab03c61a9c15c85d7209a3a643768d3283db2244013416f83da009a096c6df23f1009e9d594cf056a04b40b781e3004e0984a67805d094656a448a9571116605ac42688a326222154151862f21ae503c43496f10902122c4f286cc804f0174a1b81ef004e3cca0f7c5d703de21ca216c5630cf612420b7d4cf1c2e0174a1b92e92ace05ac0b695d5222904b69d582b505ea10b435381e3299e41fc4498ea704c221a4906886304c234cc45d88491166228c45a93b11a4e349469085d7094610840b293c307f205ac0db810b01e611b4bd9844700a60184031807b088a04b480a88650aa65b2c0b785f30b021e1498b412dade204b45c483df0691224e69988b70fc222cc45188b51136175c02b87f1006e50e4b9c843300e6165e26b975c885b533c84b43e1805a0f8421682b527561b442cb82651a6622cc42693110546175cab3816b00ba50dc655889304c21b7c461828701720b82461d0e72baa49ca449c05d11263c5487d95ad286e05acaea92ae9127175c02e808f1a6601ecab39437116a22cc3a2816b02e205cc44d884d11464c44b4482210aa23aecaea8f3491231b7c824486985225fe241cd50906911ce612d873887c300b44348839005a21a47d6802d10d20ad430e889107c209847d788bf0512224a45fc6d91f3d0f862eb861d03c602fc45f86d911860a2412d95bf05c201341f0820b056d230e74181ef1f6522fe7eb81ef1d1d22467fa86d91f720a2412d889111275b740efc24d03be190c683489184b6334ca588289017e56fc17083e10ca921a69d5886911260ad4a6888910946108469988b3109a228c82b808f00ba55c448a94372622215488d816b0d6654fca07486990d2224c15a94d11122009c43085d720ae) (q (ReplayFast.packedGroup 6 0x19a40ed844114361e1418f894f0a0a19fc6f6925524ae1fe43ea9201056a1004a838123279519fe2828a1b0032110433f82b50186486c24c8857007253a437092b10ff643f242bd1c1238e1fe42f085db12d919fe2828a1b0946486c33988812d82201c33f92188a0b253c50d84410b2a21648d19257007219cc28282b529d253c486d45059436468c01c8ded08da006409a85e70ffa141404d8807109a55e40b58e310abe4d14b3896a910ad216650d812c863f19a40ed8a1b063d215eacd8a288f0b076c3c286688ffb12642f387a929221a6a3c2c01914363e8a33fc4bb00ba2134451931d2af20a8c0b586c7286a4ffa334c0190182076c3c287fd2ad6468c77980350cfe495c33992010cd209b419185048cd3128c52187e70cd11ff6ab587fd294a20fe3708f168ffb55ac440478583b6110401680190a33030470a41398d921b1c3df86350271076e28c81db0f0a47ca3f8c1671a451e16bbe876baa3647f239ad51b2ec914660ed812d0dc2546c28c46f3aefa3ef2378c0191f3d040e2ff81028a4f00647d841db8ca6076c2938ef30d834a2c77e45278a4e076c3604437892a186c55f8deb086d1b0636084a3097e1b8476e803904e21f9c37846c1916a2024b608ecc8a4f076c00c88831d05076e0ed80330ca6006406086a70946110429386f324da494ca33826d0d811bce02e94a523be46fca33826d293a4e9c2c9c2c128f9149e25186ed0a4e3414019805d011e128c21088b5116622dc2998809109a0bbc3f08d810b251bb62208d05056a00cc02e84a3054a17cc25f85c72812202468893a70af60b14bc045f3916a22dc40487e1274e0b149c942a5ae3a17244598a43109a0af498e41db8d4e00642518441005a06740ed8f8d1f72332466585df0a4d076e329801910de1a9c220802d033a076c37086ec83b7017404784a308424fc401a823d0a6620043ff96772e3a2134451857b263a3f24b0c817710ca0a942f981db0c621bccbc488fc8ddb00647ce467f8946110433f8e1d00661b069d3870f14862024297c52f056919fe00c86df1f65198600c8e8089c7163ca48873509c61982334c5cf24a919863ce94df0e2e00a43c146238dba3bc22c0d3f91dc515ee42688a301f113e63709248898f1b8482d442d848a486a0edc84d11464c4442a82a50be618c447c88aa83b31b04b8e409180ba0244210932d1132213445187ef2af24c4442a81db03b205e421644c1ae3a03e6abc931110aa5a241ed822101f20604af6883e885f02442518421265a226442688a310ee55e498888550cd205e4110842da602219c31843c18ce61f3ca3543279132228cb9c803700ae22844028073043e59b4251961901ea1d9c26e95ee85e720544528d82815f1b847984019815e54dc00c41b9a752034c2af933b0936011c0dc81bf01c6163c17994de80330f0421680af085e00641938253008e50042f391f31b6a13e200cc327008e02bca009049085e006405783c1064e094c02394010da2131caef84c1287234ec87384d303ee33942f3960b062a4fca263c019015e1b44217832704a6011ca00849b19ca179caaa84f1062a37fc939960b03ee4fca260c03700ae1084aef8d650cfe10ca217c0af078f19e424d8ce52fa20f1c124401987820064216c06d085900661e08327003202bc023940121ca131c0488047015e0c9c00c940120ce015c2518421006e1bac938817b2d0a577cae49677102a50e4219835b2f8a1ca409b95a4878302bc99d842f01720c9c82480af267610bc05c83270782110415a805d286e02bc37591fa885f0f04216c0af2676126c04b8441018a547401643c1815e011c9fd94011dbe0c9ebb98019815e011ca688dbf05aa126c04b84410492006216dc7f924a90926aaa950b14f6501a0f7c6e11e7904b6370921e816f1f3caef8efa815f025c2208027015e535424e847b08ea02dc093812d0492011c16d83271a4e253c2e381d5039a0f8c0f743279a4e253c05b832708da014c042807b0c5e0fba16dc127129e5b3445989870b8e596ca2d81d507ca07be2368084815f025c2208027025a07bc12495af017650f4055883d0d4e06740578f131c5638a416d907f2386177cb4385d5256902be04b8441004e04b40f782492b5e11ec23a80bb01560ae402380af20ae00dc02b84a30842023cb6687ff113222ccb369655287255d4219898706b61ca406485c7026e003ca0440af812e1104013812d03de0924ad7847b08ea02ac7538f2d2d9a22cc057898683df04b412486a7012e1104013819d008e07bc02e842f085a4ce4b1480a508ea11ec26085810af6261c2e3945b2d9a1ffc44c966d2872042c26981d501ce0f041b089448b0358a4776442d83de0924217842d0ce6160431186611166366c4c34661909a5b34abc8481097605aca078eeb0d5a3aba311c0970882009c12494cf025a1a9c0ce857b0c46261cb8e91fb006e1d9ca1c843329021ffc99091988b033ba404b8441004e10b412494cf085e07bc35386230b02261c330926b0d9b173c9004661806e1d9c3709439086652043ff932123c5160602396f302561602311c037139e0924339849d00ba024c25d83e10f9e5b34a1c84330ffe134c2ff966d0c6e042c310cd9d01cd10b621781ef025a092404b8441004e130477686a7033a15ec4c3971d0baa4bdc0ce86a70af6) (ReplayFast.packedGroup 6 0x2134404887b11664f6c2b884be836f110415a805f04a6101428c8033094606dc18c826d274e290c2e4823323bd06de046805f057206dc0f8c03300ba023421093a703e2201c404874505de02ca202c40527f20c7a202d3f91a550fae0909032863300cc04681db0b925c741f58d1b116a1994085880928aa36149c290c483b7365483891de836f465c34183ea82734644090c05f05720c6412981db024200e400c84a308ce04e42ad866904da09fc0db85812e3a12fc2ea859d0b4a08dcc0490712ddd06de13682530a5a48e209cc31908ce017c12981db024200e4220813904da09fc13d853b056a191c0b185d72b9e201c406884d108e4c4415181b70bea3bb20dbc2532a36099c022920d30120b7c1fa8405081606dc08596468c8f09fc774951b247114ee12993f90a7617d664c907082730c640ed85f52516017c27c80390136201c4268e5f26220a8c233825304ce60243238139247e1b6c92146478c8e491433fc6db2491191e368978a8beb0c64945805f08820ad49fc8eed08825e7415a45efa8661b1a18cc1db0242017c25183190ab6485c2c085ef097d1696a97825f02ba15ec3ff459d811a128c21088ad101202642b8887b0d561aa49888a031f91160604685f50a650c6602f81db00ba048401c84a30882485c21685811e3a3b8c18c82b502c653a4a7390cd02d605d4aea92188b0300e404d858108820ad440488b51a6514b66e990708467015c403880b11461f847e493930c5e322a0edd04d2516076a09cc4bb008a29bc233813883b7443c82b413382c606742ca81332e26153426987d10fca16940db84ff11790486090805f03b609fc17a8441056a14b42ad82332b82286c77642338ab600643238ee304ce11b4c04826d04663c72296d56b2099076eab581da89f33bc436d8eec83b700e40908441056a128c3918a42824313e4ae084f900be076c15c85810cd209b424c85e702423c7227cc52d08ce13e2296c05f03b60ae400c859d0a5a191c334c05d00720234210809b1cc6527440384dd047e08e442688a305de4c44abc885507b603cc3a28a7e8b3b167413f921a8b3b017c13380bd0072006404d8807109a4c4415193e48a5b00e42518f1304fe57fc3688a43100e3c5442688a30fce55e4b44859d1e2113e612985e7277a13b427c41db80be14b41298039094657040ed8d1300ae420c36a90810ce61ff4835827b148652742e7823720fa10043fc452d84a6146483f86db210514662f393bd09da119c27cc61f0c1e008423fd3f32839076e9fc95c11d39017e00c844103b6017c23f802d1f1a33240ce803d09f23d1c28c8fb90cd23a0c90085d50daa14b44c34669803248042ea86d5130e3efc45a88b30ce6226cb6684310976134c7dd974d0d5a3d8228cc0190cd2146231cc6730c7119a600c8f8d0a0a13e231cc7b30fee18e2301c5e7195d16fe210867e89f300647de932d1e8e54a4aef87cf1f7511fe02f81db088211fc6c08d7f09f219f481a85bf23525f04ab182b5216e57148d592012bbe173c9f6882909a65d3476745bf853e11043ac91f1240205840ad82b5216e57149d491ab02d61cc227cc47f03b6017c8d690352a1a1bba23fc47f00be076c00c84410c061bbc13d91f10eb213e415a88cd0b7d13e60ed847f0c06017c377827b23e206740ed86ef00ba017c90086d509f2558c2ea89872ace01ec45a88b3113621342bd85c1262205fc5178867260113e63ac84f88c07017c824447f83b6245c02f801920ce21c4377405f80be1b8429344438032577c3e78ffc83e700647a2405f8dc2017c8cf40c7acd6202c3f08807114628b43fa87290dbe11fc12f405f80be1b84a528ef080bf1b640ed80c700be110c0f9839f053e1b8415e9311109a22cc4c3857723c507ce0ed86d9018e017c0f9444383b61b64063805f0dde07ce370904680bf128c36f82710dde5b0452986e121461fd440388a3101e213c4a7805f08820ad42eb909a80bf01dc3778a2d0946294c01d86090c0617fc26985c7094604d423681bb0a8213fc2228443000e017c31787450406197447b823703e60bec84d90a509aa1724478909f1e4e1d7c3c1877a818f076c06386690e861ea437082ed0dde411a334c6df2335031e0ed86df0032110413886ef0dc2428c3a187a90a0a0ad406385af88da16ba27cc0190b7d076e33484f903b61a14945977d24e91a1627c89ac8cff21dc45195fc8cd347cc27cc6d903b613e2282d4f1093236ec124443780323e8a0f6c0191f5d076e0ed91f3025a076eab581ed03b6194c28290630ed6110421b82b51a0a1b0221bc94f08ce10dc3348673204e125430d8abf09e610ec00980170f06200c8324669a06a00e400c84a310e2148e2918a42886f119c2e4854d0cd200e433f867328ce10dc136952d11bd19fe02784f502565c7451e88b50d0a4392334d28b2359141628286530e6914160f686530a0a529423386e12a2a3cea282c6e1251647b218fd28b1db107b60ed80191e9607b400c95c12c961bc20f6c1db003207b4378846700321b7c4a78669063e14143399027092a186c55f84f30876004c00b878310063d4a282c0192f350c7e2338505063d19a6a8d8f548a0b119c00c85050ce63d442a685c9086e23643f0931f1105141600c8ff31d1a108c98f431f80323e647ca86730a9a1724409843683b7)))) (q (q (ReplayFast.packedGroup 6 0x42ac1078ff10dea1cdcbb1414381e200b40c08289001e19cc05380db006e07cc22082b50032110c7fe9439086612ec26985ff28b604ac38c830f0d3a1efc6ce40f1805a0604144800f0ce6029c06d803703e60064aef84330bfe51c4b6688b32e3a261c2e78ff6814f060422082b50032029c9fc8e8c814f003c016818105e207cc0c0825308820ad40168019014e33b47468ff3017a40042ea956702d65c14093940b0395029e0f98181001e110415a802d003219cc0788e89014e08cc74540f1851219cc0f480bd04b21bf4383965b298a1ebc0a140a783e6003c33980191d12029c356971d02d639f445996cd0902503a06dc019005a036c0788181001e00b4178c6730e65036e0f982f100e60604007802d0032128ca6e867305123f4406d8fd31fb212ec2ea96cd2c49036e00c8cd70ce60174016971d116621342c396cd2af251fc240814328e205ac7b2876d01b60532178c181001e110415a802d00320bcca6e8cd705e10bce7ea82271d190bc6a6e81e91d090aae00c8f548493035427493b2848304d4021826108da111cbe2422190ca3cfa101c5c90af907c63df945a83db16147a341818032149c3708f9e828b5fd4178411389ea5d0a007c0191f5e003c29640f1a1623f52067c6cf240101ce00c8fac801f07b4016867d08820ad40f184a3084205140f8805703020ae4120808f118a10dc01b973b00e60d6c26e8899116650e421996870e520bcc09b800f098a03c40898821104e208c06788f310ba182c26d866d10c907c601681810cc206de05e85dc8303006445f4145a51200b20a0c61d2799048e00a968a82433ff43fc8ff681f30aac3a981808197126427895db049102462e48a4280bf0514abc402d803200b40908f8a805b06dc2208121005a017c07c81f1028200d404883190246023c02b819d08421794065842f0f9e0e9ca1c84330ffe22cc304973b00e6261c11f81e50baa0d62065c5e5006a024418c81230cfa165402b819d057200642178ff70f9e0e9cafd943908661ffc2b7857705e65cec03986e3105e571411f890d1ee620940658112828303e402f8121088200b40db81f10122126401a83190246149c31c81ec8247050400c82531eb232e40918f56828316540ce80191ea20504afd40918b2a067415c80190a5a088410180911fe657ec2ea90008407006410142218a5a00d402b819d05720064210856d0bc6088404780911ffe1f3c1d3943908661ffc45987292e7601cc2058986844300647aa8f570db61c9a0f8c0f9036e1104090802d033a017c0f8851904420e1421f8253033a10bc21dc61b092a119c21d80170026409c27986730f06200c55f442f8032128c6778cf1200610bc7fa443f8032128c66a8cd11fa2177c25f85d51fb10e1600c82532b820e1466b8fd90247541c3fc812325fa1002110c51903e203e40db8441024200b40ce82210032128c1f58ce719d63fcc800842f8bbe175425f43eb803213921d3c4bb1829088612980190bc608842498467277a13b430f80210872005400986f5183a0bde3408ffe844300642778fd483e3048400c81f104070bdc7aa41f1a5163d2a0a0c5d51eb103e62208121005a06740db83eb074e080c0f84091840600d49968899109a228cabc80f9085e05040484203811e00d402b84a30842577c219843f109a228c177853b262255e47e49619130e05fc0be87450442168445a88b710f61f843598073040608fc43a443f806a577c21994390e52023c02b84210ffe22ccb9d8073130e5c74205c23f03ca0d661798359001d0e9e1f5808f036e1104090802d033a0064251840b087e3fc41d38533097e17547fe43a780320e9a21fc1b700be1104090802d033a00642c0859d087e3f4400c819d087e3fd43398abf28ce128c81384e309e6173c9b484bf0b0e22ca21fc08f087d16762c0808f033a006425184e30b9e1b6c25f85331fe5138e00c84e3011e067400c85331fed160600c86d509ba22cc271d71d1fed102e090801908163f4c27195c11ff1138e00c81210db63ff2205c40b0882048401680190b02126412995c1070a335c33987fd0492094c33987fd0bce12642af84e32bb516062208121005a0fac0db80570032128c2c085cf0db612fc7ea88b32e0e2134a3f8f6e8b0355ac7ec455b88ce152229dc84d11461834abc440b8242102c00c95c1204914b600c90908a33048418c440b8da2048400c908e8483006412043eb824207ca1d3c6d51ff90c7e3eb8b2686330064765423389760e9c74841f180323eaa0dbc05f08820484016801927f23a02090c05f00b2048209cc4a3100e202c45187e1113a3f2412f973b27da170410f835b0bda1ca44704121827206dc6828121232255ac8cb41b780be048409c9191036e07c4119831f2a36477c16c85f1218908ce090805f232207c418f951b208507c6695826708ce04bc223938683b7058c01541b794363b32015c05d033a16540154139824204e41f5805f04a6110415a81b72e4214640f884a300be0ae4205823304da076c18c8d8525165714862440b806601740468421100e2024202c8a305de3f243a280b28633366483891e4846700cc02e808d00be0ae42518421274e201c40482ef0466367c05941f188820ad4046805f0572128c21081f104da0a048cb86d10b4a1b6c34182372a2e0b7c1519311102a) (q (ReplayFast.packedGroup 6 0xb40f18dfd24da37ec37780b30d161cea045c05d001e1d9c1cf85f30dde17044c382c529025e02028c00f00b2003c03b805d005a07a4028804d10a637f49378117115a2314136889b04be55d411b90aa80a3003c03b81e900ba00b433980511bfa013408b826d28e20444b6682370ffe226468a40518ce61bbc13682c528e20442013c2350122003c01684a32ba604e40ae808b004e0a1492687ff0fc2231442688a3116e1302013c091046a04e402884410946003cae982b501e200b400c80c10436009a045c00f012208d409c816700a2110425195d3056a01740f98e0d1c161724b8e8c3b1166022c45b421b8db21bb209cc00f27b6090c2c9952e80a3128c00795d3006601740468421053e558c155821b109a0bbc98881390da21a2c028857a82730b6c15e8138846b0bc404880f11dc6003c14f816701e20bfc770421b801e226445993ed0aee261a048c21b242e003c11a821b01220ae401684a30882574c15a824302ce057483582f32019090e007803300ae023401681e309464f6c403880b1012228c3f088b52c323f249c980712e3a087c1ad80f50486214447a934d0a061bdc2a785bf0c6108d610d823381e23b8a10dc091042301640074139801e128c10d808d0ae215dc2ea85c927da226445088a30b7e2014b0c8fc904be5cec07a821f2bdd024609c907b0272003c048821101e211040b18167056a3c048f881f300ae17ccb8e4211849204e6048800f0272084436f91f102ce418a108c211027202440078233212e059c9064233801e01dc1199063001e00b40f18181018d08ce00784a302ce0aac16d91f1058a15dc12f941f27d9084609c8091001e03c477481671dc104e6329800f2c2a03c401681e3042204e47744211801e585440488b5130e175410d80f11de104e611a8138804f04ac01340918ca60844188921701e2003c00c84a30882058c0ae82b51d3a00cc18c8233255a092c0484319801e00b42518293249a1f8445b84bf0baa0bcc87e4311842203c4007802d00760bfc84b82931a2e2284402924d015d0bfe007803b01e200b425184411482057415582b504da345c4508805249a3abc179c12b2ce90bc60788ee885b7015c007807b0e8a20a2155ca2d0aee294a108c211049321fc00784a304924f6c40488b5097e1754841424981e220fc779421181e2003c01684412e7e58542698809116a261c10897a7056904e60638138815f02bc77c4235801e585440587e1005a078c02b9393058a04e210dc4a3001e585440388a310da202445a880b113a1f84a6c973f011a015c11a856a84232904a518d08827b12ec1bb40f1805a4b9c09e800f01e20d34122402782ce05740134143861e593a09ec65301e300b4973800f01e2050c09e41df82ce47c2078c0f10d4e04f4220802d05120964021861d03be084209ec8cf01e10486142812081e30464078800f027a050e02c921a827b00b414482591ad904b6278821a81e303c408cd2e7005903c608c921b023203c4016894f09321874324812d24b237b433981f70d361e743d1871700ba00b402184410286092415a40898112389c09e411981e2003c15582db0dde046463f42dba0ae0aae078800f005a128c22082ab240247fc30e849928d209b452985db05b50aae0078759005a006422086e105560b6e12082b4855748440ce83f90b5d08ce0b1815d056a571487c40f181e247cc078812c83e7059c0ae90e92415075e130892503ee18745d38043052626fc3a093cd21565774188879f010e1c5c09ec5290a6a1342078c00f088204f40eb926d20ce03c4be082b483af003c0eb86ef057a4c4440a889b0b8217fc11941d78b1a04f6007803b005a0984021808d084218740f9805d053e1bbc13690ab0422075c11982ab109a228c3f793112af22154151816b027a18bcaee9471029a5cc487342ab801e0a7c44c88b327da261c2bb91f88467003c377802d04c20af49888817114e36f20f9c4c72091060613a920882df18741ea41438faa50dc16d4119a93200b2078c00f053e00b4936956302ce43948f881272ce90146aef85c0804f436cb3a91f0801f00b401390b102861b440c08051028610dc0f9805d01e2009c2b6800f033a0bd401681e3003250dc0b78119006e23142ed871d00e20c9c08681a7287255e4394866e82df32247468e8b093200c4508405187d60142039c2ff0e2d0146016802700a2328c039405181e2009c007819d05ea00b400c8441018605bc119846d00a108ce236861d04c22e9c24c87a9052626fc053824d1f4242ac18886770cea2504511864309a21624290865e83db1ea430b41e98c3a00b20e8c4991921050e00c8faf01e303c40a18019001e0174a1b8faa81e3050c25d80f1003213940138559001e006480085db130e18b4459414387d603c41554121ad4a0c3c79340f1804e15b4007819d005a006424c867301e21874a4580a701861cac20b89610ff2548c7dd86e1024103c60138499005a006430e948b03d9036e3d48293061e0f341e783df0711029e14981d0804f1104007819d004d003e1f580db014e07cc0c0800f01e201cc01b802d0ce60a2424c948b2cf20f042ff879d0b6503c600c8fad01e200b40c08289001e19cc05380db006e07cc129801902861874a38869d2cb65b34a2d876d0ffe226445996552872261c11b84d30baa) (ReplayFast.packedGroup 6 0x145404289fb0a8e15a40df940e828f0f844fd946881df1fa45c640b78ce60f844fd81470d350286050800f20a1028600791f7014208cc05b892f280a157c24c800f0bce582c71e858f0f3a537c014937b0d2e1e0c6e68a22816f08ccae08057001e19cc66e8f931d0e336c7e780b726423dfc07787fe846753c405040b7893219cc2f387fd29225caa050c057016e0284ae0800f245e003c90a805d001e0834a3f88170fc2465400780f1a6423b9a05bc499001e19cc3d980931f4d028600786730a0a02841368323240e09bc89591d5217e476c0ab85d306f1028602b8505001e110405b917122163fa40b6803f1b7e028205bc67300ae141400784410106028419182971f4d02860c9802d082e2b045de80c3014211da041c1750739015e02b80f1016e090404140f58902166c36440f180ae020c28280b7816e015c041800f1436485205bc057010602dc007803b012e1c7c895903d29d253c485f40b781ea02dc02b8083001e44f4b60880d108e201c42694f10b2a003c07890112dd2424a07ac0b704e2078c02b80830932025c007867301ea45c497083ff03a616ba07ac499012e19cc3d980c312ae39a414c40b780ae020c00780b71436494205bc00f00ae020c05b914b01ea09048d340f5801e015c041906100ba12bc05b914b093219cc0e9920704f60f4c516880709a6228c22284ff0c0502de24c86730faa1ecc93380b7234e1874a34906104da0e3a05bc67309321f543d9926720c20174a60826d04f60c8c9034057801e47dc0078057016e08ca059d4951001015e0078ee7046602cc10880570932003c339867d0d4e074c90382752cd6521caf58a2d100e202c11d872911461f84477973b08923f2407a84ab119508ce0598211001e570490a40b3801e4a2c119829f046a3b9c33e86a70ada003c828913d0166058cb9f952f0b2e516214fc00f1dce08cc353928b025608d40079195001e19f430e825f20a2481c0b382752a7654bcb9f976928b1097e1498143005234ba122c4f7061a03a2119d28b001e485400780b7a9123b9a041c00f23ee020c108800f025e091400e801f00c202dc13a92070286465205bd51b001e0a7c05b8807109a4c441518dc9086a201c4269311054611b441d825e816f59ac04e8233237a059c05b425f801e20349989195245e48d430e872104bd0a7e236812f2a36003c83c903d2cd6187413087210b62203c849920705f6223c1fd878b02ce0eca122c0830489076e9e58de681070844b60880d2662201c426803903c6076c041426b81a652ea12fc7f1240d076e23680410ce6003c8288dcd1b9201749889579054605ac0ed801d00c220ec91a922f0fe20ca4903885f21a1076e6e48dcd20a20104ba98255049648bc19490d1281e00bc240954500a1020eb608807109a11b4020812f012e030c04180610422003c8288dcd1b9244f498881db054620ec917424baef2179425d846d025e095402886350c9a15242a384f70a1a1c5c9e585630493062c4824245801e5ecc8ca4243801e47da11ac00f242908ce30e861b2379086e3fd85e5030e04e2108c00f2459083600790d083e7003c91741e987fe17640d941478f5e515c380877a827312ec23c81ff120a16f47b187bf0a0e4f2c4fd865d0cc618f4bd14119801e3e9a089c0330651044668895cf215103c602e800f29e6242488540ef80ba003c42696cd29e612ec7f440c782da051a05bc721240d02ce2e088a110221c6cb1b922c812317341bc408b8b5a083203dc953058e2582017c09501a600ba028d08b0d8d00b6903872b2f2e452a007c119001d009e095811280330a4ca34400f801e0064122400f80320144045800f004e486a007c00f0066015c046802d03c6128c21088071016202442688a305de1f84988886d27260b040594027804e1264045894f0032003c028802d09464e9c1368091097e171c03d80b71422565c12d8499142218746f48708816f009c24c8019016e00b203dc26d0db21b8413a807b242102de900861d0daa51a492c4091801e4e9c0198057011a00b40f184a3084222cc45b884d11460bbc3f0886d2c4d022e00c904c80f733f41914019801e01440198057011a00b40f184a30842006436f807b0dde1a2c2e088991136101203dc019001e0d344484019801e0164007808b00a200cc078801909461104060807b116a528c297898680f7003c404807b2cd631fc007805111362024b35826d0066345c016408b8422022a03dc051001e226c2e085ff27da1ca4404966b04da015c013856d011a00b40f184a308421264aee869f121619942e3887b00f6130c983951f09b5022e0458051016e0244028800f016e2024b3582ed0dc21b548ff40b7801e00b40f184a310022294a51825f2e7658647e480f506b6087c135800f1002097c01681e3058a031a048c08b001e2024b358091241a09d48334091801e226c2e085ff101259ac1368027093251a2045c00f00b2003c01387590bf9014611980f1001e022c02c805101221b643688efc81233ce436f8efe80a3003c028808b00b203c437780911dfa1a2c05b85c0812303c4b29408b801e0164013800f0eb20144078808b0dde0bb437086d51dfd022e013800f0932014401680ef0ddd0146007805901e23a6c07886e11d55009e0138091046a485c02886d901150146007805100b2))) (q (ReplayFast.packedGroup 6 0x22cc45b8809109a1f8468880b1263a595407983db047203e217cc13b04f60164925904d227234b4b4342978fba2cca13dc13b010a09ec74480351ea20154a55924b05463f44b348815102e226c3f08433289a595213dc13b097219f44a78673052e0c4418c924b0c7609ec1f783090c7632e417c85ff2ab61184a69836f0cb10c6602a831929560a8cb3488170fc25c5ca108fba8633492c13d817f02ee332c664817c8623021409d84b91cf612a4a55863b054629843db97172ab611847458053188a17242a6830dacd213fc6ef4297852e04ea184d7171ea50a5e25c86732cb619f44a7823fa72e18ecaad8461047d0836aad8067041909ee7a5827b2e2e3f4a13dc055095219cc9cb82a30dce4c7211fc2af2ca2083661b92fd0eba32ea0bcc15f126504ee015813b041a5b0440587e1010a00ac0bc93f105b505e63708f1e82ef108c9f8413b810a00ac7d2813b04f605dc92e92c302f2016494941798cfa253c21d4177810a00ac7d2813b02ee01dc02c8ef520be37c486e830706e236120bbc08500563e9409d827b052e19f44a7817720ee10ec8444177807219f44a786a7095201541848d8502ba201c404952f29ce20b445a823f047205dc0bc94652d0e1754371890d103e387c21d8e3e861319f44a790f30876440a14bc67d129e3c6c21d8f0a84f700ac13d829700b2497214bc4a50072172414b84bf00b2290c45b932920bd09ee252802b007219cc13d8f19210e4974880929300aa05eca73815b192e4a0a13dc02b007209ea14bceb313863a7a13dc5c9094a5c7452188b504da2024688946721e504ee015827b0276016482f925d24be5f04ae282b4827701dc09d802b00b23bd482f925d1be205f213dc02b2516484a0f2c05501d905fe0bd85c92b6505f620f803500aa023c2e4971d2b6622d445b817d02fe226c3f094390866595426a823f0472079440e4085aa8602120a3c845108620bc42696428267118c9b74125800a539a05bc0651489021608c802b209e19f44a78125010a1274049867309761fe4b2d84910ac2051c14b812f016d02160928085007e36fc0994085824a00fca0b827b005602149129205056a0c240b29222861317440ba93c3108e22e4b43427b80560494a7d91f4824b00ac8c9802b209e0494015922b0dc247d2099c04108ed04960158085056a19cc13d94cd061204940b19222824b19cca66802b026619f44a7846d04ce60240924133807202644069331108e201c45784a908da0ad4a149223244a04cc915427b8056021418682b508da099c13d8fa506224d7c3fc4311895200e404d8807109a099cba994f100a656aca799102861b0214184802b24460ad401c84a92b410c260158fa4860f4974ab890dc84f7464c13d8fa4810b00ac04294fb2c7a47d41639220810b550c04242ffa40249942aa9266855705746169616810b1414042424b9a6a469413a91b2841b1b847f24139886617fcb954085810a04660159220810b00ac8c9802b2a364fe47d282ab0232021492e86e1258d0216178846d007619f44a78673010a09b41388df324020bfc2ea90dd2c2e154c0ae8807188e24cc3c087e524be1a842f28139041a06f45c54085895211b433e894f2cd6201c42683070dc23934042910702ba24cc96685e5049620ec1519661263a05ac0298a29178e4d72042ce4d01090c1e01d852285ff37cc042c67d129e021208cd2231f4a046415542f1a0be0b6e370908c823334d4b358119058f1b849154119901a4cc433e894f1be647c490085d50aaa1e2c92f95c302324372155d24f0dc24a6213dc27b24090a7e25284a92111046e026830f02365932101c8b52762080a137c7a90c7d092e0c488868477057c481423585260c1a0f9c1f31e9d086e99986a484231a643b78d9c841b19cc1258598823311b410d402b841a00ac08c94fb125d083608c849d2b5e00aa0ebc46d03ad044e02e800f00b243d4786811325390496133846d024a5d4c097806110765fcc16983092f8d06fe02c929a823306fc08c41f380b241e20dfd28b0056003c078c0592429031e2e99526814312bc02e80c6805700aca6781be812304ac12f405782be3da2015c00f23ee4a2c0079195242a0284108800f0ce606fc24e80570d46273c220802b01e2109c903809309761244048854b001e3b9c990923510021e2c2ec96c481e31274339809309761244b2d83e12ef2273c023812b14d627ec31b94570c41015e05081bf0056084402b892e8123003c89e4057a516003c4e7804708820244828805703e5024609580d304d6038c19a83330eba0d8c035802f275e551432d4057801e481c106815f232a24cc3ff80f1242900ae0508091001e015c7db89cf240e084424e94d5229605946d8846d025e418401592672ef202da048c0a10ce606fc049849d139e535404887fb0e2a2c3407e85690ace59744fd863728ae0d92048c00f014206fc4e7812f01225de46e480b7812619cc24e84bb0922596c1f0846d13f602dc31b85ab0aa2515c3ad85448123003c0489050846722c44224091837e028424e94d5001e08444e78427245e003c4e79207093a5354048913c837f015c08c4085825e11b40698041043628f427b84e7010a0df45b497350e2e0e04b2386352796298424096a8810b034c097804101c628f4273846d2976546419a8331076e) (q (ReplayFast.packedGroup 6 0x1f6c59b43198fd21f645a04311986e55dc1a442bd858a0af45694297852e2cd2186c9e5045d08e611c87eb0fb62d02184cb0916260e4459a413b82761de41bf82ff8462324a078c40701e10ba61748fb685e32794b6c841a85d30bfc92842e78fda1f6462941d5839a29d40ea42db88b2147c22a41818b9e17547f8818124d50b1e2b19760854b13dc0734299809a0254069942f26f909ee3a794ea84e3034c9ab815084971f6c5934239962a1f5c58c422f84620ac436441b98372481a07dc37501f60e441d08afa844b015c903421987e20fb4364420382ee48420e9c5170a56114a0bbc1d302ee3fda0e9c16702b644620dcc9a323e1015ec0180571fcd064605f82e682ef057c7b94139855e362cac6411997561f5c5d740f3855e56341f282de81e337d461b936e810b50a43a84077810a046403b80930ce612e4078863b14c20fbc3e340f180ee12e431d867307de596c07880f303a503c6129820c810b00ac0bb9193010a05dc0158ee501e201dc0bb802b0322122404987f9053e489409c82db047a00d4b3b817b219d04e686e905f02f604e20c8c02b02ee03c403b80930ff2122491282c720be0154a1b81b9056905de03b809301e21fe410c41398d9a56ca078c077139e04e401580f1232504e603b89cf01e204e4078802b244601dc0bb8191093a19cc04984bb0922152c3fd80f10056481417882c721ba48040af86b8832312743398093097612441f0828f032105de078802b044a488c03b802b0ce605dc30d8abf05d21e04269922504065c720bbc02b209e48940bb8df11bde05f49274225805603c401a8077093a0a3ca3485ff044a4b0c84385b525261ef421982b501760f2a112c077005603c42da904f242648946e08dc502fb05fc0be4219893a506c25c86730c763f1a09dc9e52db20e0a078c13b01e201dc0e9c093093a506c25c8673295618ec0e9822f00a1074e25c863b14c211643bb84cc83231a7c9ce954e827701dc079c4b90ce6024c24e941b0aca412a078c077012612e4339849d051e506caa7876f273d02be1f893b480ef02bc03b8118815f12e4339863b07de52ac07880af00ee336c25c86730c760fbcb2d820c815f01dc05784b90ce618ec1f794ab01e30ac4034955a815f492c078409b8f1608741fe816b205a0eba03bc085005619cc03b809b01e63e4476880af2b8246ea057d03b00aa126402c81d3234a092c9d3949d100e0b040c8409b815e026c09cc02b010a3b9207cc17502c2031a04dc0af00ee021404d84b90ce618ec36183ef2db61f1a04dc4b9015e01dc24c856d0cfa021401586730d4e492c31d8a6107de1f1c04d80c100a225d407c82190c660e2c3d481d311ee25f477988e70dc21e5a07ccd350532255a057c02b015e3e94079c0770c7612e4530867307de1f1c00d955a815f01dc057802b01e6570490940f3806a1264339805901e502be03b80af010a030425c86732956492c31d8a6107de03e43e382b1044a254c11e91f281f300d424c867301e7074c69a93a71016227409c40af8bf20164a55924b05463c749d38807109a33648264077810a01dc7668077005602bc8e58f95006640fc07991a929560a8c66c8815102e20243f093a7058a5952079c02b2396016492591be815f01dc01580af1f223d0c07984b90b92165402a84a902fe56cc25f8f5d02d622cc426966905465bc43e4958c81e700ac7c897171f2d02ce254805500660a92057c0af00ee00ac8c940af80ee02bc05994ab24960a8c81c86e719b102ce9259717238102be0198077016612942e4971d2ba6290c45a88b304da202444d884d27b63614a1c843302ce134c2ff94ab05461a74aee8cd9015d02ceb8b9198815f406c802903702565874a994077810a04ec13d80770166492c7878059015d02ce059827b00ee04ec07980f904e2173c92592aa81f352ac151823881e701dc09d80f304f601dc09d805920c60be4a4f40b384f601dc09d80b300aa5c5c07c4271ad0e22cc42694ad19b103e692592a500b2527c93540f3a49641ea059c13b00ee5c5c84a407780ee09ec09d8085016603cc25484b901f217242a694ab0c760a8c53087b72ab61184029830d188903e625494ab054603e4b608807109a0be498e40f9ae2e3bea079c4b91d3618ecb608a61100e1edc45784612e2e311475284ff094a57d2059c085027601dc13d809b80b2492c771407784f604ec03b84a50b9252ac151809b01664c2c4269624816700e41388a42813717242a694ab054612e431d8a610f6e00e433983ef249612942ca8059209a01549858329102a2064866880911ca026c2d4826d02d6503c9da954e80ef09ec09d84b90cfa253c33980f901e6175ca55924b0546596c03b8309016608e666c86ff07b101de9258077047103ce07c827b027612e433e894f0ce60c64a55924b0546596c07983098622336440a88092d82278492a40f3833a1a9c07980b284e309c482440b3ae2e0c24059906481e712a43cc80f2863303e413d8039027652ac92582a300ee08e4ae78807109a3364188d71720f901dea5582a300ee0c44b8b902b1ad21bfc08b43118072573cbe0880b0fc25c5c184d06528420be6029955a81f309ec09d80f90baa01649259717256108e6b8b916081f304ec13d86a705f2067492582b900b24134079c039095201545ce9687116a) (ReplayFast.packedGroup 6 0x4e64f289f304da29a42098aa90a4a4d04b488123066a0dac3868515022e04e402194ec8273030417880d5010e2c1c2a197190709045e2e3815101dd03ce03980770c3a0a24a588cd304b651c4aee97f1078604e46f4804d04165d5432a87af01e606243b68a8481e701dc03994b119a60f0c1cf4089868e0642039c07300f74a2403b407380ee01cc03d861d04c25d5c03b81f70cfa00ac1bf83cd0c3a09846f4867309321a6c3d1879d0e2e4fcc65194cf048211b4061808881df02bc0539212815f0a7c95d84b32109029e1c78fa52cd6294c40392bb210a43fc112893281174a449498fcd24f24a541ce821b013901ee03b861d00e6098403d9756810f4a44370924e80f701dc30e867d00560dfc1e68073010e533c03d82611bd21c7c3ae875b08da098402181f7026a111cb2387c101161c5a043c0770cfa00ac1bf83cd00e6075c03d82610c3a533c053872f08da0f0405780870d321542043c0a700ee19f4015837f079a01cc0eb872f0f5e1dcc3b8807b0c3a09846f48043299e11b41e0875d0cba1a64057876f09421afcacf846d071e030c09a8087088e591c029815107e6484c0b581b91f4a59ac0778807211a4b340bb8933220d03beb358807109a02c48438555211102be130936c814f01dc039807b04c21874339869b08ea11e4118958d14c25bac325877f2d6201dc03994cf00f6030c015837f00ee19f41e6861d04c237a402181f70eb604d438b84470117139c072407b8cfa00ac1bf83cd00e601dc30e826105124f341268de9008651c407994ec80e701dc0fb861d0cfa00ac1bf83cd0ce602bc25d965b00f612643fc869b004601ca03dc0a7015e00ac1bf8077299e03bc06084bb00f6035408b87bf02760dc4a2b867d079a19ccb2d87c3042e093c1c780510c9e07e434c87f70a1a022c29f41f995c21fac576411794c2193411c407b815e12ec0538077299e03bc060802b06fe19cc03d87c30f7e04ec1c7811706e21fdc3d797f10d32022c0fe4117a5823f9484692991e3e392c723811682771efc33984bb2cb601dc0fb867d00560dfc1e6875b289501ee0538077299e03bc060802b06fe01ec11c80d5a5823f9484692991e3e392c72382ed022d01ee05784bb2b1a19cc11880a700ee533c07780c10c3a08bc4f780d50d361cbc2a8840100f6480206ac4bb08f207fc2908374815f01dca6780ef018200ac1bf81f70c3a19f41e68673027602bc24c94690d361e8c3ce922b04724ed40fc874b06820cfc38b806b0fee03520fec36f06c907e603b861d0ce6126434d867d00560dfc1e68de90cb61fdc35d94a083230d0c1588434815f0644015837f00ee533c07780a705e204ec060816f04721f243b680af1b3a0dbc1b285e92d6e2bfa0c8c02b06fe01dca6780ef027603041b8816e81ab03540fc413b80ee00ac1bf94cf01de0304053819104da1d7409d81fd040e0c248b68fe5211a4a6478f92cd00aa5302184c07703ee19f4015837f079a1d243ad879d14464fcc3fb94a10e9250542908d0c84970b04579420780ee533c060934a83fb030409f816f03fa17a4042832283fb04ac0b780c103aa066e29b824b162104ee3ae807700560dfca6780ef0182029c0c8861d0cfa0f34339869b08ea126409d82f1033617a40428308833719cc3ae861d0d3611d409d847d0eb61d240fb812b03fa09c40cd41fd8ce61a6c23a82190395066e3ae813b01f604ac0fe8207039603fe07f819a85e33f14903838120d904ee18682f1068204ea0c8c0770c3a533c1bf802b189651a4a388499027e29843258107871e2b8a053c077052607dc30e867d00560dfc1e6947106ee5de403b82930c3a00ac1bf8673014e533c07780c1020e05bc11c87c9079105be96092c71fca423478f920101664b32083c0770e821874149947102de1934083416f8ce61a32083c16f00ed03be015837f00ee533c3398a1109320f94144825b05be064430e81070d7a0f6c1cf85e503fe061c1e580ef07b33f9402c9298873f01dc12d82890c3a51c407994b1118200ac1bf94cf0ce6284424c83e5215657740a882ad87960e7a083c02b06fe01dca678673142212641f2828904b60b7c156861d28e203cc6f490ab0322577466994b10cfa0f343ae834907b6230409f8d9d02a20f2c1cf85e5020d0f2e1e5816707b10f9694980591fb90e7e9098059073d0f6e685807687b3057c7b343cfa4560f3c91043d58f920f9c36243cf8baa173c96143cd929e38ca1e5cfc521d6057494143c180862b2c9e6936b01850ede7ed85d51fb90e8615a9168873f3f7c7ed8fdd1e9a07647b341df9f6a077c92e439d9f9a059c94943918246593a1c7d20523ea09d47d24101899e04021c2cfdf0b9e3f6a1c0d283241647c40598f028203040428a437f86fe5c5c25c86730c761a321bfc67300ee1874a5884b90c76014412794d280e71e8c3ce807286f318ac117436596261fac599436380ca118c9b54085810a0d8c1b28dd522e10dde339965b0d3a1e942dd437584321f0c2e2437186e21f943f58b3e86e32c543ee8b16846b0da411a436f8fda1fa458a4085810a4e2c8bb43658ba6172c8b743638bb653dc2e7917881df0d8c3f680ee86c72eac3f58b8a86b317247fe42eb86b2172c2ea9266857b0af41754359a4d6173c93242c585860b141754327889e1744bad43239626))))) (q (q (q (ReplayFast.packedGroup 6 0x10a039d68511d2398202bc08d109a21dc355930a80874854015c0250daa094c00b80131bca00ac02c8f571d1e33c47fa817d1ff500ae02c8f9a804b004c36a921c802f534400b80250086098491a800f06c648aa012c0170df2005c13080251b56005a012c017004a00ac0e481c300ae01cc1308013133e015c46480570086004c69b84bd00f60e4410880d880e7070c0e4879f061e097c1a780e70c2a01fc126898c80af0514039402b802e010c012812700ae01cc015407b8d2a1dbc9ce40738e5e1ebc38580430026187413097b308da1dd4031972c80af0a4c3cf807304bd00ae1308116802f005c060802500561ea42f38ce502560c2c0ea402b802e009401582932512004c05980c10026267c02b808b04720704be680d52de2089437080c1014e03d202bc69904da004c060899f0f021cbc3d787730ee254cc02b807b06da1fdc209876f07c612f423086e1056647c404380dd15ea1ac4091407b802603044cf86e105d6066c191402b802e004c01280b30182004c944861d2bba267c07097cd2a6600ac04585c7012201ec00780ef014f118405340d98c3a10a2015c61d2bba0384be6953300264a24a38899f0f021cbc1b680910e06104c29287af06820f8c385802b0cae193402b80c1001e0364228852115c6060458f402b8566030415e93cd05d600ac28a864301de197400785370346499a015c46100562c7a070c04d0182004c15992890c3a51c4aee899f0f0208e439780910f5e1c2c3b9953301c2195c3268057018208e400780d908a21484191818115c5038611c82c5279a082c17583230a6e00acb9640d98182041a00cc50908a1005e144861d04b6334c6f480192772005c02682291b95005e144861d0932096caee95bf281a005c6e584e9038a162a00cd289004a0a2412d861d2bba334c00981b702120b7c08980d9291a4844a998177246a00647fb8f591ffa3a440bf8f728033016400c40d980260094144861d19a60424089825b05be4f34a3895dd036e347c07083d901b2118449240e1801e03847f740d988c2114c06c850f3029042612d93cd215637a4bf8840d081e10243d7940d0452077415b834905c206f4a49810928c2146c1a2865a82270094144825b0c3a51c4aee8013036e0b7c685948d281a54cc116878104b60b7c02b97f1281a077415b83ed0f5e1c2c9e6811280af481c02b8fa7023248b4a3b8c470b9648ba08cc03300763c32089c00f0226118415683e48227197406c864281c307cc08981be81b300ac2298529039d01ee03d81c10392053c11280d595661f5c55b407b811606f40a7822502321fa43ec8bb680e70c3c1e4964f01ce22541c484cb0686189a012c07300ee52c403992010e82484430e80d909321a6c33a86770916312c00982b3052a009403d80c101c2035410080fb1a060e1a039c0130c3a036424c869b2b7219d433b848b189652c414a80250e8201cc03d80f301eb090c8fa407380e603860708a230b2101ce060824f00e503669448c4b002652c414a826d0e820364625801329620a54136861d004a1d0403d80b301ea1b8436b92071fda4b64950855525bd03d606091f105d203d436a81239f7e49bc2aa927281eb0acc2bc92530f162bda06cc0d900ef01dc91540d981b203ce37086d7246503668f882e9001e49749278fb50aaa497a059d201246a1b6480192f9214a4bcc0598f3c81ab0b0c15d824a810f0acc2bc8e31157501ee232804304c2284c4924077801e48d2039c5e7064500ae290853708a5009623a82d08033420c95892ab03b243f2009c07b00e601dc30e8673003212640f68a11082e00aca8387f90826004c0128970805719cc03b861d00321264508807303da105c120802b00ee18743398019093228441bf869b03da01cc20b94cf090e030491580870bce022e18c8b370fae2cca043c487082e0db42f3979f0d8a192c58f87d9164d0066339808b0976596c039862b00ee533c015837f01e619f41e681f70c3a0de43df8019071e27cc209836906c20dac04394572d19021e0919691082e283406080d5010e179414b83b7145a134c39f8bda803319cc25d965b0c5607dc30e801905261d0411a837708f208bc20c820f2c1a085c28880d9031216f40e38108811701dc045826101ea045e2368924811701cc09c8487005601dca67837f01e603040b7808b12f21b14326864f014f0c7c591408b86fe01dc07a861d0056533c0798073027206441c7878101160224057867d079a19cc1bc848128e2045c1f183cf0426029a08bc7030a4a105cbe6838f14d24dcc2098123066a045c28a813b0a8502860ac80a084c709dc1d54209812e0822080c461077d005600a8100849f1f8c17340198c3a0062126c74f063908c633d82c6845f0d8426f421b89760e6a103c46104c5080e15f835483fb11844ca41f988c20d7a0efc7450695075e047831a8373025441540f580e603cc03b861d0272064420b8703299e00ac1bf8781071e022cbe683f50ce60db44f984132f3e0d041f180f50d8a145432581d7026a16c422382fb02a23e940dc966b101e223c1d9820303be1b8402b41d781822b0c56b8b27163a2bd42d182c124bd064633982930f3e51c49a08378827303cc03980770c3a533c33e802b06fe0f34339874118961a6c23a847906f218acb2d81388277134c9098a2d1f49) (q (ReplayFast.packedGroup 6 0x14402c8eca80871534b8e8043116504060fe8100849f1d742ad4209a1c208248a6816d2dad093631d849b0972024c99d80470cf2107416b82cd272e10d4362848b0cf6296c24182cf0d1d092e02380bb0149090e8a19715247d09061089226806317849d0803084731784b5d4235801e3f820a2c6d10cfd02463a7814480a302440ab8051012247ca0e9c12b281e5bc40e681cb09021d8444a80e70022074a119d2010f0e1c440ae90e4845f32c4873405181220142116d0e70da243920d1c16b0345037ebbe927080a308b425c8253112e117431d8069134e037c028422dac1e08a61cc80e0838312a40e0405b8db6016a105d62103e5079e0f3883083171e3c3d88ab48123024410586d10daa4a2c923401b88ba12dc374850b0bca269c034801b031657a41884219801e004c913420b8122082c33f82132c1e491200dc4b70bca1ba42858a350022006c4f58bc28427003c914420b8426003c009820b244d084e1058211801e216a06ec28101b9083e1428e448417094c100c4b908b6269c31d80df07de08320fdc5650f3507b6b8b81ec82a712dc0a941f38a9a51120f6c4b903ba079623089a683bb18ec25c955b041a007415783d507de1b142458c3083b3004c90d4153a8e6142c2b2801d0b8a555c0a941d5804a4ada048d28f012210b20e7c25b03f1072601e956e838f105c3d88b8e838705942e681c2838b0f7c1f19610838705d41a895e28383129c8344135894a04d20dbc275250103ce99695cd113101de2ea8358802f005ca8d81b6802f03cc0db80772aca005a079c0f3036e004c03b81c1001e1b5493141c181e647da0dfc2a7245103ce0db8077002603ca0dec4a9094a3d4a0dbc1b7037a06fc007926100ee550c1cc41bf836e1b6c03b41bd836e1b8403b41b7a3ee48c436e8077a46a06dc03b412582ba35040018124836f003cab2922a834712a4a73419b82be2ad2077c313054901de07780768323003c7f141358952144a03bc13500ee019450681910a0a03820c8c077240203847d88065026a2834009923503f61b6485292f325f247bc89189b72d81062626c809c829f49a42e8814f20cd06062e89063029e3be20bbc4ff026505bebd9870482670194099405b896617342a6944f00b62354333944480b705d42a6944f02ca235446f884d115e511442494f32d6602d42d4866b0366016c3dd83dd07ed055e00791f481c30384900414f82ea56ca0a4c68b1b6d03563be806508be0352005c27f001635020a2c74d08ad04eeb919378824f157c093413997ea201c64040e181c2491a093d3a92a120524b3a41238966155c0ab81472e790476a079509023a066208cc33d067601ac3da40efa46a58f40774117819255d2043c41f010e50ea089c8150169042625980f4820f003c91340f9aa865db207ac03303c903be007922a81ab0354a95851d26ce11d422940e18dbe48d206ec1672d3e0f1206cc1572a490356b808475008a117c6c8843c81971b1c10c8a088017002c0fa401580520052059c4610c7632ec32c82370bfe1bea045c0652ee1021e40d81d680ff4a2c012c025245e022c012c02500fe004c06c923280ff01fc2448025010e01fc05980cb240e3e9c053905081970a34553407f810e174c0128017002617a406a920707fa01fc20b80cb0f1631344cf8c4f0f7248ca065d2d90dae499203fc0b3010e009406a80170bd2032c916828f00261274247841f240e0ff42e9854d02ca348c46a807f0f7212c45418c4f10ee1aac61482d3166d031e0ba971529f2031a06cc6d723ed03564e780cb8166021c01280130196174c91690511f4e15340b184b302ea19c4b0a40cb8ba61ee43e892d91fda153401d8c488167009490a4087802e44f4012c6e1004900ae24c803b2cd609b434e954f2da500960158025002e004c36a91ff0912004c2e786d5228a3d5c00781751fc656cc1728e8e8057005c01280130daa00ac059926f1f7e41a48a98175139e021c8f840b38daa02cc20f86d50b9e032c06c80d529f63fd47ab8fcb02ea021e0b280870439036625285cf097e22d445993b1109a5c5484c830120e9035625285cf1e123a3c7978ea907fa059424e828f0a9a023c0ba82330365032e00780d5019653ec1728fe281ab129425f88b3109a5c544e78f568197273c74740b39bca3e1c8be8d73205e53ec764817d29a244c2015c4a521023f5c954916524b205d4a7d8f1527762064423821d139e49fa012c6d50056016401240a781f205849a9409180264872043c8d71a4500ae00991fe802f021c36b802b002e47da043c01700ff004c9194017802600ac04386d500fe00ac00b801327f61b842e790691dfe56cc0b5817b2752439a00bc07f0cfa253c00b802b00261b846f2849d24b241a48d794d5012101fe03f808b80261b54920407f802600ac33e894f002e01fc36a919d01161b8425285cf24b23efc05385051dfd029e25f8a53265222da03fc02b002601fc043c6d50dc249ca03fc02b0cfa253c00b807f0daa004c043808b0026029c7d786e1001e49bc93181fb0556439a053cde50dc20246703926f02fa3bfa045c6e120d1021e37091ae80ff004c01586d50dc24962015c0ab005501ee17193a6805700ac03d8253002e179c065407b89321ea4146954f142d00ae9fc802a808712d442683210b4d00ae0158fa700b2) (ReplayFast.packedGroup 6 0x49b2039c01900e63334129800f13c23ed2039c0192402003c039925d0daa01deb8b926e80e7179400c920100a210ac2ea8073093e03044b6839907c2179403b95c5025603bc55787ab04662cd203bd20110d647c2039c5d500a2179400c8037002603040e084bf116a202444d9615086210cc0b384d30bfe47c4226812b0c525f249a44043894e12949394031801e090200cc0430032122403980190086094c007904f049a00c2039c0190086122402a80730032010c0288077286e48fc33c828700aa50dc00782530da201f48c9824d23cd01de039801900860144059828b050e03dc15a831709e20204ad996990b8e042c662951900ed03de24d95ae8167010c33c80188103020c8a0407380861bac00c40318102416200cc05100b23d14018801900aa3eaca1b8f76803300c40288019085609d200cc00f0062010c0398fa500a2094c00c82f680e71a9c36882351ff2179c23090010f72173c0398c652b663dbc3e68a048063014402c813f0086094c0598f5501ee003c7a68013006102ce007813f0086014412980b3021e004c00c8234816702cc007813f008601441298fa50d4e03ec018c499096e156423080311b8630aa07dcced01f505ce97f88b48167003c7d280430bc6156412980b2827f01441a6800f027e3d3436897171ead04fe028800f069a3e94129805100860d34368800f0032043e6798fe301f708e42f084fd28e6142c23083f102d630dcb4c875d2bc103de0078f4d197207f2059c4b7274207f2054d239002648ea03bc4610a91010e02180770152004c82b40a980ee03dc021805104a6003c82780a90166073c81940b3806e181c6db90548153003cb8b904e80ef03dc021807700a2094c05980a900aa003c00980fb00320ad4a1b92c881f7003c009813700320ad4ab891048153011c01b8013017656bc41e891b08ea02a421884d301f604ac07280e7003a03443d8827b159a171c16d95b30c8205ac4cb81ca81f700dc054843109a6003c7208e43239e05f496485e50f622b32059c05101ee010c07d8076803318ec25c84610166269c00c875b2f4a083207dc0fb00aa003c129810f04b604fc0fc82b5286e489209fc00f026e5c5c15a9571219d043e07d8055001e043c09f82b500fa50dc8e6413f84a604fc892957103da42d209fc0370c0e01f46db86db2309043e00781372e2e0ad4ab8807d217903ee0238037001e02ecad7824b107a246c0548433265a17fc8c7919308f611d431d939b0d860b2416589e50d7a04fca8c80fa81ef010c03b805120a60154007825301ee043c0b9825f033e50dc0e792c2833f015412f8253039e0ad20b9c01300aa088403e8484821f003c00980bb2b5e20f423a847b0152043c735823f2589043e996919681ef003c009976b026e094c07b8047095200dc0878287028a05cc0d68d1682e7003c12d81732e2e44020b9c4a9006e552c0b695b5102a5a640d5889b02e65ca42194173895200dcaa5816d2b6a2054b4c81af111a226c08584310866134c344868b01d20bec1d99208828b5c5c15a410f81ee043a09bc4a9006e57540b596992776042c40a97ed0991043e89f919700fb12a4303932d00fa226444e884d116e369a07bc00f002602ec41e80a901ee39ac4f092c481ef003c99691cb1b2a2782054c4a9006e227444d88b7196a5022021c07700864164040892f0156020636890568087020403b805100aa02a40a2804301ee460c0bf971d04ae42a207bc0552ae25bdca1b82572239010e02886d100aa12a40478037083e05cc24e828f0086175cad696f7286e05c45ce88b5116622dc087819f113621343f088b1086210ccb3496550a9e135c09b82a90fde376407b40438856009402a841f008646120b9c6d100aa05ccab896f7286e446c12bc8b50b6e22da121c7e1037b011cb8641738da24604b8e88b3109a090a0a2c05100ee0204054814502e606f40238888837b461cab895ad28da447a0b9c25300a201dc04080a9028a05cc12d8287006e107c12b84310866134c2ff8757279a42ac18a81bd093a37a437a94bc837b06f4a3982b482e7014403b8081015205142ca8173125e44bcab8887d2b59095e02a84a9011e226444e884d116e4eecb3496f702d61aacaea83a510ed05ce0a28173051e45ac0ded5712b5a51b486b4173828a24bc2ca803700aa023c007841f22d6175cab895ad2dee2e740b5817102e622cc45b810f2baa21341779329220a59a4285846105520cb45ff4145837a0994368800f028a096c1438595006e10cc2ff93cd04ad09963689131196256b4a3690c6837b1b449968145913a1b6c45b96f7231502a60548145107a06f46f280ab1ce64bd40be91ea837b20f40de80ab00aa107c02191e4837b02ac91f8de11bba05f20a2c83d2fd21b4401b86071b6e4902054c0a9028a02ec055800f259e179423092fb0baa2c7a054c14501565e2a040d053015201dc0de808084bf44b4a1b91dc81030154040913e844345eca1b92e8837b09940559238815301dc05484030b2a46dc8be92f30bb60cbcad940a984ca003c91180bb24725584054407780a2016412f805100ee097c00797171f4901de7d4800f04a63e9431d84b9037a107c0f684610032269c10683ef00ee19949e284bf0eb622d40598220850b009491e4277804a400a13ac0251f61097e02880591f5e))) (q (ReplayFast.packedGroup 6 0x1c7914219800e3c32109c007253d08460039290841b001c94d420b800e4a72104c0072545080e003915c83fb001c71041f9800e499a0fac007229507be003916e83cb001c6e641d5800e43d20e7c00721a1072e003910c838f001c85f41c1800e442a0dfc007221106d60039110835f001c75a41ad800e43fa0d5c00721bd068e0038ee6833f001c8fb419d800e48b20c8c00724410606003921482ff001c917417d800e48d20b9c007227905be003905082af001c9194153800e4afa0a7c0072575052600391c8828b001c7ed413f800e4ae209bc00724b504d60038e36825b001c9604123800e3c82087c0071e5104060038ec281f7001c77b40a9800e46f2048c00723a9022e00391a680ff001c8ed4069800e3b4a032c0072255016e00391948097001c8e9403f800e3e4a018c0071b1d006612c812c801f3e9c003c00f0b2a00c403f800720b5003e003810f20a9001e048805b033a001c04b80c30202003c0188013003204d437080b725a5001e048805b033a00c400c810f000e15b42eb8137007e0194231806902ea17a44e7816f082e1cac02540698062004c080803f0116006201fc13700b6001c2eb810f0122040400784a90062004c93192cb02ea06fc05a8819108e5a9c4e79286800f00c4080867d0152016c080810f026a001c01880250026006409b803f1b7e03ec90892f902ea048c0349122826f00c4080810f000e00940099002826b001c018810f004a0244900410f8202003c018801300325594914409181220164080800f0062004c0038019252e55940ea4091803200c4a7d81010026001c13b8019006253ec08080130121040636a86d92402043c02c8100821f1b5436c920100621b5400c94fb1f61040636a8007243d03ee01880132edd00ae3d4802a80b7016c01880130b8503e601f95d501a61594a84818d16d258aa018c03101f6006407c8100820f1e2c0e34101803203ec007810124c20194aad822882030064172803081ff1794b1740fbaefe0064172821081ab105c5be4091aaca0642003c01901aa024410c800681ab550c00340918032001caa18210800f006450d80192a36001a02dc01927f2005a003c05b000e084a02dc6d1020e001e00c951b00b6001c922805b000e5e2a02dc01900ca010e2358016800f19f4bbf801900b61b44003942b23c1001e02d80430da24bac8be909902ea1744736801901223fd46f2813500ca117c03695ff04fe201c406884d108e5acca79966104ce001c9c8810b01f606d42ff820303e9016e00c80430da250ac02d91450032117c03282672722042c2eb81632fee5b0c4068847036249040ba905880b70064048805b1f0d024622f80b9260a54ac192405b8bae379417a801908be019404880d504ce02e49c88ffb1eae33c408580fb02ea016c7e580ff0362211442193b1041503fe30f860f02b23dc42759357023903ee032845f284903de15c867d01bf1b740704043aaca006600c9773008502ce2f3934b09e204ac70a804d135203940e68a3d00520f8c07f408d803a014ca7e973280d3534416a4019802601a400c81ef008501de3dc8af880d31b640214019803201a43708013249101a636c801880a313840348011003a12dc4d3835d06f61e4c1884043803213e400c80131919006600c80770166010cbbf808c8087014400c80770166480402180df2efe126c01b906724e2173cb4395b3116a05ec44d90e5192a10c206fc051003201dc059977f01f648047de90671c06380493885cf2d0e2db452940b380ee006405992010db6003cb8b9260816700649008077073102368a8814f24e101de00c808d0086006403b8013001e094c90086d51c12040493140778026006403b80b31f7e454c90085db038241a469684be80ef010c00c805114ca47c424c80131226571426992010daa3efc873815b2e7d010e07b804300320144007813f018a037c8a6925d24da0604368807724d5037e087832701f612fc45a80fd006e226c21980fb083e037c80f8153201103f602380932672029423c80fc821f003c0878145029204dc82f971720d1052600781492e2e0c1c82f4153a762175c2a9957102b22194b0d9066829341a41179274828b0ad4b8b9152821f1a9c0a28137021d0516353810f045a1b44ab89150827f03dc497804281ef006407b91f881bf43240bf80de81ef03dc021801900a2412402a91fb2e3a05fc45a88b71136090c86440f7803203dc93b971702ad043e83386d120d103de05980190026003c03e9262816700644d6407d84a601ce25b81e513c1010e00c8f9f003201cc03e8051008645340c0926a80870c9c01b8043002603ecae98a5322a205248a740438086574c89a407d803201cc028807d00323e7a03ec07d229a02cc009926d20c61f7c38740b3801e49748a6803724de129c83180551a5a0824b438153106a068a03ec07d24ee003c0a297c12e2e417a03ec01324020704ae986d522a501ce00c807300fa1bcc00c808da40202cc028407d8032480403982eb00a200dc046926b094a294c25f88b5113610cc03e80b32401023600c920100e60bac02880f701f612fc046817281f712a42529064811b023401b841f14a612fc45a88b3116e202444d884d0fc25854219857310f61a1c8338e031c024ca4b1340f780a200649008073016710ac012407d8d16) (q (ReplayFast.packedGroup 6 0x1bac25d80d32baa159499c8151014a05ac0c7818d08f607ac04680a10f62105cb8b83a1027e4f8c09640a1ae2e04da046c0d3008e1e4c1dd8303069206542038190809309d403f806d018a012437580a300920adc37580d32baa15940e28151031e23040168233162d01fe3759717011a01fc0e58257046a09dc12f816d0aa60564257814703d2099203fc08d014205ccb8b86eb00fe06b409f813701f30c5c096407f808e067406581cf00ba12bc0b689091ab60c4440a807f1096226c30382730391036606581cf02da0c440be40cb8356480448495512041028605081010196097a050c1f72e2e1bacbbc81a3025e11b413080cb088e5b8c0e5823504ee0af472c951101421c5c1b987b10461032e375812f04c25b8c051c2cd005a0892046d7172baa1c540c7818d0196028c080825f051e0e8403286e5279612bc303803d09a65d4c1c9808c81471c5437580a3046a0a3415e812f08da03e415b8165020d028e0d1856501a6054438a80470dd604bc236873d01c603640e282b703f60a0ca6382330b3200b45c780a317fa059436540d983ca03e2065d5d5031a063c38a84bb037203f406c8101051e032a07ec28d057a032eacf846d0146032a06cc715034612ec0dc95d5031a063c2b280d302a21bac0978df72b3e11b4a8881c5056e028c065828304660aec0168165171d033607e8764819704bc026825d26ba1abcb23405f818e003c0de80cb01b2097c0e586eb046a05642a9816d05560af401b805504a65de425d841f0d4e5c5c13b81f1095e0284484958900be04d4b3b82e9102e033413d8769114e18246a98fc881b3032c37580d9215207bc2a9971707420a3c1299779097607c418f813511321c4a06cd717032200dc37582532ef212ec2ca84af03e2036408682b7034e5624abc96770bfe181c40c8237108e37a410e813500fd069e25d85950dd6036408682b703e2094cbbc816b02da52d409a81c708e2171c0d38338826b0a1c0fb825b0e2e5fc4a89410d895e00dc02a8047051602b423d96cd0ffe2264aba932d1a2e03246ad81c681b312bc01b81bf02da2424ac495c9102a205c302810d11360362065d5d502d6034c0239717019607ac13b40cbae2e57540b580d3008e032c0f583a081975c5c2b295332baa06340b580d3008e1bac12984bb03be07ac09a80cb056e05943c7812d0f6217641fe8bad171e0e8c3d6857483d701540d0957883bf5c5c2b295332baa06340c780d30dd6094c25d82bb027e032c0f88382837b07ac007411781721b9429582508197011c1458793015a5fcc06540fd89ee4d6c3d8951281b310c44658600818f004c0b9800f067e01b408b80fd02fe09d402a82b72e2a205444d88170fc206f406c82cd018e05f206cd715102a011c01b84f10cf209b4143805b0c0e03640e7411780da045c10380fd818a077c07e8080840f011c907828b04a6099c14980ad08ea11ec103814f2d9a226499687390121045e0368175022e077e062933b01fa064c0bb4117ae2a205c3f08815113612cc0238055083a483c1458253015a11d423d965b040e06f40ef81cb046a045c6ad41dfae2a206447281750966077c2a685cd0b521edca2d819083bf5c5440b88a702ea12cc01b8055083e0abc09f81bf2d123f24ac48d651a7e140410f81de8683107ca18433f8026003c0f5827501ee067a0f5c861034505de2f48085159105160ba84b3102a238cabc81eb02ee051219ec80702d6123219dd71703210ce625d973b182a1ffa19ac93902f90cbe02c819e865b556c0c8432789761564316432583f21b741144323a7f205ca190c47b08f211d42f0805d095e21344519579262205ac15185ee820f095c12f82b707f208d40838264844b0adc3d8841704662e3a040c225010108ce3c4878f04650a7614e8aee863f12bc210808f10ee1994b66431d802e03ea18dc0170441027e2a6856d056e001c1e288d511be20b4408809f1e6e000c11d81c6819711ec06541c5808e034c0e28410863308ac757431782da0c460ac902111ae07a2186c155037d0c2eabc81ac83e319ec0f841fb897607ea184c03329d10c1e9b1809c82071a44081900686030b1c9d342f782b2058c14b422582da08920a6c0d3029a2d64b7842f58e3607d2178d4e903a90bbe98695fe85db09dca7481ca85d705ac1b9961085d3219440a95aa85cf005c10c42d78c0e55ec13e890683bb0b5c15240cb886a032a011d71703b9005601180148137059404d421b886a086a171c0170e3d04f619c813c819f1b4c06742e1aabe398216dc16b2752020a16bc28d00ea086216ac27500ea0602169c0bd00c908960ba81c0800f001c112402d800e00b2168c00728ed0b3e00385fa859b001c21342cb800e0f42164c00717250b1e00396de858b001cb1142c3800e396a160c007194d0afe0038d42857b001c72e42bb800e394215bc007240d0ad60038fea8563001c72942af800e393a156c0071c690aae0038e568553001c6c442a5800e3a1a14fc0071efd0a5e0038f68852b001c7324293800e3952147c0071ac50a360038f2484f7001c8eb4277800e4af213ac0072461099e00392dc84cb001c972425f800e45ca12bc00724d1093600392508487001c9324241800e37e211fc0071fcd08d600392d68467001c96d422f800e4b52116c0071fd108a600392e08443) (ReplayFast.packedGroup 6 0xa64429578802300b4b8b805f009204ac0168029012e004c10581d900ce01b402a803300d60754008824d01824de419e81d280d704e4194947f056e083440a9785101257fc054401180be082c0148097005a012402f801300ce00cc02a81fd2ab607b400e801103aa5f14194820c80cf019c173405f805a5c5c014803b009200b404b801300d601b402a805f018202cc03982bd1cb2099c12b82350652072c0e9816b030a060c03d82992f6d01ce009805f010a00a4035805f009201b40098097018202cc01680730112015401d8329039d02261178243027606fa039c06d012e03040e9816b00e601ec042c0df03f101ce13c827f17de0bcc045406b802601240168029012e019c18e831b002e0304259828d016626cc0918807109a0cac0d781d302d60be40584067a8460772024c02d2e2e00a402480670406082c0ec817509665c54a2880f5102a05840aa820d10120adc0ea93a7024e0b1a033c06b04320126014806b005a01242308013051a0154033971704cd019e009825f007612cc61f80ed039601cc11a4049805a1184016971700ce01240358029012e02fc0c9808102ed019e014806b009200b46158193012e02fc0408ac2809300b423080130052025c0168085093e12e44d38407009215942858dc32886138435b801100ce17140c782532ef2034c3b283492a020912024c173005a1c540448029005a01ac04280132ab60c940248053096603d43ef94c0811312e44d38022810b1184039c55f2a121c549d484f10972269c20380d701e2540411c85b906ce3312035d5430059012607d86230519010651e811f0f2100b6009802c805f1d743228918805b06040148097009200b400b80c1005e179442093d92b8a01040039615100e01ac1d3827680d71ec415b809701822fbc119829c808300a404b80170182179409581cd02d601ac03980411366201c42695791ef501ae02681f719be01aa017c049010a00a404b8049005a005c06080b301c200bc15b808904ce08d412b81b70aa9022615b8bef0dba1f4c2aa81f8805f00a4024802d002e038401780a500e709dc13d8257051a0174a4f4041922e022a017c029012e005c06080b3025659d4bd384d3005e099c11a81cb0b9617aa017ca2d04f2067a016c181005e012401480970186028c24f80a700820a846198417005a2b82020c0a70076025c061807300820bb412f4041808202847bd86232b02016a039c38b2ef21594a8486a30e2a21c414d8089278a01cc3ad831302622bb456e841906a61fac5704041812e030c020812f0b3222a4236825504d2007403080af014209e47bd83d70546094c21a821b280603a427b813c815f1594a8487150112076a053c03b2ef2029c15e8e5904be033417640a7812e0b8c05389b3100e21347bd957928da068c0b9954d039d029ebbc8db103ea09041218137019a032a051c02f009200a413a80a709e217842ac84bb0b16028c4d9880706423dea053c4bb0bc215649d09779009a07dc05380970186105c016809717de28e2053d7cf032e1e82017c049005200bc042c21301be0932017c02f0076021405780c500ba029c133825f01da08d2062c27701be04da057c085012e030c04680a7051a09dc13d948904ad029e48b808b00ca05241dc8090814b245c06f808a811b22a400e94ee810b025c06181e305c602341c5830f00fe02142f48b0113fe2ccc58f85310a7a194432b968c80ff13c403f408d81c20adc0468267014e097a046c0df17de59640fa94c103f101fe2b6804d03c60e2c1878127032602040758ac5157a00543968ac7072e0c12039d77901de1d9202fc059005101260148059030100be25780ae805301240098029005e003c13a805f0256331c00b8073011a060202fc05f00fe5714375812b198e0adc00982cb033a1e3c0f281cf02be02943d881f701265de4a89859f156902963d88b7880ff0604009827500fe04ac663801700e6023604681a2814704dc079808a811b067c02d9581032101fe0958cc70bca5af408d96e308f24e8c124821680d75de4009812b01de5e141878717093e276c1f04029809200bc007818100d600a403f801304ea0adc0ce817f039e05e40af817d11aa4cba03fc12b198e011c0498ce50bce13c424d83c71b960c54a0a81bb03ee20da014c02900bf004c13a402980d601fc0238017025600a402f84d301ca00740d1819f00b65604196402980d6011c00b812b05220c3cbd3814309a600a410a85ff03460bf444c884d02fe5a140e7407f88e60f1a035c12b008e005c00980d309925f14269806b056e01fc1338235051a153401b82650b961e2c46d407f80d604ac26484d3008e034cbe2805f056e011c095889505f6132426980d30e7a5f14663819d02fe067c0f281f702fa09c449c837311ba223c131406b808e04ac26484d301a65f1400982f304ea017e0ce805b2af6227c998833502fd00be0098049001e011c05d940112360adc3d8802f04ea08cc0ce819b039d00be023891b017604acad78479107a094c13595332a125aa419b833302520e0c08b870b03c200bc0f6806a8093060400980c700be003c03f80370092023412b827b04be08f4b8b8277095e59dc0b5816d2baa072a046c08d2e2e1bac050819d02e6073c06c80f8814307d412180cb026d0236049804700fe01b406297170232)))) (q (q (ReplayFast.packedGroup 6 0x25cb428815102e20243f0802500820adcbc297a7021602fc0c9806f045608dc09082f48083320413a402589e24a2401282b702b658540c040258932036c3d489ae801705fc0d1801d096a002c01284f105b6010456a804d102a202402281d10085011615b945107a605840324043860209d2012c55f2c763394be89509077a2302005c19d0346042400582b702e6068c00e84b502ce00cc04c8807101a4cc43f8854d2906082420f80568017068c084800b05ea0074069809701821a9cb9a87cb0d4e0acc0be82cf00ed002e04b801d0d4e05f43dc85cb0086520c012800a808702fc2f4837d0f8a2cda01ac81911ca05f42a688ec805f1fc42e582e0805b573c4038021915e213425a8020804f0644a7481ce80471d143a3844b055900862e6854d02ea07cc35a9598803b00040ab40158afe24f2009c2b704ea0a04007400b85aa003a000c013000209d2003c017017a1572000c0010022001c27a85e5025606ec027978308ce093c53785410a1a13d4027812b2f0617940dd977909761fcc9718479282609243df82fe800f008401a809700160004008801d000e008c013822f05a20adc06e85c7025613d402792e3002a093cb1a40278046007401a82b70016008409c82b70502025c0df8aa3013d008e9738010803b008401a800b00020044013938900460b1c016822f05a2057400ac01d00860884019812b09ea119c44b8229002a1e1c2a085c7188d00b6011817b096600440009389003a034427a804f02565e0c01080350026119c3f992e3112e11d423d80150a8a1d2401780e1024a1f4a014c227002d008e00581ce804300442768467277a183c30f80010bce0084129847e80170044a418000800705b40164001802609d407b819f02e600d404b80110002004c0058003056e0b240118029008a09d404b856d059202fc15b801303150116ab28277035a0a040b68d41019204bc9c34029806a00040058003056e025c164804500470044009802900220a0404e8807004606443b1819c804721344848327037d000e0098275000200d400580230022094c02e804500be008c03380030022094c100812c80cf058c0d795d128a2203423793312fc606d202fc16d040206b202ec001006a002c011956500ba06b409680038aa6058c2ec87872fc6311c46a8003105a186202ec0350002002c011804585b2073a014c1cb046a286c3b1828d061209da011c05d002201141298023005200fc100813e80bb004412984bb02d605b415f81bf092617842ac84ed2a8216f43d381b50a0e1fdc60e404582aa06fc01fc4931bad00a625794510345008e01f80108017004c13a800100160adc01a805f02c60a04b61880f101a223c4238045052a00a412980228053004c13a805d006a0004014800b056e017c0b182810f1e5b0c0c4880f101605ac44787e12c220dcc6b083af021e069401980708053000400582b7006a017c0b180132aca00a413b82812d86203c406888f108e04b4022cd6105d60872014c01108d20114036800100160adc01a805f02c615b4009806705860aac3d8826507fa1e2c014816b02e213d4069812f2c224d0c074837305f6081420a83ad17ba2d1c445835b109a04549888a8f1041019e0b182810f1e5b0c0c4880f101a05ac44793312c220dcc1d781a90205002e01a805f0002025c03380bf0015008e011812c80170cec03381630aca12ec257800b05824e940b594508017002c008405f800200440ce85650bc213ea01fca1b033900d6008957f001d002e06984f5009e159404a825306ba503c1f493fd270e03ac0c697f32a020ed41dd822305b900060b98011009e00d404b8001001602fc1108033007e064c04081c129d2053caa48176807f000400582210562004c1338293006a004427a804f01a6010411781632ba2203c447803f02d6017c15b878f05024b8c307861f0bfe6004348837303520eba02fc0d3012e4d6cb7880eb01220eec13f838c807f00d4000800b0442004402784f5008208bcae8880d2662201c426801304ce4eec23797e30451002e000801304ce00d400884f5012e286c9a1822f0bfe17c404081c105b2053c05b8d37018608dc12c800b0121000601a8097002600440ba8001017e00fc0c9805f153a05541648319039606fcb8a9419102a01fc40495ff038d017e08481a2807f13d402780d3008200fc162816301d60adc0918235061e5c54177804a807f034c0ba84b309ea00fc084854d0b9a0a3406e82b726b64e1c034810b04fe0c1a01fd4510245000601a80970022286c035803f00020bdc186403f8022286c00981cb046a0b6402f82768003004450d806d02ea10ac03985cd1c32017c03d88071086235408881b103665c4c00083570f1a00fa03dc84d06560c2a039c175037e155c499802d100e04fcb1c95ff1a6e090c12c804a80d70044a24847909ea047202fc011008a11a470c84d3087211d493e8132806b0044abf805f053e08b411f8175006a064c03580bf02ed01ae14f823f006a0bdc14b806d0b9a15340ba84b3002210ac49981472732051446a81b3105e5b2cb89835728c61c94002803f82d25ab201ac013056a0a7c00884f501a6019c1529715102a4ec4a2782b726b64e1c01f810b006a2972033c5f10021017e0089547001d012604784b32c060d02016d579102a20bca7481552d8d) (q (ReplayFast.packedGroup 5 0xc0078007802a067c2f28001000e073c05d80110037483c15b40118bca02ec0089348803309f4bf240118716179400e84b5002215b4047840f0032134c095883d049602ac07396452ada184413a860700b500660af8553083e00642188037007a20f40348031048d006644c889f10ee4cc433385830f1602ac13240078176061c1ca80072aae07fa00ac07d0572005c0008011034601540ab84b52876205c4538023102a226c01b841f126a10cc21884d709aa0054a6886d304e9005615495c52ad221940e340118302002c24b95af0022004e067801c8023002ca3c82748017000c0074007ac6652e2001c0070006002c00884f11ced00460ce80030346001c008805925160602008c19f00660074001800b287620544048d112ba21c6cae281ce800f0044001800b000e00fc0c04011865e09d4369801c800f001c00e80cf04e9001e0ce8003034609d4003825300ea000c005801d0066023cae281810036004440381cf0aa612b40c840119a22073a003c01d0cce12d4001800b02e6058c6a8945128da073a001c00102ae004400a8007000612d402d819d030200e4b1b802d100e05fc426882d2aca24c40c881cf28da55e2008c3230021001e003817308d2545413a8667002a06746a885f1039d000e00893f9002a06740b980030022096404b812f039e034cb3a82b70032203c403880d111e0084423817f0aca004c04d817c802709b40098141141900660b180972c2a5b0c0c0951b0025000e0088259002a0ae40a581e5033a04bc69b85530322000c0b980bd0052083cb8282d5056e007c030806328160a24b50834902fa03fc017817e802b53c400880150032009401d82591a6e009c0b94025a9320adc00882591a6e0054a788a1b042207541018909102a20240128044803300441728011002a286c349801100b2286ca788019005600e417882108057004416980a9029251bc0e34019825e3b040084015817a006470a40118082005c015842b0022025c06180b71152014c00a814902a604dc4d296c0802b005c01580410086067c215801102ae0054212871b02c60ea2021c017012e030c0464041812e0b8a015c097002e030c2ae81808017010402d817f0346002cb428815113620240bd804b0082007412984b528a23d6c9d38155056e09b401584ed0926010c3d4826f0b220a3c309402b808600ac6dd82028017002c0e7404b8016073c0d1817f008200ccb4289c3102a012c40485f7046a4a2c0bf81a30066270c020804b2d0a205440485f7050a08d2022cc8102b65854109404182fe002c0d180410066073c4e1819c8083002c0e784f102fe002c0d1803300aa) (ReplayFast.packedGroup 4 0x503c02a816b03424eea002c00502e5005620f88790031001600e8009000a073c004801701a60074333802302fe007425a973302d64eec40c88470029005e3c7838b0022005c0d180b90f29005e00e800d800a073a004c01304e900160028009096a00340024013808e2224008c0130022067c00b801f003a05fc13a94d1139e0a9c02384b5025609ac198814d02d600d405a401784ea007c0cf801d139e0adc0bf81c302e50046008801f002e05fa008c0170022001c0bf4011803a067c33382a7096a05cc00881ce802f073c012801d033e009c40d854d0b2a0a9c000817b002e064c1598b4d137605640eb825e802f00940cf854d2afe005c0108274804b00740cf8025004f0a9ca1d8105299206bc00b8082804b067c00e89cf056e070c2ca82a70002205441781cf02f6057c11d80c902e6273c023812b29a252ec1598a7b169900162a98667096a0ba40eb800510661862011d44f03e62352010c181003a021c0d1401180220024006c00d1ab5000e2b2800b0126000c38a81e5008e1d54aea80d300a254240c0816b031a1e4c0c8800f03d6088c0d1812f2c8d007e13a800302e600740058001003e0adc0b2802129f60acc0cf82cf07f20352010c003125e002a00fc9cf0015005610e817c802305b44328112801f034c3c988388007))) (q (ReplayFast.packedGroup 3 0x16008883d000700440238013000a0adc145920f124202b405c847902e60034a0795090032066404980470022248490780b9051602b423c800d281e0064a8482530002000c00f80170a7201e4007401f808e0a2c05684792a12034c0a880930992038c1da852b001f4e8c069800f03ce088c16f4019831a007413a81a302fe06043338048801b0074006801d096a0a340e5801f00aa05641338d5b0c4a554c06493be802f034c0ca8002800b004c00e84b5011e0e2c0028165170a097c333801700ca00641d8820280331e3c16b85730029005e00e800502ca2e140698047002212d4143951d2b224c5423c81010406) (q (ReplayFast.packedGroup 1 0x40ab8489033e1b5c0be40038016002400880030176006c00180070f1e0034002801d0cce12d4047817f0a9a0054bf7400d8022000c05d943d0301) (ReplayFast.packedGroup 0 0x2de00040ab817d0d9e002c13a8003033a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39744 : (runProg 6 (evenMask 217) (s39744,get4 s39744 0) p39744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h71 h74 h78 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7035 u128 128),(R u1 Z3 1)⟩,⟨Z920,Z4364,(R (R (R Z7577 u21 21) u85 85) u128 128),Z920⟩,⟨Z1627,(R Z5471 u36 36),Z1627,Z1627⟩,⟨Z2547,Z6481,Z2547,Z2547⟩⟩,⟨⟨Z188,Z3591,(R Z7135 u71 71),Z188⟩,⟨Z1115,Z4668,(R Z7696 u128 128),Z1115⟩,⟨(R u101 Z1895 101),(R Z5922 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2755 56),(R (R Z6718 u21 21) u85 85),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3801,Z7364,(R u91 Z554 91)⟩,⟨(R Z1330 u10 10),(R Z4831 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2181,(R Z6115 u71 71),Z2181,Z2181⟩,⟨(R u121 Z2932 121),Z6829,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z747,(R Z4046 u8 8),Z7480,Z747⟩,⟨(R Z1494 u85 85),(R Z5120 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2353 u38 38),Z6355,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z6940,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R Z7071 u71 71),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z4460,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5497,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2582 116),(R Z6538 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z285,Z3641,(R Z7170 u71 71),Z285⟩,⟨Z1147,(R (R Z4753 u8 8) u78 78),(R Z7746 u104 104),Z1147⟩,⟨Z1958,Z5994,Z1958,Z1958⟩,⟨(R Z2803 u120 120),(R (R Z6740 u71 71) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z596,Z3860,(R Z7396 u128 128),Z596⟩,⟨(R u27 Z1367 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2255 108),(R Z6157 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2950 57),(R Z6857 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z780,(R Z4148 u78 78),Z7501,Z780⟩,⟨Z1513,(R Z5162 u78 78),Z1513,Z1513⟩,⟨Z2395,Z6392,Z2395,Z2395⟩,⟨Z3194,(R (R Z6960 u21 21) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3465,(R Z7090 u71 71),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1006,Z4518,(R (R Z7625 u21 21) u85 85),Z1006⟩,⟨Z1765,(R Z5709 u36 36),Z1765,Z1765⟩,⟨Z2639,Z6589,Z2639,Z2639⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3710,Z7314,(R (R Z402 u71 71) u104 104)⟩,⟨(R u56 Z1208 56),(R Z4773 u8 8),(R (R Z7775 u104 104) u128 128),(R u56 Z1208 56)⟩,⟨(R u57 Z2067 57),Z6043,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2852,Z6782,Z2852,Z2852⟩⟩,⟨⟨Z631,Z3883,(R (R Z7418 u21 21) u85 85),Z631⟩,⟨(R u91 Z1388 91),(R Z4902 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),(R Z6261 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6886 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z813,Z4222,Z7526,Z813⟩,⟨Z1537,Z5214,Z1537,Z1537⟩,⟨Z2432,(R (R Z6413 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3252,(R Z6981 u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R (R Z7110 u71 71) u104 104),(R u65 Z116 65)⟩,⟨(R u116 Z1031 116),(R Z4582 u36 36),Z7657,(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5768 u36 36),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z6625 u104 104) u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3750,Z7337,(R u74 Z501 74)⟩,⟨(R Z1250 u120 120),(R Z4802 u8 8),(R (R Z7811 u104 104) u128 128),(R Z1250 u120 120)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6080,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u56 Z2879 56),(R (R Z6807 u21 21) u85 85),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z685,(R Z4006 u8 8),Z7448,Z685⟩,⟨(R u91 Z1421 91),(R Z5081 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6319 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z6920,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4302,Z7555,(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),(R Z5381 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),(R (R Z6439 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3277,Z7006,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R Z7056 u71 71),(R u1 Z11 1)⟩,⟨Z927,Z4410,(R (R Z7582 u21 21) u85 85),Z927⟩,⟨Z1640,Z5478,Z1640,Z1640⟩,⟨Z2561,Z6488,Z2561,Z2561⟩⟩,⟨⟨Z192,Z3596,(R Z7140 u71 71),Z192⟩,⟨Z1134,Z4682,Z7718,Z1134⟩,⟨(R u101 Z1899 101),Z5956,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2764 56),Z6725,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z560,Z3816,(R Z7371 u104 104),Z560⟩,⟨(R u74 Z1345 74),(R Z4842 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2198 108),(R (R (R Z6120 u21 21) u71 71) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2936 121),Z6837,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z757,Z4110,(R Z7487 u128 128),Z757⟩,⟨(R Z1499 u85 85),(R (R Z5138 u36 36) u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,(R Z6369 u104 104),Z2376,Z2376⟩,⟨Z3173,(R Z6945 u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z7076 u71 71),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4470,(R (R Z7603 u21 21) u85 85),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5571,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2586,Z6557,Z2586,Z2586⟩⟩,⟨⟨Z296,Z3661,(R (R Z7294 u21 21) u85 85),Z296⟩,⟨Z1167,(R (R (R Z4758 u8 8) u36 36) u78 78),Z7757,Z1167⟩,⟨(R u37 Z1962 37),Z6005,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2807 56),(R Z6746 u71 71),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u74 Z603 74),Z3864,Z7401,(R u74 Z603 74)⟩,⟨(R u27 Z1374 27),(R Z4869 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2259 108),(R Z6162 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),(R (R Z6862 u104 104) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,(R Z4162 u78 78),Z7506,Z787⟩,⟨Z1521,(R Z5172 u78 78),Z1521,Z1521⟩,⟨Z2406,(R Z6398 u128 128),Z2406,Z2406⟩,⟨Z3204,(R (R Z6965 u21 21) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R (R (R Z7095 u21 21) u71 71) u85 85),(R u65 Z67 65)⟩,⟨(R Z1014 u52 52),Z4530,(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z1014 u52 52)⟩,⟨(R Z1789 u36 36),Z5725,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2677 116),(R Z6598 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z406,Z3716,(R (R Z7320 u21 21) u85 85),Z406⟩,⟨Z1228,(R Z4777 u8 8),Z7788,Z1228⟩,⟨(R u121 Z2093 121),Z6053,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2856 u120 120),Z6791,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z643,(R (R Z3978 u8 8) u78 78),Z7424,Z643⟩,⟨(R u91 Z1393 91),(R Z5020 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),(R Z6290 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6890 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z823,Z4244,(R Z7531 u104 104),Z823⟩,⟨(R Z1547 u78 78),Z5261,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2437,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2437,Z2437⟩,⟨(R Z3260 u128 128),Z6989,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R Z7116 u71 71),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),Z4594,(R Z7664 u104 104),(R u116 Z1035 116)⟩,⟨(R u108 Z1859 108),(R Z5778 u36 36),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2706 37),Z6663,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z509 74),Z3757,Z7343,(R u74 Z509 74)⟩,⟨Z1254,(R Z4806 u8 8),Z7834,Z1254⟩,⟨(R u74 Z2150 74),Z6090,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2917 57),(R (R Z6812 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4016 u8 8),(R Z7453 u104 104),(R Z694 u10 10)⟩,⟨(R u91 Z1425 91),(R Z5089 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6331,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3123 57),(R Z6924 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z894,Z4310,(R Z7560 u128 128),Z894⟩,⟨(R u91 Z1591 91),Z5424,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z6445 u21 21) u85 85) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u56 Z3281 56),(R Z7011 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R (R Z7060 u71 71) u104 104),(R u65 Z19 65)⟩,⟨Z932,Z4426,(R (R (R Z7587 u21 21) u85 85) u128 128),Z932⟩,⟨Z1653,Z5482,Z1653,Z1653⟩,⟨(R u116 Z2571 116),Z6497,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,(R (R Z7147 u71 71) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z4700,(R Z7733 u104 104),Z1138⟩,⟨(R u101 Z1904 101),Z5969,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2778 u38 38),(R Z6730 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3830,(R (R Z7376 u104 104) u128 128),(R (R Z587 u10 10) u44 44)⟩,⟨Z1351,(R (R Z4849 u8 8) u36 36),Z1351,Z1351⟩,⟨Z2209,(R Z6130 u71 71),Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z6843,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4124 u78 78),(R (R Z7491 u21 21) u85 85),(R Z771 u71 71)⟩,⟨Z1504,(R (R Z5148 u36 36) u78 78),Z1504,Z1504⟩,⟨(R Z2380 u78 78),Z6378,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3179,Z6950,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z35,Z3446,(R (R Z7081 u71 71) u128 128),Z35⟩,⟨(R u91 Z980 91),Z4502,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u91 Z980 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5601,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2616 u52 52),(R Z6569 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3670,Z7304,(R Z322 u8 8)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z4762 u8 8) u78 78),(R Z7762 u128 128),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),Z6018,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2815 56),Z6768,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3874,Z7409,(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1379 91),(R Z4882 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2263 108),Z6240,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2976 121),(R Z6873 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4180 u78 78),Z7512,(R Z799 u8 8)⟩,⟨Z1525,(R Z5180 u78 78),Z1525,Z1525⟩,⟨Z2416,(R (R Z6402 u21 21) u85 85),Z2416,Z2416⟩,⟨(R Z3208 u128 128),(R (R (R Z6970 u21 21) u85 85) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u65 Z71 65)⟩,⟨Z1021,Z4548,(R Z7644 u104 104),Z1021⟩,⟨Z1812,Z5751,Z1812,Z1812⟩,⟨(R u116 Z2687 116),(R Z6608 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3722,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1233,(R Z4784 u8 8),(R Z7795 u128 128),Z1233⟩,⟨Z2112,Z6061,Z2112,Z2112⟩,⟨(R u56 Z2862 56),Z6797,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z669 u78 78),(R Z3984 u8 8),Z7431,(R Z669 u78 78)⟩,⟨(R u27 Z1397 27),(R Z5064 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),(R (R Z6297 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,(R Z6895 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z827 u78 78),Z4252,(R Z7538 u128 128),(R Z827 u78 78)⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨Z2444,(R (R Z6426 u21 21) u85 85),Z2444,Z2444⟩,⟨(R u56 Z3266 56),Z6995,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3570,(R Z7123 u71 71),(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,Z4638,Z7679,Z1107⟩,⟨(R u37 Z1885 37),Z5799,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2722 u21 21),(R Z6672 u128 128),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u27 Z515 27),Z3776,Z7351,(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4812 u8 8),(R Z7841 u128 128),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6095,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2921 57),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z729,(R Z4026 u8 8),(R Z7463 u104 104),Z729⟩,⟨Z1446,(R Z5093 u78 78),Z1446,Z1446⟩,⟨Z2333,Z6342,Z2333,Z2333⟩,⟨(R u121 Z3137 121),Z6930,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z901,Z4328,(R (R Z7567 u21 21) u85 85),Z901⟩,⟨(R u91 Z1598 91),Z5445,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2497 57),Z6459,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3319,Z7022,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R (R Z7067 u71 71) u128 128),(R u65 Z23 65)⟩,⟨Z936,Z4444,(R (R Z7592 u21 21) u85 85),Z936⟩,⟨(R Z1657 u128 128),Z5491,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2578 116),Z6522,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3632,(R Z7161 u71 71),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),Z4728,(R Z7740 u128 128),(R Z1142 u85 85)⟩,⟨(R u101 Z1939 101),(R (R Z5980 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2799,(R (R (R Z6735 u21 21) u71 71) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3839,(R Z7387 u128 128),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1362 27),(R Z4858 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2251 108),(R (R Z6139 u71 71) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨(R Z775 u71 71),(R Z4136 u78 78),(R (R Z7496 u21 21) u85 85),(R Z775 u71 71)⟩,⟨Z1508,(R (R Z5155 u36 36) u78 78),Z1508,Z1508⟩,⟨Z2386,Z6384,Z2386,Z2386⟩,⟨Z3183,Z6956,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7085 u71 71),(R u1 Z41 1)⟩,⟨Z992,Z4510,(R (R Z7620 u21 21) u85 85),Z992⟩,⟨Z1760,Z5656,Z1760,Z1760⟩,⟨(R u116 Z2624 116),Z6577,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z391,Z3692,Z7309,Z391⟩,⟨Z1201,(R Z4769 u8 8),(R Z7770 u104 104),Z1201⟩,⟨(R u101 Z1996 101),(R Z6032 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2847,Z6776,Z2847,Z2847⟩⟩,⟨⟨(R u108 Z611 108),Z3879,(R (R Z7413 u21 21) u85 85),(R u108 Z611 108)⟩,⟨(R u91 Z1383 91),(R Z4891 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2267 108),Z6247,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2980 121),Z6881,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z808,(R Z4188 u78 78),Z7520,Z808⟩,⟨Z1530,(R Z5192 u78 78),Z1530,Z1530⟩,⟨Z2427,(R (R Z6406 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3219,Z6976,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3514,(R (R (R Z7105 u21 21) u71 71) u85 85),(R u1 Z99 1)⟩,⟨Z1027,(R Z4564 u36 36),Z7650,Z1027⟩,⟨Z1817,(R Z5759 u36 36),Z1817,Z1817⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z6618 u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u65 Z447 65)⟩,⟨Z1241,(R Z4797 u8 8),(R Z7806 u104 104),Z1241⟩,⟨(R (R Z2139 u10 10) u44 44),Z6066,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u56 Z2869 56),Z6803,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z675,(R Z3992 u8 8),Z7441,Z675⟩,⟨(R u27 Z1401 27),(R Z5072 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6303,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6900 u71 71) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z833 1),Z4272,(R Z7544 u104 104),(R u1 Z833 1)⟩,⟨(R u27 Z1566 27),Z5326,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,(R (R Z6431 u21 21) u85 85),Z2451,Z2451⟩,⟨(R u56 Z3272 56),(R Z7000 u128 128),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z176,Z3577,(R (R Z7129 u71 71) u104 104),Z176⟩,⟨Z1111,Z4650,Z7688,Z1111⟩,⟨(R u101 Z1891 101),Z5850,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),(R Z6712 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,Z7359,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4825 u8 8),(R Z7848 u128 128),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,(R Z6099 u128 128),Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z738,(R Z4038 u8 8),Z7474,Z738⟩,⟨(R Z1473 u21 21),(R Z5100 u78 78),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,(R (R Z6349 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z6934,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z910,Z4348,(R (R Z7572 u21 21) u85 85),Z910⟩,⟨Z1620,Z5451,Z1620,Z1620⟩,⟨(R u121 Z2523 121),(R Z6464 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3337,Z7028,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z7036 u128 128),(R u1 Z5 1)⟩,⟨Z921,Z4366,(R (R Z7578 u21 21) u85 85),Z921⟩,⟨Z1632,(R Z5472 u36 36),Z1632,Z1632⟩,⟨Z2551,Z6483,Z2551,Z2551⟩⟩,⟨⟨Z189,Z3593,(R (R Z7136 u71 71) u128 128),Z189⟩,⟨(R Z1117 u21 21),Z4669,Z7699,(R Z1117 u21 21)⟩,⟨(R u101 Z1896 101),Z5953,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2757 56),Z6719,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3803,Z7365,(R u91 Z555 91)⟩,⟨(R Z1331 u10 10),(R Z4836 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2193 u44 44),(R (R (R Z6117 u21 21) u71 71) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),Z6830,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z751,(R Z4048 u8 8),Z7481,Z751⟩,⟨(R Z1495 u85 85),(R Z5124 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2354 u38 38),Z6359,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3161,Z6941,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3433,(R Z7072 u71 71),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),Z4462,(R (R Z7599 u21 21) u85 85),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5500,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2583 116),Z6546,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z289,Z3642,(R (R Z7171 u71 71) u128 128),Z289⟩,⟨Z1148,(R (R Z4754 u8 8) u78 78),(R (R Z7747 u104 104) u128 128),Z1148⟩,⟨(R u37 Z1959 37),(R Z5997 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2804,(R Z6742 u71 71),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z598 108),Z3861,(R Z7397 u128 128),(R u108 Z598 108)⟩,⟨(R u27 Z1368 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2256 108),(R Z6158 u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2951 57),(R Z6858 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z781,(R (R Z4150 u36 36) u78 78),Z7502,Z781⟩,⟨Z1517,(R Z5165 u78 78),Z1517,Z1517⟩,⟨Z2401,Z6393,Z2401,Z2401⟩,⟨Z3201,(R (R Z6961 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R Z7092 u71 71),(R u65 Z64 65)⟩,⟨(R Z1011 u52 52),Z4522,(R (R (R Z7626 u21 21) u85 85) u128 128),(R Z1011 u52 52)⟩,⟨(R Z1786 u36 36),(R Z5710 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2646,Z6591,Z2646,Z2646⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3712,Z7315,(R (R Z403 u71 71) u104 104)⟩,⟨(R u56 Z1210 56),(R (R Z4774 u8 8) u36 36),Z7782,(R u56 Z1210 56)⟩,⟨(R u57 Z2070 57),Z6044,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2853 u120 120),(R Z6785 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z639,Z3885,(R (R Z7420 u21 21) u85 85),Z639⟩,⟨(R u91 Z1389 91),(R (R Z4911 u36 36) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2272 108),(R Z6264 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6887 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z820,Z4226,Z7528,Z820⟩,⟨Z1539,Z5215,Z1539,Z1539⟩,⟨Z2433,(R (R Z6414 u21 21) u85 85),Z2433,Z2433⟩,⟨Z3257,Z6982,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7112 u71 71),(R u65 Z117 65)⟩,⟨Z1032,(R Z4584 u36 36),Z7658,Z1032⟩,⟨(R u108 Z1853 108),(R Z5772 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z6627 u104 104) u128 128),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z3752,Z7338,(R (R u74 Z506 74) u78 78)⟩,⟨(R Z1251 u120 120),(R (R Z4803 u8 8) u36 36),(R Z7815 u104 104),(R Z1251 u120 120)⟩,⟨(R u108 Z2144 108),Z6081,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R (R Z6808 u21 21) u85 85),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z686,(R Z4008 u8 8),Z7450,Z686⟩,⟨(R u91 Z1422 91),(R Z5085 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z6320 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3110 57),Z6921,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z883,Z4304,(R Z7556 u128 128),Z883⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,(R (R Z6440 u21 21) u85 85),Z2465,Z2465⟩,⟨(R u56 Z3278 56),Z7007,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7057 u71 71),(R u1 Z15 1)⟩,⟨Z929,Z4412,(R (R Z7583 u21 21) u85 85),Z929⟩,⟨Z1643,Z5479,Z1643,Z1643⟩,⟨(R Z2563 u52 52),Z6493,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z193,Z3598,(R Z7143 u71 71),Z193⟩,⟨Z1135,Z4686,Z7720,Z1135⟩,⟨(R u101 Z1901 101),(R Z5958 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2766 56),Z6726,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z565,Z3823,(R Z7372 u104 104),Z565⟩,⟨(R u74 Z1347 74),(R Z4843 u8 8),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2201 108),(R Z6126 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2939 121),Z6839,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z760,Z4112,(R Z7488 u128 128),Z760⟩,⟨Z1500,(R Z5141 u78 78),Z1500,Z1500⟩,⟨(R Z2377 u78 78),(R Z6370 u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3174,(R (R Z6946 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,(R Z7077 u71 71),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4472,(R (R (R Z7604 u21 21) u85 85) u128 128),(R u91 Z973 91)⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨Z2587,Z6559,Z2587,Z2587⟩⟩,⟨⟨(R Z297 u78 78),Z3663,Z7296,(R Z297 u78 78)⟩,⟨(R Z1170 u21 21),(R (R Z4759 u8 8) u78 78),(R Z7758 u128 128),(R Z1170 u21 21)⟩,⟨(R u37 Z1969 37),Z6006,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2810 56),(R (R Z6747 u71 71) u128 128),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3866,(R Z7403 u104 104),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1376 27),(R Z4870 u8 8),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2260 108),(R (R Z6166 u71 71) u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2955 57),Z6869,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z790,(R Z4166 u78 78),Z7507,Z790⟩,⟨Z1522,(R Z5175 u78 78),Z1522,Z1522⟩,⟨Z2409,(R Z6399 u128 128),Z2409,Z2409⟩,⟨(R Z3205 u128 128),(R (R Z6966 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R (R (R Z7096 u21 21) u71 71) u85 85),(R u65 Z68 65)⟩,⟨(R Z1015 u52 52),Z4542,Z7633,(R Z1015 u52 52)⟩,⟨Z1791,Z5735,Z1791,Z1791⟩,⟨(R u116 Z2681 116),(R Z6599 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3718,(R (R Z7321 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1229,(R Z4781 u8 8),Z7789,Z1229⟩,⟨(R u121 Z2100 121),Z6055,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2857 u120 120),(R Z6792 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z3980 u8 8) u78 78),(R Z7426 u104 104),(R Z665 u78 78)⟩,⟨Z1394,(R Z5058 u78 78),Z1394,Z1394⟩,⟨Z2276,Z6293,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6891 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z824 u78 78),Z4246,Z7533,(R Z824 u78 78)⟩,⟨(R Z1550 u78 78),Z5265,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2438,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2438,Z2438⟩,⟨(R Z3262 u128 128),Z6990,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3564,(R Z7118 u71 71),(R Z139 u71 71)⟩,⟨Z1036,Z4614,Z7673,Z1036⟩,⟨(R u116 Z1860 116),(R Z5782 u36 36),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2708 37),Z6664,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z3762,Z7344,(R (R u74 Z510 74) u78 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4807 u8 8),Z7835,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2152 74),Z6091,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2918 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z724,(R Z4020 u8 8),Z7458,Z724⟩,⟨(R u91 Z1426 91),(R Z5090 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6337,Z2325,Z2325⟩,⟨(R u57 Z3124 57),Z6926,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z895,Z4318,Z7564,Z895⟩,⟨(R u91 Z1592 91),Z5428,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2488,Z2488⟩,⟨(R u56 Z3282 56),(R Z7013 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7063 u71 71),(R u65 Z20 65)⟩,⟨Z933,(R Z4430 u36 36),(R (R Z7588 u21 21) u85 85),Z933⟩,⟨(R Z1654 u128 128),Z5485,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2573,(R Z6501 u104 104),Z2573,Z2573⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,(R (R (R Z7151 u71 71) u104 104) u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1139,Z4722,Z7735,Z1139⟩,⟨(R u101 Z1936 101),Z5974,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2788,(R Z6732 u71 71),Z2788,Z2788⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3833,Z7383,(R (R Z588 u10 10) u44 44)⟩,⟨(R u74 Z1352 74),(R Z4852 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2214,(R Z6132 u71 71),Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z6845,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4126 u78 78),(R (R Z7492 u21 21) u85 85),(R Z772 u71 71)⟩,⟨Z1505,(R (R Z5150 u36 36) u78 78),Z1505,Z1505⟩,⟨(R Z2381 u78 78),Z6379,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3180,(R Z6951 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3449,(R (R (R Z7082 u21 21) u71 71) u85 85),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4504,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u91 Z982 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5605,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2619 u52 52),(R Z6570 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3689,(R Z7306 u128 128),(R Z323 u8 8)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z4765 u8 8) u78 78),Z7766,(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1973 37),(R Z6025 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2819,Z6770,Z2819,Z2819⟩⟩,⟨⟨Z608,Z3875,(R Z7410 u128 128),Z608⟩,⟨(R u91 Z1380 91),(R Z4886 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),(R (R Z6241 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2977 121),Z6875,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4182 u78 78),Z7513,(R Z801 u8 8)⟩,⟨Z1526,(R Z5181 u78 78),Z1526,Z1526⟩,⟨Z2417,(R (R Z6403 u21 21) u85 85),Z2417,Z2417⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3509,(R (R (R Z7101 u21 21) u71 71) u85 85),Z88⟩,⟨(R u116 Z1022 116),Z4550,Z7646,(R u116 Z1022 116)⟩,⟨Z1813,Z5752,Z1813,Z1813⟩,⟨(R u116 Z2688 116),(R Z6610 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3724,(R (R Z7326 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1235,(R Z4785 u8 8),(R Z7796 u128 128),Z1235⟩,⟨Z2117,Z6062,Z2117,Z2117⟩,⟨(R u56 Z2863 56),(R Z6798 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z670,(R Z3986 u8 8),Z7432,Z670⟩,⟨(R u27 Z1398 27),(R Z5065 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),(R (R Z6298 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6896 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z828,Z4256,(R Z7540 u104 104),Z828⟩,⟨(R u27 Z1558 27),Z5318,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,(R (R Z6428 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3267,Z6996,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3572,(R Z7125 u71 71),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z4642,Z7680,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),Z5805,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2729 101),Z6703,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3780,Z7353,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4815 u8 8),(R Z7842 u128 128),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),Z6096,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2924 57),Z6819,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z732,(R Z4028 u8 8),(R Z7465 u104 104),Z732⟩,⟨Z1447,(R Z5094 u78 78),Z1447,Z1447⟩,⟨Z2336,Z6343,Z2336,Z2336⟩,⟨(R u121 Z3138 121),(R Z6931 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z904,Z4342,(R (R Z7568 u21 21) u85 85),Z904⟩,⟨Z1603,Z5446,Z1603,Z1603⟩,⟨(R u57 Z2499 57),Z6460,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3321,Z7024,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,(R Z7068 u71 71),(R u65 Z24 65)⟩,⟨(R u27 Z938 27),Z4446,(R (R Z7594 u21 21) u85 85),(R u27 Z938 27)⟩,⟨(R Z1658 u128 128),Z5492,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2579 116),Z6523,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3633,(R (R Z7162 u71 71) u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1144 u85 85),Z4732,(R Z7742 u104 104),(R Z1144 u85 85)⟩,⟨(R u101 Z1940 101),Z5982,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2800 u120 120),(R Z6736 u71 71),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z592 74),Z3854,Z7389,(R u74 Z592 74)⟩,⟨(R u27 Z1363 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2252 108),(R Z6146 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2947 57),Z6851,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4140 u78 78),(R (R Z7498 u21 21) u85 85),(R Z776 u71 71)⟩,⟨Z1509,(R (R Z5156 u36 36) u78 78),Z1509,Z1509⟩,⟨Z2388,Z6389,Z2388,Z2388⟩,⟨Z3184,Z6957,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R Z7086 u71 71),(R u1 Z42 1)⟩,⟨Z995,Z4512,(R (R Z7621 u21 21) u85 85),Z995⟩,⟨Z1761,Z5660,Z1761,Z1761⟩,⟨(R u116 Z2626 116),Z6578,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z393,Z3696,Z7310,Z393⟩,⟨Z1202,(R Z4770 u8 8),(R Z7771 u104 104),Z1202⟩,⟨(R u101 Z1998 101),Z6038,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2849,Z6777,Z2849,Z2849⟩⟩,⟨⟨Z618,Z3880,(R (R Z7414 u21 21) u85 85),Z618⟩,⟨(R u91 Z1384 91),(R Z4892 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),Z6248,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2981 121),(R Z6882 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4199,Z7522,Z809⟩,⟨Z1531,Z5193,Z1531,Z1531⟩,⟨Z2429,(R (R Z6407 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3233,Z6977,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128),(R u1 Z100 1)⟩,⟨(R u116 Z1028 116),(R Z4566 u36 36),(R Z7652 u104 104),(R u116 Z1028 116)⟩,⟨(R u108 Z1846 108),(R Z5760 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6619 u104 104),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3746,Z7333,(R u65 Z450 65)⟩,⟨Z1244,(R Z4799 u8 8),(R (R Z7807 u104 104) u128 128),Z1244⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6070 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u56 Z2873 56),Z6804,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z679,(R Z4000 u8 8),Z7442,Z679⟩,⟨(R u27 Z1402 27),(R Z5073 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6305,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6917,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u1 Z840 1),Z4286,(R (R Z7545 u104 104) u128 128),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z5345,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,(R (R Z6432 u21 21) u85 85),Z2455,Z2455⟩,⟨(R u56 Z3273 56),(R Z7001 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z184,Z3578,(R Z7131 u71 71),Z184⟩,⟨Z1112,Z4662,Z7691,Z1112⟩,⟨(R u101 Z1892 101),Z5851,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),(R Z6713 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,Z7360,(R u91 Z541 91)⟩,⟨Z1307,(R Z4826 u8 8),(R Z7852 u128 128),Z1307⟩,⟨(R u74 Z2161 74),(R Z6100 u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2929 57),Z6824,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,(R Z4040 u8 8),Z7476,Z739⟩,⟨Z1476,(R Z5101 u78 78),Z1476,Z1476⟩,⟨Z2348,(R (R Z6350 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u121 Z3149 121),Z6935,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z911,Z4358,(R (R Z7573 u21 21) u85 85),Z911⟩,⟨Z1621,Z5453,Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z6469,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3339,Z7029,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7054 u71 71),(R u1 Z9 1)⟩,⟨Z924,Z4378,(R (R Z7579 u21 21) u85 85),Z924⟩,⟨Z1634,Z5474,Z1634,Z1634⟩,⟨Z2558,Z6485,Z2558,Z2558⟩⟩,⟨⟨Z190,Z3594,(R (R Z7137 u71 71) u104 104),Z190⟩,⟨Z1132,Z4670,Z7702,Z1132⟩,⟨(R u101 Z1897 101),Z5954,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2758,Z6721,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z557 91),Z3805,Z7367,(R u91 Z557 91)⟩,⟨(R Z1332 u10 10),(R Z4838 u8 8),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R Z2195 u44 44),(R (R (R Z6118 u21 21) u71 71) u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),Z6833,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z753,(R Z4052 u78 78),(R Z7482 u128 128),Z753⟩,⟨Z1496,(R (R Z5128 u36 36) u78 78),Z1496,Z1496⟩,⟨(R Z2355 u38 38),Z6362,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3168,Z6943,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,(R Z7073 u71 71),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),Z4464,(R (R Z7600 u21 21) u85 85),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5507,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2584,Z6548,Z2584,Z2584⟩⟩,⟨⟨(R Z294 u78 78),Z3644,(R (R Z7172 u71 71) u128 128),(R Z294 u78 78)⟩,⟨Z1154,(R (R Z4756 u8 8) u78 78),Z7754,Z1154⟩,⟨(R u37 Z1960 37),(R Z5998 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2805 u120 120),(R Z6743 u71 71),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3862,(R (R Z7398 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R u27 Z1369 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2257 108),(R Z6159 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2952 57),(R Z6860 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z783,(R Z4154 u78 78),Z7503,Z783⟩,⟨Z1519,(R Z5169 u78 78),Z1519,Z1519⟩,⟨Z2403,Z6395,Z2403,Z2403⟩,⟨Z3202,(R (R Z6962 u21 21) u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R Z7093 u71 71),(R u65 Z65 65)⟩,⟨(R Z1012 u52 52),Z4526,(R (R Z7630 u21 21) u85 85),(R Z1012 u52 52)⟩,⟨(R Z1787 u36 36),(R Z5714 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2675 116),Z6595,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3713,Z7317,(R (R Z404 u71 71) u104 104)⟩,⟨(R u56 Z1214 56),(R Z4775 u8 8),Z7784,(R u56 Z1214 56)⟩,⟨(R u57 Z2074 57),(R (R Z6050 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2854 u120 120),Z6787,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z640,(R Z3974 u8 8),(R (R Z7421 u21 21) u85 85),Z640⟩,⟨(R u91 Z1390 91),(R Z4956 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2273 108),Z6269,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z821,Z4230,Z7529,Z821⟩,⟨Z1541,Z5219,Z1541,Z1541⟩,⟨Z2434,(R (R Z6415 u21 21) u85 85),Z2434,Z2434⟩,⟨(R Z3258 u128 128),Z6983,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7113 u71 71),(R u65 Z118 65)⟩,⟨(R u116 Z1033 116),(R Z4586 u36 36),(R Z7661 u104 104),(R u116 Z1033 116)⟩,⟨(R u116 Z1854 116),(R Z5773 u36 36),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2700,(R (R Z6628 u104 104) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z3754,Z7340,(R (R u74 Z507 74) u78 78)⟩,⟨(R Z1252 u120 120),(R Z4804 u8 8),(R (R Z7816 u104 104) u128 128),(R Z1252 u120 120)⟩,⟨(R u108 Z2145 108),Z6082,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2914 57),(R (R Z6809 u21 21) u85 85),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z687,(R (R Z4010 u8 8) u36 36),Z7451,Z687⟩,⟨(R u91 Z1423 91),(R Z5086 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6325,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z6922,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z887,Z4306,Z7558,Z887⟩,⟨(R u91 Z1586 91),Z5388,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2468 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u56 Z3279 56),(R Z7008 u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z7058 u71 71),(R u1 Z16 1)⟩,⟨Z930,Z4414,(R (R Z7585 u21 21) u85 85),Z930⟩,⟨Z1646,Z5480,Z1646,Z1646⟩,⟨(R u116 Z2568 116),Z6495,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3599,(R (R Z7144 u71 71) u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1136,Z4688,Z7721,Z1136⟩,⟨(R u101 Z1902 101),(R Z5960 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2768 56),Z6728,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z570,Z3828,(R Z7374 u104 104),Z570⟩,⟨(R u74 Z1349 74),(R Z4846 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2203 108),(R Z6127 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),(R Z6840 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z763,Z4114,(R (R Z7489 u21 21) u85 85),Z763⟩,⟨Z1501,(R Z5145 u78 78),Z1501,Z1501⟩,⟨(R Z2378 u78 78),(R Z6371 u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3175,Z6947,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,(R Z7079 u71 71),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4486,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u91 Z977 91)⟩,⟨Z1732,Z5595,Z1732,Z1732⟩,⟨Z2592,(R Z6566 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R Z298 u78 78),Z3665,(R Z7299 u104 104),(R Z298 u78 78)⟩,⟨Z1181,(R (R Z4760 u8 8) u78 78),Z7760,Z1181⟩,⟨(R u37 Z1970 37),Z6009,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2811 56),Z6765,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z605 74),Z3868,Z7405,(R u74 Z605 74)⟩,⟨(R u27 Z1377 27),(R Z4874 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),(R (R Z6168 u71 71) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),Z6871,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z793,(R Z4172 u78 78),Z7509,Z793⟩,⟨Z1523,(R Z5176 u78 78),Z1523,Z1523⟩,⟨Z2411,(R Z6400 u128 128),Z2411,Z2411⟩,⟨(R Z3206 u128 128),(R (R Z6968 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3491,(R (R (R Z7097 u21 21) u71 71) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z4544,Z7640,Z1018⟩,⟨Z1801,Z5736,Z1801,Z1801⟩,⟨(R u116 Z2682 116),(R Z6600 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3719,(R (R Z7322 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z1230,(R Z4782 u8 8),(R Z7790 u128 128),Z1230⟩,⟨(R u121 Z2102 121),Z6056,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,(R (R Z6793 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z666 u78 78),(R Z3982 u8 8),Z7428,(R Z666 u78 78)⟩,⟨(R u27 Z1395 27),(R Z5059 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z6295,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6892 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z825 u78 78),Z4248,Z7534,(R Z825 u78 78)⟩,⟨(R Z1551 u78 78),(R Z5270 u36 36),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2439,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2439,Z2439⟩,⟨Z3263,Z6992,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3568,(R Z7119 u71 71),Z141⟩,⟨Z1095,Z4616,Z7675,Z1095⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5788 u36 36),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 Z2712 37),Z6667,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z3763,Z7347,(R (R u74 Z511 74) u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4810 u8 8),(R Z7836 u128 128),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),Z6092,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2919 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z726,(R Z4022 u8 8),(R Z7460 u128 128),Z726⟩,⟨(R u91 Z1427 91),(R Z5091 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6339,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z6927,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z896,Z4320,(R Z7565 u128 128),Z896⟩,⟨(R u91 Z1596 91),Z5436,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z6456,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3284 56),(R Z7014 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R Z7065 u71 71),(R u65 Z21 65)⟩,⟨Z934,(R Z4432 u36 36),(R (R (R Z7589 u21 21) u85 85) u104 104),Z934⟩,⟨(R Z1655 u128 128),Z5487,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2574,Z6510,Z2574,Z2574⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3616,(R Z7158 u71 71),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1140,Z4724,Z7736,Z1140⟩,⟨(R u101 Z1937 101),(R (R Z5977 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,(R Z6733 u71 71),Z2796,Z2796⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3835,Z7385,(R (R Z589 u10 10) u44 44)⟩,⟨(R u74 Z1353 74),(R Z4856 u8 8),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2222,(R Z6134 u71 71),Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6846,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z773,(R Z4128 u78 78),(R (R (R Z7493 u21 21) u85 85) u104 104),Z773⟩,⟨Z1506,(R (R Z5151 u36 36) u78 78),Z1506,Z1506⟩,⟨Z2382,Z6380,Z2382,Z2382⟩,⟨Z3181,Z6953,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z7083 u71 71),(R u1 Z38 1)⟩,⟨Z985,Z4506,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z985⟩,⟨(R Z1737 u38 38),(R Z5616 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2621 116),(R Z6571 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3690,(R (R Z7307 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4766 u8 8) u78 78),(R Z7767 u128 128),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1974 37),(R Z6027 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2821,(R Z6771 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u108 Z609 108),Z3876,(R (R Z7411 u21 21) u85 85),(R u108 Z609 108)⟩,⟨(R u91 Z1381 91),(R Z4887 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),(R (R Z6242 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2978 121),Z6876,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4184 u78 78),Z7516,(R Z802 u8 8)⟩,⟨Z1527,(R Z5190 u78 78),Z1527,Z1527⟩,⟨Z2418,(R (R Z6404 u21 21) u85 85),Z2418,Z2418⟩,⟨(R Z3210 u128 128),Z6973,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,(R (R (R Z7102 u21 21) u71 71) u85 85),(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z4552,Z7647,(R u116 Z1025 116)⟩,⟨Z1814,(R Z5754 u36 36),Z1814,Z1814⟩,⟨(R u116 Z2689 116),(R Z6612 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3742,(R (R Z7327 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1238,(R Z4788 u8 8),(R Z7803 u104 104),Z1238⟩,⟨Z2122,Z6063,Z2122,Z2122⟩,⟨(R u56 Z2867 56),Z6800,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z673,(R Z3988 u8 8),Z7434,Z673⟩,⟨(R u27 Z1399 27),(R Z5066 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R (R Z6299 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3074 u52 52),(R Z6898 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z829 u78 78),Z4264,(R Z7541 u104 104),(R Z829 u78 78)⟩,⟨(R u27 Z1564 27),Z5320,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2449,(R (R Z6429 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3268,Z6998,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3574,(R Z7126 u71 71),(R (R Z166 u8 8) u36 36)⟩,⟨Z1109,Z4646,Z7685,Z1109⟩,⟨(R u101 Z1889 101),Z5814,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),(R Z6707 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3784,(R Z7354 u104 104),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4816 u8 8) u36 36),Z7846,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6097 u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2925 57),Z6820,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z733,(R Z4030 u8 8),(R Z7466 u104 104),Z733⟩,⟨(R Z1469 u21 21),(R Z5095 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z6344,Z2341,Z2341⟩,⟨(R u121 Z3142 121),Z6932,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z906,Z4344,(R (R Z7569 u21 21) u85 85),Z906⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z6461 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,Z7025,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,(R (R (R Z7069 u21 21) u71 71) u85 85),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4448,(R (R Z7595 u21 21) u85 85),(R u27 Z941 27)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R u116 Z2580 116),Z6534,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3635,(R Z7165 u71 71),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1145 u85 85),(R (R Z4751 u8 8) u78 78),(R Z7743 u104 104),(R Z1145 u85 85)⟩,⟨(R u101 Z1941 101),Z5990,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2801 u120 120),(R Z6738 u71 71),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z593 74),Z3858,Z7390,(R u74 Z593 74)⟩,⟨(R u27 Z1364 27),(R (R Z4860 u8 8) u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2253 108),(R Z6150 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2948 57),Z6853,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z777,(R Z4144 u78 78),(R (R Z7499 u21 21) u85 85),Z777⟩,⟨Z1510,(R Z5158 u78 78),Z1510,Z1510⟩,⟨Z2389,Z6390,Z2389,Z2389⟩,⟨Z3192,(R Z6958 u128 128),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R (R Z7087 u71 71) u104 104),(R u1 Z45 1)⟩,⟨Z1001,(R Z4514 u36 36),(R (R (R Z7622 u21 21) u85 85) u128 128),Z1001⟩,⟨Z1762,(R Z5671 u36 36),Z1762,Z1762⟩,⟨(R u116 Z2627 116),Z6581,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z396,Z3707,Z7311,Z396⟩,⟨(R u56 Z1205 56),(R Z4771 u8 8),(R Z7773 u104 104),(R u56 Z1205 56)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6040,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2850,Z6779,Z2850,Z2850⟩⟩,⟨⟨Z619,Z3881,(R (R (R Z7415 u21 21) u85 85) u104 104),Z619⟩,⟨(R u91 Z1385 91),(R Z4893 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2269 108),Z6254,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2982 121),(R Z6883 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z811,Z4210,(R Z7523 u104 104),Z811⟩,⟨Z1533,Z5211,Z1533,Z1533⟩,⟨Z2430,(R (R Z6408 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3234,Z6979,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7108 u71 71),(R u1 Z101 1)⟩,⟨Z1029,(R Z4578 u36 36),Z7654,Z1029⟩,⟨(R u116 Z1847 116),(R Z5761 u36 36),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z6620 u104 104),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z3747,Z7334,(R u74 Z488 74)⟩,⟨Z1248,(R Z4800 u8 8),(R Z7809 u104 104),Z1248⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6072 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u56 Z2874 56),(R Z6805 u128 128),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z680,(R Z4002 u8 8),(R Z7445 u104 104),Z680⟩,⟨(R u27 Z1403 27),(R (R Z5078 u36 36) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6313,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6918,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u65 Z859 65),Z4288,Z7552,(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5371,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2458 u44 44),(R (R Z6437 u21 21) u85 85),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u56 Z3275 56),Z7003,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z185,Z3579,(R Z7132 u71 71),Z185⟩,⟨Z1113,Z4664,Z7694,Z1113⟩,⟨(R u101 Z1893 101),Z5852,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2753,Z6715,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3791,(R Z7361 u128 128),(R u91 Z544 91)⟩,⟨(R Z1328 u10 10),(R Z4827 u8 8),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2162 74),(R Z6106 u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2930 121),Z6826,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z742,(R Z4042 u8 8),Z7477,Z742⟩,⟨Z1483,(R Z5104 u78 78),Z1483,Z1483⟩,⟨(R Z2350 u38 38),(R (R Z6351 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z6936,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z914,Z4360,(R (R Z7575 u21 21) u85 85),Z914⟩,⟨Z1622,Z5462,Z1622,Z1622⟩,⟨Z2537,Z6471,Z2537,Z2537⟩,⟨Z3341,(R Z7030 u128 128),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R (R (R Z7055 u21 21) u71 71) u85 85),(R u1 Z10 1)⟩,⟨Z926,Z4380,(R (R (R Z7580 u21 21) u85 85) u104 104),Z926⟩,⟨Z1635,Z5475,Z1635,Z1635⟩,⟨Z2560,Z6487,Z2560,Z2560⟩⟩,⟨⟨Z191,Z3595,(R Z7139 u71 71),Z191⟩,⟨Z1133,Z4672,Z7703,Z1133⟩,⟨(R u101 Z1898 101),Z5955,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2760,(R Z6723 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z558 91),Z3813,(R Z7369 u128 128),(R u91 Z558 91)⟩,⟨Z1344,(R (R Z4839 u8 8) u36 36),Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R (R (R Z6119 u21 21) u71 71) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2935 121),Z6836,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z754,Z4078,Z7486,Z754⟩,⟨(R Z1498 u85 85),(R Z5135 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2367,Z6365,Z2367,Z2367⟩,⟨Z3172,Z6944,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,(R (R Z7074 u71 71) u104 104),(R u65 Z30 65)⟩,⟨(R u91 Z970 91),Z4468,(R (R Z7602 u21 21) u85 85),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5550 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2585,Z6550,Z2585,Z2585⟩⟩,⟨⟨(R Z295 u78 78),Z3645,Z7293,(R Z295 u78 78)⟩,⟨Z1158,(R (R Z4757 u8 8) u78 78),Z7756,Z1158⟩,⟨(R u37 Z1961 37),(R Z6000 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,(R Z6745 u71 71),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z602 74),Z3863,Z7399,(R u74 Z602 74)⟩,⟨(R u27 Z1372 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2258 108),(R Z6160 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2953 57),(R Z6861 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,(R Z4156 u78 78),(R Z7504 u104 104),Z784⟩,⟨Z1520,(R Z5171 u78 78),Z1520,Z1520⟩,⟨Z2404,(R Z6397 u128 128),Z2404,Z2404⟩,⟨Z3203,(R (R (R Z6963 u21 21) u85 85) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3472,(R (R Z7094 u71 71) u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1013 u52 52),Z4528,(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z1013 u52 52)⟩,⟨(R Z1788 u36 36),Z5718,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2676 116),(R Z6597 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3715,Z7318,(R Z405 u104 104)⟩,⟨(R u56 Z1219 56),(R Z4776 u8 8),(R Z7786 u128 128),(R u56 Z1219 56)⟩,⟨(R u57 Z2076 57),(R (R Z6052 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2855 u120 120),Z6790,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z642,(R Z3976 u8 8),(R (R (R Z7422 u21 21) u85 85) u128 128),Z642⟩,⟨(R u91 Z1391 91),Z5010,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2274 108),Z6282,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6889 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z822,Z4242,(R Z7530 u128 128),Z822⟩,⟨Z1544,Z5221,Z1544,Z1544⟩,⟨Z2435,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2435,Z2435⟩,⟨(R Z3259 u128 128),Z6986,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R Z7115 u71 71),(R u65 Z129 65)⟩,⟨(R u116 Z1034 116),(R Z4588 u36 36),(R Z7662 u104 104),(R u116 Z1034 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5777 u36 36),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2703 37),Z6662,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z3756,Z7341,(R (R u74 Z508 74) u78 78)⟩,⟨(R Z1253 u120 120),(R Z4805 u8 8),(R (R Z7817 u104 104) u128 128),(R Z1253 u120 120)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6089,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2915 57),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z691,(R (R Z4012 u8 8) u36 36),(R Z7452 u128 128),Z691⟩,⟨(R u91 Z1424 91),(R Z5088 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6328,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z6923,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z890,Z4308,Z7559,Z890⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2474 108),(R (R Z6443 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3280,(R Z7010 u104 104),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z7059 u71 71),(R u1 Z18 1)⟩,⟨Z931,Z4416,(R (R Z7586 u21 21) u85 85),Z931⟩,⟨Z1649,Z5481,Z1649,Z1649⟩,⟨(R u116 Z2570 116),Z6496,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3603,(R (R Z7146 u71 71) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1137,Z4690,Z7724,Z1137⟩,⟨(R u101 Z1903 101),Z5965,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2771,Z6729,Z2771,Z2771⟩⟩,⟨⟨Z582,Z3829,(R Z7375 u104 104),Z582⟩,⟨(R u74 Z1350 74),(R Z4847 u8 8),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2205 108),(R Z6128 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2941 121),Z6842,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z766,Z4116,(R (R Z7490 u21 21) u85 85),Z766⟩,⟨Z1503,(R Z5146 u78 78),Z1503,Z1503⟩,⟨(R Z2379 u78 78),(R Z6372 u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3178,Z6949,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,(R Z7080 u71 71),(R u65 Z34 65)⟩,⟨(R u91 Z979 91),Z4490,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u91 Z979 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5598 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,(R Z6568 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R Z321 u8 8),Z3668,Z7301,(R Z321 u8 8)⟩,⟨Z1183,(R (R Z4761 u8 8) u78 78),Z7761,Z1183⟩,⟨(R u37 Z1971 37),Z6010,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2813 56),(R (R Z6766 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3873,Z7408,(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1378 91),(R Z4876 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),Z6238,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),Z6872,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z796,(R Z4178 u78 78),Z7510,Z796⟩,⟨Z1524,(R Z5177 u78 78),Z1524,Z1524⟩,⟨Z2414,(R (R Z6401 u21 21) u85 85),Z2414,Z2414⟩,⟨(R Z3207 u128 128),(R (R Z6969 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3495,(R (R (R Z7098 u21 21) u71 71) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1019 116),Z4546,Z7643,(R u116 Z1019 116)⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨(R u116 Z2683 116),(R Z6605 u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3721,(R (R Z7323 u21 21) u85 85),(R Z429 u10 10)⟩,⟨Z1232,(R Z4783 u8 8),Z7794,Z1232⟩,⟨(R u121 Z2106 121),Z6060,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2861 56),Z6794,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z668 u78 78),(R Z3983 u8 8),Z7429,(R Z668 u78 78)⟩,⟨(R u27 Z1396 27),(R Z5062 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),Z6296,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6893 u71 71) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z826 u78 78),Z4250,Z7536,(R Z826 u78 78)⟩,⟨(R Z1552 u78 78),(R Z5276 u36 36),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2443,(R (R Z6425 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3265,(R Z6993 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3569,(R Z7122 u71 71),(R Z162 u8 8)⟩,⟨Z1106,Z4622,Z7676,Z1106⟩,⟨(R u37 Z1879 37),Z5796,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R Z6670 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z512,Z3775,Z7350,Z512⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4811 u8 8),Z7840,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2155 108),Z6093,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2920 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z728,(R Z4024 u8 8),(R Z7462 u104 104),Z728⟩,⟨(R u91 Z1429 91),(R (R Z5092 u36 36) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2330,Z6341,Z2330,Z2330⟩,⟨(R u121 Z3136 121),Z6929,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z898,Z4326,(R Z7566 u128 128),Z898⟩,⟨(R u91 Z1597 91),Z5440,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),Z6457,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3317,(R (R Z7015 u104 104) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7066 u71 71),(R u65 Z22 65)⟩,⟨Z935,Z4442,(R (R Z7591 u21 21) u85 85),Z935⟩,⟨(R Z1656 u128 128),Z5488,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2577,Z6521,Z2577,Z2577⟩⟩,⟨⟨Z247,Z3620,(R Z7160 u71 71),Z247⟩,⟨Z1141,Z4726,Z7739,Z1141⟩,⟨(R u101 Z1938 101),(R (R Z5978 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,(R Z6734 u71 71),Z2797,Z2797⟩⟩,⟨⟨(R Z590 u44 44),Z3837,Z7386,(R Z590 u44 44)⟩,⟨Z1355,(R Z4857 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2250 108),(R Z6136 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2945 121),(R Z6847 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4134 u78 78),(R (R Z7495 u21 21) u85 85),(R Z774 u71 71)⟩,⟨Z1507,(R (R Z5154 u36 36) u78 78),Z1507,Z1507⟩,⟨Z2383,Z6382,Z2383,Z2383⟩,⟨Z3182,Z6954,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R Z7084 u71 71),(R u1 Z39 1)⟩,⟨Z989,Z4508,(R (R Z7618 u21 21) u85 85),Z989⟩,⟨Z1759,Z5635,Z1759,Z1759⟩,⟨(R u116 Z2623 116),(R Z6572 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z390,Z3691,Z7308,Z390⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4767 u8 8) u78 78),(R Z7768 u128 128),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1995 101),(R Z6030 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z610 108),Z3878,(R (R Z7412 u21 21) u85 85),(R u108 Z610 108)⟩,⟨(R u91 Z1382 91),(R Z4888 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2266 108),Z6245,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2979 121),(R Z6877 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4186 u78 78),Z7519,(R Z803 u8 8)⟩,⟨Z1528,(R Z5191 u78 78),Z1528,Z1528⟩,⟨Z2420,(R (R Z6405 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3211,(R Z6974 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R (R (R Z7104 u21 21) u71 71) u85 85),(R u1 Z92 1)⟩,⟨Z1026,(R Z4562 u36 36),Z7649,Z1026⟩,⟨Z1815,(R Z5755 u36 36),Z1815,Z1815⟩,⟨(R u116 Z2693 116),(R Z6617 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3743,(R (R Z7329 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1239,(R (R Z4789 u8 8) u36 36),(R Z7805 u104 104),Z1239⟩,⟨Z2134,Z6064,Z2134,Z2134⟩,⟨(R u56 Z2868 56),Z6801,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z674,(R Z3990 u8 8),Z7438,Z674⟩,⟨(R u27 Z1400 27),(R Z5070 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6301,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6899 u71 71),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z830,Z4270,(R Z7543 u104 104),Z830⟩,⟨(R u27 Z1565 27),Z5321,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,(R (R Z6430 u21 21) u85 85),Z2450,Z2450⟩,⟨(R u56 Z3269 56),Z6999,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3575,(R Z7128 u71 71),(R (R Z167 u8 8) u36 36)⟩,⟨Z1110,Z4648,(R Z7686 u128 128),Z1110⟩,⟨(R u101 Z1890 101),Z5841,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),(R Z6711 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3786,Z7356,(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4824 u8 8),(R Z7847 u128 128),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6098 u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2926 57),(R Z6821 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z735,(R Z4032 u8 8),(R (R Z7467 u104 104) u128 128),Z735⟩,⟨Z1470,(R Z5099 u78 78),Z1470,Z1470⟩,⟨Z2342,(R Z6348 u128 128),Z2342,Z2342⟩,⟨(R u121 Z3143 121),(R (R Z6933 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z908,Z4346,(R (R (R Z7570 u21 21) u85 85) u104 104),Z908⟩,⟨Z1618,Z5448,Z1618,Z1618⟩,⟨(R u121 Z2519 121),(R Z6462 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3333,(R Z7026 u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3403,(R Z7070 u71 71),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4458,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5496,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2581 116),Z6535,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3637,(R (R Z7166 u71 71) u128 128),(R Z272 u38 38)⟩,⟨(R Z1146 u85 85),(R (R Z4752 u8 8) u78 78),(R Z7745 u104 104),(R Z1146 u85 85)⟩,⟨(R Z1957 u104 104),Z5993,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2802 u120 120),(R Z6739 u71 71),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3859,Z7395,(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1365 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),(R Z6151 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2949 57),(R Z6855 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z778,(R Z4146 u78 78),(R (R (R Z7500 u21 21) u85 85) u128 128),Z778⟩,⟨Z1512,(R Z5159 u78 78),Z1512,Z1512⟩,⟨Z2392,Z6391,Z2392,Z2392⟩,⟨Z3193,(R (R Z6959 u21 21) u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R Z7089 u71 71),(R u65 Z62 65)⟩,⟨Z1003,(R Z4516 u36 36),(R (R Z7624 u21 21) u85 85),Z1003⟩,⟨Z1763,(R Z5708 u36 36),Z1763,Z1763⟩,⟨(R u116 Z2630 116),Z6583,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3708,(R Z7312 u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1206,(R Z4772 u8 8),(R Z7774 u104 104),Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6041,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2851,(R (R Z6780 u21 21) u85 85),Z2851,Z2851⟩⟩,⟨⟨Z621,Z3882,(R (R Z7417 u21 21) u85 85),Z621⟩,⟨(R u91 Z1387 91),(R Z4901 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2270 108),Z6257,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2998,(R Z6885 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z812,(R Z4214 u36 36),Z7525,Z812⟩,⟨Z1535,Z5213,Z1535,Z1535⟩,⟨Z2431,(R (R Z6410 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3251,Z6980,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R Z7109 u71 71),(R u1 Z104 1)⟩,⟨(R u116 Z1030 116),(R Z4580 u36 36),Z7655,(R u116 Z1030 116)⟩,⟨Z1848,(R Z5767 u36 36),Z1848,Z1848⟩,⟨(R u116 Z2697 116),(R Z6622 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3749,(R Z7335 u104 104),(R u74 Z499 74)⟩,⟨(R Z1249 u120 120),(R Z4801 u8 8),(R Z7810 u104 104),(R Z1249 u120 120)⟩,⟨(R Z2142 u10 10),Z6078,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u56 Z2875 56),(R (R Z6806 u21 21) u85 85),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z681,(R Z4004 u8 8),Z7447,Z681⟩,⟨(R u27 Z1404 27),(R Z5079 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6317 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R (R Z6919 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z866 65),Z4292,Z7554,(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),(R Z5375 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),(R (R Z6438 u21 21) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3276,Z7004,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z186,Z3589,(R Z7134 u71 71),Z186⟩,⟨Z1114,Z4666,Z7695,Z1114⟩,⟨(R u101 Z1894 101),(R (R Z5902 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2754 56),Z6717,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3792,(R Z7362 u104 104),(R u91 Z550 91)⟩,⟨Z1329,(R (R Z4828 u8 8) u36 36),Z1329,Z1329⟩,⟨Z2170,(R Z6113 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z6827,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z744,(R Z4044 u8 8),(R Z7478 u128 128),Z744⟩,⟨Z1489,(R (R Z5105 u36 36) u78 78),Z1489,Z1489⟩,⟨(R Z2351 u38 38),Z6353,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,(R Z6938 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z918,Z4362,(R (R Z7576 u21 21) u85 85),Z918⟩,⟨Z1626,(R Z5465 u36 36),Z1626,Z1626⟩,⟨Z2541,Z6476,Z2541,Z2541⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39744 ok39744)
