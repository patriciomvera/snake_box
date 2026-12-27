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
private def s28723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 10920724719606218145828) (lf 900825490670485556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 8707556831907562078216) (lf 876635) (lf 876635)) (node (lf 140203773452495) (lf 882790197950447642) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7379454313395251101828) (lf 878307491057238046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783085) (lf 1071933684510515212) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248573974) (lf 693631310173945868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 8781650066171335786528) (lf 2023639) (lf 2023639))) (node (node (lf 10805780631) (lf 963875882702389312) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 1112519960582537248) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 882782501369053196) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 108864805060676) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53330676293657) (lf 109962706681900) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 1071964475467087940) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012120989734) (lf 891809487940616206) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408183) (lf 107760730112068) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 1144052857240010876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058124478226382986) (lf 8781388844198808289288) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657936433) (lf 8781713113267584204826) (lf 8657936433) (lf 8657936433))) (node (node (lf 9961448981879698046982) (lf 1144006673658003496) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417811) (lf 135802974158862) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 7305604284502109274124) (lf 14430052505) (lf 14430052505)) (node (lf 16980598971) (lf 7305703376888051138596) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550660251) (lf 136352864755832) (lf 12550660251) (lf 12550660251)) (node (lf 1126003273486450842) (lf 1062939679999754276) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265145767599913156766) (lf 8781650055176219508748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178765) (lf 15972810832) (lf 3178765) (lf 3178765))) (node (node (lf 123705863905425) (lf 1135009370343440442) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 135804584968272) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369576617) (lf 1071964470836232206) (lf 15369576617) (lf 15369576617)) (node (lf 3178821) (lf 990900778263347270) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 107213927612460) (lf 1122437) (lf 1122437)) (node (lf 130304812916909) (lf 891811141637423112) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449862223) (lf 8707655911099364409352) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 122056528871456) (lf 2007219) (lf 2007219))) (node (node (lf 10109185075051814371347) (lf 1135014320024813612) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16443220149) (lf 792718200235491354) (lf 16443220149) (lf 16443220149)) (node (lf 1117015867118911640) (lf 7305649320498383061004) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672121417788) (lf 8707755005684329529380) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1548429) (lf 1144037459983581280) (lf 1548429) (lf 1548429)) (node (lf 11658900734477227950124) (lf 1466448) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101321437) (lf 792721498568917006) (lf 15101321437) (lf 15101321437)) (node (lf 3424537) (lf 8117450194722365145136) (lf 3424537) (lf 3424537))) (node (node (lf 55528894341157) (lf 1144037460319125600) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 130850474614894) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 1071986461069115406) (lf 15906726115) (lf 15906726115)) (node (lf 3375445) (lf 8781650099156684619868) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 126453502009446) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 792710503654096908) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 8707754990291166740488) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 8707745996286051516448) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546515) (lf 1116991672963498036) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 10737836064) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 7231916387398939181068) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 107763951239216) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 837756401773658142) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 1048695) (lf 12685058221) (lf 12685058221)) (node (lf 59930162274341) (lf 990882084149297166) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375401) (lf 8781650074967428808752) (lf 3375401) (lf 3375401))) (node (node (lf 1368103) (lf 8264916056523206393896) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 738665108095483912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135037413930598572) (lf 120956614574106) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1008916280579457088) (lf 11342766245) (lf 11342766245)) (node (lf 1794253) (lf 87970057289736) (lf 1794253) (lf 1794253)) (node (lf 1144045712696983758) (lf 8707755000186771390490) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1138699) (lf 878296496611885096) (lf 1138699) (lf 1138699)) (node (lf 106114751783057) (lf 98415686975500) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038151) (lf 792710503452491788) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264583224) (lf 96768029491236) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1319065) (lf 1116998270033264704) (lf 1319065) (lf 1319065)) (node (lf 12416622761) (lf 792723697793630244) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 8707754992490189996044) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371))) (node (node (lf 1297089473536073752) (lf 1144008873016803372) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17114325151) (lf 990900775847247923) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 1062946276330831886) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 990899678751719492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 1112466082901360648) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 108860778528776) (lf 15906611405) (lf 15906611405)) (node (lf 1007733) (lf 6493992592248802672672) (lf 1007733) (lf 1007733))) (node (node (lf 88520417976457) (lf 878304193461829676) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466515) (lf 129749620252686) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 6051252709085342334988) (lf 15101239449) (lf 15101239449)) (node (lf 16846250171) (lf 8707655926492527198244) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832378011) (lf 139651399639166) (lf 14832378011) (lf 14832378011)) (node (lf 35738222026797) (lf 98417297588260) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 1071933685718958092) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293453) (lf 130856648556636) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 1135012668878323776) (lf 1335331) (lf 1335331)) (node (lf 869299194305118384) (lf 135805524607056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 126459139653800) (lf 999907975236206606) (lf 126459139653800) (lf 126459139653800)) (node (lf 3342661) (lf 1071965571556163654) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 102264246198330) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 999873890375589896) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 8191201120230085984264) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 7231916398394055458848) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 1116999921649516590) (lf 14161207443) (lf 14161207443)) (node (lf 466967) (lf 891811142845382682) (lf 466967) (lf 466967)) (node (lf 8255152219) (lf 8781388846397831544844) (lf 8255152219) (lf 8255152219)) (node (lf 139104664527069) (lf 1062939679261327396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282853200012) (lf 1135032463510175844) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139101174472891) (lf 14765416540) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 87966299193358) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162395) (lf 891809488611885104) (lf 3162395) (lf 3162395))) (node (node (lf 95119098552483) (lf 8264898033328603856920) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 6051162634893771505672) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 90170288537626) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 1071977666184069212) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 138548129915004) (lf 13355901063) (lf 13355901063)) (node (lf 130854635831471) (lf 882803942651101196) (lf 130854635831471) (lf 130854635831471)) (node (lf 1531287650685304900) (lf 1062924286098538504) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549861) (lf 8707755003485306273824) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 792721503333777440) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 8191147079233580695564) (lf 68725987057749) (lf 68725987057749)) (node (lf 1148555360443678910) (lf 122057602613296) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122606352326807) (lf 1008893187614048286) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 1112497971423395888) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 90168543707150) (lf 15369789637) (lf 15369789637)) (node (lf 3506473) (lf 8781532987974186729532) (lf 3506473) (lf 3506473))) (node (node (lf 6912598055) (lf 1144024267790204968) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 891787497707782152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413527748780) (lf 7231916395095520575514) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 9371954901322555981888) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794255) (lf 8707583853505326350344) (lf 1794255) (lf 1794255)) (node (lf 1144045712428351662) (lf 1062934181703188506) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 109964250382376) (lf 1155211) (lf 1155211)) (node (lf 106114751733905) (lf 90163376324622) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798001593970114710) (lf 990868890009583628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 11006509092) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 1144019867797536832) (lf 10805780617) (lf 10805780617)) (node (lf 16711622825) (lf 90165322604580) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 1062926485121794060) (lf 123710025195735) (lf 123710025195735)) (node (lf 3449251) (lf 120959567364166) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910161) (lf 837768496401563700) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221944865) (lf 1062958375723958342) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711999717) (lf 990895278289027086) (lf 16711999717) (lf 16711999717)) (node (lf 3473723) (lf 1071964472044535876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 83572548526104) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 806234502379896840) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 8781388857392947822624) (lf 1007699) (lf 1007699))) (node (node (lf 87970662154376) (lf 1008900880973791243) (lf 87970662154376) (lf 87970662154376)) (node (lf 11363716799950966136882) (lf 130853897093134) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101141145) (lf 8117288045344570212364) (lf 15101141145) (lf 15101141145)) (node (lf 68727731888189) (lf 7305793448880598712356) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12684845197) (lf 1135024763170685014) (lf 12684845197) (lf 12684845197)) (node (lf 68723570860077) (lf 12013928496) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 846761396367736846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 14899216478) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 123158725263456) (lf 15235063971) (lf 15235063971)) (node (lf 869298094524989600) (lf 999920075568562268) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925227) (lf 122052099571726) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 120954869743696) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 13422952587) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 74775381598216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 882780299124572168) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8707655924293503942688) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250788484) (lf 864790093830291508) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 974871) (lf 999897533902471194) (lf 974871) (lf 974871)) (node (lf 14967087323) (lf 107761535320076) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703836) (lf 8707854084876131860516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022421519) (lf 1135043458626453624) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 14899142750) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 1071944679626637326) (lf 7181492323) (lf 7181492323)) (node (lf 3440927) (lf 8781541988576371720240) (lf 3440927) (lf 3440927))) (node (node (lf 125906229469349) (lf 8265006119719660945432) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 630578719991365640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501029) (lf 738675006653104154) (lf 8389501029) (lf 8389501029)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 878296495538143256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719405) (lf 98415686582284) (lf 3288719405) (lf 3288719405)) (node (lf 14832804037) (lf 8707854069482969071624) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 1062937480238071840) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 31338296188937) (lf 1116994971498381370) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361316282518) (lf 87966299349024) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846489067604) (lf 7305757406889440149516) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 70927023841345) (lf 107764756545596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999887088878043286) (lf 783718703803252776) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228341807) (lf 990895284127760444) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 13288128526) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 891820483728162884) (lf 3457327) (lf 3457327))) (node (node (lf 15503581351) (lf 9298023798844391161900) (lf 15503581351) (lf 15503581351)) (node (lf 1646791) (lf 1062924286097997832) (lf 1646791) (lf 1646791)) (node (lf 8523735143) (lf 8191147086930162090010) (lf 8523735143) (lf 8523735143)) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 1144037464077221984) (lf 11342749833) (lf 11342749833)) (node (lf 1925315) (lf 738665111048454152) (lf 1925315) (lf 1925315)) (node (lf 8657952849) (lf 8781641055673546145818) (lf 8657952849) (lf 8657952849))) (node (node (lf 1206988890263601156) (lf 1116985075893731368) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 864788446778294416) (lf 974862) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101255881) (lf 76974403993612) (lf 15101255881) (lf 15101255881)) (node (lf 8255135803) (lf 130852890460196) (lf 8255135803) (lf 8255135803))) (node (node (lf 10404224882845061103626) (lf 123158725681248) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 138001528610971) (lf 990882085961695268) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862815) (lf 8707854071681992327180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 13288603718) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 1135006071808557108) (lf 12953329809) (lf 12953329809)) (node (lf 96716463925156082222497824) (lf 108860242059334) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16711999657) (lf 107757508788238) (lf 16711999657) (lf 16711999657)) (node (lf 3350935) (lf 1071965570347958342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 107212988088350) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 806241099449761800) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465167) (lf 7305703361494888349704) (lf 5436465167) (lf 5436465167)) (node (lf 2023669) (lf 107762877497376) (lf 2023669) (lf 2023669))) (node (node (lf 792721505079361672) (lf 1026927928967725100) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416622757) (lf 1112479278249050138) (lf 12416622757) (lf 12416622757)) (node (lf 1008923978503880856) (lf 720652914783420428) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 68727329366109) (lf 882795695508586532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1548449) (lf 1117015865977405536) (lf 1548449) (lf 1548449)) (node (lf 68723570810925) (lf 13288128563) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313249) (lf 1071941381091704846) (lf 70925010313249) (lf 70925010313249)) (node (lf 3391763) (lf 7231970450385677025328) (lf 3391763) (lf 3391763))) (node (node (lf 55528088969251) (lf 1008923973939626070) (lf 55528088969251) (lf 55528088969251)) (node (lf 1614019) (lf 120958292590684) (lf 1614019) (lf 1614019)) (node (lf 7449960547) (lf 1071977664975962126) (lf 7449960547) (lf 7449960547)) (node (lf 3211601) (lf 1071986461069115472) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543626759) (lf 123154967126112) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 720652909616037900) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 8781532959386884407304) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8781496943784004911136) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 1008905281906409524) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 84670986248218) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 122055186694156) (lf 14967070931) (lf 14967070931)) (node (lf 9335178535360133824700) (lf 999889285820432420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870927) (lf 1144052856904466556) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472885) (lf 15972810803) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 846766893925957646) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 8191345257408394657840) (lf 3326241) (lf 3326241))) (node (node (lf 8412490009117514285188) (lf 7084324430306089467934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 8781280757807751200776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 96767358402586) (lf 139104127639725) (lf 139104127639725)) (lf 3195229))) (node (node (node (lf 110511187435657) (lf 1116999920173121560) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 1062926485121556492) (lf 3288703017) (lf 3288703017)) (node (lf 1745093) (lf 999873892657643528) (lf 1745093) (lf 1745093)) (node (lf 974935) (lf 8707854082677108604960) (lf 974935) (lf 974935))) (node (node (lf 1261038684137005064) (lf 1144021520219095098) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 3825639449) (lf 1062937480237834272) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344076) (lf 8117450174931155845132) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658067577) (lf 122058407919676) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 783720902826508332) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 891820490371940420) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 15838576654) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 891820486949388356) (lf 3473717) (lf 3473717))) (node (node (lf 26940786663433) (lf 9150593961442522431532) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 84671522357256) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 7305793443383040573466) (lf 69826438324271) (lf 69826438324271)) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 10920724715757726105608) (lf 8265006135112823734324) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328519692063621130) (lf 8781343808202534502408) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203773452463) (lf 891797393983979546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7379454317793297612932) (lf 109961767116830) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524526737) (lf 1071933685114978316) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038163) (lf 720652908340822028) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 999887086797176864) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 1008911878976176192) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 11006271524) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 891789697402585100) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658034785) (lf 13153992772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1297089471455674392) (lf 1008900884195442732) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 17114325179) (lf 108857020432435) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 96762392346638) (lf 16040911075) (lf 16040911075)) (node (lf 3424567) (lf 8191345268403510935620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 630578718045208584) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 738665114269679624) (lf 14832738501) (lf 14832738501)) (node (lf 7315529777) (lf 1062934183045595162) (lf 7315529777) (lf 7315529777))) (node (node (lf 9961593097067773902854) (lf 878297596391964716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482931) (lf 7986610190) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 8191048000041778364428) (lf 16711868569) (lf 16711868569)) (node (lf 17114816747) (lf 792723699739787300) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539877081226) (lf 136352865214584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 1071946878650048548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 999876091680899084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195149) (lf 1048656) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454617) (lf 109964048859200) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171377) (lf 129749620490291) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711753897) (lf 107760730013710) (lf 16711753897) (lf 16711753897)) (node (lf 3195205) (lf 8781650087062056714310) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 107214061830190) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 74772159815688) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 8781442887394336833544) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 129753110380576) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 109964250431534) (lf 1269907) (lf 1269907)) (node (lf 16443154597) (lf 792718204798894106) (lf 16443154597) (lf 16443154597)) (node (lf 1794139) (lf 8117306059743079727116) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 891802894763343908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1810573) (lf 1144037463741677664) (lf 1810573) (lf 1810573)) (node (lf 11658900736126696718380) (lf 974928) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 123710025212065) (lf 846764694902669326) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473689) (lf 8191237171017337569328) (lf 3473689) (lf 3473689))) (node (node (lf 88253503491431971867082756) (lf 1144039659342381156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021381) (lf 135805658988654) (lf 55531042021381) (lf 55531042021381)) (node (lf 16846266603) (lf 129750962896910) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 999920072146010204) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134560903) (lf 126456924602470) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 792710508217499660) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 891787501600555016) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852433461) (lf 8781532972581023940640) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 1116999922052169780) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 12013797408) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 7305703363693911605260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824415) (lf 108863462883376) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357615255) (lf 864777999537930270) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 1112496871911751728) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328208785445) (lf 999889283538255886) (lf 64328208785445) (lf 64328208785445)) (node (lf 3408169) (lf 8781713125362212110384) (lf 3408169) (lf 3408169))) (node (node (lf 2751782947) (lf 8265006128515753967656) (lf 2751782947) (lf 2751782947)) (node (lf 7896134315035445444742) (lf 9126920200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1067481769849749676) (lf 129752707727386) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 8412724209487914467392) (lf 11879653543) (lf 11879653543)) (node (lf 1925325) (lf 6936696422425988169736) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983726) (lf 891797397205205018) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 106507) (lf 878300894658461736) (lf 106507) (lf 106507)) (node (lf 106114751766697) (lf 76974404853772) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038103) (lf 846753699786244108) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623416) (lf 103365099356196) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1253513) (lf 1116999922857476160) (lf 1253513) (lf 1253513)) (node (lf 12953526441) (lf 846766897885577252) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 8781541968785162420236) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139))) (node (node (lf 10805829777) (lf 864786795630952494) (lf 10805829777) (lf 10805829777)) (node (lf 9371810785588751483038) (lf 990900781685899334) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15503777959) (lf 1071953475719790606) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 999906878006476868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 98415417606152) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 9127460872) (lf 14832738445) (lf 14832738445)) (node (lf 958515) (lf 738678305187987488) (lf 958515) (lf 958515))) (node (node (lf 97316510998665) (lf 864785695783780396) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 129754385448974) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 87970325725196) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 7231970443788607258660) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269901) (lf 139651400097918) (lf 1269901) (lf 1269901)) (node (lf 68723839311931) (lf 90168544387108) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 738675003700232206) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326221) (lf 14764998748) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1144019868133081152) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118368) (lf 8590590003) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117019166727536808) (lf 1071965570347876366) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3162439) (lf 999920069864292432) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 107214867136570) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 999897532694511624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 8707709954294892953608) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 792721500716531744) (lf 1859763) (lf 1859763))) (node (node (lf 1482899) (lf 1135002772938129454) (lf 1482899) (lf 1482899)) (node (lf 417831) (lf 84667764465690) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 738667313292935180) (lf 6241869851) (lf 6241869851)) (node (lf 139104664527037) (lf 1071946878650286116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 1144039659006836836) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 16577691740) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 990879885126008846) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 8117459201921619902512) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 8264916047727113371672) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 76974940848136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742821) (lf 6493992588950267789338) (lf 7315742821) (lf 7315742821)) (node (lf 3359063) (lf 1062971566440939614) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 138551552508028) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823270) (lf 882782500765073420) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804051) (lf 1071931485487497224) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 891800695740088352) (lf 16980549845) (lf 16980549845))) (node (node (lf 7895918115861830975622) (lf 878307492936286266) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 846764694902824992) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 8707655913298387664908) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1148555360443547838) (lf 129754184122416) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 122608365609119) (lf 1134993977180651550) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 98418102501424) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 11811553294) (lf 15369789605) (lf 15369789605)) (node (lf 3359023) (lf 8117459208518689669180) (lf 3359023) (lf 3359023))) (node (node (lf 11745435815) (lf 8264925065921484406828) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 74772159512584) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7305703371390492999706) (lf 1957999) (lf 1957999)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 9372081002112122585152) (lf 11879653541) (lf 11879653541)) (node (lf 1925327) (lf 720650715760164872) (lf 1925327) (lf 1925327)) (node (lf 8657952877) (lf 1071941381092147226) (lf 8657952877) (lf 8657952877))) (node (node (lf 1269899) (lf 1008898684836642856) (lf 1269899) (lf 1269899)) (node (lf 864788446912544936) (lf 90167939727374) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101255893) (lf 999876089398542348) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 120957285662756) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 98417297195044) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 1071933684510752780) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954577) (lf 864790094165835828) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862567473) (lf 1071965570952183878) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023753) (lf 1062952873400696846) (lf 15504023753) (lf 15504023753)) (node (lf 3178813) (lf 990900775847329862) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 107212585435160) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 9127223304) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465223) (lf 130851011411976) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 738678308409212960) (lf 1007667) (lf 1007667))) (node (node (lf 96766755176584) (lf 1008900883859898412) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363716797751741530148) (lf 12013535246) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950489) (lf 8191075021639542636556) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492573) (lf 882795692287361060) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832328845) (lf 1144031966183538774) (lf 14832328845) (lf 14832328845)) (node (lf 35738221977645) (lf 12616958003) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 84667764260878) (lf 70925010329633) (lf 70925010329633)) (node (lf 3260687) (lf 130857722298476) (lf 3260687) (lf 3260687))) (node (node (lf 1017911383462019235) (lf 136352864796792) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1597507) (lf 1062970470351863900) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 8590589966) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 1062971565098647632) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 13423370384) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 98415686041612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 8117450172732132589576) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 8781442900588476366880) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 1062947928685772826) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 108861046964236) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054703804) (lf 8781641061171104284708) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 34636831121423) (lf 1144050654123114616) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091067) (lf 15838576691) (lf 16980091067) (lf 16980091067)) (node (lf 15504023779) (lf 87969520418830) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 990888681219424304) (lf 3178785) (lf 3178785))) (node (node (lf 99517413499013) (lf 9298023787849274884120) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 8117197971152999383048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693613) (lf 8191093043734633545754) (lf 7315693613) (lf 7315693613)) (lf 3490135))) (node (node (node (lf 1188963496369373188) (lf 878307490654584856) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 990890333708189708) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 8781641045777941495816) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 1071944679627030560) (lf 991351) (lf 991351))) (node (node (lf 1261025489527685128) (lf 1116999922454822970) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515577) (lf 87968916832288) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 8707709956493916209164) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658083961) (lf 108864268189756) (lf 8658083961) (lf 8658083961))) (node (node (lf 999903581619609754) (lf 864783497096069160) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341791) (lf 1062952873400696883) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 655374) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 8117459212916736180292) (lf 3522863) (lf 3522863))) (node (node (lf 8486285992611741450374) (lf 963880282963492908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 1071931485486956552) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 8707655920994969059354) (lf 7449927727) (lf 7449927727)) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 1144039663100477540) (lf 12416589993) (lf 12416589993)) (node (lf 1925339) (lf 8117306057544056471560) (lf 1925339) (lf 1925339)) (node (lf 8657952817) (lf 990876589007536154) (lf 8657952817) (lf 8657952817))) (node (node (lf 147337511018506) (lf 1116999921246863400) (lf 147337511018506) (lf 147337511018506)) (node (lf 434227) (lf 103362079457294) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 6051225687487578062860) (lf 16711950551) (lf 16711950551)) (node (lf 17114833147) (lf 11006902308) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033136959498) (lf 125357748478052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855787295844221082) (lf 999897534573559844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612375) (lf 8781641047976964751372) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 14764703824) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 864793392700719162) (lf 15100813457) (lf 15100813457)) (node (lf 96718788228421268288241712) (lf 135802974634054) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15503794345) (lf 990899676335603726) (lf 15503794345) (lf 15503794345)) (node (lf 3375425) (lf 108860241739846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 92368641548328) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 846775145363636232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 792708306576998408) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 108862389141536) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 10335182874) (lf 16443187381) (lf 16443187381)) (node (lf 1117015867253227672) (lf 90169349013516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68726792364093) (lf 891802891542118436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1810593) (lf 1135030260728823904) (lf 1810593) (lf 1810593)) (node (lf 11658630518499585720364) (lf 13289021510) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 70925010214945) (lf 84670985486350) (lf 70925010214945) (lf 70925010214945)) (node (lf 3473683) (lf 8707709976285125509168) (lf 3473683) (lf 3473683))) (node (node (lf 29140078370853) (lf 1144031962760986710) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1062971569863491678) (lf 1630403) (lf 1630403)) (node (lf 8255299691) (lf 120954869743630) (lf 8255299691) (lf 8255299691)) (node (lf 3244369) (lf 129750962896976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 123158389719136) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 720652914179440652) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 882780302345797640) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 882793493264105504) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 1008913530995081268) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 738678303241830432) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 129751768203276) (lf 16846151899) (lf 16846151899)) (node (lf 1139544861982818492) (lf 1062939680603734052) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 52228882915343) (lf 109961364504600) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559213) (lf 15972884590) (lf 12953559213) (lf 12953559213)) (node (lf 59930162520133) (lf 882795691481792526) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195173) (lf 8707854091473201627184) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 8264916051025648255006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 630578723212591112) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 107762474844186) (lf 139104127590573) (lf 139104127590573)) (lf 3244381))) (node (node (node (lf 110512261177481) (lf 1134990678310223896) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477613) (lf 1062947927746248716) (lf 4362477613) (lf 4362477613)) (node (lf 2007253) (lf 8781713103371979554824) (lf 2007253) (lf 2007253)) (node (lf 2040055) (lf 8781641058972081029152) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 109964048818240) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 1062937480976498720) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 8191237151226128269324) (lf 1826911) (lf 1826911)) (node (lf 70926889590849) (lf 129754989428796) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342749209) (lf 810742500590780460) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 891820486345408580) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 15972810766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 999906875724660804) (lf 3506485) (lf 3506485))) (node (node (lf 26940786647049) (lf 8265006131814288850990) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 6936669400828223897608) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 882790194729222170) (lf 69826438291503) (lf 69826438291503)) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 1144024268595511348) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695949) (lf 693629117995892744) (lf 1695949) (lf 1695949)) (node (lf 131407143362735) (lf 8117459189826991996954) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7379454317793767399558) (lf 1134993976845107230) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751783081) (lf 1112519959240359948) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134471) (lf 738667307118739468) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756623476) (lf 1062937481580478496) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10805780617) (lf 1008913531800387648) (lf 10805780617) (lf 10805780617)) (node (lf 8120639513) (lf 12013830180) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 8117459182130410602508) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658034753) (lf 120959433146436) (lf 8658034753) (lf 8658034753))) (node (node (lf 1297089473536073758) (lf 1116987275252531244) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12819226783) (lf 108863664291910) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 990888681219162126) (lf 15504007367) (lf 15504007367)) (node (lf 3473719) (lf 8707854102468317904964) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 806221308240166920) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 103363220307976) (lf 15906480325) (lf 15906480325)) (node (lf 8657707057) (lf 1071941382300352538) (lf 8657707057) (lf 8657707057))) (node (node (lf 9961593105863866925062) (lf 810742500255236140) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1532083) (lf 120958292295694) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 8707556834106585333772) (lf 15101239497) (lf 15101239497)) (node (lf 17114816731) (lf 8117360116132747804708) (lf 17114816731) (lf 17114816731))) (node (node (lf 1319067) (lf 138551888011388) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 1071946879254511652) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 8781713105571002810380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244301) (lf 122060555403356) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454609) (lf 1008911879311720512) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 129754385449040) (lf 106115557105825) (lf 106115557105825)) (node (lf 136354878750920) (lf 108857020432398) (lf 136354878750920) (lf 136354878750920)) (node (lf 3227973) (lf 999907977518104646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 98965711314996) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 98415418146824) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 7305757404690416893960) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 130852622024736) (lf 2056419) (lf 2056419))) (node (node (lf 1728659) (lf 1026916381881040942) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759972) (lf 882803943590625306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 8191093036038052151308) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 990882084149657636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1810621) (lf 1117018061242564708) (lf 1810621) (lf 1810621)) (node (lf 106115557187765) (lf 2023504) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 882793492458504206) (lf 15101321377) (lf 15101321377)) (node (lf 3490073) (lf 8707746005082144538672) (lf 3490073) (lf 3490073))) (node (node (lf 88255274378863047984037892) (lf 1135043455203901560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221260487139394) (lf 630578715562180616) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943843) (lf 130850474541070) (lf 16040943843) (lf 16040943843)) (node (lf 3473749) (lf 8781713149551467921500) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208302727) (lf 136349106659448) (lf 11208302727) (lf 11208302727)) (node (lf 104465417232550) (lf 1112485874379390988) (lf 104465417232550) (lf 104465417232550)) (node (lf 64327672045637) (lf 990866690986868744) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 882793496485330976) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546503) (lf 1135006071473012788) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 10738393120) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 792710505600253964) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 11811815472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282395) (lf 109961767157790) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091061) (lf 891809487940640816) (lf 16980091061) (lf 16980091061)) (node (lf 13134604257418382426148) (lf 1062939679260966926) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424553) (lf 1062946277673500720) (lf 3424553) (lf 3424553))) (node (node (lf 3154452519) (lf 9298023796645367906344) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 792708304429236232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930401964) (lf 130852219371546) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 9150593972437638709312) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 720650712538939400) (lf 1679499) (lf 1679499)) (node (lf 1076488969238724782) (lf 990876586591518746) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 122891) (lf 864783496760524840) (lf 122891) (lf 122891)) (node (lf 97318390276241) (lf 135799082319884) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430036119) (lf 882782497342078988) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 107763145932836) (lf 2040053) (lf 2040053))) (node (node (lf 1515673) (lf 1135012668542779456) (lf 1515673) (lf 1515673)) (node (lf 12953526425) (lf 882803944261713956) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 891789700623810572) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227907) (lf 13154385988) (lf 3227907) (lf 3227907))) (node (node (lf 12953329823) (lf 109962840899630) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 999907980940656710) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 882808885621522446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 8781713136357328388164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 59927477755949) (lf 693629112828510216) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480269) (lf 120955406614536) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 8117306070738196004896) (lf 974947) (lf 974947))) (node (node (lf 97317584773261) (lf 878307491996762156) (lf 97317584773261) (lf 97317584773261)) (node (lf 11363464596172608782372) (lf 129750358917134) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16711852185) (lf 6493974566855176880140) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 7305757420083579682852) (lf 2072701) (lf 2072701))) (node (node (lf 1548443) (lf 1135023667417153620) (lf 1548443) (lf 1548443)) (node (lf 33539064504365) (lf 135800692932644) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 10334978062) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162383) (lf 129757271130206) (lf 3162383) (lf 3162383))) (node (node (lf 6644080675) (lf 116561655496788) (lf 6644080675) (lf 6644080675)) (node (lf 869299194305052832) (lf 8590909520) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136354878521512) (lf 108860241657870) (lf 136354878521512) (lf 136354878521512)) (node (lf 3211591) (lf 1062970465587003472) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 105562781081664) (lf 1351813) (lf 1351813)) (node (lf 1062946280693858444) (lf 1062947927477813256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130856783569094) (lf 8781496930589865377800) (lf 130856783569094) (lf 130856783569094)) (node (lf 1728691) (lf 8117360113933724549152) (lf 1728691) (lf 1728691))) (node (node (lf 1482905) (lf 1135014320159031342) (lf 1482905) (lf 1482905)) (node (lf 516119) (lf 135800021450778) (lf 516119) (lf 516119)) (node (lf 8255168603) (lf 96766418878476) (lf 8255168603) (lf 8255168603)) (node (lf 139104664395965) (lf 90168544067620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022454287) (lf 1117019164512288870) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 14898937907) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 999887084514967566) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 8191246178216592326704) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 8264925054926368129048) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 6493884492663606050824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389501035) (lf 7231862351899992031258) (lf 8389501035) (lf 8389501035)) (node (lf 3408215) (lf 1071978765695696990) (lf 3408215) (lf 3408215)))) (node (node (node (lf 891803995751907463) (lf 139647641542782) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1450033) (lf 1112496869495832588) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 74775381278728) (lf 14295916741) (lf 14295916741)) (node (lf 16980549813) (lf 990879885126402080) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 1008908580441292858) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 846764698862321696) (lf 2023591) (lf 2023591)) (node (lf 1567305453124927572) (lf 8781442889593360089100) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1148553160883421374) (lf 130853695766576) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 122608365592731) (lf 1144001176435408926) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 135801497845808) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 12616957966) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 8707755018878469062716) (lf 3408175) (lf 3408175))) (node (node (lf 15503515811) (lf 8264952087519248678956) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 990866690986328072) (lf 13490512069) (lf 13490512069)) (node (lf 7449960551) (lf 792718202181648410) (lf 7449960551) (lf 7449960551)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 1144030867007455316) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 90169080578056) (lf 1695883) (lf 1695883)) (node (lf 7449976913) (lf 84670985928730) (lf 7449976913) (lf 7449976913))) (node (node (lf 1155085) (lf 1026913083346157608) (lf 1155085) (lf 1155085)) (node (lf 797232803100295312) (lf 417806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150857) (lf 1062926485121253388) (lf 14430150857) (lf 14430150857)) (node (lf 8389615675) (lf 122056797306916) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 117661167542358) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 90167940087844) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 76974404534284) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))) (node (node (lf 10805780625) (lf 109963243552820) (lf 10805780625) (lf 10805780625)) (node (lf 70922862567457) (lf 108860241657907) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023721) (lf 1071960072789655566) (lf 15504023721) (lf 15504023721)) (node (lf 3195197) (lf 999907975236288582) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2483101701) (lf 86871083409438) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 12013600776) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 9127854088) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 96767761055776) (lf 811091) (lf 811091))) (node (node (lf 96767761850508) (lf 1008913530458210348) (lf 96767761850508) (lf 96767761850508)) (node (lf 103916265447589) (lf 16576937998) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711753881) (lf 8707583855704349605900) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 8117450188125295378468) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14832607387) (lf 1026943869671735392) (lf 14832607387) (lf 14832607387)) (node (lf 68723839311925) (lf 12617441340) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 999883785980035086) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326223) (lf 15838740588) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 138551888052348) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1062970466325332060) (lf 565315) (lf 565315)) (node (lf 7315742819) (lf 999920069864292366) (lf 7315742819) (lf 7315742819)) (node (lf 3342667) (lf 1071978764487606352) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006706695) (lf 116561319952468) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 135799081385996) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 8191237149027105013768) (lf 5704933395) (lf 5704933395)) (node (lf 8121131109) (lf 7231970441589584003104) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910035) (lf 109963243511860) (lf 1677910035) (lf 1677910035)) (node (lf 1515699) (lf 84670985691162) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 9395896332) (lf 16846135515) (lf 16846135515)) (node (lf 1139548161054572732) (lf 990882086565675044) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 52229017165839) (lf 1144050657881211000) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 15839158380) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 11006148622) (lf 15504007331) (lf 15504007331)) (node (lf 3211553) (lf 999895880608383024) (lf 3211553) (lf 3211553))) (node (node (lf 6641602578041397330052) (lf 1144024266716463128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8190984947447971807240) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 8707601877799440515098) (lf 8389500973) (lf 8389500973)) (lf 3539287))) (node (node (node (lf 1188972292462395396) (lf 109964250251288) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719401) (lf 999876089398845452) (lf 3288719401) (lf 3288719401)) (node (lf 1810645) (lf 990866693402886152) (lf 1810645) (lf 1810645)) (node (lf 1040503) (lf 87969520812064) (lf 1040503) (lf 1040503))) (node (node (lf 1261038684137005078) (lf 1135009370007896122) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 135800424103968) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 8781496932788888633356) (lf 16980386013) (lf 16980386013)) (node (lf 8658083937) (lf 12617121852) (lf 8658083937) (lf 8658083937))) (node (node (lf 999903581619609750) (lf 109962438246440) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228243487) (lf 1062952878165819452) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 14764703758) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 8191246189211708604484) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 1144024268058640428) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 74775380738056) (lf 13490512009) (lf 13490512009)) (node (lf 8523735087) (lf 8781442897289941483546) (lf 8523735087) (lf 8523735087)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 1144040762612105318) (lf 11879653513) (lf 11879653513)) (node (lf 1794187) (lf 8191093033839028895752) (lf 1794187) (lf 1794187)) (node (lf 7449747505) (lf 8707863086577828479002) (lf 7449747505) (lf 7449747505))) (node (node (lf 11611021453) (lf 1134999474403246120) (lf 11611021453) (lf 11611021453)) (node (lf 483379) (lf 107764152565774) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 6493947545257412608012) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 6936768495413189017636) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501148682) (lf 125357748936804) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126004373065261234) (lf 1062939679261089828) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 990868892426141708) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227913) (lf 14898937936) (lf 3227913) (lf 3227913))) (node (node (lf 15101075617) (lf 109963646206010) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421873) (lf 135804450734160) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711983305) (lf 999906875724562446) (lf 16711983305) (lf 16711983305)) (node (lf 3440961) (lf 8191345269503022563398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 107213659177000) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 882803942382665736) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 8117360100739585015816) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 10738073632) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 1116999921515298860) (lf 1812127763) (lf 1812127763)) (node (lf 12685058213) (lf 12013748250) (lf 12685058213) (lf 12685058213)) (node (lf 1117010369560772760) (lf 6493992581253686394892) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658419804) (lf 8117459195324550135844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12684894349) (lf 1135030264486920288) (lf 12684894349) (lf 12684894349)) (node (lf 11658900736126696767540) (lf 13288529990) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 12987084341976450695200) (lf 738678302235164686) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 7305793455477668479024) (lf 3375385) (lf 3375385))) (node (node (lf 55528357437477) (lf 1117015862554853472) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1071978769118249054) (lf 1728707) (lf 1728707)) (node (lf 13355992209000642732130) (lf 1071978764487606286) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3260753) (lf 130850474541136) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764852231) (lf 125353990381668) (lf 4764852231) (lf 4764852231)) (node (lf 61027123585039) (lf 12013633548) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 8117459179931387346952) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8117450185926272122912) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 1026919680415924276) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 738678307805233184) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 130851279847436) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 1071946879858491428) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 783713206245113886) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472877) (lf 1048627) (lf 139101174472877) (lf 139101174472877)) (node (lf 55531981545509) (lf 891802890870751246) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227941) (lf 8781641067768174051376) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 8265006123018195828766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 693629111150690312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127393965) (lf 108861986488346) (lf 139104127393965) (lf 139104127393965)) (lf 3277149))) (node (node (node (lf 6198790635083801870468) (lf 878296495940796446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362477609) (lf 1062926485860220940) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 1062924287440945160) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 990879887542419488) (lf 2089207) (lf 2089207))) (node (node (lf 1253527) (lf 109964250579008) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 1071944679626792992) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034775) (lf 8707745985290935238668) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658067553) (lf 130854501072956) (lf 8658067553) (lf 8658067553))) (node (node (lf 53328528793625) (lf 837764098355052588) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 990899682174271556) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1048590) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 1062957271447371844) (lf 3522869) (lf 3522869))) (node (node (lf 31338833158153) (lf 1144024268192858158) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646729) (lf 693629114774667272) (lf 1646729) (lf 1646729)) (node (lf 140203773485287) (lf 8707745992987516633114) (lf 140203773485287) (lf 140203773485287)) (lf 3441003))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1144024268998164538) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 6051252706886319079432) (lf 1679555) (lf 1679555)) (node (lf 140203773255855) (lf 8191246166121964421146) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7379454317793767399556) (lf 1144021518340046878) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524493969) (lf 76974404296716) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134423) (lf 9395355660) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 1071944680835235872) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458905) (lf 1026926277485690944) (lf 12416458905) (lf 12416458905)) (node (lf 12953526453) (lf 11006828580) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938719) (lf 8191246158425383026700) (lf 52232909938719) (lf 52232909938719)) (node (lf 8657838145) (lf 122058944790596) (lf 8657838145) (lf 8657838145))) (node (node (lf 10625756967207516225560) (lf 1135001673762045996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 108859637760070) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 999895880608120846) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 8781641078763290329156) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 630578722608611336) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 107761266884616) (lf 13758931085) (lf 13758931085)) (node (lf 1657395038999380016) (lf 90170691190816) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 9961593105864873598986) (lf 878300894926897196) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466531) (lf 122057803939854) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 693631317019148300) (lf 16711950549) (lf 16711950549)) (node (lf 17114816699) (lf 8191147092427720228900) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805797005) (lf 138551888470140) (lf 10805797005) (lf 10805797005)) (node (lf 35738222026805) (lf 90168543830052) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1062926486464200716) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 129757136912476) (lf 3260685) (lf 3260685))) (node (node (lf 8265006124671624741008) (lf 1116998270368809024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 129750358917200) (lf 106115288670369) (lf 106115288670369)) (node (lf 136354878750888) (lf 990900775847247886) (lf 136354878750888) (lf 136354878750888)) (node (lf 3260741) (lf 1062958372301406278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 107214464483380) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 990890333439754248) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8117414143935113560072) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 10738466848) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1116988374428614702) (lf 10403111059) (lf 10403111059)) (node (lf 466995) (lf 891797393312735258) (lf 466995) (lf 466995)) (node (lf 6241869907) (lf 8707601870102859120652) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180221) (lf 999889283538616356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607373) (lf 1135032459752079460) (lf 14832607373) (lf 14832607373)) (node (lf 12953559227) (lf 14764703795) (lf 12953559227) (lf 12953559227)) (node (lf 15101304993) (lf 891800691847462926) (lf 15101304993) (lf 15101304993)) (node (lf 3522841) (lf 8781532981377116962864) (lf 3522841) (lf 3522841))) (node (node (lf 88255274414894044026257412) (lf 1144050654458658936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459212463387459588) (lf 5682227753418909384712) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846282987) (lf 87971265249306) (lf 16846282987) (lf 16846282987)) (node (lf 3490133) (lf 1062970466929311836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355786375) (lf 136352529252472) (lf 13355786375) (lf 13355786375)) (node (lf 130853696299174) (lf 882782497342382092) (lf 130853696299174) (lf 130853696299174)) (node (lf 1531287651155091538) (lf 999873890375827464) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712114357) (lf 891800692518862880) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 792721498770374688) (lf 1564823) (lf 1564823)) (node (lf 53332555817045) (lf 8117360102938608271372) (lf 53332555817045) (lf 53332555817045)) (node (lf 1148555360443678942) (lf 120958090969136) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606352326811) (lf 963857191340261406) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091053) (lf 891809491229130800) (lf 16980091053) (lf 16980091053)) (node (lf 15906676963) (lf 1071946878649925646) (lf 15906676963) (lf 15906676963)) (node (lf 3457321) (lf 8707746011679214305340) (lf 3457321) (lf 3457321))) (node (node (lf 6912548903) (lf 1008916278968844328) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 882780298318823432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 10335813658) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 9298167925027583557696) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 8117288043145546956808) (lf 1695939) (lf 1695939)) (node (lf 1144045712696787118) (lf 999883785980477466) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 98416625664014) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631447) (lf 891789696731037708) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039993) (lf 108862657576996) (lf 2039993) (lf 2039993))) (node (node (lf 101715631349897) (lf 1135014321366990912) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 891811143516471332) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 999876089399083020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3252619) (lf 13288210502) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910169) (lf 1135002773273673774) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010401) (lf 999907976914124870) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870067985174806694) (lf 891816085010481166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 1062957272789778500) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 720650710592782344) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 122054918258696) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 8707601881097975398432) (lf 974931) (lf 974931))) (node (node (lf 97317584773257) (lf 109964250415148) (lf 97317584773257) (lf 97317584773257)) (node (lf 93091568025198314593337380) (lf 135805524606990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950537) (lf 7231844329804901122060) (lf 16711950537) (lf 16711950537)) (node (lf 70926889607261) (lf 8707709969688055742500) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1810587) (lf 1117010364661170262) (lf 1810587) (lf 1810587)) (node (lf 68723570860085) (lf 11811577904) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 792718200033984526) (lf 70925010329681) (lf 70925010329681)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 117661167124566) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 16576938064) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136354744303784) (lf 120952453726222) (lf 136354744303784) (lf 136354744303784)) (node (lf 3227975) (lf 1071977664975962192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 107215269789760) (lf 1613957) (lf 1613957)) (node (lf 1062952877965025420) (lf 74775381041160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 7305793433487435923464) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 8191147090228696973344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670937) (lf 878304193998700596) (lf 14295670937) (lf 14295670937)) (node (lf 319511) (lf 990890334647713818) (lf 319511) (lf 319511)) (node (lf 6376087579) (lf 103363488743436) (lf 6376087579) (lf 6376087579)) (node (lf 139104127525053) (lf 8191345250811324891172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165851) (lf 1135043454868357240) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685107373) (lf 14899634270) (lf 12685107373) (lf 12685107373)) (node (lf 6778806307) (lf 1062937480237678606) (lf 6778806307) (lf 6778806307)) (node (lf 3277083) (lf 8707755012281399296048) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552453) (lf 8264952076524132401176) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 7231754255613330292744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478821) (lf 7305649328194964455450) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424599) (lf 1071986462277091436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 139651064135806) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 891811141905858572) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745107) (lf 8191345235418162102280) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 999887084515360800) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619768329) (lf 1026922978950807610) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023575) (lf 891800691847618592) (lf 2023575) (lf 2023575)) (node (lf 1567320846489067610) (lf 7231970430594467725324) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658083965) (lf 11812208688) (lf 8658083965) (lf 8658083965))) (node (node (lf 855771900802187414) (lf 774711504548495400) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592287) (lf 1112519961656279088) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 13153894414) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 8781541995173441486908) (lf 3440943) (lf 3440943))) (node (node (lf 11745419399) (lf 8265006130714777223212) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 999873890375286792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 8117360110635189665818) (lf 7449960495) (lf 7449960495)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 1144031966519083094) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 7305649318299359805448) (lf 1794243) (lf 1794243)) (node (lf 7449976881) (lf 8707854079378573721626) (lf 7449976881) (lf 7449976881))) (node (node (lf 147335430619140) (lf 1026927928699289640) (lf 147335430619140) (lf 147335430619140)) (node (lf 864788446912512144) (lf 1466382) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150809) (lf 1071933684510212108) (lf 14430150809) (lf 14430150809)) (node (lf 8255266875) (lf 129753378816036) (lf 8255266875) (lf 8255266875))) (node (node (lf 50029859659795) (lf 123158725222496) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104751533025091634) (lf 990890335318802468) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862863) (lf 8191345237617185357836) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 130855172161606) (lf 3383707) (lf 3383707))) (node (node (lf 12953329817) (lf 1008905282241953844) (lf 12953329817) (lf 12953329817)) (node (lf 70922862469153) (lf 108863664685126) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999689) (lf 891820483057057806) (lf 16711999689) (lf 16711999689)) (node (lf 3309885) (lf 1062958370958999622) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630585349) (lf 86871082819614) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 16577003528) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 103364830920736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96767761850504) (lf 1026915282369413164) (lf 96767761850504) (lf 96767761850504)) (node (lf 12685090997) (lf 806234503587856410) (lf 12685090997) (lf 12685090997)) (node (lf 1117015867253227720) (lf 8781370831999322030092) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889361469) (lf 8191237164420267802660) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1319053) (lf 1117015862219309152) (lf 1319053) (lf 1319053)) (node (lf 68723839311917) (lf 13154803780) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 1062934181702746126) (lf 53332555735073) (lf 53332555735073)) (node (lf 3358995) (lf 15972958318) (lf 3358995) (lf 3358995))) (node (node (lf 29139809902627) (lf 139651399680126) (lf 29139809902627) (lf 29139809902627)) (node (lf 581699) (lf 1071977665580089436) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 1062970465587003406) (lf 8255283307) (lf 8255283307)) (node (lf 3178833) (lf 122054381387856) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 117660831580246) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 806229005090111500) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 8707745983091911983112) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 8707709967489032486944) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 109964250480692) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 98416626499610) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 120955675049996) (lf 14832853147) (lf 14832853147)) (node (lf 1139548160517701820) (lf 8707863092075386617892) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 17044242358287) (lf 1144052853146370172) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953559221) (lf 15838666860) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 792723697592205326) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277089) (lf 1062946276331094064) (lf 3277089) (lf 3277089))) (node (node (lf 8412526040113757855906) (lf 9150593950447406153752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511682) (lf 8707493781512778776584) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 8781388854094412939290) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845))) (node (node (node (lf 92919001391241) (lf 1116976279800709144) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477615) (lf 999897532962947084) (lf 4362477615) (lf 4362477615)) (node (lf 16443416773) (lf 8707863076682223829000) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 8191345248612301635616) (lf 974951) (lf 974951))) (node (node (lf 1261038683667218440) (lf 1135014320964337722) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 999887086193197088) (lf 3825639465) (lf 3825639465)) (node (lf 16980353237) (lf 7305793435686459179020) (lf 16980353237) (lf 16980353237)) (node (lf 8658083905) (lf 120958896275516) (lf 8658083905) (lf 8658083905))) (node (node (lf 999903581552459926) (lf 1134999474738790440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1062952874139287612) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 14898937870) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 8781541999571487998020) (lf 3424565) (lf 3424565))) (node (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 6051225685288554807304) (lf 1646789) (lf 1646789)) (node (lf 61030076833839) (lf 7305757414586021543962) (lf 61030076833839) (lf 61030076833839)) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 1144050658216755320) (lf 12416524425) (lf 12416524425)) (node (lf 1925259) (lf 8707601867903835865096) (lf 1925259) (lf 1925259)) (node (lf 8657936465) (lf 8781650062872800903194) (lf 8657936465) (lf 8657936465))) (node (node (lf 7527046280383705464964) (lf 1135014319756378152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417827) (lf 108863664209934) (lf 417827) (lf 417827)) (node (lf 16711868617) (lf 7231817308207136849932) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 7231916400593078714404) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426299748362) (lf 126457260564582) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227824150620029082) (lf 1062947929356861476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194702) (lf 8707863078881247084556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 15838576720) (lf 3326217) (lf 3326217))) (node (node (lf 106113677861009) (lf 1008908580776837178) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 122057803939920) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711983273) (lf 1062957271447273486) (lf 16711983273) (lf 16711983273)) (node (lf 3547567) (lf 8707854103567829532742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 94567664803884) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 891787497708085256) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 8191147077034557440008) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 120957017227296) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 1135001673426501676) (lf 5570256915) (lf 5570256915)) (node (lf 134702859460773) (lf 10335739930) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867253129368) (lf 7231862344203410636812) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 8191246171619522560036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607393) (lf 1144037459110920203) (lf 14832607393) (lf 14832607393)) (node (lf 11658900736126696767532) (lf 655411) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 12987084341976450596896) (lf 10737680398) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408153) (lf 882802289357127728) (lf 3408153) (lf 3408153))) (node (node (lf 55528894308389) (lf 1135030261064368224) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 129750962987116) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 122054381387790) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 8707863122861712195676) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764917767) (lf 125357412974692) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567662002214) (lf 16577036300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 8191246156226359771144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 8191237162221244547104) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 1026927929504596020) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1112479278651703328) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 9396289548) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726687) (lf 103365904662576) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431759) (lf 810734804009386014) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980123837) (lf 1466496) (lf 16980123837) (lf 16980123837)) (node (lf 64328745918533) (lf 90165322481678) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309861) (lf 8707863098672456384560) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855876) (lf 1144024267119116318) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768159698950) (lf 720650709317566472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598604) (lf 10335420442) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342685))) (node (node (node (lf 7379382255801213173892) (lf 864777999202385950) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524526761) (lf 1112518859728715788) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 1071931486695702536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 8707863089876363362336) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 954868683447631936) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 1071944680231256096) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034719) (lf 8781532961585907662860) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658067521) (lf 12617515068) (lf 8658067521) (lf 8658067521))) (node (node (lf 53330676293663) (lf 864785696119324716) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 999906881429028932) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 882802288551657486) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359031) (lf 1071964470836330564) (lf 3359031) (lf 3359031))) (node (node (lf 31339370061833) (lf 9371954891426951331886) (lf 31339370061833) (lf 31339370061833)) (node (lf 745551) (lf 8117261021547782684680) (lf 745551) (lf 745551)) (node (lf 140203773485231) (lf 8781532969282489057306) (lf 140203773485231) (lf 140203773485231)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p28723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c3bf82d28ecb205c3b24399905a1fc20c9c0f505a63fa439e419181221514058418f831e22640c88399032620ea2a9c809100d0e6633d84b30946224c38386fd111a22741be869b01ba1baa0c9c1910d1a1a3c20f840d0122406405880b30326224c38386fd111a22741be8289051e0e9434d89250da616442f141938046006c24d81a50a8e15140c9888d01d61bfc824889d20660a4a0c8c09111421bd437b8893111a12cc80c883b034a02c20c7c191031e254c37a86f70dde24dc484894f10ca107420a840d0122009c011801b0026069405880b507fa40642d685af061a12a424e83cd08be0f8c2a9418f8122063c497839914721bdc5188902947302444a08a31896640640cd80b0925f1c1c37a89108733213437b886c831f0e6425984b5031e229643686f510b1063e812818e8733024480c8399033202c21ccc093012221b437a86ef10b221a40ce84f505d70d7c0a4419181220e641be892f205240640c880b310ca216434786fd07520d7c4344191914a40a480c892f07320644175819910c90bae0489038832340641be841f083a0244013802500461a3c34685970b3a12ac24f855708be064437e8a31075602c481e867d083a1054049902f0a4205bc17182eb0c9e1b8c1354a3186fa107420a8023003624940c6852101d64122492c67d083e1054012801b0c1a07cc37686e91236235632482f083230df433e841f083a105446a885903220a24290860d0dd9245e3b388090e852296814892f07322484452891691ab02440588858914b1bf4452869b1249229680c837d0cfa1ba4452841f082a183446a80910166214248dc0230036122c82048d585122142452c67d06fa1bac374868d0d1e406401280130b22160c3018589207e410c15181db1462235458981fb114a21441478b6a91ab0a8c20f840d0122187c428891b11aa02cc0df828f0bc62c7a518c2a314622914452862510a20a3c51c50438046006c32782f1090641060b480eaa07f1bf404883af075602c481ec29506ba21a280cc01b00264062814c92f07320df400d8013061a40fc81e8103022202041d783ab051240a482089370dfa410a814c67d083e105437586ed0c9240a4306504386be253a81fc37d0cfa12d4250893701ba1bf4375869b129d40f61cc818f125e0df433e886509460374375869b10b21bf4434418f8122067c05840dd883a10540498027004a006c009852101ba063c0b7492f8732024449784b1034612cc812903981622192814c58905e124be00d801320320e64048819d016221940ce837d0d1e129c1d588c78046004c43bc35701a10e6633e841f083a10540138023207205e482190290a8a411c81e84af093212944848877125e117c13e86ff05fa19e406c894f0d361bac37382df06d20e1c1c1860d0b06231c478864f03ca0a7433682d311c21dfc19387170f360e6281ed039208640a42a389210d1a40f447d86ff124a066c81f50498cfa0e1c37586ed0c920984178503d812202cc81e5047834241162598864a087006c00983fd206b04440415029a06a40c43469039208640a4149813b206540ee47d8707122d40a681a869b0cfa0e1c37486eb0c0640ec20e8415050640a4383818b0a42127c48b50298d1a107c20e840d004e00940118013115623ec2ce84ab093e07642f18557120e40a422f85d3163e193a821c091016640ea820c41d082a024c00d801307fa020c08184a302de1482817c3870cfa1bac324902ea07f40cc14c5039a07240ec432903d895e214281dc84d0e0e216281cc091016240de1fe9024a06b40d438386fd121940d648186ff127540ce34d86d104821b52818c9090e0e24da2a9c6690aa619fc20f8415004a004c144828f0c1e163c17082e50c9e0eac363835903aa15ea817c0930046006c1c386ed02e6098407582f0a05b08043b087458e2e1dac12f47138e261d12815c51d02ed229645281bd03762372452c8b7037e2292814c907037a22aa813c2a30589409600d80132047042c04150219d123bac11a8ccca03f08dc76f501d86e2406e34a8317853a0c5a80cc3fd0105405e3f8882d0e7940563f8882d0ec11b6e41687ca84d31a6c374426784ce0b9413446d7835e07ca31dc6db0c761b5a809c2a50d420c821d8c2a506350eb61d882d7075940461be86eaa01f12241f1500d8122091c2168049013d1ffe3ff87a590221e92805c2e50751120633c84809faf012c7eb500985a61dbc40b878287cb0eec1f247718476027a06fc8090ee1037606f80dd0a421074017470f81321c9438787a50791401e18383aaa00b1c9c3eec8030fb9400e1da8561079140061da8561007a0f223afc7e30ebd3ffe34f86d49ffb13643274ffb84b23fc27fcc4dd0841071601c81c501313fde35d85d68133022c04c4ff5807a3fce0fd805700e93fc604680a49fdf08740404fed861a0eba7f5c47f0c6e1f34413880c8f57207c3d54fe9905a1dfa7f3c37904d53f9602e80a49fc708640404fd987121a6c7ec4fe18e423f7e40f872c81ff03fc1784749903e1d227eec74b10421cba3aec8010fc61ca20e2c1c50e4a20443ae47e78fd21f9a7edc45108fd3f6633e85190dd53f5e21383ce9fab19f430181f10b1d3f4e2f981e904bd3f462a5856484370274129420b8436082c17841cf8a9615fa0e4c1c9039e00ba342c6730d09) (q (ReplayFast.packedGroup 6 0x1bc443688d911a222340bc841d082a23841d7837d0a4a23941d68493118d2396446841d11b2234420a817911c20ebc1be849d893a1492470ceef0616039a46cc8cb111b05e437880910df621b605a884c90570b6c16b816e8df7024c44646f182f2024477786f10df628c405a886c8df71bec4654777905a20aa37dceef0df6052c0bc8091016a41143bb48cb82f2024446548d1812623446f8814d1b0d2346049814f02aa34ba465c0b5106922fe267815b023522ee0ce83ac916706641d648ab8f1e0262452c72f0f4720843d1489d88e20f32446c37b075e0b6c0b748858e921c8243fc097078e1e3e39587990f511e2e3d788110e611dde41a817b10611c46416878a8d1719cc3454323870a0992175c777062e1c443c7418f831e0bac191486586f22212191c323031e039c432887f1fb22444379888c90cb0c8c0738865111b24242d188fa90cb0c8c0c780e70de6244443284a511f5219634d867d083e10742068027004623fc432890108be036c44684fb0a82068417d88d10cda1b5436883630bc60a8c449c5670c9d2236446859b11f5219624c88fa8e2f40641584323831e039c38288650646167c2d0892086470c8c25284b10b3622342a085450e2d223634d867d083e10544464323883e107420a840d004e009401183230b322482191c69b0cfa155c2d28665094e126c22f83230c9e1b4416f85410dd5219637b870501ce254c2d18928831f039c0c788650b4640ea442c1eb050a09920c7c35f031d1f2e31286210c363ee23bec10b00fd0d7614d865906b91d9e244852088d711ac327435d8ce60bec81442c58c8e1b520c7c0e7031e0a8c184866d058a07440e6841f081a178c369869b0ef9063e073841f083a10542068027004a008c0c7835d062219942d1859f11261d9c44287ca9127199433d85990d361b4c191845f09062236375877f070f0e1c306488581220a2c12583a906fa1df23b3c013081a024c809841f004a178c0ee86d3110a1a6c37a892886bb039c432830b0ece24dc37a835d12a51d9e0738865061600940099055111a0df41d4828b03ba1d9a432d04120611d9e049901301ce219444689370dea1d9c4a9488d81ce107c20a90550e0a1c0c33e869b12060c2c1be86e907520a142ca860c90cb2234206841f0bc623c4470894510ca22ea446c703110b103420f85e311da236449a88b310cb070419685d31d5d063e33584f70daa18ec34d886520aa063a432c0e7083e1034048859f0bc61df4125828b0f9724bc48186f712811df60488219042602cc4524767a0620c2c1aec37d07520a4443243238cfa16642cf85570bc6193c16f82e10dd2183413f8264831f24dc37a895281cf063c38180e6834319cc32b8fdb0d120c8c3e540e78efa1d9c0d080e7031e224c4429053061a0df41d5832506ba0d6481c88b2910b063c0d0903c8efb06840c7877d209921ee10082d31fd21d823bec0e7033e06840c7870310b11d9e0d0893b031d1c5638a877c85630a6c15841a181ce063c3b381a303421c14426476781ce12c408587668eff19f434d86e68ecf024405888508bb7209c3e140e7831e039c2ed87670df2255a3b3c6f3031d0bae27a819d05d5176e3b385db033a1d9c2ed84f505d7024c04882ea8ecf039c0c787670de624423b3c705031d1c5e04980910046004c06883650291039e2ed80e709ea063c07387050e2e1d9c4464717831e039c382876720ba1c5c192902b06ce22aa3b3c35f20b91c5e1b288d0864720b440940e781ce063c37c870512190646404876681cf063c47280e70df222fa073c37d0bb6063c0738885034a232c14483af05b20992073c37d0646063c43d83050cfa176c33989310df209c447a889d01ce0a741b881e505a61dfc3c187170e221d843b7820504be01bc2f581910dd924c61be8323060a19cc43488490ca60cc434a8371062e24c43c54a31812614640b8432381260a94353832290f721ec0c748e586b62392498c71710261a22472c18f10f6239437c889c90f71be443d48e5831e0df451885db11ca0c1c49883aa91cb232c0f288e50df2039a518c28104ca0b641d448cb8df2232a472c303146219cc47a829d06e20b4c3bf871710260c0c33986f911ca19643444931834a221637c88688bb7063c82b9047209624ec45990530d3640f41ae863b0daa19b481f85da81cf036406b893101ce2212823c18f209a063c823893b8df21c0c49d48f58df223d2823c18f20ae41441928359208e40ac38188d8a08f411c0c750518e06414282ec02300261a6c36a866b0cda034282dc5e320b319a436a5051a0a2024c0488148a0af063c011801308ea051409d80d120820c1c1d5837d20ab1c0c829c6f3128141460cc8858a09f1c4c40d504da07a412e381818ea08f1c0c4494a3181260a9451850438d361b4a820c703207940fe147885890331d9c40488188bb7024401280130496176c0ed503d8e0a240a81cd02b11b140be7138e43046a32aa815c3030ce60a6c32c81bb20531a2415790198eea20520b9c38902dd05c60b882e702e52dae3918b1f90421d52073c38901cd2c4e33686d4948b19b434d86d494730df41d74741902e1d02518c3770635039e04980e72055253e3e887f790121fda492c8270e7d228639e80f490171c5c405863691331cfc3bac8270ee9201e35386ea8fe3) (ReplayFast.packedGroup 6 0x79c2bf865f0fe61ebc2b250ad8852177c855c6c912af1b1426a89570c9d42a61bf879ea13b427404b50a78b7e08f42f150a5844e3fd4851ca3111f5428639188faa13f1e8c20e9083a10623ea84ec725083a01ca84dcfe11fc94266391809881cb011407240ff847a03fa84bc56f07ee3f5a84ac6ad0bbd424e028857907a5224e2b68892a11342241e4509187e21f8a31bc5650fc218da847c4050826178a3c0c7f70f014236027856f21170fdc1e75067888a419a844c5590bc5421e2df85e2a09b41dc2e185c108db11b423b864e820f132c08f40ff808602bc1088295209a0a6413080ff020d043e26284ec81ff043c07f50858e56025a841c03b042e42060de83c8a0ff15c42f1506f808a11e4837507d8f5a41ee3918096a0f319ac36a5077884a15bc2f140e587de019c03f40e181c2039401750759fbe028a3a7c74f0e66028a82ac04b08564152839c01d00fd41c62c383e09ff3112c7fc506f87f20f32836c067005d41ae24b83e2a0d312241f05061a0c20f22833c0551ff515ae0d8856aa0cb1ecc3f95051815e087414b43df8afa11f41ef500f899604727edc40109dd24863a484cb023600343c1491187f60212476c043042201f21d3c3a1074d232e0198096917f108c0279054911b1124476487f80aa028a083c3a700f903ee07d810705e121ee22483e28ad715ac2c18556905b01547f848278432020a412c6a707060c72410c2591fc9207e0ad87ed102f001405148118b0e0f92407c0550e423f7c7f8480d806621ea404c08b10fd1c3e01d870e8ffb0ed482847ef889624823f6c08f117d1fa633b888c8fc7111c807477181221dc20e7c677039d160633b85808aff19dc2bf43c7876a0f1a1e2c3b507890f261da83c888ff19e423f46e18cf23f6a343c6730d0d1a2633986888ceb19d437043df876e0f7a08cc08f0231047e047811e823b023c08e43d7876e0f5a1eec3b707b90f6e1db83da8237023c08d40a7811a029a156c29b05590abe14d82ae85670a6c15940a1811a0282051c08d01450f661db83d8812f022c04b409b8116026a3cfc2a512211e6622488ca8ee71e7c3b947478f3e1d1a39dc8170e751cd63cc873488072084201400f9042003a3adc8210eb51f4e3f487d28f8f1fa43e347e190121fba3d9c82710191c2e413870a8f63209c41247af904e1fb23c6c8270f19030641680c08ed720b43b547978fc61e5a386c8110e191e1e40887ae8f07207c3c14709903e1c223c2c81f0fc118de40786368b7b1ff42de44038f66100a3c1c7b108050b4e3c382d28f031e14169473b8f060b4a39bc78105a5030639b80c08e731cec060470b8e720302007c70b001d1c36386800e8e131c240074fe5887e02347f2491b808a0f3a3dac3b90f6909a633e82688203040448d50118cfa4042091c09302450fa61dd83e887c30eec1f046e78cfa1b9a190c2a506411ba633e86e888bf0ef422f43cd87720f32376c67d0dd9163e33f858e87cf0eec1f343e387760f8a2abc3bf0aad0f2e1dc83ca87a70ee41e943d187720f421e7c3b9079d06ce15381b2813f024404f44918d021242463c3b9118d3f5e1dc8fd6a0c702bc033810500820fcc03f50618f461c6a82fc21303b140e6224842089ab135481c505d8a861d9e2238766a0af15a42b9864ea0ab0ee423883d2874f0e9c823503d815e0ff481e5053809a0762052c05d011a0edc38d872f0f5a01cc03a80a3014a0f6406c837503ca21ea828c03b046a1584387504780c6411a826c3a104c60a5a825c57d0b51411e03282f090f72394039830110f5411622584d10a86148280ad01504011c7e3cc871ea08311f407684b8a07f08d4745503d8222021e10e8085810a0044043503b8d7613ba10bc05711c9077e10b82f083af077c00b81d6a073134c327503187fa01fa814c21f05e11e26169879f0f111d2e410874a963f00a406847d9963e1f6280cc6650da53fa6021821903bd34be31086231f3522761dc842307f6011444e4a318e361c8e410872292af0ef42104953845e3bea4a2c6a50dd525061ff86b7127714e4277431f854a0c7a49bc6b50d7636ea3fac8170fe920364068636926b007c0ec493192121ee23e7c8170f9d0c76152831c8eb31e643ac492f8b8e1714327492987220612492c24f12fd1f0e49287c292431b9429149118d420c72486c3bf0c9d1e564108794900714ac277472b8f321caa3abc8030ead242641087d892071f7427749018772109c0258577079d23fe4f8809d135123ee019809891eb1a0433e852491e31a0433e851e91db161c30648e5806601d2470c19509811d3e401874e91b3011404148d185520a9c01748cb8b0e0fb41f2487f807621fa463c04f08462272446c1e7039d20063f1880090db104c20d8520900f19f41c188068dd719f43754831818600ba3dac04507f20f4218dc2a506351cb6396881f0e3107ce2c481f28e3b1ed420147018f461ee237dc03b0de3026422783818e561e643df431b87020c6a250c30f06fa0ea2249c0990e4a01d420ec8110e39037677780dd02f210740c78868883b024405a40dd892605e404880b510b21bc406e883102fa1bec46540dd8e021bc4249809102f202d406e84a110a1037620e841501ba0df428f470182f2024c0b888d111951bc6249809102f202d442c884d0e023bba249c1790122))) (q (q (ReplayFast.packedGroup 6 0xbec459920505120a4413689cb139a27240dd921183ca4842688c1431a2101de0a18077016146a63ba91a8a42b114423351a9902a46a2909c10b0161484610081910565483e02a843910fe1cb48f4520d81b61f32838c44920e1482e14883ac80f30c341d5407780f201dc2d75209837a06fc1a15207802243ea902c28f0759480e02680d1240300a40ed51ff8652264a8fec43f237d47ee21c844ea3f3056c43f51f78d923cd28fac23101311b46279866b0da147b611b91eca3e708f48d251f180aa462c03a51ef99b647b61188e96a3d700dc83091e88ee71dcc3fd51e9806e01ca86ac03b0131426621c8ff0903f1d247ef8443103d3f7686a8fdd0e5e000c84c50df8076437a071c0e3005d3a7611b82351d393cee8f48f3b04623aa28f4c22b044e3aba050c0550141479e21c80a6a273196489c48238e22208a8f2c03b23c722ac1e351e1883610448efc67f0cfa18228eec05d00aa30e28edc03523b3015403a51d780d20f927eed0d51fba1fb28ead0470105474e2e68782a0eb015483a8720a3a30d0419f82f50565473e0a58520a39b205c08d51cb807e02a403f51c9899613ba8e3c4c5086a100a8e2c05d07b5470e117809aa36f1c8c7ef91b7012d44be01f912ea3831b7c28751bf80ba0f628dec16b034d46ee0198055105a028c472807306ea035c13781e5101946e63db844ea36f000405151b580ae0f628d9c03b012d44be216912e91330fcc04184a307c51956159889901ed17a632a86848bc3178420585e8a3631a6c28a9010a35f1a7434f8420a35b013c882c3eb220946ae008801f03b91c3e1da870ea353196434451a7833a0d5c1d5504f8cae03d48278686a34b16fc2f251558d361baa401c4c510054446046815b099e455405150038e4a1c8c3d2900322220f228d1c4d1089610828d0c039046a02628cfc001012d460629484c50a152cd622781f701b2467a414cef523022cd461247658eca20a28ccd16722e1333e22f90cc966b333c8b08b351de545d62d886ad0bc92cd60a1919b22ea3b7c02b8037166a1e843d487a51fbe1c7c3dd8073089e45c40be887f1b212cd601b83c90ab22ccc59a8ef723323bec29b91711212090c3db87bb0bd21eac20e86ad0ef213ba8cfc5290a6a464a8cdc61f1dfd1dc60248770a327189c40287cf8fea1f3c2bf863508fd1ba6436851f07121ba2888c0570e361eb4039807507b60c048884ccfa32645848cd8ccea28341943f4477980ae13148a0419183221de28cdc03723351ebe10087af0ac9467602b8037076a1c6c3d687b900e60f6422780ef0a62025c40487250f9a1e9432f83c8a33741ec8ccc7b9089e465e29d8efea32745848c98ccf006e3bdc83d87b9089e465629a8efea32704ec71b51918836178a3d7c7af0ec5463e465838122e146368b7844ea31741d438c5189899613b28c3c67b0b4d43362f485e30d3a43328c2c56f117d460e109823d05311c363868724a3030fdc778517f8a6e45f60a6917b887245dc22751798e6a1efa8bbc7b71fbe21fa8bac1371c6d45ce0a680a2a2e314dc227516f8e3e1efa8b6c00f22d71c2c39b5161887245828b4c7870f75459e1c08096a2cb24c427851638996100a8b0c4331b1d457e2218155014d45767ef9142a2b7007404151598f460f1a8abc5bf0c1d455639a871ca2a700dc21f887f114b22941e4514d806e4532818c10b20610c7e350831ea2a30fdc882514f83ea0a528a6cff50ac241828a5c047084e440a8a4c5250932148a8a3c4db0841450e02e9142a28b11140515143887e028a246c48d07c5450626484c7006e0f6403980d9078e0f241ec83db08ca152c7f5513f87fa0212881c3f72205231e1fb88c6a27b143423e83e2a277019c1dd83f30fc5448603391209ff711147fd513985f61a1a3b2c765040944de0089090a26b1e143eb481187e22042848c3bb212144ce23083c6a2631a9c1c186e8a25f02ac896c243013d43d60aa852d21e944ae08790ef22531cd43ef5127887e44960a6887ea24711c41f583cc8e9b1e1c3a6512187ea204288fc54109f1447615581c2a053083481441138226040c178410f8a5a043a88dc71b22331c8c4655117879a0f3c2b4846ca22b0f6c1ee843b08fd438e21290e2a22711442a584670aca1f843e2511183ce40543f447cd88a211fc23385db0f99443e212906ea21b199c3479026a21701fc87e8082a21320942925107809e4416212910388f20f32880c7890faa11fc37084c709d943fe265814d0e9e046a87ec21d016943ee00f81daa1f31fc43b08204821b24bc7fc40fd821a03f417850f781e21e243ea5039877640e287ad0ef030643ce3ab8732a047010481150f180d60bc2877c44302aa028a876c48308bd43ae02e843f029a43a605190e79fc2025a872c5bf1ff3024c7fc50e38af2429a870c05500e5437e3c780969023112440850dd8b0e16a281cc5bf2071436e2c583e6a1b3089c04c50d7a1a23f92043c0af010d4356221815b014d434e04c878f8f1e0f22868d0990e5d433e2e190cd8b82193a865c3db04aa15f430650c98d5a13aa85ac5bf0ae242d2863c559079143160fa8074a1870954860c5bf111942fe062845ea17b00a40ec50bb844e07ec851d0a3042d42e61ed90b78f163f9285ac56b215942ce11381fb216323ec51888e489bf137c32750af8a96) (ReplayFast.packedGroup 6 0x10e48b88107145e28b60928a2ca2ef448c8a7d14f23661c8c3dc834b07e62e0a8a7d1b30e421d24083914f024a0fcc577514f87e62b1a083c2a1053a041a891c3b5011a447e02e870d85420a7c01d870d23650e1e1c38608a153010c91e50938f420f22845c3f32045417e0269212838f0a7c14d8039038d406e1da880892370fbc48d5013853a0a6c1c8833a9fdf015c8f44de7886633ca5b0c4d1223d252e08288ec928f163c2d4490d8226020a483c04507f63fba480c24b210d23be2e5878291bb111c21048c586ea079406b880c916f10d4294844e916711848f2489589120fc4838439b886a0e6a42ec05521dd20be26284ee90470ef4486479d848e179a3cdc3f712011dae91887188e2309548a746bf876e131421d87828d2b013c8454687889646a2330c56f0795184621290928c1701141f783cc8bff108c891450d887245dc8b8441f8f421ea47ef871f1fe209d403a439b8a62113a1b5c155088614b4262850c86a3030c091434f891212e21a5c43922e10bd61a890a885d71844209860a851b122c29042838bfe181c21040bd8cc20cb405e424d8a0603e20dbc1e90be6073a05ec1c1055d016602c818f128e02f4377894a817b016407380bd06160df40db83af033221720dbc05901ce02f4148885c817b01640c789470dfe241a044c0d901e9016620f88b7105e024c048808916ba2d8466f8d7d1bce21741758e9b00720bd446e80990e420934136828d051e0a0c44a8907118a0bdc0db901303ca0db41cd879d00b202f2126c2f511ba0bac20f88b7012222cc126832506b60d3c1b385c9120e23bc4a3836b0cba1a5435f8823062d0bd620f88b705ea0d8445942f585d621740488cdf083e22dc146828f0506241c462836d05ea3bfc922836306961e6c4a388ef0e22406a17ac325221a16bc1fb90df1e190bae42e80931bce35f40488cdf16c22d7420f88b7036a0bac13682391dfe0bd4916889501360a0c39088c51fbe0a3c483836d0ed50bd6012801311ba076c809828b120d0bae0da841f116e22cc19282450d0e23bc15e88dd06b60d9c483894706d60bd432e869505d60aba459ceef10ba107c45b8eff1166241c80988dd245a09f444a441f81220094009822319be107c74d81dd20be3bbc11582bd1dfd417e1118013004a107c82f8e9a883f024466f8223083e103411a85e31e69492e66f82351e69404e19390128d0f02441a7824e8ca7194c343524983ca0802923c65d05614916136828d07360bf444a5243860e49063369026a0270cd44779013128d02f639d80bd0e1148fe11a8e90a47b08440ec523b89ea18ea91cc091179548de1bf860ea46b10e483ad0751195404e0498351202548ce265811b110a026a88dc03300aa446c03a405b8ab2437a02cc05900b61cea8a2c37b07551dae17e81e504021d843b587f104be055c02c9144a46310fc865522f8e761dbc12f522d883e10340488309039a0944813866f0cda177a915c255052d48a636785e4a42f216c42c802e8fcb000c08d477d80821df2286d2170a191cd639a87e4a44f0d6c1d65225921213ba911c03921b1488605e80d7023547e622191f8a0d3111c834521f8912278290ec067010124c649884eea43701640a880a2a433042c042518ba31601ca49ac0111269485e3f287350145484e15e81d4a3df401404d519d886646728c8c4092321473e02283d085670bec1594373853a0dcc3c451bf82a621fa8d4c43f1cad46362d985bb0c6d44f62df84292346251421050f18ae210b41239086a19701747ef87ab21963fc286dc4cb0235419629684c520753db601b83c69ecf00ec1e345b78a9616dc83281ce9cc313143c28fdf0a5a43bc0aa80532279395e3d58fdf00ba46fc051847d239d344602a91bb037a2392679c05707b532d61178098963f15c42f04a0d89de42143ef4a0b87760fac3f14a0387761f8a164c2f901e903e606d86e081e703e416480f293f701ac86d49f980d243c24f7c427079927ae1c4812293c7207c39049e189a2111c28f49cf80aa10e439087251fbe10747f880a300ea47a406b837503ca0c040c94077827601da1e9c04b07a5273602a8439139346340394077a3ee1b2403b89c9028632d429d8d10939319a436491f700ee27244e7853b1399273e45f8e60939b22fc7be49c9812a484c4e449cb80ae01ca4e4c6650d9a19a433586c90cda47dc27a80770d5a27248d98725083a1c843d587290f2e00ec04a84c121be12ec23e89cb1ce20ff41f88c111cd210cc8da49cb872a14cc29d8fb30912272c1fe8f971d9231a402b920900e9272e4e89203051a01ec05c49c99cae086e29d8ef480ef13d4364866b0cd21b343328077043622fc0a18f6719e646cc39187b909820fc477a8f6d0ca310cc227421b8cca1b3433486c90cda47dc27a80770ca227244e589cd075a280c50682f923520acc0da89e1043627ba4e6c6650d9a19a4364866d23ee13d403b89cb0ca2272413689cf240a0a341418a03141a282c4f189fb05f227324e7c6650d9a19a433586c90cda47dc27a8077139619444e489eb139d27de10981d693d7050c4e891ee93c3280c0e08a0a93af00a400b80d093a3013458f81dc939f09b44f789ed13f227dc144829105f227ac4f089cd83ca06fc40cc2010d13206434449cb872a390a4e4c9d7139e272438289d09393)) (q (ReplayFast.packedGroup 6 0x22925c9c0550e4a10743908fdf170610e430a80a3105a2d645c988c497070154392841d0e423f7c5c18b871f321114051882d251f035c1ba880d84b62032942c03b250948ae02a871b0e5e239441681f5245511ae239846aa51b053c88f493b8d6624ea8f1c03b09f211848f1528b8d1a0b0c23d8670a47b00ec1e48f670ab248f2944d1211d754a1e73885611c5520be296882e86271a3c189525d85460342266c5bb099a1e0a26bc4d70245447688e80d09ecb49747b28f62a3a7474c27750af8cd215ea27ec6150076022c1da870f0132479437d855f0ab6172c39087830f56114c26684fd0f660f641eb87f300c215fa84fc7b90f76427c85752858866400a941c30705e14a062ac870e9ecb18647b24fe380863f8a93fc68f097d49f61138e96a4f7478447a52798216209a93bc54309a21fba93ac47b05860342301c6030b4d49ce3ea874701e9405e80b80f4a4a7015c9295271925e0e1a929c03724a601d27e8d2151fa21fa2937c68f05e149b606c86e0a4a746d41ed8fef01b2494a8c6c5b9231949ae1bc83a8a4d3189469347ff87921ffc2eb5267872639d2932c12f1c21498e1da87ab0ef21e0a21ec5b3087a1e0a930c7d301f13fae23284631fd5497e3e9847e8ddb0df4376525580e601d407681f5240511be2379254a4bb185477650158fd2079c0789014a4b709541755259a49e495e30f8eee8d53120c32743218d520c82857c057086600dc3dc87b70f761e8c3d5841d1eda0f2467990af00e949560628632a4a71b844a787e8a4a30dcc3ea524f8c4648b2926d0911e5d49162988f2ea487189430e8fce9f3f22547cf523d88c2480a916c6251e6948a60fc87eaa4270b2c3274fd18f8e1fe23f5cfd1039e0e643f551c586c2076a413c04307fa209a8d3c5371eb1461e1fe85aea2ef24bc307514f87fa408a486c7d30dc10ae61fe890c842b010c10a82b8a247188c30a8ceca23f0e5c299818483bf08240ef40c7818e048a88bc0ed09790ae615c81d486a313741a851118c4630c2885c62319b5440e29c90fd872a061285ec0152179083e10782b903ad43b61188e90a1b30d440a4509580764724845d005013141fe204841b0bc9417621b84351f81413e294853518f114761d28efe8a33146428e84baa07f14a429a8e82a063090416350278852177c20d84f88233101408c501f887a46d2809c1c707353a7626584c51c1d2e2627783ff089d2d7629b853b1e552a5629b85310a763f0a270c5b12129021e0438a9489bf138426f4b4d8812106c2f34b47803200b40ea42b5856a075a599c66f204d2cbe33f918696130c1c8a24b0387460a62380c3c90e0222da577c2bd03ad195617c865495c3110c8884acb87ee445a490c08f12412b1e21991709133019c44c4ac1860a413a524c23d2025194e37c8652946708dc04d4a2f845e3a72516c22f203d27be11b903e910b0c1c8d34831847a41fa060c2a101811ce615087388e170a843854765887e4712159c65905651af602791028c67136487645c586b2490a2b5c04b13dd0f4e21383d2859717142b5411988261792043ca2f00760ed404682a1053e0464043822301321c84384805d167244845ac8b2f0c362d72043c1190596021c563862b8d9e1782165c5590ae22c0c1658b2e82332b1c0438241043a06cc5708119026a2aea2c5c3b50e190b2e01d8ac0858f10a491441b3815e0e9414c411985420a744424087966600ec1da808d05420a7c08c822b01321c843848087146504660d98b2e810f448c59c8067010e0fd410c9022810f01bc0d98b3302321724043858b058e2aec0928ae0858f00ec04c87290f2e1d7c1638633059618ac14e829f053628b41a0833b16120e540e187650d79162e1188b02838f1c041e441b383662ccc59f8ac70852071c5818571214e2d1a0e3c03b076a0234150829f0462026452487208367448c10e8acb044608f45c483b500760234150829f01321c84384805316662c0c0e38559023216a459c83bb0b0a162c02081b31576024c4184acb843a448c08c8aef20262d340978acaa02710a410e804320fe15c485381d9035e06c420983fd003e16a42d788990b1d2d36891821d15de2d345814b8987ea2ce25a6c4291666071c2ac9087168f2d6430c8b5c838f00ec11881c701312bbe0438b89023f019c845411995de0a8414e91b30e421d2440f8119023e052c2619013169a021c82e8b46a02702341da870d00ba2bbc043813b17112bbe150829d15c222160a691b3110a0462563c087168d2b0686c8227038f1ca43af81c694931c24519c055146517e610c80848a1f17e42874a3f8e421e1428747e38bde3fc2043c087145e0ed404687e3223e2e0a3f1c10b22ee2b2c020809500ce0fcc092910a810f28bc0208095011a448c085808702f228fc8a7910a810f042c89191770fc62d645248aef07fa021c30e8b649493019c1f990230216010403f809521fa02bc092861d158128be5178a32948701048184a2d8456404a3f1d1770fc6448c5169121158d28b60468125145a28fe1da80530e1928b63f1804114860254085910a8fc728bc8bb8a2d0fc528be1da808d00aa1c323f1c3b5011a1c3459f84391486014c02e8055147e28bc1dd844923661f8c3908e61149145de8d98885020d290e1da808d22ee1c348d980550e421c8c52187490f72) (ReplayFast.packedGroup 6 0x23be940929e918b1854619480f8dca11bc8bb453d8c3e3c6227ec6870927187c723427f8c2a391211cc4931856124c13f80950d0e02c4136803b1ae601543fe84fd146223ec38780ed0e521c942ac8797083a1e9403a81f50a7a08e440788c5175a4a7c91e8ef50556293c7cd48c58e421eac7ef8a3104da17ac2228b8319e617cc416480f91f61ff4343826d00762bc45798e6725422eb211cc493012a1a1c058827f1ae613f429e803b00aa23ec392841d00ea07d43d287290f2e1c3c2ac8a3101da1ff4136880f118a0a5411c8ef511de2eaa55acb43254123be52782ab247923165788af3254239ca407c587052a0a5c17585a704721da61be830f075514f601d805511f61c9420e807503ea1c3c2ac87fd04da2c4458a92a32542231227ec22311de48fa249c27f012a1a1c058803b01160ed424987fd0a7a10e43b486150e1e026437d87210e56172c293871d098613f42938c07184214c460e844b112a46a460b47698ffa088c4778c148a7b2f8c249c26d0076022c1da87fd156a10e402a880f20a21c3c51888fb23ca187c37d849306021c8439585cb03ca08047ef871d0ed2028c27387e709fe05f429e5051844609fc04a8687016223bc6b1c7fd0c3e3a6a5c9d1190f712ad613f80950d0e02c4136803b1726185404c9285156a2e4c957803b01321c8c3dc86150ffa1a1c69e8d67073622546b14b9384464a64477c213052909fe13f88ef185609546b98b9311f61c847ef8fe51e1d2e4e6b9803b046e3bd45938f0f21d604b46ef4b278d0e38f2527c6b5072a0d0a477c8ef149d2ad630f8dac91df095440788aa84ff09fc615827f07e20f5404a8687016209b401d8d730ffa2c9c1098ab50e1e26042ac82810472437447789a31dea2eac22283951ce52ad612a803b0ba60f243d08fdf105a110c5c9929484ff09fc5274ab38c3e308a452c61f17e909fe1f88255012a1a1c058826d101e22944c0827f2559229612a880f20a2084c30f8615156a2acc9158dc4901f00ec21c88a5101e0262828c255114a4a621d2c3a520a120661818818a51f08d474c47ff8ac21ffa92ac4430f0548ae2c38811089241c486e85ad090a15d4347892f070e27e28c5d03d149d42562218fb487cf019c1f3500382d614827dec5592179384e81e8c1498d74a3c04b494b815e252a60cc05523152f0633e82ea89d71314275468797821a1c455c61f1af91a1e34388ab17824a440578a4e97831a1c11b897697273c3c44a8f1c96571c6c39791ba964f1ff47484a4f8c3e30d2343c7fd0d0e293c6af8a518c3e35a2527d2b10d0f22ac01d80990e4a107438785590ffa02bc1368687164e187c60c8b11162a015447292a3251e07d4462d0dd175a3aea343c70f0ab2084c94f88ab0076026439187b90e42479438787fd015e09b41da88c50d0e293c5288bab08721854227929709ce3f22527c03b01321c8c3dc84fd18da149c8fd4687915602bc462803b01321ca4392841d0f2e4794230870f0ab2187c5958ef500aa1ad434392550c2604941558faf1c260d0c3839094918b00ec45580af0ffa0264392841d0e423f7c136854709fa015451888e5149e29445d584390c2a20b40518b5917822312528c03b04260264387855904da17ac86e8bad1e31293e01d88ab015e02642a384fd146203b402a870f23ca118413683b50c3e1a1c30985cb175a3e641f884b909123ed457081291c251a1e01d861f04260264387855904da17ac86e8bad1e1d13f601d809904261c843878559076a2cac6368a51149e10e430a929718fe130c86e8c6309fa1a1c63c4b2b8c3e30aa486c90d0ff122ae45582351f7a2cac81e92a896573ef4455903d042608dc94d8ef525224a9a477c8fb0e4648aa455c8ef1f7a22ac593c179007640f480180990ffa308c5958b27139d22ae4778fbd04da187c45592a3207a31aa455cfbd0c3e23bc2f588ab12ef04e477a48aba07a187c13686b502760c942e4863b115623ec5d687fd136a0fc475d48ab80763064455900091df084c0da8fbd02f209b42e4803b253640f4952813b0c7625dc5d5809911de18545ac8bc1139d25de10981b504da00ec30f8ef50d6a31ac47d8a31136a25dc30983f117262eb601d8baca54b40f41098fbd04da00ec04583b50bd604ec9528f23013210e439086fb0e1e47942e585590f0643742738fa1250a31d2952c2132536172409d863b0bd640f47de826d0076187c77a86b5254a02646158bad1e1d4a961f889b49f7b4a9494c8d73254a187c7de52a5a54a4ac681e8d73255f084c13692ad8c3e00ec5fa92ab0e1e17ac04c8559250a43746d652ab8c2a371286ec3f121b94aa67488235182a4a4611b861f0a3a4a42953c23725363092952c213046e4a6c6b64c6b8c2631aa951c03b11f61ff45888b15251e3b2a801c7fd1d990e9614a83a504a13ef66b485610e1d2eb621f9002946323ec51890e0975731b45d58bad1f7a4a8694788faa53f08e4577529b874a4a6a869c55921a54a3e22280550e421c947ef841d01463fc4947807289bf137c091529d8b5215f43b2521d87ea4872477c03b01160ed421c80990e1e479430a86fb0e4231cc27388eea53708e414c5299846a355294bc08b087223ba94ac4451e414a4e2ba866d03ad4a4602a82230076229412a829303ea01d42e99060914b00ec21c882d0ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x43b460a8b0708722caa012cd55009a084c2b88b1f1842423c59781d90d5a00946b98be311961c9c39187dd0f722aac8bb8d74955742d45938d7a8edf14741188223047200ec1da876f043a2aac906880921be025c32f85590e421c8c78f8fdf0f561ee421c8bad24360e6c3e691fd163a3b5c89d8ec0955708e41118aab043a3c7c721843900f92aae10e80411a9e2aac5578b0a8edf483411c803b21be025c39087251fbe107478f8c3116a62d5c21c8d108c574644667451d8a3a1dbc576862a984b053486d4aed807630945768ef4984b08740208223076a309440490df08c215642f08c4786ca042c068801d229d309611c803b025a051404b87210e461ee45fd8e1121d6207c7cb913b1f65302e29d8fc697f70d2c793462b8ede18ac28e4b739756172a315c223043a18ac77a84391c6e01f6020803b015e041414a807d04aa014c8738ff08c570874111862b036638f2315c21d044600ec5b981b321be025c2ac87230c561ee48fd8e3f0a6a391a5bbc053229d2dce111821d036608e4721476f8ede35b2590c571163b24d493c4b198ae24a7a585c0af020a01f41d382988e8b0de41d5451d8a3a1d1477a803b1ada2bb604b87230f72465c8fd47458e8a084c02d929e8e8b02540bc80b104721dbc3a28f1f1856088c86f911b0ab207d42f0835f05311d16111803b15da1d1486f80970ab21c8c31587b9069647ec29d8c748e8b088c04384390076463c3a283c90ab2025c88d862b0e4606f458c4aed847230c421c8223047200ec3a283c9012e446c39181bd16392bae0be84ee8edf088c11c8d7921be466c2ac862a8a3b2c8477a803b0a3a06d43b78d4318162bac576843920f62caa3b7c2131dea088c01d876f161615c458f908f126a46443568b73024a04ec04b8bfb188e1c8439384cb103e1f742778c490a4e46a48488c4496e7084c1118ef5087200ec04b87210e4a3f7c20e882d0e2209540cc8292961708e477d476f844608e401d8d93163e1ab409d80971b221c9c39187dd0f7246545c4451d9642147471b47458f421ea47ef871f0e2114765908ef51ada1dbc6128223087200ec136805516160f248f587a10f523f7c38f882d0146476412a81e506ea035c0fa83010526147430c80f50e8a1cf2585c087087200ec04b911b0e4606f45858b2a8edf10e41118239007609b47578b7718962dcc02a925b079247ac3d087a91fbe1c7c41680a323b209540f2837501ae07d40fe873b05261dbc28e90cb8c32097a590cb21057a06d411182390076084c0eb85590ae20f243d087a91fbe1c7c8e890cb23822bec6088e7115f210e48dd51c184264a6a865c21304724a6c6a745e78d9e10a42f34b219642437a388d1d90e2220b2607c05523b210e43888ff0963b3b2421c8b1c981b36e430c8dba9643088c2ac8b21219618ac92e81bd223600ec04b87230f7204e46098c0f2382303292ec03b012e1c8c3dc81391c5638cc8e08e2ca19708e401d925d0872025c39190cb16392c862ac822304724834315919a963b2c8458e8b2b183d49767648c6924b706f488d520d847235e28e8c095027202c28e0c53523f5466e01d80970e461ee439387dd0ab2088c6bc85e10d5a35d46b991779afa14d45c450cb837a446c6184dab84aa07d41494c1b88de193a603c61918692d6e30c8f34964f18646be4b1998362c645954b11888a133c0ad91c0953305548a148ef87fa16a238ac57d24b5172e3b291fd22863f940f481cf09fb253c126429d8c3e4aaa11cc03b219613f414e80990e4a1e941e483c70e421eac7ef85cb0bd608e46b9805d0eca47f48a18fe521de1a660f481cf24c21fe211cc29d0472172c8908f0e8b970a7411c8c070b963c84865803b01321c843d58fdf053a2eac6b945cb9e1e019c93c44ff86fa183a27ec29d164d114e1fe9218853b432c11c8c0711de13f401d80990e461ee439387dd0e421eac7ef87290f2e1c3c2ad855f23ca06d41da808b23362c445ad8433089e172c2e8878308a613fc23387c10f921c548e8829d0d322a644054b5b8c3e06d45ad91211b5610e46d64dab8e1e00ec04c87270fba1c8c3dc8b110e421ca43cb855b0abe47941da808b0b9617443c1845308ce1f043e4871523a20a7434c8b3d10152d6e01d80990e461ee41cd8615036a2d6c21c8dab227636f25adc03b0c2a2d6438780990e4e1f7439187b916221c8439487970ab6157c8f283b50116172c2e8878308a6119c3e087c90e2a474434c8b5b101513fe273914323fa13fc90650cb8ba6437a603c7fd04720ff48bb90cb180e08e410e803b01321c3c39085592512357c3d5929ca2ef1ff48659176a47f357c3b28ebaa2ef3b2c3098ecca197301c11c821d00761ff404c870f0c2a1c842ac87ab0c3e3b7489083fd0b5215f476187651ad1414621f844b219540b688680d0983b098460e4d6385524972603c9ef11df358c11c8211180e23ba739c67f0cf616b26b1c7fd1ac63a42610c2a3054e0752603cc0704720844111905f003e49e260ec26305e1301e11a8687028a389c6aa8e911d262eb61a58381870246ca5d5cfe50be61d92406c055088a46fc4068ff0970703643e64b1585464a0a08ed125029a0ffc08e80a103ca0dc48164b118a6e1aec5c44af381321c8c3dc87211fbe10e45188af190fe293e0be91fa85830b0415b880f05e1) (ReplayFast.packedGroup 6 0xec04c87250f4a0f242ac821d048217840208c46899b00ec84587c4841f009403e85d9099a1afc6b991e50076026439287a50792197c391841d0e421eac107803b01321c8c3dc88b70e4a1e941e485590e4e1f7438e9171158e14dc5c486ad0bc209046d689411b1d1c7601d80990e4a1e941e4841d0e421eac39c91e4841f2fb46d3919d041d1afe6b980950162479401d80990e4a1e941e4865f0e461ee420e85d90d7e1dbc38e8bdf112a45c421b8bf28edf22dc6a683f10a6e15244d8471d80760264392841d23ca11841f884892122260400e801100a608f4120807301da40b425e46bf97da352c1f8839b0ede280c2448053135e2e0c03944cd804a479401d80990e4a1e941e4865f083a1c843d5874900fa176404383b5011605e43e0871d17d62a8c6d28daf00ae085c231807306021f246d8843b0d7e46d4679854d01b2079c07a873d0732202c26681ce8f930c0402b817909f6049469984cb244203d439e83990db6445437081e7203e073a38ec7c102f2479401d80990e4a1e941e4865f083a1c843d585d9041e1c745f484330df614d45fa471d827200ec04c87230f7222dc39287a507921c9c3ee841d0e424794043808b024a1f244018d3b0116479401d80990e421c9420e87a507921c8c3dc88b70f561cac1da84cb1ae210cc6f392530bda1c72401c5350d6e2e223e4c7ab0e92363c54d91611a623fbc6f38779236a498c92992210a9616ec7f5420f97da369c21982171fde46d4180921501b2083a3e0c1090076026439387dd23ca11842ec83f1069e1f046d88daf02723bd46d987c58d6e200a3e0c5d923ca118408483f1069e00ec04c87230f721dbc45b8d768edf36d421a844f0a5e36ea1a7c545069d1d162198de724a617b493145d989ca00ec04c87230f7204ec2ec87450ede1f046b9839b233a2fba3e0cda5073636a23b7cd491a8e3534219844f0a5e354a3a2c4e50076026439287a50792107439087ab23ca13ec39c8d710e8a2fac5fa84330a761bea3a2c03b01321c8c8ce8d728e7335245ef8d471aa610cc30c92528bb3025409d80b10076026439187b90bb20fc469f812f02e225946bb839b029e34ca2ecc3bb0076026439287a5079215648f284610852134422383f10a8221444c090270bb2108239bca9f1542193a08ec4371b7901f6012807d023a4832316c5592095047610e8239007602648f287210e4a1c8c08e87ab0f4a1ee41e485590c5a2fec1fe914f00ce4a747cb462d84721c2c316870d207a39c2386c03b01321c943d283c90e461ee439087ab1fbe47945b991fa8c5b40f4734411d843a08e401d813b0c5a1c3408e914f00ce3e5a386c03b01321c943d283c90cbe1c8c3dc87210f563f7c2728239087247ec1cd921b0a761f348fe8fa70e17087408f462d807639c48a780990872019c39086fb1cd2437c2a7cfdf0f562dca14bc377052d0476875926480fb01f4012920d023a08e4618411d842608e401d826d146223ec07687250f4a48f415e803b146247941da808b11f61c8402a81b50e4a10748ec87a507920c0432f81e30e12035422a87491fbe025408e846709ca153c3a1873901ea04540bc81488a9f0ed4045803b11f61c8402a8725083a47643d283c914620c048f2865f03c61c2415087e10aca18b419d8f1e823b035415083010f821f143e480c10fc21d1c2b280f50c5a203408e41e383c6153c3d7433b91f600ec57989ce84bb44948df916a8327035c1ba819280fb483401282390076025438680b100fa31a4608809908721bec5d687210e4a47942988fdf0f561e9463b921b0792197c3e691fd18c20fc424489ae80fb08e401d83b5012a022c51888fb00aa1ca4390872523ca1e5c7ef87ab083a1e948ec83c903ea0c042ac865f0e8a43bc57980ef1d922e9c5d181f7037e06e4384807d08aa095414b8295071a0974272835b02923bd408a833b0e160dc439b425d97462e9c7d987cd08ce47f43e08f970fe2225412e8fb88e8b2be49438afb139d1c3611c870d18d210e437d813b18e214d463e470d82f208e401d83b5011628c447d80550e421c948f28fdf0e9210743d291d9079207d418085590e1a04ec03e81e50e8a3b245d38fad0372118c38480d501ea1cf43f880c106e20dd480747458e461ee40bc91fb139e2ed429a8bbe8a3b115406a8467041f1f0c07a407d905a3f9421c84451f2e43747dc40258ede14741118025043a2c8410e8231044600ec1da8d5500fa202486f80970cbe156439087270e4617847ef87ab0fba1ee43568745041e10a48438e9b1d3218648764745869620bc763913b07fa412c91f420f9d8a10e41cd921b0f9a3b3c8fe913b1d7901f611182311c4e087402080af00fa487421f84391d7506a69268f16804b2aac10982230ede15c4107851d064a025401281790e890096111851d0ede2aac1098571211e08c401282390076025413680970e421c947ef841d035202c471e8c0f181106a601d80970e461ee4390804d044615c40ec81a9232224d40438aaf185610e48fd8527027630b445b8c2f1cae42446144aaf8076025c392841d0e421eac86f83b51012197c045805522364384384830108aa035407a873d0e861b6c06087e1103e1594370862d23fa31ac4e78f0f21ba3c823a2c0b123061d1414a4aab8a3a08c4111876f004a021c01d80970e46)) (q (ReplayFast.packedGroup 6 0x13b453d8a730996292c3eb893b151113b616f82e3022a05bc4eb8091029a10e43248641054e0a9415182a909da02ac01f8839106e25844af802f00a6028c3978a5302821b644b58b7094a7242421c808d0a6e132c20185cd09dd13b60a68439008e294c52385370996292c3a987d7030613b407684611ac5294e515861f177128ae21c814d10fe1cbc4848055011a14dc26590ff09de00342e6840293af05345d989d7015645fc52649d78c92190415282a312c2257c0a08b750db225ae197896a8af3050c51542d595c62cc417082df05aa0b8c5a4857913ae294c54b488380ce2a8c1f7888294a705345298a570446026c3908fdf103e450c5a7913b1675295e4d78b05007243ac04b8b3b0e42207c89d8b4e94a7053491a8a3494973f7c3a4876e8af32d24598857915c528ae16f82d505c60b844eb4a25847a26ba2bcc579025e2af239bd15d0e41193605190ef02960d445254579953a193454b87370af2291c8878b7c8af310e41a587b90f6e1c8c7ef8097013600040188039044643bc051814b158a289415382a30af20772512c2a5156e0d4458d473788720a945128a5714e629a4049834b15461edc0298fdf0e6d1936152864d087200945128a5714e6024c1a58c490f6e29bc7ef805d0e6f43bc0518a7702960d42326c64b0c9219043268a2b151e2a9452980410126202c6258736953b01bc0588a9d006e34c41118d43154e2bcc5394a9d953a01545538a73199e2df2553c439054a14348c78d10953b2a745478aa514a60ee4212918f086e10d455890e5154d34c66988d43804a294a698c0371a6229cc38880969a630a945d6850d1a23295c0a5815506a229da5a4cb3115c644bc51a8a97169204ac55e4b49a2fe050c5a44ac5854a0aa40a5814d02aa2b146238b7e976316fc83b4acf854a0aa45678c4717611c4601984390e421c947ef841d0e2126be10889ae999f013c15182a9006611e406880ed213931de30f8a8898d742445254c618a9212e2625c2a705520eec8364c4987760a9c154804120d9311e26e8122984301040858d62980f267c4cb832713492fee11b85d697d73edc2968fb097d315dc5efc04f08f20fdc1e84bbf8c323c325dac42521191a562bc84250d292c661098b18971318647954b878c323a125abc6191f8d1ba6209854109061ba25a9c6191a392cae30c8e4689e31ab42784b278aee22fa58ec61919952c2e30a86191a4d2c1e02b87b90f6e1eec3d187ab083a0f246f380750ab215f40fa85a6960715648134afba09a198257cc3f70b512bb618a81228cc310941fb866095d710b48964ae5899624ea3e4c6b50f912ad61818200955f1aec2784aaba19e179a551c3b9008a2342550c3f90ef92a7e01c91f495373a3411a8cd09173229c0df88b894bf3bc41188e8c93df090458149d794be297417849af808630824a0c5370a5232ca46ac61919bd214610e913e858b18fc16248178d0212ea406c42909a21b3c2a091e290170e0456348098a723eaa401c64311a91f064f787c08f930e5419f436186c203423e0d1ed1df51de626887668edf053440b90da8e7308c477d46bfa1da3bd2317c53b0ca117666038c3285a3186477f420f8c66193a02dc05b0bc1078e219844f086600ec04587b90f6e1eec39187a3083a420c84f83c9078e498c32f8463231902860dc81e280fb13243c14025814201f401285d88327090488640a180fa083c01280950d7e18bc05882d118560b44043803b04da28c447d80550e421c948f28fdf0f5610743d291d90792197c050823d04823bd43b787390f821de43588f0f087e47f4679819301b2152c8778fea8ef323ec39387dd0e4a1e9420e87210f563f7c787843f0ef2450c57581928f8301547368f9321de03bc3e691fc8edf00ec47d87250f4a0f242ac841d23b207d41f890dd0b5e44344ca81bf156a3b2a050c03b11f61c943d283c90ab210748ec81f50e4e1f743908fdf14621c442f08981052a0ffc21f86ad07e209547338f9315d60282168c087047200ec13680990e461ee41688c2d06963022168c03b15e60b42317c07d041e00943178c2b02f2021c01d8a3111f61c8439291e51fbe1eac20e87a508c247641e485590ede1ce40c9843f1e1d1dbe0fa80ed02f20d3c86e8b430326111484a41938602015441680a303ca064a39cc6770eca2e1a38ec6650da918be0bc86bf00fa083c0438025047200ec136809908721c3439387230df647943ee87b908c20b4409c81090aa60d3c3178c44869f0fc41a7462f98c6200c62e4553a09e31bc2978c74832b06544eb42d1a3ca00ec04c87250f4a0f2432f841d0e423f7c21c86fb076a022c51891d9067620b418082d10c5e03d43a1873f0aa6176c233853509ce189c2f787828d7f083c03e80250076025409d80b121a6051401d86bf21aa1ca439087250f2e3f7c3d5841d0f4a0f241e38c2b08c200ec02a91d90e3a409c71e90ef0a823c7238ec03b14620c0402a865f1dea139413686ad1c7a03bc87787cd23fa13d438e817d03020284904921106851c764c189b11e4608f41f8839524123aea35fc08708721bec35f8c090a7630d235fc03b06762bcc572420f80fa00942ec820e8367087412081b28bb300ec04c91e50e4a11843d283c90ab2176410e804107fa042c8a785af003a007c068910d047a42a22ecd1e508c2) (ReplayFast.packedGroup 6 0x6bc0ec481983ca2062344c1e5156a0c0c32b8688937319ec33f85aa8a1327044dc850912d12e062b885ae85af08cc35d82d6946300cc51845d7846e1aec2eb41a1860606822f9c5f30fd52446088891096ff044489f4b7d8222019c1f991ca96f32ccc0684b758b9a20ba4fdc48914061d9c0b589fa96e3091c0ec4b6b8076434487745ed8bda33ca4e4c433006e015c32889c90f721edc3dd87a30f5610741e391b500ea118c06c830124e611fa5afc38722a92a9e01b878f11f5294e02e843f154d27ee4fd89f901f703ec93f400d8872053487f80a3001a294c39749e181da12fa481c4390f421e947ef87ab0f761b9e8a191fd0a06113a351c6a30dcd1ffe10c84528f4f14dc8b2917082e71504268848914061d9c4f0806902e5100627a835f0c750b5e80082d70f4e100448142d7807a1ffa14bc3b106fe0a5a110c2e505ae08825a7d0f11c65161621c89d706950d3e24484470212151423783f121220d3c83484bf08f61614347864f13f2136c801454f8076025c80d90df0e46153c5a74b55a28645e43284b4f8f721942564c03320fa1d92361c47d08862b22213c81f0e4246ca025c04b0d82109c22586c29693015c4e44883925e220a59dd1a91597106c918454f8a9e1c82239c47316c12a2620486c28e2f122c29246c38772451c56546c188162a2232cc9e3012d18a618492408b2b1b0431486c287cf196438b91388103019c1f7804501ca020424b859507cd2cde02e8b1b873645e48774b17806a3fca4b0c22712c12c3e2ba928a961b013493a4b078a6e40fa582c16b24ed2be6225927a95e708f458f46538606194a571c2d51749029621f80a48b6f157c2db4ad790164672569c6a308412b463919222959f2dac8d94ac99cc20dac390919e920f02bc4834ac588e2410255ecfdf0f56172a55bc03b21d51df61f9877c9563140c77c4aa78c1e182412a857d21712a962ac81f521b90026221808d1fbe1e0c00490ee887b0edc21e4921888a05344908721012e000400190fe95470fbc03382190aee236454ec91b239e101483549d78f72275c3db4a97806a07ec03a4a8f83f6476a544c5c7159529ee01b841d0f4a42048ec4a4f80aa028c52790e094ef1e640089104939310cc4e44a73870e0992537c587207218241c3894494d30e5c77f44138826177a52ec01520e5295e117927c8f171e2c8fe4a4d9bd23d0c0ad8d7e949747140ec4a47802a00740404a2f945e3cea520c01f002e020251ec235045e3a7a51dc10f22561f7c0009084946b118486448dd8e6a142a049c4dd01260eec46e49d78e963f7c3b7475d80ce0f942ca80808d271cbc3d68baa8c6f282c00885fe8b9f1d7404d454d8a9a173c3498636935f00dc1e44993829a450a2ebc09b0e521c9c40087dd1fb6175a101c2af0322080a4b9c6770a9645024b5c96b0456089c755496b9e7208c474f496184623b7a4afc04d057a07722abc5c10aad234618889f891070ee421191a28a2f010c87d80828a27145c289842082eb00cc0ba822315e52126219918e84ef25cc13b89708af30b5430f8b5e82371d2c08d42d58af20b5459b4845887220b216ac2d5004a297409b8004906f08f4109857103ad0b5616a8b30906b0fc42c385ac8e2316fc21491a28db3267c4cb832f137d19364248845064e2132325c99d132a0c9c4d146418afa13b22bcc04f22a22d52276c56f15f1135e01b8b0685c710942b785de85c309142b88fe8800b001416ac62516bd0aa61fe8852854b0e444564115854a0a8c02cc99313360cbc4d4400596622b8c16a8005152d00c67f091b2800b10e42768059029a15e40028223246a0b7c171811502de0254012834b05520f54875803100720b844d78b0d113a2c5a170c2e105c602c403684d685530aa40588a41147a0fac4b245798f7246dc3db42a987360d2c2bc8b7922762dfa002c2df05c6016408a816f09da053421c809b0e421c8c7ef8749103e1ee405191430ede001408d84c30552113c01285270af22de43b38b7e8af3220c44e8b8a89af20e441a88d0855301640a684ed0e4210e47ef80a300a6450c40f923518d62902153c03315e5016626b805900ba13b421c809b0e423f7c05184ed00b2135c02e83b70296055432086d90872023415282a901361c843938fdf0fba028c877814b054e048c41b8ace89af13b4111817516aa088c11a8a35135e2c120bac09500de02c438888ca80b32af402c84ed0872023416f82e309ae1c843938fdf0fba15e43258a410c9a014c004895f212205d24afc2a505520a9c0918a47106f130c29b91d28c9b0a94326464b88720a941548055246a20b4877814b04aa048c20d84dd171a18544468bbc8af3293402a923521de052c32044d79196026c526812d046e28ea02cc4ed00b21c8426b8093012e026c01880390446312c4d78b0e89af2b4c8d08ab7135e088c04d42a7854a0aa426b40599fbe10e415282a900b2028c877814b0af20a9c89d8ad08c830a941548ad3188e2eea02cc83700b22b4c153c09318910166029805912be2a8a02cc0590c2a44845c04059854e0a8c32080590ac231240098093156e08440ed405980b23122320c64b0c8215ec0218c4b12bf024c55e48379722187c5cb45799592311c5c644ed8af204ac2768abc8db32b4c30f8ad68c93109c837457998ee29ea276c4390af2))) (q (q (ReplayFast.packedGroup 6 0x222154c3b91e1903ce8ef8bc281a70aa429f885302f200b400c8021005604ec0848833056620f4069830101e631d439e87470db620743458867095e127c255921710ae2154294926c856716842d1859b10be219c43185e9060a1874409881b07321c4c0e782cf01e9034e4198853005a0064010802b077620f40ff81fb01123b0c76a80d301b203d439e87470db620743458867095e12ac90b88550a521b82069c433236a44643d6408990660ef401583bb161a17cc433868b1026205440d87770eea1c4c159808901ea211c42b80d3059a035c1518681092a124441c882309f61464348867510dd14fe154826d02f20ee40168019004200ac1dd8f811f3631b485288531d9a0424419865b107a17cc29f81ff10ce485c34584991036215c38980888cb707d42d090a30446257c18b453f90660ef41dd883d03fe17cc433868b10361c4c3f3808901ea14fc42b80d309f612422f9c83d04da00b400c868f0b3a25b4525827d24d6213a27bcfe111f508b61168ee4805f072c0e9802e89e7187c30c8f6289d3151c27c4469887601740aa80a321e624a20b1c0370e01031e0b180c686df11ac31943539932343485b91fc869319ec25b43179dfe08ac77742f992de09d44bc42b181a20d8488642af90564512156c69b203109be27b907884bf1a6c1af84f2849b0e3413e82768437035c1b787f0833f11441a987c308d102f605e824d06b60c5a05ec25f049a067c4ea830f13ea086c137859f0b32286c50e828513fa06dc15687f314421dd41ac8349140a281c17c80bc850b0de414283ae855b196c2e981e9036e17cc3f981c10f1a281480e82b084df26dc0cf89d513d20c04187824d04be086c4fa8bb313fa09bc510819106ae28120c8c65d03760644157426f86020d6450281bb055a06460c8826e85630d14503421b875a086c1d5425f8cc626dc14789f509d20c94126819f13aa0c3c34691450756277c1bb817d140e28641988a2104be13d41584663864a09341d644e9864a09340cf89d5061e0eb48a283ab04da277c1bc80d713fa13a4502910d036a084c4f4830103ca13f607a8917040113a61878325049a0eac1bb8a07065a0c5c4fa42b1864a0eb40a4863b0daa10b4121869d106227d42e2832d1409097e097812b1ffe4362126c199136d067e0cf824d019a2812126c24d04be27a417b84b314320c3c25683ab094628541928a170cc60ac43bd87c7242a13a41af8a20849b097c4f482f7096628641bc837b06ee27f44ef8a0703ca12b4251876d142a285c126867924a1097e2598a19061e12b42cf85990946285450d8a1d142e13f412f83ae89fb0de41bd89fd13be13f40db419f833e26da3b6c0d701b627542518a1689030c2c14583a8862f48144db421b843627a412fc291136d086e1bc837707420da44fe81e513ea281c77f826d04361ab480e85d50df21e4477d8a1f01be17842c88fd31439086e4fa89fd140e3bfc1368a2104363bec30985d304be286c3b686690f1a1b4c34883168437288471b821b0902286210dc21b1dfd120677f84f50902455c77e86191de9120677f8ef50a9218642258efc84df09bc92442d38cf20b4c3e98480a04f14ac2948e14a0430be49234bbd83ca2ef27f6c19f1fd90dce06b837286ab0c1c1aa83a883e318240f8860e86db0db40f282fd21f1407e2df86088d53130425c868d0d51295e12c8f0a845308a452b8cdaa0070be43c0422994ae08a27fdc2450bc132d601d8cb4955709145554ff38c323bba7f4c6810cfe0f827edcfe11ff53ee63128efe93f7151c26889fa9e77106420382491e733b5c2f243e7848a257a17dc2fb07cd3bc625980829daf1b1c36588229d97107c8444ec183f600d43964eaf88721eac67980551fbe3fc4046803724c63db41e485f724a53aae01d86cf058e177c11190d28bf707a42fd81ce9cd3079413982009cc310e405191790695395e0998172981f1ea438f87a11fbe303a6dec21d08a536c6484840322ea13ba6d7c7dd0f7a22da520c2111482021406681d49b27112c77c4acb88961e845658d908e8b019c1fa8082883f015421c8037083d146e45b87ab0e89116e22d851b09c5046e08d872e9b231e843d291a90f76149c3284d6d9c8e189471e454d8cb615326a7c05514f61cc484c458d806e41848ec43e580d616341f24d498c3a1fac6f3472d80aa47643968ffa9a8f0c049174d438b7e40c23b5c0570ed601d2698c6c70c9d3446046925489e713cc83c4ccf8cae11443d94b09a0a6443228fc4db0a3d0c6e1b28b1282430d5c58440e982420c6a071c0e901c531de1ac83a886a7036407b431f86a60c7a635c6a30efe17924d0c9a1207a2cc2625c4c50a5228322bcc5791681312610880af1221311e02a8fdf213126860028b409333266419389a088b31e6400883ed20e2102c2e383cd079e116482b4bbd86ea035c3f84bbb80aa47aa4b3ce4f12ce39325dcc6ab10452ece1bc8289075d0c5e1b883168d0b195c3424ba5845e3b9a5c8c6211721081e0218206845340841148cba9723187c7a94a5794ae4082103c20715692e3649a8fe2893b12742a4496d908609d441e481984de20624b3c52d0a52392a284c42d0bbd141620284090a451406284850512da14044b349bb9dfe3be42978ef48a0b140c28289ba8aab15541f8858e97170de40f78b14956b) (ReplayFast.packedGroup 6 0x2a60548f22819b101c00c809f15d6489a054c089077202a477780cd225e03a47328c5b1b46050c0958f8922fe3802074c0a91dde0334121912f077603a40ed8dad17ea00dc0ec87a50f762b1c0a18dba83b702a477780cd225e090c07483bb0872076c631803703b21e843d487a51fbe1c7c3dd8a4e83b710e40548eef019a44bc12180e903b6076401b8143025631d460289d7158d076e02e8b1b082e103c3d087a90f4a36447ef871f0f7631e48a1865102fa3fba0ecc0a91dde03341218419080e4222074c0890832101c6098d3f006e422404483bb1cd6105c20789031b223a0a066c0a91dde101c1dc8305019a1dc405581d9028604ac07441d982823bfc0548eef080e03343b880ab04760c141dd814303b2076c095834b0f7610743dc87a312121edc21c89d71c46382c6028ad515b2419475741db8a6e370c6d68937158e04ac3dc8d3b121247220ecc3bb082e00b400c840f1f4236ec63a805d006e2c6c7e182131b22431c0ec40cd82820332074cf8f18b6368c7c48a2b1c01033677f823301523bbc11f828b03b60c144578417081e2094074887d019a35a40aa91491db103364578419081e0a043078609050e0a242c98889115a22e40bd80cd10e10a061408f348517027411f42818c2a3cda0edceff047e02a4777830501120a0404e828b115223ac19b81db11ed0a2e18180cd052e0a2c15982cf06720ca419588c0867322b4198890e85170a2c0bd88ad066248ec4874303860622b419688d286070ca419388a6856721f41948880852f21cc1948870851705f40bd890485033bfc044920505120a44145829703b60a0214bc1db052e22a447b85d51e690a5e77f8297118208ce79a82331d350a5e19888a31112229c43e81e5221a033445e830310e10a2e09082af026618ec14088a711ce0cc44674281850222a419c88f685030cb419788c0847f02a47778089080e006404f823f1dfe0a0407484951096213c09082af108e04cc197863b10d50a0604480a91dde0c142038019013e08fc77f8281108620e414b884b093a213c145883d03ca0dcc423832f05650dce88680cd0b8a219c419886b060719cc181865306e6207224ec17b064e13a214bc839011202a47778305080e006404f823f1dfe0a044128297109e05ec24e84e9906603344234297880e006404f823f104a21bc4218eff0832103c14583770c1e0a5c3cf85f5026621ac7e486bb1f9d127641c8417005a0064010840f005605fc0bd8335242e20cc43584f509390a062038019013e08fc140884f092a20e40bd8833019a211c193833510960bd4435449581d2212c195832710d6211c167c63b248204cc41542b390d6076e0a1863a81e7101c00c835b013d02a630e80a90c4609b40448005077203cc7328f8f1e76125477f83ad044a0e4416788ac81e70eec78c86230c3a09b404481db092a3a147e782b3028e03cc77f83ad006e0e4463e83fd11f91256044826d000a18740548f3b075a3bfc24a839111fa0b3c20c84070bc622b42d08279111d12565a78e8683b7050c0ed82b3059e0c160448e46859f022413680050c3a02a479d83ad1dfe0e4404e884e856710cc311861d0112106420782b283b7050c219861d0152188c04480050832103c0ed82b39d0a3f3c7e38dc322e207fe91887b683b709b40448f3b1dfe0eb411288ad0722391a079c61d0152188c04480050832101c2078e851b8648c402e8a530f422c6c1e38fcb08c21b8c5b091f7104502a620c840f01e502266be81db19be0aa479182b303fe3bbc044840701520c1424a84e9006e107c1e485590a320b3c76e4519806e106420382471d9513a663f90f11845125679181ff1dde11463118f3486a70eec78c430587763c640ff8eef01123c8c1548623007a02a41598419081e0c1463e8fcf03f61daa182c30505663cda182c2a9007a022420c8407081e48c43d083c90ab20b3e04e9086856707fc77782a901120acc03780371d8202cc39681f50c3a3b3416786171f750b3e01680190ae22dc2159c1ff1dde076c044861d18da02a468a41ff83b602240568cde83b70aa40128f2303b635f42a782a883b7025404480b30222076c04a80890166008441341db87763e6c77782a901123b0c1138b9b172e02540598419080e0064010802b0c461c3c8f28fa70ab211842ef8ed7020a453c31480d081a7088c2b8908681130ee47868f2301123bbc20c8407003200940698aeb10623264665803d03b60acc1e341db81123bbc2bc80d3004a00645758a8d059a11840ed81ff1a390b3620c840704823ce20ffca8d0832105c20383bf004e103c856856d12ae13a20edc4611e46022477780250032034c5758c9908720eec6868419080e20c40bc802b0212049481e80d1194e2f6c88684cb10ce20cc56080d924421d348da40d3826e02247778f23004a15e4693903d1dde009464c8a8d005a00645ed803710a60acc1e39001079207fc66585590d22084c0ed80d310450ace1dd8d0d082e103c4818d911a4507fe77785611996084c41e855f0ab62a1c1dd81ff10ce127c2cb885710c6114430a897283ff2a1c54586850d122054667835281a719b42e8886a8113034c04481371a29022609b80d3011200845218bda8113214c0698179011204dc66581fb021220f41598832811306d44298179021220cc159883d03fe)) (q (ReplayFast.packedGroup 6 0xba41bb837b21564362010c35701be0d7c010886f0d3609bc42a439f8cd60bea1b8c0df06be008442a865b01121bd4137869b10dd0d8620c840706b2171445d883108010d4e37987031285008606f83bf005a00641de8021005602241ad867d0d360d4c90b85790e06193c332886686a7037c1ad8fd9107246c442b80db06fa455427d869b0cfa0d4c1df83bd0af2193c33281a110cd0d6e044886f06ae216c3798867095e214a1abc6f501110d4e06f883d06a6097443780890de6219c2d1885286a720f420c840f10ca18342cd885283b30764054890e868f02a428c8958866306d429f417582f205d207fc4d301fd0cbe293855a85fb189427942f785fa39a2179c37d18ed0b06216879c855300ec1e44121831a04820f6c1ed0aa90a062a0877884d311241f2425d86fa09a2054c6ad01510816150825c84070a8c16040a5806602920f9c2e9101d079601b89ce838339cc91541978b6616da07fc6470dd103ce51280fe81bf21ac054c0890df2022407982030552037c10280f3032e02a404440df81e6219c136808901e6080c1548519038207cc20c8407051e0a441d985e51136175414081e5064a0d1c4798371203a1e4478f80df2195080e07981f304060a24433420381e602240cb8203015301bc05b80a8840703cc0f980890a3207041be8197075e0c1c471865d07760efc7ea894d06160c140f382f3075a0c9410181bb244e1252102c0f303e6022428c81c106fa065c1d7830711c60c3443c830b060a0bcc1d6832504ea079410287630eea4082140c8251df60cc447941c18df22552079c28103e60c3c0cb851901e60eac1be84af125503ce14084af01e506461a988971116070444440f383e6146405e8325050207cc187819706fa28e417b832f01e602744428bb303210cbe0cb81f305020c3c51c82f7065e214c0cb80b0832322bc46188910322235a197c01900423bc217bc29110a50a060448281096a07cc18784ab032e022428c866f06fa0eac17b83570dfa236a17bc2ab06c1064617b81908567056c6e341f38b26076404486fd120a12bc47e419783b202240cb85f303b2198c0cbc19d0ada146420b83bd081e0eec0cb82e705be0df41bd83770ca60e7c4a188f9110e148c333849111d224cc1978ab0832f065c2b6830f075207cc04f808906b6106420385e504520af4159435b8dfa22d20f9c1970ada0c3c1ad83a8832f15b418785190112105c20783a10af219bc0cb818d0502127c0f9466f8dfa250a0f9c52103e61bb2331c19b109d15b62b686f90111196e0ce802d003200840158199242d15b60ec890b0112196c1434519811214642b6465b834a219a1a2c30706ee0d141d546538832105c1748377177115ee0d283ae8adb1bcc37789508a33022428c857b0dde022228cc6ef0dea24f20ecc089071a07642b680890a3215ee25789268ab715ec2ad46298af624122f9c6fd120917a633285cd8af20bea28cc6ff0a31164e0ec80888af71c1c37b8942856700b400c82b303b903a638380e88adb1bfc044455b8dea244a29fc3bf077206ec0de88e7129219bc2bd45198e0e24f20f9c67d082e00b4010840f00561484075904905e2082c0f944ff86b2401a274ca9b1e1112761bc84fe892b23041d9c6f911790dce473902b12a1027e20380190332027a1b0c019005603421a9c8b9037606f446f43398966034219bcd6f14ae3b82194c8670de621ba182c89f0df2226a16cc2d920150bee33e869b10450b3e4b58cef19c2089465f42b38b3e0752154c8c90df22332152c03311f61c8c0524287850e24e437c893c850f1bf438189508503246437e8926847f08fc37b870512a908fe48986f3121507660ec890f0df2242a0ecc7050dfe2542074c705127102a643386f910d502261dc8f0d01520d4c0ec80e9011200b411f82a518fa3a141408eef050e42941928edb12be417c15e85a10b3e235c17d8922854b08fc01d80e90832101c2f185590f1e08fc1408eef083203a420385e30ae2179401d922301322ca45968ed7062d02a61dc8f0d047e08e4054429782aa43a2054c0a919be3bbc0ec80e90152022411780b9108107661dd81d91e310a2e23e910883b302a466f83b903b23c32143c317050d076614b828b03b10a5e054808919720a5c791428b9e4602a4044828b19720a5e1dc8e650a9e354a145cf23086602a414581451a3a2b1c3dc87b7025a1d2c7ef8ca70ede3262145c1451e460a2c405803b025a386c8758dba85173c8c21983b9004204b470081451f12132c145803924f23ae2145c537011603a420c840707720ecc04b8a0d0e421ab43c185cd0bca3e3a143ceef01d2022477f83ad05490a16185828481d30a1c054828b1a3a0eec686808919720aa4074801900560a5c68a8ac706c21eec076810b083a3fbc5ed429788c20a1c054828b1a3a0eec6868089197203a468a8537158e1ee4484812d2312329a145c14501d10a1e14382a9044622ca143c019005603a41b082a9044643541a9803b0e4a107407689cb021630d2119cfdf0f562eaa0edc05d16d503a60ed80890152088c11980e91dde0ee401082811a02368c0ba8c5b043a453a140c025047f02a466f4233815202241dc83bb197239ac732870d1a7d076e0548d1507723e040448e7503b303a40128eee81d33bfc054808904da0e441d680b5109d) (ReplayFast.packedGroup 6 0x3f948a18de7236a01d40f4837501b607f439d87890ea21fec2bf85510806471c265816084bf097c71d822103c60a8c72185eb012200d41368433048610b48d290870b7e156415682cd1a8a0a0c22785351cc90a0e00c80570f6e1eec9188291083a104422582830d3601d40fa829e859b00d402b8433079247ac3d087a90f4a1eac38f87bb1bce46d459a8074855b090c21690870ab239741e48d4b15960a964818e7685472cac72242a184862ec214fd0110525097e84b8e4283c7078c5f4825f03c608841368e3b15b62b746548d3d054a088c14f8e31176240ba14fc25f195238ec56e8adb044209b469e82a50446078c002829f0c2a38ba14fcadf15f50a4602b8fdf0f56426438a8de6850b1edc7ef909903d21eec20e807500e63f4c180900883c738e412f81e30442390c11c8caa83c70a1412f82211c76078c14f8571044210a48538e4483c701bc14881e3053f18640128cb8852308f42b8908f15e6084c2df80b1004a0a546418b1914a609bc30141e38b9232dc73d8afd15fe078c29a8e86850b097c11080251951097e12f84931c85097e0a182211c4e086e21682431062084c57985710b86086a110ce35050a38d412f8e3b217632ac14882210ade4152148c25f052238ea14dc0190e22397c2978e6485232c5c38c87ab083a1eec7ef871b0f4600d4219861d089e189471c83c9078e172c6a9425f844238ec6b68291195a097c714857115d22b9c214908704460a946a042919c5243c412f4221844238d4142c6230c4a3a12110cbb51c7608841428d6d195a39245748ae70b920a1c0f142859ada393212fcff31ca508fe0fc8d488443425c1108e3b047e00d42f580570866097c1428e49051e1ee43db87bb0f461eac20e83c91bce46d47f780750fd203640fe9016851f113c143c5351ddd0a1611f803508662c5c38d8719083a1e8c3dd8625089e39942f583c9078e2af46a9425f9c9a189473e423fa1e238a43128e328443088430e8e348443394c3128e8684370c6c0eb41ed970207b42d341dda2de22da0ecc63f09c50746245851e834b132c6e34191853e0a84384413d86c64902090c15b088643a2074c461239d033602e843f21fe000c87540a986120744599409f8032251456986ea81130bfc10d88a080f300e487440278d020d2200cc0270032076203bc52916a900b6219865122d20f6a015c43309ae113a010c05d06d500660548019004e00844a884ab019900863418077003212940664019804e0084015837d003200b403c81a5050e15ec1d6808901522304183830b060a0c941b94079803201de0138284805b0064013802105220a241478077015200b44a84019805601e400c84b5019901e63b48199004101de0108419080e0a3c2f2402d913e24b446688c10662195c40c402b804e0d1a00cc019005621da013c02700ee027c016835f00420664905402d86be00840cc83ad06be008403b8027019a00b400c802b051e022403c84ab096a167458480d081bf30046388c110b0a2fc204fc25f011101ee16e82e9075101de0138089019a13d4010819b095e01dc20b840f093215242928121047d01de06684b1003200ac25280d0804f009c34d80770da219f4151835b019901de06f80270cfa1a6c15180cd004200b400c807700f616840ee80e9032209b405980b70442049c04f831f027a0dc477d419181d2006406f867d0d360a8c01680cd00ee16840ee802100f6064476f80b3016e0884093809f063e04f20c8c02100f6101c1dd8291104a20a409ec30311d60cbc46740e9819a01dc2d1802100f603a414882fa81d30084059813d016d01de2f4807701120d7c0744077804e0ab40c8802100ee18ea0c8c0df004e19f434d82a3168e0a6c0c880890c3e3a42156c02720850a6e1df83b9215d037e01380df06ce0ab206fc0cd07fa037c010809d0165037e044867d0d360a8c0668021003200ac147857901d20e7c1ab40278cfa1a6c15180cd0042106420383bf004e103c14d8579059a0e7c06f90ab04de178c044828f01d20d6e00c802b06af12c4068429b853603341ab84b50962008404480e906fa3fb21abc02b0cfa1a6c151801901a10d4e01d90d6867301741178b6a80f301e41a98954862340a42d742fb81d20222151c3bf077a0dda14dc579073d0a1e01081a5051e489a142c2870111037e33482fa819b033448c80df053615e4142429b925603341ab8918850b0bec04486650e06248a066c2851246033449586f301110336066828512460084044870511fa0a440d2830b14710a16142892b015217a44934285819a166448f8677062200840548927096621d4044859f09361bdc48e891511fa036414881a5050a0d841d788c311ae0da40f485fb0536400a066c0cd01bf02a449340cd819a248c00c802b0966022425385e912561bdc47e836101a1033634185af011202a43798927125619a42e640218112033401080190056037c427870510ce129c19c40df81be0a8c33682fb06b50dde151866d0c9d0dc63118ef4865f0ccc45443298cf6205a137c69b0e390336066808881d303a4482870312150336066885a84bf0cbc31440cd80421c1c42740798dea1bcc49c402181be0064015835f06e202242bc802108020334137888500f20eac068830f04be0ca2010c02110b509be1af8419082e101c1df8027081e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335c56387b90f6e1e8c1e483c70832322402e8b1b2462112c674441986d20f163128c988563321402e8b1b2462112c662413d8b7e17ac216813d007a0ac429b8ac70f721edc48487a31fbe1eac1e483c70ab214241e2805d163639847f287650d3247f21e2c6ad012204ac27784c309960c6c225882f1a690ac601e8d750786194429382b115962a52158c10b007e10b41fe83c9078e1564230908709820ac404e8a5c8787017458d803d08661ee43db87a31fbe1eac1e483c7243647f42b187cc827b16fc09e8ac70f6e0f0c6ab805d163648c42258ea68787106456387b70f5610cc00083d908fa1efc3ac87b90f46242429b83fd00de16fc08581410786356458d8d9324610f0e1c889290312035c1e183c508c2119425e8655221a0eb450043c38ab20f0c278850888332b1c3dc87a30bd60f241e383691aa904f675286251da902e603e802f083202e42f58493007a126429b8ac70f721edc3dd87a30f5610741e483c70ab2158c23184a5179a298402b802b1bce01d4347857d03ea06f40df89731dde16a435784af132e260c09e89be894b2b1c3dd841d1fea2f2a24ccce70c4a3472249cbc91986108601b840088331064017842d012216fc2108ee70a6e2b1c3dc89090f460f242ac85090d5a04ac41784ef0986132c18d844b1be110862df85eb0842124c29b8ac70f721eec48487a3083a0f241e38ff50ab20da428486ad025613bc2658bdc8927124c24acb5d0ca1124e3dd841d1fea30b2210c5eb1d262b1c3dc87a307920f1c1b48be108032b1c3dc87a3078e0f2432f87bb083a1edc3d585370b92105a03ec07d007a3a2430e8e9880fb00bc2108401158e1ee43d183c9078e124c03e8ccd005e100456387b90f460f241e3861d092501f656387b90f460f242ae812b0c3a35ac56387b90f460f1c3db87ab1fbe10cc1db808d0b0a017458d921b1fca1d948fe8191158617dc03e8fea8927124c67686251a51124e56384330256124c6fa89d71b15124e095842d158e1ee41b48559121214dc21983b71a72132c20784e109dd0da656387b70f563f7c02e8b1b1cc23f943b2836923f910ae0a6812b1c31108621983b707ca14dc56387b90f460f241e3846508c6108430e8ac70f7210cc65e842b0b0a04ac6e5442b876e04ac5488a931a5646342074421921233245918b250256375c265840f0a9a13ba20cc037007a305220bc0571692379c03a80f10a96079c3f5861d0f5d103e0479162880f31cc30e8c3c88033b9c30e8f2887cb3b4c30e8ea4862316fc225846f22ae183437186e50b06224c327868d0621078e225843301321bc43908527167500be24981e28033006401740e180320382071c01901c50efe00c90e4877b006428943bb80321c421dcc01922790ece00c91ae875700648d1410d803204321cfc0191ff10c6e00c8420839300640e441e38636078a1bbc3fb0aee08641bb85f9239e033c903437787f63f8a1b9c6cf00b50d265838e7c80b710cc02d822323ca1bec86f84610a4e2c0a120c245163d040e120821d10a227bc14a810318390cbe2148830854b086405a84528537084411e857123060a541038fe683c7078c71c427fa46214d43db865083c70d240128cab03c60a9413f889d181109fe15283730692078c71d842b0ee230248978e431a7e38e414d827e854b0cbc3248e3b02820a921b3c61f1cf90a9609582a48537389c1b3837105350a961b9832f1a7e0d241cf82a51b8e132c71b83571c8d0a9601f8aeb1cba39e415283771c590a96800837105490e7e1b9832f069200fc575827f1c850dde11d83fd14810dce1a480ab065d0dc6565900086d303e412b894f039d0d9e71c8e4306c740047134361a2f222da1adc81f0f6d0d261a48e3486af1adc29a893123f50d263128e4680ef056c03b43478e9e403a198c4c50a5213ba197c1e318110c6e0f18c09221e390a184cb5f203d078e24981e2860b00d402b83b70f6e06443db82ad0f5619dc6f3429b9206390212fc67f1781078e0f18e4284431eac20e91b500e60fdc56241e3865e097c0f182211c760c242df90310636009418291850b7e00d42198e5504622a7c378872105361054918431b84be0cbc1848c83230a097c0f180351c7632bc18d855907922b2c4818cb28637006412f85bf065e10a42ef8cb9063632cc0c78710863714bc8bd815b025e371a184c32f04be078c1108e3b19560c2418d88fb0e4208cc182d18506090c6e1848cab004a01bc05882231a7e0c6c2b78e3886134614184432f9c86097c0f182211c76015c197856f069217ac5d885bf04460904171835706620d1c1ad88fb21621c840fa82912462180413785a686b725046584357806a10cc6418d4b0de214d46a943498442078c71d806f016234fc1a4822306ae32ac850869286af015c65b90b103ea190456443498ade001418d8b0115f50d1e01a84330de247ec52d8a59055a32c2198c433089648c439087b711f6113c658853519710cbe12f822119560c7e0128e38863700d402b85e104661c6403a81f5052a0a6412a825d21321cc43c38de70be226240de89c2861332dc0128e62860b320c0128d44860715048d4425f8286097a17dcacb22662d8214fc3c90b1a1e840fa82912462181c14f42dd8a0646d2166c2330f6d0ab6046803500ae10cc1db87b90f6e1eec7ef87ab083a) (ReplayFast.packedGroup 6 0x12e58d8f24807f00bc01f819705060f6c6188c270c2a00bc002805d186628dc04883f7009615ac2898c2e87b745fc24a849307b6185424a805d163645fc0958091000a375c55c804b1ba5125656387b71fbe3f943d58de703d219dc21991b50f7610743dc89090a1a05440a9805d1636023429b83b7006a47640c881fd2201124e0958dd488af04ac6fe44198cee19e41eb4283807e0a0a203c63b0d6e26fa141d14b1add065e01f802f032e3a4c616805d000a0a0c58d84070c3e18548fd85271f923e247e180910096112c8f088f0880f017458d8035011a10cc1db87b70f763f7c3d58191083a3f9490d91bf1bce46d48ec867703d207f43c487fb0faa11fc31a8457087a15fa141d14b1f09065e6db80df8c3e3caa01fc433005e065c29b8ac70f721edc3d18fdf0f5600fc046805d163616147308fe524361d948fe815303d219dc07c8283200202ee09580de807f00bc0cb803f01762b1c3dc87a3200235e205dcac70f7610743db87ab0f721e8c29b826d017617ac60a840180ae00dc5a48de700ea40541e443e5a2a605f45dd43c38f9a1e2a0dec78723f9065e0178e93092a1ee43d190011e4d04f630a8f28807f10cc01f8537158e1ee43db87bb0f463f7c3d5841d027a065c046805d163616147308fe524361d948fe815303d219dc14180f9876e00dc5a48f6d032243dc07c41978f4610cc1db8d5717c235945498a9100ae00dc7b68de700ea0f2423181f9032e04ac2078d2a827b2b1c3db87ab1fbe1ee43d18433076e071c01e90010aba0f1c09e808d00ba2c6c7f2921b0eca47f40c886e10cee07a47f587d109921fdc20185bb0afd04f65f884e11b1102ee6b386151ac900fe05d81bd007e017458d813d07863efc3118f588787194401f803d0bd60dc45658c711eb63db41e48b17157a1c620decea50c463b4205dc0bb07c904f63dc85550f46400463840bb807e10cc1e18651080e02ec01e915323e215840fd8f5a817705f4215854d1fdd00fe6db86231b0900ae01f813d005600bc05d81bc873700548ad41bda21e44bc668419387fa064a05dcac7086608741fe80bb007a064e5bb839a817744bc65d402b807e04f405d802f0056064c5da8bce8327015c56387b70f761eac20e8de7094a15f401a807503ea13b4668402b805e04f456387b7007e02ec29b8493038e064c2df802b178a017458d923108962f52015c03d0f7610740154193805e2b1c3dc87a3007a0f1c0e3855d0f6e1eac7ef8433076e064c5118a2717b22f14046805d16363f9490d876523fa3fac2fb84c90805064e0178ac7007a071c3dd841d0a6e00ae21980570056100403a84af037a06fc05889830326265a200c7bb083a015c01b90c50735071e563803d038d02ee121802f212e02ec613842d0a6e10cc1db8057158e1ee43db87bb1fbe1eac20e8de7236a19dc2008035169201d407880ef03ee35bc0468b1b237e06443c48db10faa131c23f44019ab616141edc12b1b9902ee2168433076e2b1c3dc87b70f463f7c3d580bb07b600f41e483c70ab215742f185b1081e1004046805d1636486c3b291fd0322100c33b84c91fd510060958bdc87b72f842c2828382562fda05dcac70f7610743db87ab0f721e8c29b8433076e001402b8037080200ac7b691b500ea0f2433d868d08c211f40fa81bd03721564315839b017612bc458800e827b00fc0178283225e04f420c439b8f721edc3d187ab079218b41ed4283807e0a0c66b413d8b7e324409e87b70ca214ec68e428384da00bc121842d0736421c2ac84d7085a090c8d285bf0122425c2698eb518a6366c01a828323f513d622583b309e9135e2df85c90866135c02e8b1b0a3e194429d8c750ab600dc849451f8f721edc3d192310792112c01e8ece89af2fb46b08037202615543178dba87370e6c84b8f04873700bc121856d0a3e135c1cd8f2489af0c9401787b71fbe135c02e90ef0aad135e3dd841d005e2fb46b08db500ae00dc26b80750a62404c8868549037e06f44f6456d848609b42e4843309f6147c60685570ca214ec76a803d0ab61c643c987a1079215642f086ad185a00f48ec8fef037e06f40c083428ab73f7c3d582331fca486c3b291fd03d2464a2abc7b70aae1554616455784663b4a2aac03708661ee43db87bb0f461eac20e8f6d079246d47f785631705153611987188a3f050477b44b18b06155a09ec05d163648c42258d168173264c6f7407d872229a201fc07d027a00bc05c803f221e334201fc3fd221e12c401f8d7f0a3e050476f451f80ba147c7a1836b0a7f43d4895847d08c2148e0768c608a3f10b41df8de91dde264c0a68519a1e6440a27ac44b23be3ff418d403f896200fc216910f021613c428c84f5025618947004519a21e35ba289c461225513d602e808d0a6e10cc1db84cb21fe264c0a680bb0016000c397873312121d6c6d887572312088c0c2846104fa4472278c6251d71134e29d8f88817302e424c84d3176a13c2279c62517b513c65e784e1197d138e7a086251f111386563916f162d04f603e813d221e3b84887861d1e1512c68878f04827b01f4017813d08322b1c25884d3976a3382258c7bb083a129458b861d17b112965da8cbe88332d4c68d413d805e02e684b8f05158e425c7708e8d0f76107458b8c2680fb00bc03e80b90b7e17ac09e8cbb007a)) (q (ReplayFast.packedGroup 6 0x12401580b7005a037a07cc24515dd037e56380df04da321c3db8fdf2286052c7f2843324362a643d589d70a6e00148fe87650cf215f412a82eb0cfa0864165804300de0ff42d485ad0aea1a3c07c86d701060ae425986e506fa279c5048a7506d903e633e801d208e1b941c184df1945037e64380b50f6e3f7c219921b15321eac10c853723fa0ff404289b112ea12cc25489b3034226b2028cca501be347a006c02f00922b1c3db816f005606d405b802d001a15dc02883f7079e10142059230801b017429b843303aa003407c8bc7158e2d5458d87b702962f541a887ab089613741ec812d051503e602e808d0a6e10cc563850d16361ee43db814b02a2054c3d18fdf0f563f948da8de703d211f433c80f9193e33ec06fc4dd0896149406f835083ab01740ea8bd70b0a2c6c2df8bc717aa07fc1cf41d580ba14dc2f58ac7053a2c6c3db8cfd094a16fc828416f805e01242199171005e00ac05b802d009205bc16087bb083a1edc3d587b90f4614dc2f581b5178a3234311840082df012401580b7005a06d4219802f178a325421085bf191a0b8c30886ad08c21e9a0a7cce10c4a340206fc12d1049012601580b719ae00b6219802f01be0754024879b03aa09b406f802f029e05bc095805d001a14dc6ed8bf915762afc5638b55005a00dc0a88153050907fe205840503fe2b1a0eac0df005e053c0b7805d001a188c0cbc12b1bb105be06f8433005e05bc177804981561dc42058405042208ec29b804904360a648ef838d03aa23b407681970311075600f806317160752177c79b036a17ac13685371ade2f8c1778ac682df02ec0a740df81be053e017814f02de43c41bcc5850256378a10dc21904350da626d85c7063505be8788c0b16aa05340958e16829f1e6c017816f0bd606d48788d9f053a2fc40a08efb07b62b1c3df87590f6e1eac3dc8909155a2aa429b8433076e24a41c8818901ae49e4029802d07b204ac69b840f099646240a7855109de1ac47f5429d958e1eec20e87b70f561ee43d1853700ae100401b8f6d1bce0f2403a819388ca48a20b7d0f11b6d02de01580b706d200bc3cd8615053a04f456387b71fbe3f9412a805d001a05bc10c86230326086e11d80ab0529064e0958df482df05bc0958dfe82df14dc02e808d158e00b45aa8b1b0f721edc33b815102a61e8c7ef87ab1fca47f40f480f90256300a05dc6231ad502de01580b70a2600ac05b8cdb005602dc0178571017605bc10c8cdd036208f40c941b18c3a33320b7c5370ae206d405881b10c3a05bc11e821323060a540268379156a09aa0b7cbcd02de33820d8ccff02de2f6205dcd1b0c3a339c11e82130176064e85482070362163c47740bb842620dc579823d0162460c14a837909fd02de3cd80b68173161458d812b1c3902de10d80b9005e02dc0c980bb050635e430e8585025637ca0c9c4951b8102de017900d016e02ac26485710a6e10cc1db8ac70f72064c22bc12b1bc902e6793802f201a02dc0558f2909ae3ca480680ab0ca21edc7ef812b0c3a02e46c2421b836a00bc037821b0a6e05bc05b84571b3d086e10d806f016e2d5a10dc06f036a00bc10d853702de02dc7c6421b9f8a02de806821b016d144e34a8cda894b05bc67d4417806e404a177c7b90f6e1eec3d187ab083a1002160cbe90055064e484840f099616c427786ad058105be32887bb083a1edc3d587b90f4600dc01f8f6d0792119420b403d85de0ba40b788f4805700bc015853f0af6064c017802b0a7e15ec01e88c70563187c6804193807a16844638cfc807b00f40c982b086e30dc464c42b18ca21ee43db87a30f564004642805d16362d548fe8cc5029611f4268844b0a82148201ec03d032714ec66f403d856200f42f584e50866194428984a50f721e8c1e48559178a325421485bf07fa177c64c86cf19160e5428f821d0325147e05a851e8563331c2df8ccb0a76194415887b68af714fc1b4857a8b6f187c694457b8a7e336c015853f0b4215ec29f802f0b6e2354289853b1a5116de58e8cc88b4346146684593a30a33fa2bdc53f190d15b630e8cea88e7186464c40ff885211cc07f455b8c46495a2abc6231dc115566c486251b8514fe0a1802a8a3f0eb44d1451380ba2c6c01e8b550ca200b40a887b90f6e1e8c7ef87ab078e0f247f291fd0aba07a4370894f0afd13b603e8eef072a3b7a270c17113b9132630c84c889af14ec264c61d1ddd129601a8057086600b432887b90f6e1eec2aa87a30f5610748098f6d236a01d42b18fd088e71b2423940ff81fe433a0dbc53b1e1900fe02b8433006e194401687b90f6e1e8c3d58f6d07920f6432f9112805700ac01f81b708db187c66f40218a7e0082089c46d0f6a112c306860f0b1216443728113097a145426043698c2a33720e3c61f193106de015803f19b5065e3ab87bd22e100fe2528369005e065c01f81c70c4613240db84d38c3e3c32264c05d001a04ac1418dca838f188c2648d6f0ac2071a264c2831aad0da61b484a58c9200fa1b4c02f032e35e4249803f06d206dc1418f4488af161422b41b780ba14dc0e3803d158e2d540168b1b0f721edc0a887a31fbe1eac1e38fe523fa24340db4369805e124c784861d038e00f456387b906d2456224ac58502563882249c58509250f6e6c48283815636f20cbc0df1e4d) (ReplayFast.packedGroup 6 0x186462c40db918e036a09fcc350c3e30c206dc039019e0f540178433036e1bc2067c0cf230a016c06d826d083e0bec09f8a5e819f036c02d81e3032a00e411a8423019e070c61840cf815e087402283fb12ea02141e681bb019e26520cac05b04da0bec1fb819483c7016c06d826d016e08840f184e905f7017401c808b076e026451890b10e4208cc0fe81f71fbe1eac0c88fe522861d941ba80d70cee48ba110c221046a3c22110c05b043a02bc01c80b701321c847ef8fe504aa0e920f1c0390866315c11a91a10c2a1bc43908c591fbe1eac0f1914323fa140c62a4195884615e401c80b70a8e22fc23885730ad2009c26a84f9027e025c3908fdf1fca09540ca82350e71065681e86d30d3609440ca82eb130216444704195918a30c206dc05b01b600e42199185032a015c6d186191b4204fc6c682310de242c429781f51b3a039c1dd40db80b600e481e80db0386367c30f8da28387015c2a3843311961c841108724832b40f48c28be681b722945f8405b816e0f5406d805b032a00ac65e81c3191204ec67380b71dde14d430c865119da1edc2df9231089633a4092807719390b262df83ab031e0bea11fc3b707b5070e05b8ceb200232248918903159633a20cac1950a9e036a0cacd6b00b7016c31281ac80fb02dc4818acb1a45018605b8c8680b7189402d8e9a80bf4354392841d0e421eac8f2870f0cbe188c11f821680b7016c31290bb1869016e06d854f01b6187402d805f0c4a35a202fc4330c46089c38692230df618946e1870f0e421eac394875f05aa017c1ea802f0a6e36ea02fc0870e1a479421986fb007605e42b1855d0ab21184293843302220ff419484b908fa0f641eb800700c2017c2be8677039e16a43f987f903ea1c4c0e182c90556256c6dd8dc508c614a43d98dbf032a1a4425886a880b7036c03e83cb00b61b3c31283170e1a35a21e5c6231d2d01f606d8623016e0f54113870d0c4a370c02d86cf027600bc03e828787fa147a06dc3cb050e036c1ef8bb524ae3d8a1efc2871fe50f6e3c187ab0bd90f2e77082878c3a036c1ed4229816e33420a7c0b719b9036e06d8ee10516036e463814f01b6156c1e58d8505aa0fdc1ef82290b7e1984212856f05c611dc1e78013002e12c427a8d868453355c01c80b7086608a414386f087bf0f7c200c03922ce22da1efcbb51d510f2e1e5855b09650f2e0a7855b079642ec1fb8625220e31f21e5c625176a3b6a167cbb5183d053e06d80b7191a053c05b9185221610020a7c0db016e053c20083f7016e188c16a83df059e0f2c2df8661084a15bc1718477079e004c00b84b109ea324a1e5c0b724d10b3e1fb83cb059d0f7e8878c9487970fdc05b83df0b7e3244262852907961f6c20e8b1709e50f7e05b8d1917ae077458b42cf816e331c66185bf098a14a46d783ca81b7125406d83d5113a132426b82d5059e0f7c5b18f431e8a0eec06e8eef005e039c582810120510f7e167889d016e0f541ef802f016a3c2421484f1007243ac3128f8b077e3802278ceb71d720eec2a0853b10b10f7e167889d08663c242df84f124461c841ef8f06859f22741ea84fb0aa23a7c01c82cf005e43ac0978de8859f227474f8039016e04fc16780990e423f7c29f91428aa3227414544d7892a036c44e855687bf112c02e8fdf0f563fc48a18255029618341ef9044892b02dc06d84c909ae231c74f8c37006a15447a285bf1dde125411182c7059d125621986f103c612522a8ce9f006a017421983d5147a0a9c01790e903c614fe0948a4c89af231c26b90bb0a27189462d44d7918e13c2264c0db07aa114609d802a8227183c30686e30b06044a06dc45101b63b8492b910f1dd512ce887922c88a3036c1458625221e114224cd25719d5100605b8ccc81d3156407441ad816e337a06dc55b01b606b461b8bb5188106b60d680db08010f2e212856f05c628d41e54401880210cc2278625184600e411381e30aa510063dc8723244630520d6c0db016e13cc5e640db80ba02342f58433076e06b401988cb22362b2487487210e4a19dc0f38fdf0f56064420e8ff1236a01cc1ba827501b6351a147c2752135095e45b85290f6e1bc47ef82711fe106b62f580b708660f540158179035a32f46738a6114c60ab414741ad8ab602dc24c85eb07aa00ac0bc81ad0c4a12ca0d6c05d011a10cc1db8a8f006a07ec182871b0e3247c445b8fdf0f5610047f88cf3236a055c20782570aa206b42bf863124be1fe2259c0b7199512a605b8bca894b1b3c8d244958a5e3d0a210c6211869107e81e8c2688033f7c3d5816087b7189479b43918c4a35f21adc4d31e1106b67ef87ab1fca1d9412b85510afe1fd42de41ab86b622da047c05d011e0edc80087a11fbe1eac38491431fca1d940d681ab02b20e420b0d1431fca1d948fe837503d2036c0b087cf0ea10e7e0478433076e40043d08fdf0f561e0c8a18fe50eca16d40ac81e907233f4c3b9857e870716fc565908886d31e843d58de7006e015c3d4871f00ea079c8f48433236a036420f823323250bbe39787ad16e50b063128c74816f050c05b429d8c4a31fa145c6251e190a165658903187d086e29a8f0c83ff0c1445b41d58daa0686225836882df136c18d40dfa07a30c205bc09507aa04dc00640498ada3492016c3ad09da268a006c00d005e))) (q (q (ReplayFast.packedGroup 6 0x35603083d5005e02dc5e98077024a2f1a015c0b7002e00ac06a80f5001e005c0d8c5bf065d00ae030807501ea003c00b80b70866438c2df823d19f200ac67d8d01089614d491891b8805716fc0468433076e00ac29484c5116e1edc91884051b6106b605b8c9482df103c6404161827213bc35b8efa829f14a427541178dc6294a089c3c5191103d605b81ad0c4a3332007c0b719ba003c13f40d5964e33f2060c6131ddd01d605b8cda801f053c00b85c907aa00bc0da8433076e044c0b08057022e09b4110808d0a9a08a401b8fef00ea0c0411987a10f6e3db41e491fb0cbe0bbc050800f08aa035407a873d0e861cfc06087e10bb6159423385b9081d058600b81170952046e057829a822f02dc0d841138d2a005a080c5711269033e00a9200811f170c0b7405b9a460eec68e402b88661cbc3d687b90dcd009e08d9142802f02dc00b80cf1975005e08983d5019e00ac02d8117002e040401a80270376023c046805702f20edc2a2816103d22b2c0e38f6d07921c643db85631fde01d432881fd037214d40ff41618a8a00d401381bb011e172427d805702f209b405b81e91a3a2b2c0e389c91eda0f2438c84e705de3fbc03a86270e9604940fe8805194e1d0491080f48203045c02d80cf07aa00ac0898017004e10a401a81bb011e06b4164814e811f023c05b8579193229540808c96811f13ec0bc80b7192205844e4402789f605e413680b704fe009c0d9808f1a32272429a8d26836702dc0e1402784fe00d402b817904da02dc1db84e50a86009c046808f1a4a2b2c0e38f6d07921c643db865f1fde01d41488650804f02dc64a8c970c3e0dc200bc11702260f54067802b02f2016c0d98251004e0ac4156857902f207a4009c56f084a0fdc1e780170026198423b85bf096213d417141e9816e10cc5408a831a5207a468d42ad816e10cc5358a6719f20ab422785351a010ac605b8579230a164c5368d0102032c141dd81010416039a013c2510366045c08983d5019e00ac0bc8027016e10cc0f18a7914fa346469381e9855a14d422741e3816e11b20e3c44b1675009e2bc80b70a86071c21183f7117e11c42b98027079a005400986331106073e2db8d24838f02dc1588cfc8367033c05b81b30387071c64a41b3976a32320b0c5351931045e1ea80cf005605e408981e30386073c0d9408f839e00d480087a11fbe1eac8a18161073e045c04741cf811a00d402b8433076e240c1e482d11fbe1eac0c882cd1fca450c67991b50ca2057c0ae867703d2141c3dc87bb080610742fb8075039e07f43c042d1806a240c1e48f6d0cbe023402b83b70e321edc7f780750ca222dc148c1fd037207fe177851d001d070e0f1808d02260f54067802b02f202dc21982d103fe345c0e18305089e14d469141c3816e070a0ffc11300b60f54067802b02f202dc17d837503fe33e405b817903fe346c2df82e3176210cc33082dd08ee14bc819844f05221eda0ffc08d03fd0dd617d808d02f202dc21982dd0a5e187c22783051a310b7605b82dd011a05e405b83051a390bee05b861904661edc16ec8b71a390b461ea80cf08a10b3e1fb84c0859b3f7c3d582dd228509fe05b8b0a84a3033c0dd4221816e11ca0f1c0cf00c1070e30c8d22837702dc46a41b7889609fc5ed41b3816e3362089c05b07aa033c01580b7207a2f2a067c05b004a033a087c4330e421c943d5841d0f4a33cc10b8fef1ece0aa40f383010a96197c3d740cf821e044c42480cf1d1a231c749411380b6033c0878e8d0366044c0db82cf016e443c0228ed1019a37545ef8479021604b406180d11df62ccc1838edb0c761adc1ca87c104a227c20dbc0cf00b6043c7468113059e443c6b24113836606dc5288e931566033410e811314663a2c0968dc882270fdc0bc80050c3e1c8430a8fdf1ce63f9476e8255022506de6aa8b371d2906ce44e8c14804301740bc84fb0041043e067810f00b60f540178e130866016c13688cb0066017404583b70e421c8c0c4c7ab032233cc33b80a482eb4464397410f819e355206fcb93116d033e02d826d036615e408780cf016e10cc1fb80df02ea0bec1118235031206ec2278535223607d47398afb249506261118579036e3c9a06fc1b307ee016c2bc810f019e00e41ea81c3044608d411880df005e088429b80970e421c9c7ef87571fca09540c481e3186106262bc910f043a011477d8e7305260e341ce83a3031203b48ea4221846a30b48878f2681bf15e481e80df03c728dc57d41c38366043c0e18bb500b604fc01c80990e423f7c54c8fe504aa0fdc2bc821d1ce6078c0898f2d0c3e3cc20f1c1e31e66086e30f8f3683c718545ad41c383662ed402d83d5005e40f461883d5231600ba0d9c10f019e016c21981b302ea3c140dd821b089d06ee04582cd060906ce02d810f019e00e41ea8f0506b606ec52f8c27036600bc875812d1bb506ee01c8099083e0f5401787230f722b1a0dbcb4b15f5043e6b78bb5021d044e22580450d820fdc089410f915635e206dc17909f6043c41784c508c21bbc37f850b031211f429140cf819e016c06d8235044600141ea802f016e06dc0ba81c3037613a421484a514bd070e8c2889d186106ee0ba8231016e13a4613821d07fa39cc0dd8f0701fe40c41688f688377017401c8433052d06de4638d6e832b) (ReplayFast.packedGroup 6 0x17242f58eab1dea08ac86a90a3154e4794390872503f2197c3d5841d0fd63fbc1ee8cf301b210ec3e64165821e03e400291851e05043e0028bb502ca043c61585c90bd600146b990df2036446c0c98ac882cf11ec15d80d082cb2ed40028f03000a04668528c2a80ff0014772807f01f2001408c801f00c605940b3822b12ed059e002818901361c847ef8fe504aa2d0412f87211fbe3f9412a83fd0622001439387dd1d223c74791857107ce059a0c4c3fd0216443c0028d991abe43542b8821907ce145c3948db31dea0aac3cb83930d6e0d0a0b2c095000a0a947484119823201fe07c92230e4e1f743908fdf0072059403f41678f8a3bd20b2c3fd0b7e00146b98b45168201747f2825502ca018c1888f231e3a1f144bb416596822d146b9914f02ca3c7409081251bbd01fe91187211fbe0ff4020810b012a02d403f806301f200146b98b45168238f47f2802104aa0c4478e416588de151422583fd0216083402f85830b32130425f847b0916193c81484db02c305ac3f74119800a49e47484113800a3b92087c0051e0503561df854502ce035207cc0051e3503d636a90790c7a1aa206ac44b081214143f78521051a1b8c2419029112616a42d7858924dd031e09180c7031605948148b7e81a7001466a40bb800a30aa05bc05d000a43bc4c98e0e814b05341a3409f8a5a11a2045c3bd013d01d641d827d1099017e539860c807f0ecc0ec86d4802f3bd427692671c95001603a8004801b09148434005807e003402f80050066015c0458017036a10cc1db87210e4a1c8c7ef87ab032210747f2841911ca09d4052405f800a232c01f400d9ade001401f803300ae022c00b81b508660edc006862300be1c342e982a90f421e8c0c4405f801a001411c80ba801b00142a780d5016e00fc02f800d007e001402f872321aa0c5c31286191dd9017e0028017036a10cc38d87ad15ae085c7f791b519e6036418081e709fa001438d8217002e06d413c805e801b02dc002872321aa003477d822b1b11003600287a30552156439190d5044600342149086816f00140128005001a0dcc2aa403f81f200fc00280d3004a02dc07a861d0c2a310207acc7b0c46310a05bc005016e034c012803f0e1a03d462085d3050a0aa207ac03f2221034e0028025001a00141b980b7007e034c38683170c4a186462140d3801a001421480b7002e034c38640b7800a009401f8be5007e18945fa400d81ea02dc0068f0481eb03d405b80051196044c147911a81eb02dc01f800d184d02de07a8f05021e02dc1368113800a00cc02b808b002e06d421988cb0e421c9439187ab083a1ee48da8cf311ca01cc45b81e706020364100876107321b6c23f8635098e08fc2bf410f81ea03e601f8c2681eb02dc06ac025000902de07c855b000a46cc01f8017036a02dc06a8c2c816f00148d987230f72194429a80b7007e30d206ac0d501e903e62718005086603e446587230f72113c29a8da281f300fc2898c3681eb017c08740f3858230f206ac00523661c9420e8017036a015c4728279021d02de219800523661c843d584190e461ee439287a5083a437c80d808b00ae162c28d4077889607ca01fc01717d201dc002803f0472134a03bc55b007f01d401f800500ee00947844077802e08f41088b20807f00fc03acbe9002d016e0428a4700b500fe01f8ee1007e0a2a030c21917020b2c2b889b9008609141708241126a42f48c882bf0d8e020c327805b894612b422f403f800a153c1c88d6a805b08ac77b400f8ae203e2006c54f000b005c0068b2700ee185407a802d00ee08a4030805d00b60034272800f02f2001400b81b5016e2c6c03a803f006e153429d83e500e60da4077817d1eda450c32f83c280eb28a45eb8bd5085203fc418402d83c600b2024c36f0c9d00b600b800d005a292403a402d80b600340078179000a005c05b83d5016a012406a83fd005903561fe8571043226e421486cf048a0b840288207169a42f415f85c30b822aac235858f08be13e424d85aa80fb1b3c7fd4077816e337402dc05b00ee02dc007805d1636336202dc0770896016c05b846d001a134400780b71a4e14ec32883030f6d01de0f181ad00b70034272800f02f2005c05b84290b7e01dc2b890a700a202d427683ad109a0eec59b8ce90c4a016a03bc00d0852005c05b8571214e044a028c2450bcd00361ea800f02f20032015c19b1339003e0f1802b00a2018407a800f00ee01d401b80170b7e08f421490a723e60e0c2ac86c5053d01de05b8cdb00ee005c07a823d001e16fc028802b006e01842bc80b700fa15c484785e123be48c4529869b0e321e843db91d91eda19440fa84610a6a42f40eb8d170c6619b4909407d80ee005c07a823d001e16fc028802b006e01841ea802f016e01f46918f6d0792112c230855914a604244e882bd0bc21b8c5894077802e03d411e800f0b7e0144015803700c202dc48183c90ab2423c91887b7116e19442978d1c80a303d41ea802f016e014481e8bd680a3003c00b80f50362018400783d5005e02dc06a8d1900ee349c29a8b550ca2052c3dc87b712121eac8fe847d00a2132c0b0407780c20f5401780b700ee049465240d580c203d400783d5005e005c05b85bf01e62f4c06a81b717a903ce11e85bf01e602bc10886390c86477c94d86d50231)) (q (ReplayFast.packedGroup 6 0x6e406c819b908a353c27b408794ee021c0cd416382ba055c0b18012837306e4422872f0e46488c1a78f4282c7058c06c41b7844e35aa06cc895036e03646c341b9912a3672043d0c104aa021c0dc88951a9a2bdc6a7833a837300e404b8bad0e4a107444a81b79b0e2a5c0d9c053102105760ab801302ba14d40128a77112a3e2a0cdc8951cbd058e01c916723f505760098157004a29dc6b78b9323f5056637c89bc82af004c052815717a600d46488055218229dc12a8cf921321cbc39887a3083a0f2455291d882af004c22485c905aa16fc0ab819b036629dc2c38159070e05742c38a5502c6156440883f121ba23442d241b380aa06cc860825521321cc420e8895152e33a20d9ca7702b2043c0838a6314c203e20cdc0a5002611245e284392182161c12a901f0dba225440883f117aa014c8388529098a057e84c847d11b9055e0ab801282bb22546494157889216fc8ef85c905aa22342c3881107e2055a0a7c81100d2053a0accc8d02b2225467d415980aa10e42df888d04aa0d847f8415784c6475c0a7c9f904161a3c41a40138042004c0cd92230e4a1074052802102ae2a3c0a741578c4a318a083c1dd151d004e052802119a605740af81071e963e7400980251ee5004e2e482d50025041e052802119a605740838087004a30e46c08b67036607944654107814a0084669815d02be06dc2e482d5020e365c0098da8820f00e42e482d50bd610e402a81b911961c84391911b21d21d243dc81fd03ee055c0ac810723f614d431388050e762dec0098b8e8373172416a8df90026381a0dbc5c905aa317c0098c4e82bf10d40108039080231746d38e0500aa056c874415d804205740128d811e962eb4092802e82bb00845da8f008263015414b410f82b614a48bd40f9876a00d402a808d0a5222dc8bd87b90f7605740af87a3083a3db41e491d908c607f40fb81b922d9029689080a481eb1d543a9874b1fbe473206dc3f310f5034e033877c814b040c0108d710b920b5406980a5085a02442df844b0776477c18d84d9021e092408580f4814b06dc01080a5005e034c06d8f13028e0764779812f01f1036e0db80d3085a029401780210376092409891a50a922a540b8835f01b6276c13d89dc837706dc01080a51e263bcc017853102aa24a43ab87bd23f506de01080d3225e3b8a07cc15512521d4c40f8ddc81b705340aa8e0681a7008474780211ae2034c0108f190c4a3b8a069c0a501f206dc2df90310042036c2e482d507fa087473980d281b700e404b87270fba1d5c390878508720ff40178a951e223c4c06d8f1881f3008405281bb005e0ff410e80f919a6070c81283ba838710e401c80990e423f7c10e81c283b314ec2988fa48387453c097805322e643bc70341bb814a06dc0108f11005e00e421c9198836f008466941b39e9616146f540f99d1e03e466940a5804202948978b7d1dc6046478740a5a24202920d8ceef1ea613347aa40a5827602920d6c9611d4208ac756419b8c4a34320c9c3c90ab22402052c0a50207008478740a580423a3c010910f207a04e47888cd3014a040a0c4cd81029f18946d640a592c2435405281198c4a3c62052c7270fba172416a8b691dbe3bbc29a84cd0d6e3d348e480a51bd5040e79e86251ef103e61188ef281bb10d421c8da881ab1ee4484814e8177091415a40b7a00a0cc2052c3fd01a9008606e80a500420a8400280f91e06029409580a5085a008412191a50122421c33485790b7e159c27a8559225e02dc39787a3135e02ea07cc137014901861fe806081a708741fe8103229e042c0318311183a0a2415b8312816f450c03f8005016e39ba052c0d3176a0084002809f804a3c0a04ec53321f9015e21f805d0149008601090f1023100860028ee5176a00147488f03013a03e400285bf023210b404f8141004204dc77a809108960c6c02b84c3000a30ac7fa8f230e361adc29c922480af001471e4021813a0624002805719ca050407c81371c962cc41fe810b1b0600847aa846f01e90626002809d02320504085809f08de2d0407ac0910b7e10b4225831b23be06841fe889301ea142428881d520f21a3425e409f800a027c6b941659b621d5204fc119013a001407c8f1d000a050477a8137013e38f208cc05701a5043e0d08893210d03d62df81a1112603d42ef409d813a03760028d72813b0014772812f00ae027421480050b7e0eac0488cd4813b00142df813b013a088c1638ef5044a38ac7638ecd0a6611a204ec0570276001406e8e6f1c1e343c0a68147013903762df80570276001403f809d058e092466a409d82e2005c1d6896313b2027405a407f82aa0aca02bc05700fe04ec06e805700fe001444e8f0281bb015c03f80dd000a00ec04a82a51c56357c875812f1ba1037608780dd00ae01fc0028e3d24461c9c3ab87211fbe04bc27d8005016e34cc9468db2821f037411381b500ae01fc2148095000a16fc0878e6f1f6e0e5c7558286821f10a404a85bf075602d441f880d0495037602b807f000a037444e8f3e81bb001402b807f01ba04ec72540dd885216fc06e83ab1eaa043c7518571210e360c11181da821f16fc21480dd07563d546c1805d16d6088c11882c71de9015e0028ee5000a015c08c816481b32b4438d4057800a30ac0b2810f01f2015c21480050b7e) (ReplayFast.packedGroup 6 0x7e44c0400f8026091416585710b9200840f78217211e07ac23780130ae200840f785bf00a243c406c80b3001e040c09c8549006a078a081cf9b1f4234346d68c631dde037c7d2400f802609042b88245211e040c2cc800e820716fc184400f801e004a06cc01321e216fc418823d04260a4c06c857103a2180c114854502061412114c013004207bc87885bf106210a4092823083a300840f7801321e216fc4188429047a084c14982610ae2423c04f8b2f01b220dc57985c9042e1a3c178822904de2c4c09282310a8a0742118cf01004a07f2114cb190025089e7ef90991ae1032e06580ce84433c641108f0e844b201c1bf82ea844314d42978f9c842f0b545c2420b80862e3449a90350169080668185351a0907fe0178e6683fb341c6818d05191e06ac65041fb9e9214bc7a641f99de63b8c1158cd281c7117407141f79a0e14bc68141f39ed63be476f80df1889038e071849083df07bc44a84490b7e161c18441ef8b7e004c2b88af30892161c02f820921b9012636486c50091079624e815e83c7269438289bc806b00d40f181e5101239ba0f5c5bf23be17843658d3082330464372852483d307a437f8705138907a64d386f9135102ee18580ba83cf1c1c38189a6806b00d45f58e7483cb14cc2958e6c83c714ec583852f1ced07862948d2283bb077429585351ea9064e0c982f883bb3d642978f5283b709dc13c82f883b3259c29891a68387269437b89c083771c0c37a89c6837327e424682f0832709e4138897082b305644df402b832600aa0dbc82502bd062e0c587050dee271a0d9c99f134a0cac4df40f381e61a9c18c81b183e2200a0c9c9b50656268a052c193014906860d08ce4835b209491b83b0834306c479f419b8e0e1bd4509402d8a5e14d468b802d1eb1064e0c9832d23fd064e4c883331335063637b89b68317269c37989aa831304648ef84df063203ca0b1c5df0bc2103400c415f83e209943074107820e3bd202cc05913320cac19a899082330e241c2860e820f3ee476f41038316063414c40d981620a6206ac263148a455a04fc26322ae0df41494035952a0d22009c0350206004c04885bf0892027c2c3901f070e0ee204fc0130892161c2df838723be027c06c8192813f15e40a74035806a050c00940358026050401a8021013e3a3a01ac0130282027c0af809f00423c44009803501aa10b42df809108960c6c261809f00423bcc0c4811906ae3bba06ac42d0b7e0244225831b0342090c0b14035813e008401a8f11002600842df81070ade0b8c1e986ad08c23c4c06a88b6820f00846b88f13020e2d9c5b280f91e7900d6010809f006a004c2168243210e15640cd8f9d1b4e0a847b98417079200bc0568c0e8337004c010809f054235c47808f1316722cf407cc10f01f103ce41292370639027e079809f0026064e048842d207211242df90c10b0e064c0f7805e832711242c3901f07d21a9422d41638bc6416483f40f38026036622485bf012210b481c84dd14dd027e0098091089216fc2168243207241fc1d9905a811305ec0444013813e004c081409f889216fc2c383872182036404f801314e211242df8587070e477c0a7409f8026027c22485bf0b0e0e1c86080d984ca01ac408409f94ee027a052c97b12fa0c9c4bf40878d6e440c1ca814b15da0cfa009c0a5004216fc009808701e6330460b80d9230a3ac206ccd5d00aa10a40128eab1d4206b447d90b10e4209d46234087810e03640afc021014a30a20abc155013903660438013014a036422485bf0b0e18241c39239077103662248087002610a427285c9014a00842df85eb14ee161c80f838707720364059805f10c2055c0f08581064a1b3c75587f310d230dc3d886250b29055e4b0824b107d021e010808719a603ce00985870892407c2df83870772006c40840878026021c01080f3230a3c02079c035085216fc01280f2810f004c04380a5016611242df90c114ee161c80f838702ae0ee413281eb107607ec7704157806a10a42df80f39d56258447d87250f4a064a043cd43004a430453b825514be23ec3908fdf108a35ba009c0a5002630540098021010e3af466180331ac203cc75290c104aa211439787310e46107447d827923b103ce0108ebd004a29dc75a40878026021c64280f300aa043c58d8c9b024a32a2079c0211982225466240df887201540198256810f021c00980211d1d021e00980df112a3a52009c0a50026055c043815f14ee314c01280f282bf057c0ab80870026058c0cd81b90a5e29dc7c4419ba18209540cd4163810e004c0b18157010e004c0128d85036642ca0afc157010e004c0af8055112a06da0dcd1fb0f6e3f7c8618844836f29dc7c1802521663d620b1ca771b35057e0098087112a36d2043c08702ae004c0528163036e10e422481b90a521314860858704aa407c36e881107e2014c0af9070837310e486082550372488c3908fdf03663fc20dcc895187d06de2248be50b0e488c80f87210dba1e141f8889520e22fbc23e84352301058e0528013010e055c06cc02514ee309a043c1570026021c21a85292182095406c8163105a3f7c8dc4163807206dc37840d98072036453b80251c7235bc02a815d824204946ed40d9886a4662043c157002611242e482d50b7e05740b18537218229dc12a91df010e)))) (q (q (q (ReplayFast.packedGroup 6 0x342148831001e01f409d83ac804306ec4e086f3137900362df80490896477c007849d002643c401081ef00b6172410b82cb0ae20794371800d03f212841d4830b060e0c340159079240500ae0679207075a209c0598075005615140ac820123ca1184338820e801b16fc22591df093a0b2c2b8800d048a090405d81eb0812032c1d781d72356077c24780c902d214840d180ea80c30ff45c0404983de004c2b8802121e2016c007808b013e07e43568049075a01b4110812500c103661f88e56802b005407140d58dfa066a006c5710019032e18382f2818f112c10140c584e60db205bc3f113f5028e1f881c0813f16fc12286c7211e40440f2408b80b6003c009857121e2172401081ef042e16fc1208b1f0bbe10140f2849d23be2094250822306aa0ea424083ad05b2404490382db061a191c248819d0116010c15c408b816606b403a802b0db212ec45981f680b7003c0098571047a2bcc41b8213211e4644949835901aa2cbc0268ab5162a13fc36a805b02d21a6c38b405b802608f42b8908f001e2bcc41b835901aa08a427f403f85da00fa007c00f00331a54009400f8026003c00c85710432461c00982cb0b9200840f782170ae2086459785bf0852177c36486c50c9e135452490f102760ff405a805a810701b40308f0080db03747ca84431b4901860fc8cd321aa1bec3908f951b4a207c70140499ee23dcc67b8f75016e026a00cc0130ae2003c10c8019230d00ae7b886251e79006600985710b7e172401081ef042e003c030802b04de177c20490f100320864597804307fa1a3c152811100921b948ea404987fa20940fc821902220e6c41380c700a63c040248cd321aa1c84041806d0115020e7ce8e05103e369a036c4cd1e2501266788d8f1df237dc01d81208057004c2e4802103de085c0078061003208642b890f1005619941fe820b009201b42ee81d480db00ac00985c9004207bc10b800f00c2199436a86a10d3e00642b88219165e010c87883fd04161a3c2d485dd00920ecc21886050ffe0ff40fc80b50222020c1cd91d500a6031c1c58f010296041c66990d500da1c84045cdad1f4a207c705406da1aa1c847ef80a31b4e13346d44049843240da015c013001e006410c85710b7e177c20281f122ae407c0af82550646165c0159219002615c42df85df080a003c8788019016a00840f7801321e2172410b80610432010c16585bf0d1a0444041839b00a606247808f1903f2012466990d50e423c4411380ca809333c46c78ef91fba37da00cc5c9004207bc10b800f002615c410c823d126a081c5978043211e027c15c400f80260b2c2b885c9004207bc10b85bf0032112c8ef800f08520eec2ef80230091003e0078019004207bc00990f101b202cc225806d00ea038437180c503d241e42e482170b7e477c37281df041207e402f859b01ce17740c7848b011612da073c97f0e0a2612070d01f0b32062a036c0190896003c00990f101b202cc01081ef0b7e01b437286e3018a07e407381e9031e1b5494985dd01160382073cf9b1a1a36b47bc8c6317322e5419d40c58dc616fc22591df00260b2c2e4802103de085c052c68d183501b6007801321e20364059802103de01b40c580759f3634346d68f7918c62e645ca8317067501b600c844b22ae16fc0f8800f002643c406c80b30ae2057c191802b0bbe19940ea80e700ea3bba015c44b0812141424d81188033004c87880d9016600840f782cb0ae2172410b85bf003200ac21490870bbe1b243628f1903164554052867d05ce0b94327806d031e0312070c1e703c5029600985710b7e10a42ef85c9004207bc10b8b2f0b4e063c30090b4807f0ba4132825e805700ac01081ef002643c406c800f035a006405985710b7e040c0c588070d36455458982e503f202942ee81e703c6152401f8f110c96166c02f8431024a3c040fe86fb019713347ca403f8316201c34d8b130c9a169c300831b024a00fa015c02103de004c87880d9003202cc0f481028033003c00990f101b202cc01081ef059615c42e482170b7e19ec0e88019041216642d1805f080a104420a85df0cca00ac362864f08d6032c070849b217d038605981cd01c203cc8aa82e700da031606281c881c3192c77f40cb844a1e7a015c0130ae216fc01081ef21e20364059800f03a20064104859900be10142ef81cd0b4609bc0d682eb05ea192a00cc013004207bc87880d90166003c0e882230ae21a3401580e1027600647358d0d1b5a3de46318fa500aa2daa00cc0130596172401081ef042e19ec34686c50c9e11ac26a8571031e032c22f849f0946121c2d492030b1201b400c416384ea262a079c1c3137607ec1c980f281c302cc13786d502061a840c780e10a9200d40e140e1835a040c059804d0212058c0928103016603840bbc4af031a268a070c1cb034e032c070817700320b940364163a406129c603870701e71bd44d5402b8d1e004c01081ef21e20364059800f03a215c42df85df080a10a407981ad0056152401a81b2805716fc34785710bbe10140798059081a058c092802a82c716fc17382e500da032c0b1402b8d1e03cc02c81090396074c0bb81a7095e00aa0bbc0e102ed06b66788ef503e6363a079c1b7035a0b9c07941d1802615c487881ef00422c7c843908f085209bc80f859700a3) (ReplayFast.packedGroup 6 0x84c05140eb89ba4362071c4371b15037e21a80de819308ac4a940498a6a0782007c00f221e038a007c0c901c6012489d800e81930324071800d009203ac00286191ea103ae0648ee481cf096478b40c981c6012400680c881cb10e421a8c9281c7038c07280e7000a3d3c024912105f9039e071861f0091039607186250091038e7728f1f0c4201267918049000a44ec78c4075887243a2024c075009103860028d0a81bf10e408e404980923bbc0658cdf00ce0444413800d1e46049430e8dc51f9a3b7471289e32445037639b809a817b3d5c29880bd1b11036e2988d85017a30f206ac06701b5033e0028ee28197018477740bd82aa45ea05dc5d30e0100a6072806707de00a2005c235001648ca04fc81f0e4228ca030c0611e69027622184cf01ea24a203acf2316fa01d203ec44300f9022e0028f1481074484921407d806604c203ac0051e3100a60148081092e246c20283e280c3188c791404da3de40ea014c60b080a01141f7875d07a1002e00581c4802b00a400a404387e2161c41a85a503ea15642c6402d80ce4932015cbb50027004c78e802d0027010c0a180130056010c02681451dea335402d8d72808700ac2998013001e00342a480751dea0e5402183ad00c21adc507877f14221b7c79040619f5e186c7a94043809a00ac0098075001e15240308f1b048600342168c6b076a3bd41ca8533098a1f143eb80430dbe110449f8a110f0617bc4ff8289138101ee0aa885d21e6027203ac14100c301340158013001a01842998f1b1ae63354262844302aa28fc8d940618a661b7c3778faf1a26131401d8a0c809b004c781402b801e38f4009c6250056004c007800d0c323bb40a1800d0a5e18647228c97000a0554685917b0e162f62015c00f0026003430c802b00c23d746768d8b1ca605540a0804d1dbd018630c852f00c20ed430c852f00ea01f403d912f1a36325c67a8155009b0134881407d886a14bc22787b90f6e24247ef885d1b721f146ca407b886a14bc6268bd918e62fcc1ca842d04861314046815502ca061203ac00500f601d4897870b1a1501ee21a844f0f6e3f7c42e8141192d01d60a08bd880c30ed421a8cb71cf635442168243098a02342278db10f7100ae21a8da119fe3e1c7318f4702aa44bc62c887f0e661d5c88181411ed1004e30c802b004a004a02dcacf02ad01460068f0a809b1f643e2402b801a3bb2007c04d0c36003c0158ee4809b00ac021c00d1e4100ae09b802a805b003430c8f2e8057003c006802b0c3218947b0402b801e00ac30c800d005a003466e8625024a109c6fa402d8c4a362a015c00d001e18643128f46801f04dc09d903d001d00662228fdf0fc63442007c00f19aa009400c4021a3f21cd458840199e06003e00986190af2003c0068b590032009464b8bd91506346c07c8d20803300946644013801a1864785400f826e04ec0078013020a04e400c86650daa1914021800d0ae2086493c83fd0e8a01944a3401984320182007c13b001e004c00c82450d2a003404f80b3001a1dfc0158021033a062a015c5dd04460034059877f0d5a199436a812500b600ac187818f07520ecc1bd844d07e218941338edf00fa02f44c685f5019d00ae00680b30efe18940ee817703850066007800d0026027c006877f009a00ac2b8804d024a003434a908f0efe1ab4332830f02720b141d482d90daa0b9c1bd86450032168c2cc805b0166001402883e10936260401689b08033099c0598193126a077400c84910b1e020c2d48005095e14047aa401987e200644d8404d809a02cc00682670d2a15c4847877f0d5a062c33281390daa191409280750b46166402d80b30316001402883e10936070c016898080eb062c0ed8935156a07740e184af0032251a028c0b300a1016624283e0801f04ec34a823d0ae2003408d807500b20494791800f1a3a32646918bdb021e329a007c025001d01d610983a120a606bc135819905290166009823d042615c4847800d02362c64829812503da1ab4109829304aa016c9499053035e1b54322893500b1016e66a805b1e363a74506852b1e39016e019803b18a10166002805907e208c202cc77f0d5a16a42c7801900b2016c29a852f1a2d016e50486f71431016602c905d00b600cc01d8c5280b7025c3908fdf1aea20b40538bff02b631ba02cc059006600ec0ca40598a6a312c50684cb0c32387a015c19d03320082009c02b00922bcc0158eef04823bfc2b880bb0852177c2e085c308362c7c0068267048e004c03a80b300b6022c0e6805902520c82015c00d0ae202ec21485df0d4617042e1841b163e2bcc1238013048200ac03a80c902263b8a015c02b00b701ec235805a805702cc06a802a81771a5458f800d15e6091c111824101762c7c0068af3048e088c2b88013048201d404f80cb0c4a186c77a8d131f5e3dfc2668fb4819702cc76f81a101961864067cced1eba13347b040cb84ce0cdc7a086b7131d02ee05d804980923c6205dc0bb0193189430d8f2081773b7c0d080051e963cf467184cd1e99027e7778f230c3a34a47e68dc51f92037c63f408b84ee09340b1407d84ce0cdc526895c80eb0fd4021821911322e0202dc19d09f101260028f228057151c0e14019893612bc1f14013880a104a007cda31f163e240d58e00801b00642df80130ae2)) (q (ReplayFast.packedGroup 6 0x11c028804900323332024c0491c9a017c0068f5b1b0a2e94153405f800a3d2c01b8d8500aa05640358102809301247b28005011e2eb444a8d808093003477780e3231e186472940478032012402384990032012e777804b00a1011e00c8eef00920774028804700b310e421a8d8680970f040094049803201245328579000a0d3c671404980323bbc00280491e96186444a8f5c809300647778535009202cc2a281391dde101c76f40498a6a014400c800d01c6011e1c0844e808710dc21a8f60807b0014098402180fe390200cc019028601440128c87007a008402a8cd9163632aa010c03d00a200841e081648043001401e80190042334c02885790086073a010c6151a3e349c29780210252329201ec051004a016400c8579007a32540238005191e003403a403d800a016400c80510af200f4025800d0086017a01ec03d000a016400c80510af2334c2f5804900eb10a422384d107e203fc0498172809329fc024403d800a334c00c854309a215e401e405980a208e40028059191e185444a8c9680b30144002823919a615e4028801904721854002804300972a14685804980ea1504140909109120fc41c4814b13f2483c34789e0808f00146478a55016d00f622388f1016d00be793800d1e51006600c802f007a00346bc403d805e011c00c80510af200146b8803d009203cc6aa4049806e15843808d76807b001444a8d70805f011c00c804900a215e401e8137000a00340958043005e1614704403d80a2011c00c803d0091010e2c3844907e2010c7f480590d1a49c40a7403d826e01540028579007a084c02580a3005e2c6c789404b800a04ac44a802f0b0a377201ec13700aa00140258091005e00f458d8ebe812315e40488e270b0a04446e44091806e158401e87010c3e3a0a025c005025622540178585007a373a023c019009201446ba8055000a15e40238137009604f40488b1b01e63e72048c055027a15e4079802e8097003402a8127007a0d9a023c005001a3e7c0958137008e012c11d808f028200141098091112a3812048c439006e449439787a301223ef41e44091887200dc892814d22fa1cbc90781810f2a1e8c07683c7079211842e885d301a20aac1a18ef6811f2254017404b826e38fc749803d887215848008bbb0f421e947ef87bb15e10066025804900a200646bd803d026e04ac121842d006e10dc1da8d3f22e21ee43d183c90ab2178c2d8840f1a5900f630a8d788033012c0248137007a00640478e81021e04ac6e3408f80aa161458d812b1c3d0066028861500aa10e40468037076a023c2168243003214dc286834b163605444e687b90f6e1eec07887a31fbe10746d883c7079242648ec84c708ca028412d870916a2081200cc3c1002601541da80191d05023e30a80550172185473f88b70f6e3f7c0ab403d8092012c09b803d028204ac047858508ad023e72c8dc709960d5c743403d8af20144024804b026e02b401e8213047600dc1da808f078e0f24230855913ee24d485e82c3012210b45978633219902461bc9091005d00f62bc80510092012c09b80ad006e0ed404783c9007a1564048842d028204ac6e48243211e178c2f091910b62057a048c4931c5d023e02a8439011a1e843d28fdf0f7642641a585ef025606943c1403d815a00f41218379170d00f601b83c90ab20f1c23080ad000a02441da80e5085a0504095908f0bc617848c8808f0b62170401e815f1b8e377429b848907e2029488b89cc82bf10e42c2840f005e057c244825d055e1492072c4fb006e01540468005076a2e1c29b85850a1a0d2c4e6815102a61edc3dd80f102563f7c0c88a7b1c12426424483f104b60b4c4f940ad81ca058c30a8005015a084c11d84fb006e0f242ac89350351058e30a8e31145604ac6eb40e58c2a4004056c7a50c3e1eec1a58e86809735d402880e5009202b4025413d9c5a2c6c767404b80aa012c71f41279cf22c6c7df40ad827a02b402a8037076a3c9c2168243181e049c1e485590bc616c47928ae11bc1039602480e5181a2e2473d8fc90a7610ac8bd40e5827a001478880ad1e4e44dc575404980a200940b180510092058c002889519a5012666b80050af2334c2c3844901ca0ed408883f100b23fa40a78387009216c4497844f0d1a1ee4021816e82d3004c69441658026337a0b1c051004a3374028802511a9006626288b700321eda0afc0550e361cbc8ec8dab2131036605b80d882b71a3c16741599bde39340a6923482af390c42e8f2c8263046c78a40ff8a8223c407f40758a82487a02fc0051a11014602880cf00be0144770405f80a2017a035c14b00e9017e09884490af21e641f6858700d63fa422c805e826346b408cc2fd0195038e21c80e281f72dd4004405180a2046430a8619176a3cd200dc3ed088e282c24485451fd201ac00d816b01f606e2091c005001a3c5208cc0510232086c08e91ad1e65006e2238545141612243b38011003621b4544411d800a3c5a08cc11d000a003408c8f14823b046408dc0050a79013611b804c823315e4089c44907d63fa42c38459070e053a088c8950221040e223810280131314004411188920414083c3f11fd104162c384491022053c00e8263044a0e1c175841b13d5040e848848909ba00742929131024503e60098f9080a32efc028835a81e7) (ReplayFast.packedGroup 6 0x15c4c99153004e06f48f8816b0e6202fc0ac86970f0e158c4b98cf2805b04ac0a1802d1b8e03c4265889503fe058c2bc846f0896045c0d781bd0f420d8a016c895015600dc0a1857908de112c27d843f022e03bc0a0817902fa454c8a191f10ab2158439981f50eae2cbc88181bd005905f622584fb028603bc0a08179022e15e4237814b029a2be40de80e105ae149c0be81c8837b08ec16582130c9e4a4c58740ef887e00dc06d814d1326454c60c872f0e62157c07787a3037907360e68006839f04b431d8b0e837b0f1c3e681bc80f7028400381cf028202940bc807b0145073e0068007039a053c02480b6839b0a0c05d41cb8a9200d44b441c988963fbc59d8718838b009405b41c38896134418141c181f2188408c41bba07a02820dcc1790c760eb40db88fe8043055488f4017802e00820dbc6b50d7604720d9c24f130d06be21f83b7011a1e0c2d89230835b003c02541ab801e044204cc4c502f240ec3eb87df0e921cac04c8a9f00061fb407041a9a286031208bc5c7022d069e01990ea81d3175c0748aae802f053400b41a5a1d6039a0d1c15721d6038a0cdc14b062a03aa0b5c40f0e5e45ca082c00f021d01863e5806081af066c0b54089912a0412011c0d7011100560118014818f097c06341a1801e0a9203bc2df00ed030630b80c0833b44d4588419b82be1a1c0874199829e1a1c0534197815e00aa0cac2370131005e0aa80de800b001400b4193800a3a720c8c0050459063600286be831700145d34189800a2b320c3c005175106060028b9c82f3001477a4177800a2e7a0b7c005174505ae0028bd082d300145d74165800a2e820b1c00515e9057e0028c6882b300147644157800a3e5a0a7c0051e3d051e0028fb2827f00147dd413d800a39c2099c0051ead04c60028f3e825300147a94127800a2db2091c0051f5904760028fb0823700147d54119800a3eda088c00518cd043e0028c50820f00147be4103800a3dc207fc0051ef503ee0028e5a81f300147aa40f3800a392a078c0051cd903b60028b4481cf00146fd40e5800a377a071c0051c2103860028dd081bf001470740db800a383206cc0051c29033e0028bfc818b001470140bd800a37b205dc005185502e60028b3e816f001477240ad800a3c6a055c0051e1d029e0028f02814b001478e40a3800a3c8a050c0051c7902760028d7281230014790408f800a2d0a045c0051f31020e0028f948103001475d407f800a3e4a03ac0051e9101ae0028f9a80cf00146324059800a31b2025c0051875010e0028eb2807b0014763402f800a3a8a016c0051d9900ae0028e2a803300147484013800a3b12003ccd5000b001c27d803d005600146be4007800a01ac6bb40058096010c0bc8007012a02d40338005007a003400c80750c4a034c7d440078096010c0bc806b000e139429b807f002605542a4814102560eb427684e0802700f40068067002600b400c401380fe010c003853700d6012c0338005087200f40068f511f46055407380a70e661d5c49481411edd001e01e80670b9200bc021806700d601d4003803d0026003403f814700b23bfc7e68155013a04cc712407f807a019c0358007002600346944075800e00f4035801300963bba035c067000a00f4006801922763c5a025c04b004a019c002803d001a001c00c8f77227603e2025c019007a44bc033800d000e05a400c803d225e019c006804a80cf186430e8eef00d60094033406b8c321874777803d0c3200648978cde80cf18640038f0c80b300f400692448087010c01e800d054500f601e80590032020c00c8059000a01ac7a7806710220462035c0190e1600f202fc5452379016692c80190e16046a028c00f1c69012e89d80e0800f0064028804b0246001a028d121000d012e00c80072242046a003c019113a006488780068087006481e800e800f010c003811c8087185404580078032443c02180071e66010c0038b5a808700640338029920e003a003c5c924b200640148615000e2a8c76940078052010c30a8fc11cf636e40aa8531176e00640288d1b16b2037c03383ef00de468411a87210e4e3f7c3ab921b21de479c10e800711b203b402581870ab203140e240298032010c30a8aa30052391400c83ef00ce087446c80ed0a6e4a3c04d87270eae060c79781551af500a600c8051005232da028c3ef01563f5c040856a805314dc00c83ef00ce00a410e80ab11b2348464b80ed02aa060c3aa8753121203ea025c06707de2a72024c26d0b92011e31080ca808744ec00cc019249e010a00cc00d008e006414e8042808f187402140198032011c312800d1e6d011e30e80188087006409f8019001a176200cc0190086012c02392590091012e021801900963bbc30f8005112a3d3a025c0191dde010c17e40499ca202f47af40438032012c02180190092003400285791dde18645b780d91ea101260068019008e01246768e531dde14ec0718b93089d011e09d804380323b9c0238043003204ac6b58dd90b0a38d2023c0191dce011c02180191ad63ba40878196808f00640238f65112a033a023c0490032003400280471ea1012600c8ff2808f15e42238107069d010e00c8ccd0032011c02480510086393406d8f588087076401b8043001a01648c786fb1ca202ec72740438086463c71a40498032))) (q (q (ReplayFast.packedGroup 6 0x4e400040179892003a009c13b000100460928000800705340134001801a053c02480b70142002c04a80010022000c0bc801309ca0522009c005001a005c002823701361c8400980ab0c6e02b2009cfdf1326070c06d4003801a053c000800b0022004c0028579005a00ac01a8013006e000c0028579022601aa01bc0cf119641d439383ff0fba24ec06c4035829a044c062402d8002002c0088013227600b4062806b0007132c29c86b3127628343eb80030e923092016c00b00020044009802b819a039200bc0e30246227431b815f034e055a009c02b000a15e40098017028a044c03f402b800a15e4225814b029a062406d84230a8213442388b610a421b3406c8483031e220a00bc43f20ea02ea009c01300090046006814f000204b40bc800b002e139404a823701361ca439387970eae00b40b480110af200aa008c00d029e01740058095000200440968179002e139411b86bb01360374394872502961e5c20e80eb062a1f2419f805902f600cc0394011800204b40bc800b002e139404a800d227600440ab823701361ca439387970eae01ac016c7c90336440a008c00507f201140378001025a05e4005801709ca0254006802d031605bc31d813f072a1adc008814b02a211e4061810b01d61ed40688315055602a41a2833d13ca274c3c983011fbe03dc7f28bbd0e7900b62728095046e1aec04d80dd0e521c9c0a587970fba03ac18a833f02fe03a2015c08900d5005e0058001001a15e40158179006a04bc091818100ce08dc47d87290e421e5c7ef802d0296450c00b402d82f200340918237012a00b201ac00b000a00040158179012a003489d889d00fe048c11b809b01ba1ca40a58797005b03ac08e83150f9100ae09a80ac802f022403f4013913a02b2005c0052296001a000c0a1000a013c03d80950002002c05881110066004c0b8801701be43ac04185ff0395004e000800b022205dc006814702ca01ec00280c3025e046c46587290f2e004c0a5812d02f21aec11b8bdf0ad215cc2ac84df0bae0c540bf833e802701ec000800b022204bc08d88cb0e4e1f743908fdf001a051c43f83ff12760462005c001001a051c03d800508f2025444e87b502361564009801701be033404180d3023e02d40fa8211001600f2009c4790f6a156444e812d02f200d42eb400180f6000403e80ba800301ec01b8001000a227400680e30246033401681568003001444e806f02aa0f04009852d147600b401f87210ea61f5c04b8183030a20bc00082ff0d7200aa01fcfdf103e06a2009c15501b6133c40f80270e4201fc8e191a1023e04a41088012806f001423c87b507f2042c03d804f001a030c09680d102f202a4811805321de1cbc391809b046e053a016c005008a0fe451d8461079a101436180d48057067c1b54027a2861cbc3a587e521d5004628c9142800b001444a802d002200140138095001a03fc015805500660572015c02b020900b60028895004e00ec008800d005a015401b8147024204940714037801a02fc01b8027005a00440928055007604840724037808e03e2016c00d002200140138095005606b40d5800f02be32d4390881f024a033a015d06301ad00460028895004e004401580fb00fa03fa015c02d021e0046013802d000a0044006815f00aa00ac44a81468057003409e803b08860a5a008c00507e2001444a802b002200b40138095016205c400b81ca8057009c0168011000a05cc0b880950162005c4b24011800a0fc40068027012a0014097842f08923fa4134802b09ba12240499069140617f400880690a4a05b42bc846f0186043417880fd02cd00ae0138005005a00340968179006e00ac02380f2805700ec0ca87211fbe00340e0885d005500de2248fe90af20222016d121000900ae025842102bd001600680a7004e01b4002800f0056151409d813923661c8401681c702ad00b631d8179012a02cc51681b7036500ae0368037004e01b4002813b019600ac0bc802d028e048c09980c9099900b60bc8a2d0c422e4426680f8805704e4002c0a7005601b40138095016a016c217802d007e094c51783ad000a25fa01fc02d007604b401f81a3027900fe01f80bd1a5e10848a68018807f025405a80410216114c521820d043e0074031812d017a08bc697835304aa15e412f80c7208e034423d8076805b0254016817908de02d41d680050c7605245878115007e0432016c03b08de015c0c38ae3027a00b40d14057812a068402b8cb50e423f7c697812d0176028489380e480af11bc59880f3024e04a403a802d00ad016e0368027029e051404a80b5075a001404a8a2d124900ae0368027005600de0838047026100ae01b803b00b603bc02e802b028e0a5c09e40ef82ae011c03a402b8ffa00bc0158081067200f202dc095016a06d40d0805b064a0af40a280350a92265c1ae89bd136212ac25a859d0b46480a02dc0cb02f203bc0a3805b027903be0238a2d23ba03cc5b580f8817f0094013406d804e00940534037887e01b2013c027026e001a013c0a7001a009c01b8006817b03cc094805700e900de01b814e80af02f4777899322522b9201bc143028205e40028191037100b60e7810c804f01ec00381cd025600b409e80e30286048c265814d02de061c01b80550af211bc22583b50bd622540ab8117087e) (ReplayFast.packedGroup 5 0xe05680010176053c00185790d0e000401680130066023409280a70036025c39080e5099610f40554003802616cc0198055088a000401680950142023c05c88cb124241d439487210e4a03940a5815102a61e5c7ef841d06a220b4096831504b605e400680090d760cfc1a0838f00461fc40388761037e0bda000c00101220014007800b0006111400c80ad014e00e48d980290e521c8439380a50f2e3f7c3a487570ede039406184dd025a05e40c68016800b06ec002400b801602841fc9107029e16cc00780ad08f21ed42ac8009124205e409680e48007001481e800f000602b2004c2370b9e0082001c0a100060014108809502160394061812d02f2004439487210e4e1e5c0048757014a137400a8017810e028a00ac223001a04044134011812a46cc04d80a7221e0032001c0050422003c13689a101da02b4085811f099602ac00180a1015e005c09c894b033205e400f806300ca0e9c11e821505e2028c02f802b0149003e09780050276003c008803b0422047c00a80a0802305140bc80050422047c09d812f113a040c07380fb13261cbc39180310069003e002870b000a04ec44e831f000a009444e812f001e004401c81a50205004600281970086020455b80e0801f042c4288005805e003c00e83c1000a025405a80d31486014c0088081011601d47ed92228023007405b83c1000a0044048402f812a068200ec0a7000200741fc802f01f2441c030402f801e025405a804507f2042c23c906f08de021452e8c210f6a0344204840b0b3e02a41a68365098212f434085150d56415a00ec001001e00bc00e80fb20de1094030401d805e025400780b5014e41bc550842500a60074065402f812a003c05a844300a204c40aa8377154200bc0298078806b28cc8d98106805b029401680bb0066196407240318d2a46cc053402d814a02ec03e8125014100ae3e2852b033900a604b80090e41009e4008bfa80131e147ef8445001100862d982371fed007601090f321dd005605590eb01c9002629684c502aa0024287915e80270004048401180622082006c179029e08dc0034001801a00040a7400b82720072000c001000a002c23c854502120ca40278d6307ee056c36084b9091611e402781091ac61514194846f08961af45ef840920ae058437181b08017004c00580110002001401380290056046c0c98179009a149c0848479009e2f7c00a815b16f100ae0148027001605e40088013013e05e411b80db204e0262014cbe9000900760848479009e003c05783f912221ed452e80a901a1005600e8029022200cc084847907ee1e6408c80150d6612e42938a0c804f)) (q (ReplayFast.packedGroup 2 0x28407284cb029a03d488180a2800704dc000c007000202ec0018005004a2ed40534005816e004c0ba90668007002400280030266009446381068013000405d80130012000401680030b6600cc0538475084622fc5b08559028a1ab404b8179004e1ca2004c1c5000b053c30b80128007000c00980c1029d) (ReplayFast.packedGroup 0 0x9d0002000c0a180ac800700040a08001025605e400984450006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28723 : (runProg 6 (evenMask 217) (s28723,get4 s28723 0) p28723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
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
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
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
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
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
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1011 u52 52),(R Z5598 u36 36),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1885 37),Z6776,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2849,(R Z7361 u128 128),Z2849,Z2849⟩⟩,⟨⟨Z190,Z4212,Z190,Z190⟩,⟨Z1229,Z6093,Z1229,Z1229⟩,⟨(R Z2195 u44 44),(R Z6885 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7481,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4522,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),Z6344,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R Z7000 u128 128),Z2388,Z2388⟩,⟨Z3280,(R (R Z7588 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z796,(R (R Z4803 u8 8) u36 36),Z796,Z796⟩,⟨(R u91 Z1591 91),Z6562,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u52 52),(R Z7109 u71 71),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3574,(R (R Z7747 u104 104) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,(R Z5788 u36 36),Z1036,Z1036⟩,⟨(R u101 Z1904 101),Z6804,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2874 56),Z7395,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4310,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6136 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),Z6923,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3138 121),Z7503,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u78 Z647 78),(R Z4578 u36 36),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R Z1498 u85 85),Z6391,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2430,Z7029,Z2430,Z2430⟩,⟨Z3372,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z821,(R Z4847 u8 8),Z821,Z821⟩,⟨Z1640,(R Z6612 u104 104),Z1640,Z1640⟩,⟨(R u116 Z2689 116),(R Z7135 u71 71),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3632,(R Z7786 u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3992 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1136,Z5994,Z1136,Z1136⟩,⟨(R u37 Z1972 37),Z6826,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4364,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1352 74),Z6245,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2275 108),Z6950,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,Z7536,Z3182,Z3182⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),Z4670,(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨(R Z1525 u14 14),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u108 Z2462 108),(R Z7070 u71 71),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨Z901,(R Z4888 u8 8),Z901,Z901⟩,⟨Z1712,(R Z6711 u128 128),Z1712,Z1712⟩,⟨(R u101 Z2732 101),(R Z7170 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3707,Z7835,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z6053,Z1181,Z1181⟩,⟨Z2117,Z6853,Z2117,Z2117⟩,⟨(R u57 Z2955 57),Z7450,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4458,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R (R Z6297 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6972,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R (R Z7568 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z747,(R Z4772 u8 8),Z747,Z747⟩,⟨(R u78 Z1543 78),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2560,(R Z7089 u71 71),Z2560,Z2560⟩,⟨Z3508,Z7680,Z3508,Z3508⟩⟩,⟨⟨Z936,Z5320,Z936,Z936⟩,⟨Z1812,(R Z6734 u71 71),Z1812,Z1812⟩,⟨(R Z2801 u120 120),(R (R Z7326 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1019 116),(R Z5710 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1891 101),(R (R Z6780 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2853 u120 120),Z7367,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z194,Z4256,Z194,Z194⟩,⟨Z1235,(R Z6098 u128 128),Z1235,Z1235⟩,⟨(R u108 Z2201 108),(R Z6889 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7489 u21 21) u85 85),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4542,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1422 91),Z6353,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7006,Z2401,Z2401⟩,⟨Z3317,(R (R Z7594 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4812 u8 8),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1598 91),Z6577,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),(R Z7115 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3579,(R Z7758 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5956,Z1108,Z1108⟩,⟨(R u101 Z1939 101),(R (R Z6809 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2915 57),Z7399,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z390,Z4324,Z390,Z390⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6157 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),Z6932,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3149 121),Z7509,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4586 u36 36),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1502,(R Z6398 u128 128),Z1502,Z1502⟩,⟨Z2437,(R Z7036 u128 128),Z2437,Z2437⟩,⟨Z3378,(R (R Z7621 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z830,(R Z4857 u8 8),Z830,Z830⟩,⟨(R Z1654 u128 128),(R Z6620 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7140 u71 71),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,⟨Z3641,(R Z7796 u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6009,Z1141,Z1141⟩,⟨(R u101 Z1996 101),Z6834,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1365 27),Z6258,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2284 37),Z6957,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3201,(R Z7543 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z721 78),Z4688,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1530,(R (R Z6426 u21 21) u85 85),Z1530,Z1530⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7074 u71 71) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3441,(R Z7652 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z910,Z4945,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z6717,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R (R Z7307 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3715,(R Z7842 u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4042 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6062,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6860 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2977 121),Z7458,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4468,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),Z6303,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6977,Z2341,Z2341⟩,⟨(R Z3259 u128 128),(R (R Z7573 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z757,(R Z4777 u8 8),Z757,Z757⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨(R u116 Z2570 116),(R (R Z7094 u71 71) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3514,Z7695,Z3514,Z3514⟩⟩,⟨⟨(R u27 Z954 27),(R Z5381 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,(R Z6739 u71 71),Z1817,Z1817⟩,⟨(R Z2805 u120 120),Z7333,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5737,Z1027,Z1027⟩,⟨(R u101 Z1895 101),Z6790,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2857 u120 120),(R Z7374 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4276 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1244,(R Z6113 u71 71),Z1244,Z1244⟩,⟨Z2222,(R Z6895 u71 71),Z2222,Z2222⟩,⟨Z3105,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u108 Z609 108),Z4550,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1429 91),(R Z6369 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,(R Z7013 u104 104),Z2409,Z2409⟩,⟨Z3333,(R (R Z7599 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z811,(R Z4826 u8 8),Z811,Z811⟩,⟨Z1620,Z6590,Z1620,Z1620⟩,⟨(R u116 Z2675 116),(R Z7122 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3594,(R Z7768 u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u8 8),Z35,Z35⟩,⟨Z1112,Z5974,Z1112,Z1112⟩,⟨Z1958,(R (R Z6815 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u57 Z2924 57),Z7409,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4341,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R Z1330 u10 10),(R Z6162 u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2267 108),Z6940,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3168,Z7522,Z3168,Z3168⟩⟩,⟨⟨(R u78 Z705 78),Z4642,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1509,(R (R Z6402 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2444,(R Z7057 u71 71),Z2444,Z2444⟩,⟨Z3385,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4861 u8 8) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1658 u128 128),Z6654,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2700,(R (R Z7147 u71 71) u104 104),Z2700,Z2700⟩,⟨Z3661,(R (R Z7807 u104 104) u128 128),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u8 8) u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u85 85),(R Z6027 u128 128),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2067 57),(R Z6840 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7431,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z509 74),Z4426,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1376 27),Z6274,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2304 101),(R (R Z6961 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3205 u128 128),Z7554,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z729,Z4724,Z729,Z729⟩,⟨Z1535,(R (R Z6431 u21 21) u85 85),Z1535,Z1535⟩,⟨(R u57 Z2499 57),(R Z7080 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3463,Z7658,Z3463,Z3463⟩⟩,⟨⟨Z924,Z5005,Z924,Z924⟩,⟨Z1762,(R Z6723 u104 104),Z1762,Z1762⟩,⟨(R u56 Z2764 56),(R Z7312 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4064,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1205 56),(R Z6070 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2154 108),Z6871,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2998,(R Z7465 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z582,Z4502,Z582,Z582⟩,⟨(R u91 Z1393 91),(R Z6317 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6983,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3268,(R (R Z7578 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R Z772 u71 71),(R Z4785 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1564 27),Z6510,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2580 116),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3540,(R Z7733 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z980 91),Z5462,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6745 u71 71),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u56 Z2811 56),Z7338,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1031 116),(R Z5773 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1899 101),(R Z6798 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2867 56),Z7386,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4302,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1253 u120 120),(R (R (R Z6119 u21 21) u71 71) u85 85),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2254 108),(R (R Z6900 u71 71) u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3124 57),(R (R Z7499 u21 21) u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z639 u14 14),(R Z4564 u36 36),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1489,Z6379,Z1489,Z1489⟩,⟨Z2418,Z7024,Z2418,Z2418⟩,⟨Z3351,(R (R (R Z7604 u21 21) u85 85) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z817 78),(R Z4836 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1627,(R Z6599 u128 128),Z1627,Z1627⟩,⟨(R u116 Z2682 116),(R (R Z7129 u71 71) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3613,(R Z7774 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,Z5982,Z1132,Z1132⟩,⟨(R u37 Z1962 37),Z6820,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2930 121),(R (R Z7413 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4348,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u74 Z1347 74),Z6240,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2271 108),(R Z6945 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,(R Z7530 u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),Z4664,(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨Z1518,(R (R Z6413 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2451,(R Z7066 u71 71),Z2451,Z2451⟩,⟨Z3403,Z7633,Z3403,Z3403⟩⟩,⟨⟨Z887,(R Z4876 u8 8),Z887,Z887⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6670 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2712 37),(R Z7161 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3690,(R Z7815 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4022 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z6041,Z1158,Z1158⟩,⟨(R u121 Z2093 121),Z6846,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7442,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4442,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),(R Z6291 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R (R Z6966 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3209,(R Z7560 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z738,Z4732,Z738,Z738⟩,⟨Z1539,(R (R Z6441 u21 21) u85 85),Z1539,Z1539⟩,⟨Z2541,(R Z7084 u71 71),Z2541,Z2541⟩,⟨Z3475,Z7673,Z3475,Z3475⟩⟩,⟨⟨Z932,Z5211,Z932,Z932⟩,⟨(R Z1787 u36 36),Z6729,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2788,(R (R Z7320 u21 21) u85 85),Z2788,Z2788⟩,Z3743⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,⟨(R u56 Z1214 56),Z6089,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6877 u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7476,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4512,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1397 27),Z6337,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2376,Z6995,Z2376,Z2376⟩,⟨(R u56 Z3275 56),(R (R Z7583 u21 21) u85 85),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z777,(R Z4799 u8 8),Z777,Z777⟩,⟨(R u91 Z1584 91),Z6534,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,(R (R (R Z7104 u21 21) u71 71) u85 85),Z2586,Z2586⟩,⟨Z3568,(R Z7740 u128 128),Z3568,Z3568⟩⟩,⟨⟨Z995,Z5491,Z995,Z995⟩,⟨(R u108 Z1859 108),(R (R Z6766 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2821,Z7353,Z2821,Z2821⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1013 u52 52),Z5601,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6777,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2850,(R Z7362 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z191,(R Z4214 u36 36),Z191,Z191⟩,⟨Z1230,Z6095,Z1230,Z1230⟩,⟨(R u108 Z2197 108),(R Z6886 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,(R Z7482 u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u108 Z600 108),Z4526,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),(R (R Z6349 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R Z7001 u104 104),Z2389,Z2389⟩,⟨(R u56 Z3281 56),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4806 u8 8),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1592 91),(R Z6569 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),(R (R Z7110 u71 71) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3575,Z7754,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5953,Z1095,Z1095⟩,⟨(R u101 Z1936 101),(R Z6805 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2875 56),(R Z7396 u128 128),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4316,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6139 u71 71) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),Z6927,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3142 121),(R Z7504 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z670,(R Z4580 u36 36),Z670,Z670⟩,⟨(R Z1499 u85 85),Z6393,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R Z7030 u128 128),Z2432,Z2432⟩,⟨Z3373,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z822,(R (R Z4849 u8 8) u36 36),Z822,Z822⟩,⟨Z1643,(R Z6617 u104 104),Z1643,Z1643⟩,⟨(R u116 Z2693 116),(R (R Z7136 u71 71) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3633,Z7789,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3996 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z5997 u104 104),Z1137,Z1137⟩,⟨(R u37 Z1973 37),Z6827,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4384 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1353 74),Z6247,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2276,Z6953,Z2276,Z2276⟩,⟨Z3184,(R Z7538 u128 128),Z3184,Z3184⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),Z4672,(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨(R Z1526 u14 14),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2465,(R Z7071 u71 71),Z2465,Z2465⟩,⟨Z3436,Z7647,Z3436,Z3436⟩⟩,⟨⟨Z904,(R Z4893 u8 8),Z904,Z904⟩,⟨Z1732,(R Z6712 u128 128),Z1732,Z1732⟩,⟨(R u101 Z2734 101),(R (R Z7171 u71 71) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3708,(R Z7836 u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,Z6055,Z1183,Z1183⟩,⟨Z2122,(R Z6855 u128 128),Z2122,Z2122⟩,⟨(R u57 Z2956 57),Z7451,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4460,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R (R Z6298 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6973,Z2325,Z2325⟩,⟨Z3251,(R (R Z7569 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z751,(R Z4773 u8 8),Z751,Z751⟩,⟨Z1544,Z6456,Z1544,Z1544⟩,⟨Z2561,(R Z7090 u71 71),Z2561,Z2561⟩,⟨Z3509,Z7685,Z3509,Z3509⟩⟩,⟨⟨(R u27 Z938 27),Z5366,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1813,(R (R (R Z6735 u21 21) u71 71) u85 85),Z1813,Z1813⟩,⟨(R Z2802 u120 120),(R (R Z7329 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1022 116),Z5732,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1892 101),Z6782,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2854 u120 120),(R Z7369 u128 128),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4264,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1238,(R Z6099 u128 128),Z1238,Z1238⟩,⟨(R u108 Z2203 108),(R Z6890 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7490 u21 21) u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4544,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1425 91),Z6359,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z7007,Z2403,Z2403⟩,⟨Z3319,(R (R Z7595 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z805 78),(R Z4815 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1603,Z6578,Z1603,Z1603⟩,⟨(R u116 Z2630 116),(R Z7116 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3589,(R Z7762 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,(R Z5958 u71 71),Z1109,Z1109⟩,⟨(R u101 Z1940 101),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2918 57),(R Z7403 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨Z1307,(R Z6158 u71 71),Z1307,Z1307⟩,⟨(R u108 Z2263 108),(R (R Z6933 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,Z7512,Z3155,Z3155⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R Z4588 u36 36),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨Z1504,(R Z6399 u128 128),Z1504,Z1504⟩,⟨Z2438,(R Z7054 u71 71),Z2438,Z2438⟩,⟨Z3380,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z833 1),(R Z4858 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1655 u128 128),(R (R Z6625 u104 104) u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2697 116),(R Z7143 u71 71),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3642,(R Z7803 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u85 85),Z6010,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1998 101),Z6836,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2943 121),(R Z7426 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z4414,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u27 Z1368 27),(R Z6261 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),(R Z6958 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3202,(R Z7544 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨Z1531,(R (R Z6428 u21 21) u85 85),Z1531,Z1531⟩,⟨(R u57 Z2490 57),(R Z7076 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3443,Z7654,Z3443,Z3443⟩⟩,⟨⟨Z914,Z4959,Z914,Z914⟩,⟨Z1759,(R (R Z6718 u21 21) u85 85),Z1759,Z1759⟩,⟨(R u56 Z2754 56),Z7308,(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3716,(R Z7847 u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z6063,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2144 108),(R Z6861 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2978 121),(R Z7460 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z560,Z4472,Z560,Z560⟩,⟨(R u91 Z1390 91),Z6305,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),Z6979,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3260 u128 128),(R (R Z7575 u21 21) u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z760,(R Z4782 u8 8),Z760,Z760⟩,⟨(R u27 Z1554 27),(R Z6462 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2571 116),(R (R (R Z7095 u21 21) u71 71) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3536,Z7699,Z3536,Z3536⟩⟩,⟨⟨(R u91 Z967 91),Z5424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),(R (R Z6740 u71 71) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2806,Z7334,Z2806,Z2806⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1028 116),Z5752,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1896 101),(R Z6792 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2861 56),(R Z7375 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4286,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1249 u120 120),(R Z6115 u71 71),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2250 108),(R Z6896 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3110 57),(R (R Z7495 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4552,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1446,(R Z6370 u104 104),Z1446,Z1446⟩,⟨Z2411,(R Z7014 u104 104),Z2411,Z2411⟩,⟨Z3337,(R (R Z7600 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z812,(R Z4827 u8 8),Z812,Z812⟩,⟨Z1621,Z6595,Z1621,Z1621⟩,⟨(R u116 Z2676 116),(R Z7125 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3598,(R Z7770 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R (R Z5977 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u37 Z1959 37),(R (R Z6816 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2925 57),(R Z7410 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4342,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R Z1331 u10 10),(R (R Z6166 u71 71) u128 128),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2268 108),Z6941,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3172,(R Z7523 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u78 Z706 78),Z4648,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1511,(R (R Z6405 u21 21) u85 85),Z1511,Z1511⟩,⟨Z2445,(R (R Z7060 u71 71) u104 104),Z2445,Z2445⟩,⟨Z3386,(R (R Z7630 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4865 u8 8) u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1659,Z6662,Z1659,Z1659⟩,⟨(R u37 Z2703 37),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3663,(R Z7809 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u8 8) u36 36),Z88,Z88⟩,⟨Z1147,(R Z6030 u71 71),Z1147,Z1147⟩,⟨(R u57 Z2070 57),Z6842,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2947 57),Z7432,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨(R u27 Z1377 27),Z6282,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),(R (R Z6962 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3206 u128 128),Z7555,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z732,Z4726,Z732,Z732⟩,⟨(R u78 Z1536 78),(R (R Z6437 u21 21) u85 85),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 Z2516 121),(R (R Z7081 u71 71) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3469,(R Z7661 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z926,Z5010,Z926,Z926⟩,⟨Z1763,Z6725,Z1763,Z1763⟩,⟨(R u56 Z2766 56),Z7315,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4080,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,Z6078,Z1206,Z1206⟩,⟨(R u108 Z2155 108),Z6872,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7466 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4504,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1394,(R Z6319 u104 104),Z1394,Z1394⟩,⟨Z2367,Z6989,Z2367,Z2367⟩,⟨(R u56 Z3269 56),(R (R Z7579 u21 21) u85 85),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4788 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1565 27),Z6521,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2581 116),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3543,Z7735,Z3543,Z3543⟩⟩,⟨⟨Z985,(R Z5465 u36 36),Z985,Z985⟩,⟨(R u108 Z1853 108),(R Z6746 u71 71),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2813 56),Z7340,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1033 116),(R Z5778 u36 36),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1901 101),Z6800,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2868 56),(R Z7387 u128 128),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4304,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6127 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),Z6918,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4566 u36 36),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1494 u85 85),Z6382,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2420,Z7025,Z2420,Z2420⟩,⟨Z3352,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z818 78),(R Z4838 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1628,(R Z6600 u128 128),Z1628,Z1628⟩,⟨(R u116 Z2683 116),(R Z7131 u71 71),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3614,(R (R Z7775 u104 104) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,Z5986,Z1133,Z1133⟩,⟨(R u37 Z1969 37),(R Z6821 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨(R u74 Z1349 74),(R (R Z6241 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2272 108),(R (R Z6946 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3178,(R Z7531 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z4666,(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨(R Z1521 u14 14),(R (R Z6414 u21 21) u85 85),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2455,(R (R Z7067 u71 71) u128 128),Z2455,Z2455⟩,⟨Z3407,Z7640,Z3407,Z3407⟩⟩,⟨⟨Z894,(R Z4882 u8 8),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6678,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z7162 u71 71) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3691,(R (R Z7816 u104 104) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6043,Z1167,Z1167⟩,⟨(R u121 Z2102 121),(R Z6847 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R Z7445 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4444,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z6293,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R (R Z6968 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3210 u128 128),(R Z7565 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z739,(R (R Z4741 u8 8) u36 36),Z739,Z739⟩,⟨(R u78 Z1540 78),(R (R Z6443 u21 21) u85 85),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2547,(R Z7085 u71 71),Z2547,Z2547⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩,⟨⟨Z933,Z5215,Z933,Z933⟩,⟨(R Z1788 u36 36),(R Z6730 u128 128),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,(R (R Z7322 u21 21) u85 85),Z2797,Z2797⟩,Z3745⟩⟩,⟨⟨⟨Z186,Z4114,Z186,Z186⟩,⟨(R u56 Z1216 56),Z6090,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6881,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7477,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4514 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1398 27),Z6339,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z6996,Z2382,Z2382⟩,⟨Z3277,(R (R Z7585 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z783,(R Z4800 u8 8),Z783,Z783⟩,⟨(R u91 Z1585 91),Z6535,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,(R (R (R Z7105 u21 21) u71 71) u85 85),Z2592,Z2592⟩,⟨Z3569,(R Z7743 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z1001,Z5535,Z1001,Z1001⟩,⟨(R u116 Z1860 116),Z6768,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2824,(R Z7354 u104 104),Z2824,Z2824⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),(R Z5616 u36 36),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1889 101),(R Z6778 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2851,Z7364,Z2851,Z2851⟩⟩,⟨⟨Z192,Z4246,Z192,Z192⟩,⟨Z1232,Z6096,Z1232,Z1232⟩,⟨(R u108 Z2198 108),(R Z6887 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7487 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u74 Z602 74),Z4528,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1404 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7003,Z2392,Z2392⟩,⟨(R u56 Z3282 56),(R (R Z7591 u21 21) u85 85),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4810 u8 8),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1596 91),(R Z6570 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),(R Z7112 u71 71),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3577,Z7756,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,Z5954,Z1106,Z1106⟩,⟨(R u101 Z1937 101),(R (R Z6807 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2879 56),(R Z7397 u128 128),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4318,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6146 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),Z6929,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3143 121),Z7506,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R Z4582 u36 36),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1500,Z6395,Z1500,Z1500⟩,⟨Z2434,Z7034,Z2434,Z2434⟩,⟨Z3375,(R (R Z7618 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z823,(R Z4852 u8 8),Z823,Z823⟩,⟨Z1646,(R Z6618 u104 104),Z1646,Z1646⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z7137 u71 71) u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,⟨Z3635,(R Z7790 u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5998 u104 104),Z1139,Z1139⟩,⟨(R u37 Z1974 37),Z6830,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4398,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z6254,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z6954,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,(R Z7540 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),Z4682,(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1527,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1527,Z1527⟩,⟨(R u108 Z2468 108),(R Z7072 u71 71),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3437,Z7649,Z3437,Z3437⟩⟩,⟨⟨Z906,(R Z4901 u8 8),Z906,Z906⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6713 u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7172 u71 71) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3712,Z7840,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4038 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z6056,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2134,(R Z6857 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2973 121),(R Z7452 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4462,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R Z6299 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R Z6974 u104 104),Z2329,Z2329⟩,⟨Z3257,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z753,(R (R Z4774 u8 8) u36 36),Z753,Z753⟩,⟨(R u78 Z1545 78),Z6457,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2563 u52 52),(R Z7092 u71 71),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3510,(R Z7686 u128 128),Z3510,Z3510⟩⟩,⟨⟨(R u27 Z941 27),Z5371,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R Z6736 u71 71),Z1814,Z1814⟩,⟨(R Z2803 u120 120),(R (R Z7330 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1025 116),Z5735,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1893 101),(R Z6785 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2855 u120 120),(R Z7371 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4270,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1239,(R Z6100 u128 128),Z1239,Z1239⟩,⟨(R u108 Z2205 108),(R Z6891 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7491 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4546,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1426 91),Z6362,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R Z7008 u128 128),Z2404,Z2404⟩,⟨Z3321,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4816 u8 8) u36 36),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1606,Z6582,Z1606,Z1606⟩,⟨Z2639,(R Z7118 u71 71),Z2639,Z2639⟩,⟨Z3591,Z7766,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5965,Z1110,Z1110⟩,⟨(R u101 Z1941 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2920 57),Z7405,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z393,Z4328,Z393,Z393⟩,⟨(R Z1328 u10 10),(R Z6159 u71 71),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2265 108),Z6934,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,Z7513,Z3158,Z3158⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z4616,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨Z1505,(R Z6400 u128 128),Z1505,Z1505⟩,⟨Z2439,(R (R (R Z7055 u21 21) u71 71) u85 85),Z2439,Z2439⟩,⟨Z3382,(R (R Z7624 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4859 u8 8) u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1656 u128 128),(R (R Z6627 u104 104) u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7144 u71 71) u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,⟨Z3644,(R Z7805 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4006 u8 8),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1144 u85 85),Z6018,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6837,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2944 121),Z7428,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z4416,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u27 Z1372 27),(R Z6264 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2290 37),(R (R Z6959 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3203,(R (R Z7545 u104 104) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z726,Z4700,Z726,Z726⟩,⟨(R u78 Z1532 78),(R (R Z6429 u21 21) u85 85),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 Z2493 57),(R Z7077 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3445,Z7655,Z3445,Z3445⟩⟩,⟨⟨Z920,Z4972,Z920,Z920⟩,⟨Z1760,Z6719,Z1760,Z1760⟩,⟨(R u56 Z2755 56),Z7310,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3718,(R Z7848 u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4046 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1201,Z6064,Z1201,Z1201⟩,⟨(R u108 Z2145 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2979 121),(R Z7462 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z565,Z4486,Z565,Z565⟩,⟨(R u91 Z1391 91),Z6307,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6980,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R Z3262 u128 128),(R (R Z7576 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z766,(R Z4783 u8 8),Z766,Z766⟩,⟨(R u27 Z1558 27),(R Z6464 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2578 116),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3538,Z7702,Z3538,Z3538⟩⟩,⟨⟨(R u91 Z977 91),Z5436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1847 116),(R Z6742 u71 71),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u56 Z2807 56),(R Z7335 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R Z5760 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1897 101),(R (R Z6793 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2862 56),(R (R Z7376 u104 104) u128 128),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z247,Z4290,Z247,Z247⟩,⟨(R Z1250 u120 120),(R (R (R Z6117 u21 21) u71 71) u85 85),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2251 108),(R Z6898 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3112 57),(R (R Z7496 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,(R Z4560 u36 36),Z618,Z618⟩,⟨Z1447,(R Z6371 u104 104),Z1447,Z1447⟩,⟨Z2414,(R (R Z7015 u104 104) u128 128),Z2414,Z2414⟩,⟨Z3339,(R (R Z7602 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4828 u8 8) u36 36),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1622,(R Z6597 u128 128),Z1622,Z1622⟩,⟨(R u116 Z2677 116),(R Z7126 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3599,(R Z7771 u104 104),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5978 u21 21) u85 85),Z1114,Z1114⟩,⟨(R u37 Z1960 37),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2926 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4344,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1344,(R (R Z6168 u71 71) u128 128),Z1344,Z1344⟩,⟨(R u108 Z2269 108),Z6943,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,Z7525,Z3173,Z3173⟩⟩,⟨⟨(R u78 Z707 78),Z4650,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1513,(R (R Z6407 u21 21) u85 85),Z1513,Z1513⟩,⟨Z2449,(R Z7063 u71 71),Z2449,Z2449⟩,⟨Z3390,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z883,(R (R Z4866 u8 8) u36 36),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6663,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2706 37),(R Z7158 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3670,(R Z7810 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4016 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z6032 u71 71),Z1148,Z1148⟩,⟨(R u57 Z2074 57),Z6843,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2948 57),Z7434,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4430 u36 36),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1378 91),(R Z6289 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3207 u128 128),(R Z7556 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z733,Z4728,Z733,Z733⟩,⟨Z1537,(R (R Z6438 u21 21) u85 85),Z1537,Z1537⟩,⟨(R u121 Z2529 121),(R (R (R Z7082 u21 21) u71 71) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3470,(R Z7662 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z930,(R Z5020 u36 36),Z930,Z930⟩,⟨Z1765,Z6726,Z1765,Z1765⟩,⟨(R u56 Z2768 56),Z7317,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4084 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1208 56),Z6081,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6873 u128 128),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7467 u104 104) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4506,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),(R Z6320 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u78 Z2371 78),Z6990,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u56 Z3272 56),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4789 u8 8) u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1570 27),Z6522,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2582 116),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3564,Z7736,Z3564,Z3564⟩⟩,⟨⟨Z989,(R Z5472 u36 36),Z989,Z989⟩,⟨(R u116 Z1854 116),(R (R Z6747 u71 71) u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2815 56),Z7341,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1034 116),(R Z5782 u36 36),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1902 101),Z6801,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2869 56),Z7389,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4306,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6130 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),Z6920,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3136 121),Z7501,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4568 u36 36),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1495 u85 85),Z6389,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,(R Z7026 u128 128),Z2427,Z2427⟩,⟨Z3353,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4839 u8 8) u36 36),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1634,(R Z6608 u104 104),Z1634,Z1634⟩,⟨(R u116 Z2687 116),(R Z7132 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3616,Z7782,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5990,Z1134,Z1134⟩,⟨(R u37 Z1970 37),Z6823,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4360,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u74 Z1350 74),(R (R Z6242 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2273 108),Z6947,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3179,Z7533,Z3179,Z3179⟩⟩,⟨⟨(R u78 Z711 78),Z4668,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R Z1523 u14 14),(R (R Z6415 u21 21) u85 85),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R Z2458 u44 44),(R Z7068 u71 71),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3432,Z7643,Z3432,Z3432⟩⟩,⟨⟨Z896,(R Z4886 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6682,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2722 u21 21),(R Z7165 u71 71),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3692,(R (R Z7817 u104 104) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4026 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1168,(R (R Z6050 u21 21) u85 85),Z1168,Z1168⟩,⟨(R u121 Z2106 121),Z6850,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),Z7447,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4446,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z6295,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R (R Z6969 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,(R Z7566 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z742,(R Z4770 u8 8),Z742,Z742⟩,⟨Z1541,(R (R (R Z6445 u21 21) u85 85) u128 128),Z1541,Z1541⟩,⟨Z2551,(R Z7086 u71 71),Z2551,Z2551⟩,⟨Z3491,Z7676,Z3491,Z3491⟩⟩,⟨⟨Z934,Z5261,Z934,Z934⟩,⟨(R Z1789 u36 36),(R Z6732 u71 71),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2799,(R (R Z7323 u21 21) u85 85),Z2799,Z2799⟩,Z3746⟩⟩,⟨⟨⟨Z188,Z4196,Z188,Z188⟩,⟨(R u56 Z1219 56),Z6091,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2170,(R Z6882 u128 128),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7478 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4516 u36 36),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1399 27),Z6341,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2383,Z6998,Z2383,Z2383⟩,⟨(R u56 Z3278 56),(R (R Z7586 u21 21) u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z784,(R Z4801 u8 8),Z784,Z784⟩,⟨(R u91 Z1586 91),Z6546,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128),Z2594,Z2594⟩,⟨Z3570,(R Z7745 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z1003,(R Z5550 u36 36),Z1003,Z1003⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6771 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2843,Z7359,Z2843,Z2843⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5671 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1890 101),Z6779,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2852,Z7365,Z2852,Z2852⟩⟩,⟨⟨Z193,Z4252,Z193,Z193⟩,⟨Z1233,(R Z6097 u128 128),Z1233,Z1233⟩,⟨(R u108 Z2200 108),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R Z3074 u52 52),(R Z7488 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z603 74),Z4530,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1421 91),(R (R Z6351 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2395,Z7004,Z2395,Z2395⟩,⟨(R u56 Z3284 56),(R (R Z7592 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4811 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6571 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2626 116),(R Z7113 u71 71),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3578,Z7757,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z5955,Z1107,Z1107⟩,⟨(R u101 Z1938 101),(R (R Z6808 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R (R Z7398 u21 21) u85 85),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4320,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6150 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),(R Z6931 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3144 121),Z7507,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4584 u36 36),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1501,(R Z6397 u128 128),Z1501,Z1501⟩,⟨Z2435,(R Z7035 u128 128),Z2435,Z2435⟩,⟨Z3376,(R (R Z7620 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z828,(R Z4856 u8 8),Z828,Z828⟩,⟨Z1649,(R Z6619 u104 104),Z1649,Z1649⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7139 u71 71),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3637,(R Z7795 u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4000 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨(R u101 Z1995 101),Z6833,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4410,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1362 27),Z6257,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2281 37),Z6956,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3193,(R Z7541 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u78 Z717 78),Z4686,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u78 Z1529 78),(R (R Z6425 u21 21) u85 85),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u108 Z2474 108),(R Z7073 u71 71),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3439,Z7650,Z3439,Z3439⟩⟩,⟨⟨Z908,(R Z4902 u8 8),Z908,Z908⟩,⟨(R (R Z1734 u36 36) u38 38),Z6715,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3713,(R Z7841 u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6061,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6858 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2976 121),(R Z7453 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z6301,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2330,Z6976,Z2330,Z2330⟩,⟨(R Z3258 u128 128),(R (R Z7572 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z754,(R Z4776 u8 8),Z754,Z754⟩,⟨(R u78 Z1546 78),Z6459,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u116 Z2568 116),(R Z7093 u71 71),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3512,Z7694,Z3512,Z3512⟩⟩,⟨⟨(R u27 Z945 27),(R Z5375 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,(R Z6738 u71 71),Z1815,Z1815⟩,⟨Z2804,(R (R (R Z7331 u21 21) u85 85) u128 128),Z2804,Z2804⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1026,Z5736,Z1026,Z1026⟩,⟨(R u101 Z1894 101),Z6787,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2856 u120 120),(R Z7372 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4272,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1241,(R Z6106 u71 71),Z1241,Z1241⟩,⟨Z2209,(R Z6892 u71 71),Z2209,Z2209⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7492 u21 21) u85 85),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z608,Z4548,Z608,Z608⟩,⟨(R u91 Z1427 91),Z6366,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z7011 u104 104),Z2406,Z2406⟩,⟨Z3322,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z809,(R Z4824 u8 8),Z809,Z809⟩,⟨Z1618,Z6583,Z1618,Z1618⟩,⟨Z2646,(R Z7119 u71 71),Z2646,Z2646⟩,⟨Z3593,(R Z7767 u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3951,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z5969,Z1111,Z1111⟩,⟨(R Z1957 u104 104),(R (R Z6813 u21 21) u85 85),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2921 57),Z7408,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z396,(R Z4332 u36 36),Z396,Z396⟩,⟨Z1329,(R Z6160 u71 71),Z1329,Z1329⟩,⟨(R u108 Z2266 108),Z6936,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3161,Z7519,Z3161,Z3161⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),Z4638,(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨Z1507,(R (R Z6401 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2443,(R Z7056 u71 71),Z2443,Z2443⟩,⟨Z3384,(R (R Z7625 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4860 u8 8) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1657 u128 128),(R (R Z6628 u104 104) u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7146 u71 71) u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,⟨Z3645,(R Z7806 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4008 u8 8),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1145 u85 85),(R Z6025 u128 128),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6839,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7429,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4424,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1374 27),Z6270,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2291 37),(R (R Z6960 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3204,Z7552,Z3204,Z3204⟩⟩,⟨⟨Z728,Z4722,Z728,Z728⟩,⟨(R u78 Z1534 78),(R (R Z6430 u21 21) u85 85),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 Z2497 57),(R Z7079 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3446,Z7657,Z3446,Z3446⟩⟩,⟨⟨Z921,Z4984,Z921,Z921⟩,⟨Z1761,Z6721,Z1761,Z1761⟩,⟨Z2758,Z7311,Z2758,Z2758⟩,⟨Z3719,(R Z7852 u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4048 u8 8),Z141,Z141⟩,⟨Z1202,Z6066,Z1202,Z1202⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6869,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2981 121),(R Z7463 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z570,Z4490,Z570,Z570⟩,⟨(R u91 Z1392 91),Z6313,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6982,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u56 Z3266 56),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4784 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1559 27),Z6488,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2579 116),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3539,Z7703,Z3539,Z3539⟩⟩,⟨⟨(R u91 Z979 91),Z5457,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1848,(R Z6743 u71 71),Z1848,Z1848⟩,⟨(R u56 Z2810 56),Z7337,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1030 116),(R Z5767 u36 36),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),Z6797,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2863 56),Z7385,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4292,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1252 u120 120),(R (R (R Z6118 u21 21) u71 71) u85 85),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2253 108),(R Z6899 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3123 57),(R (R Z7498 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z631,(R Z4562 u36 36),Z631,Z631⟩,⟨(R Z1469 u21 21),Z6378,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2416,Z7022,Z2416,Z2416⟩,⟨Z3341,(R (R Z7603 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z815 78),(R Z4831 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1626,(R Z6598 u128 128),Z1626,Z1626⟩,⟨(R u116 Z2681 116),(R Z7128 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3603,(R Z7773 u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3983 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z5980 u21 21) u85 85),Z1115,Z1115⟩,⟨(R u37 Z1961 37),Z6819,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4346,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u74 Z1345 74),Z6238,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2270 108),Z6944,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3174,Z7526,Z3174,Z3174⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),Z4662,(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1515,(R (R Z6410 u21 21) u85 85),Z1515,Z1515⟩,⟨Z2450,(R Z7065 u71 71),Z2450,Z2450⟩,⟨Z3401,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z885,(R (R Z4867 u8 8) u36 36),Z885,Z885⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6667,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2708 37),(R Z7160 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3689,(R (R Z7811 u104 104) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4020 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z6038,Z1154,Z1154⟩,⟨(R u57 Z2076 57),Z6845,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2949 57),Z7441,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4432 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z6290 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),(R (R Z6965 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3208 u128 128),Z7558,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z735,Z4730,Z735,Z735⟩,⟨(R u78 Z1538 78),(R (R Z6439 u21 21) u85 85),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2537,(R Z7083 u71 71),Z2537,Z2537⟩,⟨Z3472,(R Z7664 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z931,Z5039,Z931,Z931⟩,⟨(R Z1786 u36 36),Z6728,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),Z7318,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩⟩,⟨⟨⟨Z184,Z4110,Z184,Z184⟩,⟨(R u56 Z1210 56),Z6082,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2157 108),Z6875,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7474,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4508,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z6331,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u78 Z2374 78),Z6992,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u56 Z3273 56),(R (R Z7582 u21 21) u85 85),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4797 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1580 91),Z6523,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2583 116),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3566,Z7739,Z3566,Z3566⟩⟩,⟨⟨Z992,Z5488,Z992,Z992⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6765,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2819,Z7344,Z2819,Z2819⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1035 116),(R Z5787 u36 36),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1903 101),Z6803,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2873 56),Z7390,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z296,Z4308,Z296,Z296⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6134 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2257 108),Z6922,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3137 121),Z7502,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4572 u36 36),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1496,Z6390,Z1496,Z1496⟩,⟨Z2429,Z7028,Z2429,Z2429⟩,⟨Z3359,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z820,(R Z4842 u8 8),Z820,Z820⟩,⟨Z1635,(R Z6610 u104 104),Z1635,Z1635⟩,⟨(R u116 Z2688 116),(R Z7134 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z5993,Z1135,Z1135⟩,⟨(R u37 Z1971 37),Z6824,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2933 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4362,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1351,(R (R Z6243 u21 21) u85 85),Z1351,Z1351⟩,⟨(R u108 Z2274 108),Z6949,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,Z7534,Z3180,Z3180⟩⟩,⟨⟨(R u78 Z713 78),Z4669,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1524 u14 14),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R Z2460 u44 44),(R (R (R Z7069 u21 21) u71 71) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3433,(R Z7644 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z898,(R Z4887 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6707 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7166 u71 71) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3696,Z7834,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1170 u21 21),(R (R Z6052 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2112,Z6851,Z2112,Z2112⟩,⟨(R u57 Z2954 57),Z7448,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z6296,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3219,(R (R Z7567 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z744,(R Z4771 u8 8),Z744,Z744⟩,⟨(R u78 Z1542 78),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2558,(R (R Z7087 u71 71) u104 104),Z2558,Z2558⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩,⟨⟨Z935,(R Z5276 u36 36),Z935,Z935⟩,⟨Z1791,(R Z6733 u71 71),Z1791,Z1791⟩,⟨(R Z2800 u120 120),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3749⟩⟩,⟨⟨⟨Z189,Z4210,Z189,Z189⟩,⟨Z1228,Z6092,Z1228,Z1228⟩,⟨(R Z2193 u44 44),(R Z6883 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7480,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z596,Z4518,Z596,Z596⟩,⟨(R u27 Z1400 27),Z6343,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2386,Z6999,Z2386,Z2386⟩,⟨(R u56 Z3279 56),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z787,(R Z4802 u8 8),Z787,Z787⟩,⟨(R u91 Z1590 91),Z6550,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),(R Z7108 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3572,(R Z7746 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z1006,Z5571,Z1006,Z1006⟩,⟨(R u37 Z1879 37),Z6773,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2847,Z7360,Z2847,Z2847⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28723 ok28723)
