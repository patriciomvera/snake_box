import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654890127552) (lf 882802288686039088) (lf 57349)) (node (lf 122606352326811) (lf 109961363914776) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 806229005224329230) (lf 12416622761) (lf 12416622761)) (node (lf 14228717720) (lf 6493920523659648335884) (lf 14228717720) (lf 14228717720))) (node (node (lf 40134925950983) (lf 3457325) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517145063587) (lf 12885688384) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 12013797408) (lf 1564735) (lf 1564735)) (node (lf 6778806309) (lf 7674539167076483022862) (lf 6778806309) (lf 6778806309))) (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538393350157) (lf 8855301933377975222302) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167501956) (lf 1112511165563125808) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438291503) (lf 7231916391796985692180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880044) (lf 806229004821676040) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040730831) (lf 7674512142180183867400) (lf 16040730831) (lf 16040730831)) (node (lf 16980549845) (lf 114359947362336) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1138823) (lf 3326217) (lf 999906875724578884) (lf 1138823)) (node (lf 8191210140627843104910) (lf 92369580261406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 1112503466699915278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 720652910891106316) (lf 16846119067) (lf 16846119067))) (node (node (lf 900812294652502150) (lf 3473719) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2751782947) (lf 8855139800492854706200) (lf 2751782947) (lf 2751782947)) (node (lf 17114325179) (lf 16577232932) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 96766553096206) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6641530511650192507012) (lf 3342691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846773498580074636) (lf 9371756729744811786280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399365) (lf 114361222430790) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 8781587009179482718228) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 14228676692) (lf 18143888236557) (lf 18143888236557)) (node (lf 64325524299797) (lf 1112496869227397128) (lf 64325524299797) (lf 64325524299797)) (node (lf 131955422773452) (lf 8781370829800298774536) (lf 131955422773452) (lf 131955422773452)) (node (lf 206716307161144) (lf 8191291205416773091360) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516209176) (lf 109962437656616) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 81371846983700) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 1071955128611618852) (lf 106115691421857) (lf 106115691421857)) (node (lf 126459139653800) (lf 8191237152325639897102) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10671546503) (lf 3342701) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221903) (lf 8855247897879028072492) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679555) (lf 1071971068510322768) (lf 1679555) (lf 1679555)) (node (lf 974965) (lf 10335338522) (lf 974965) (lf 974965))) (node (node (lf 10537361549) (lf 954848892238331932) (lf 10537361549) (lf 10537361549)) (node (lf 516153) (lf 639588120886624268) (lf 516153) (lf 516153)) (node (lf 64327135043605) (lf 7231916385199915925512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 846766894597242916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 105564793733166) (lf 15235063971) (lf 15235063971)) (node (lf 103916399599773) (lf 1112485875318915098) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332689952801) (lf 8191291194421656813580) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 11879653543) (lf 1035913684256079900) (lf 11879653543) (lf 11879653543)) (node (lf 565315) (lf 13959618640) (lf 565315) (lf 565315)) (node (lf 8389533797) (lf 7674566191972782178324) (lf 8389533797) (lf 8389533797))) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695672361) (lf 864793389479493690) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432077) (lf 5460875831733246869512) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 999883785980395546) (lf 1859795) (lf 1859795))) (node (node (lf 18144022421519) (lf 1135014320964337722) (lf 18144022421519) (lf 18144022421519)) (node (lf 1368215) (lf 882803942651101196) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 8781650052977196253192) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 107764756545596) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 936845484885590064) (lf 90119)) (node (lf 122606352326799) (lf 92369446043676) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416524441) (lf 12013649934) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 8191020978444014092300) (lf 6376087579) (lf 6376087579))) (node (node (lf 9740205152082650513412) (lf 3522863) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119098552453) (lf 139650862661696) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 882793495881351200) (lf 8523358271) (lf 8523358271)) (node (lf 13134604253569890156580) (lf 6493974567954688507918) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 6641602578033813061672) (lf 4094009381) (lf 4094009381)) (node (lf 98530627489893313900199942) (lf 135802303070268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361574202983892762670) (lf 8781442893991406600212) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85231410240267290920763402) (lf 13087473688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 738665109102297096) (lf 434227) (lf 434227)) (node (lf 16040714383) (lf 6493947543058389352456) (lf 16040714383) (lf 16040714383)) (node (lf 16443416757) (lf 7674638256163890004000) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204363) (lf 3260685) (lf 8781650085962545086532) (lf 1204363)) (node (lf 18144022470681) (lf 105563719991326) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026781) (lf 1112477078823108628) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980222109) (lf 6493992581253686394892) (lf 16980222109) (lf 16980222109))) (node (node (lf 221195) (lf 3440955) (lf 221195) (lf 221195)) (node (lf 6912532515) (lf 7895918118056491204636) (lf 6912532515) (lf 6912532515)) (node (lf 1581121) (lf 1112485875990003748) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 114358739402766) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7822230220957683957892) (lf 3506533) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34637904994319) (lf 9371783751342576058408) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490495625) (lf 122057803939910) (lf 13490495625) (lf 13490495625)) (node (lf 7583965233) (lf 720660607472500762) (lf 7583965233) (lf 7583965233))) (node (node (lf 33537051025421) (lf 15302418532) (lf 33537051025421) (lf 33537051025421)) (node (lf 93091568025196665124454420) (lf 936847137911209992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 738665110377365512) (lf 5839167571) (lf 5839167571)) (node (lf 8389615675) (lf 107763145932836) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893785) (lf 95669054717996) (lf 106113677893785) (lf 106113677893785)) (node (lf 95507501207548606221221916) (lf 936830094340128788) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 52232909938719) (lf 7674638245168773726220) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 25840603750407) (lf 3293509) (lf 25840603750407) (lf 25840603750407)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575585) (lf 12616958003) (lf 12953575585) (lf 12953575585)) (node (lf 909419) (lf 1071934784022298638) (lf 909419) (lf 909419))) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 1071961176731410598) (lf 8412616112101741101100) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695939) (lf 5239505895649074839560) (lf 1695939) (lf 1695939)) (node (lf 1007715) (lf 6936768489915630878746) (lf 1007715) (lf 1007715))) (node (node (lf 10805813397) (lf 85771236081692) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123072213014) (lf 806229005090111500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 8781442887394336833544) (lf 14295916741) (lf 14295916741)) (node (lf 8389566525) (lf 936838887815823396) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1543626759) (lf 3326241) (lf 1543626759) (lf 1543626759)) (node (lf 29139809902627) (lf 138550143057966) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 882803943590625306) (lf 106115557138589) (lf 106115557138589)) (node (lf 193520556703776) (lf 81373390077966) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (node (lf 11879653541) (lf 1144000075715772444) (lf 11879653541) (lf 11879653541)) (node (lf 1728707) (lf 15972810803) (lf 1728707) (lf 1728707)) (node (lf 1639378441600843876) (lf 7231862348601457147924) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 10268893321) (lf 3449251) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333661736) (lf 1135012667535917120) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1695823) (lf 6493893499862860808200) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 8781650062872800903194) (lf 2007157) (lf 2007157))) (node (node (lf 52231030448159) (lf 138551552344160) (lf 52231030448159) (lf 52231030448159)) (node (lf 1515577) (lf 98415686500364) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 78074720927756) (lf 14967038163) (lf 14967038163)) (node (lf 17114718399) (lf 130854501072956) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 8781587024572645507120) (lf 286739)) (node (lf 105014032031887) (lf 102265050841116) (lf 105014032031887) (lf 105014032031887)) (node (lf 67624059232283) (lf 882803942785318926) (lf 67624059232283) (lf 67624059232283)) (node (lf 1827035) (lf 6493947545257412608012) (lf 1827035) (lf 1827035))) (node (node (lf 92919001325703) (lf 3309873) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 936836688792412192) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 8781370833098833657870) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237074) (lf 3318163) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915728511141) (lf 6641611585233067819048) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 135802839941188) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 882786895523250196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 13087522846) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482931) (lf 12013600776) (lf 1482931) (lf 1482931)) (node (lf 12396716473473078771784) (lf 8781343808202534502408) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1040503) (lf 846764695573987360) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8781650092559614853200) (lf 1597587)) (node (lf 53330676293663) (lf 125354929586206) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 9933086740) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553096503452) (lf 7674584201973245181964) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 1155085) (lf 3309885) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 6346436651858344083484) (lf 11745435815) (lf 11745435815)) (node (lf 35738221944865) (lf 90164651515940) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128745) (lf 792711604440793102) (lf 16175128745) (lf 16175128745))) (node (node (lf 5838675991) (lf 3457383) (lf 5838675991) (lf 5838675991)) (node (lf 61027123585039) (lf 8855337967672552390696) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646729) (lf 130853897093190) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 7231862351899992031258) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996881045) (lf 999897532694511624) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 96766150443016) (lf 6107586579) (lf 6107586579)) (node (lf 8255135803) (lf 130852890460196) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 105563922088092) (lf 109962706092076) (lf 105563922088092) (lf 105563922088092)) (node (lf 95509714816837451367415836) (lf 1112477079225761818) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 846753700457709580) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9961593105864873598986) (lf 3227975) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920688686960707141640) (lf 954848890963263516) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557105825) (lf 13154803780) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040943843) (lf 6493947549655459119124) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143619751945) (lf 3359091) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176664227982) (lf 9371909854331165917228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794243) (lf 76974940848136) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 8781442897289941483546) (lf 2023669) (lf 2023669))) (node (node (lf 103914386137229) (lf 864783491928686632) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515671) (lf 1112479277309526028) (lf 1515671) (lf 1515671)) (node (lf 1745093) (lf 7674728314962298044424) (lf 1745093) (lf 1745093)) (node (lf 16980598973) (lf 8781587017975575740452) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 4765048839) (lf 4765048839)) (node (lf 55528357437477) (lf 12080382004) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 135800021368858) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913024035) (lf 666610814874189838) (lf 6913024035) (lf 6913024035))) (node (node (lf 10403094675) (lf 3293521) (lf 10403094675) (lf 10403094675)) (node (lf 101716705222793) (lf 9297915704756752678942) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953868501719538221060) (lf 882802291974373424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441600794668) (lf 8781388850795878055956) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 101715094446217) (lf 3187075) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 114361222750288) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 8190993954647226564616) (lf 5436465167) (lf 5436465167)) (node (lf 8121131061) (lf 7231862355198526914592) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431771) (lf 138551552344184) (lf 52231030431771) (lf 52231030431771)) (node (lf 8120639541) (lf 936847138179645452) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 639588117598289932) (lf 14430150857) (lf 14430150857)) (node (lf 9408965512754617893054) (lf 130855037943876) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 936852081955356732) (lf 1138821)) (node (lf 122608365592719) (lf 10469769244) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001394393243) (lf 98415820718094) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 6051252709085342334988) (lf 14967070931) (lf 14967070931))) (node (node (lf 756688309476966532) (lf 3506485) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412490009117514285188) (lf 983136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 1071944680231256096) (lf 12953575583) (lf 12953575583)) (node (lf 1099004218327990436) (lf 738668408912248846) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (node (lf 103365905588388) (lf 6862999535715749363752) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535120437257) (lf 999906881429028932) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855513644349823500462) (lf 936830091722801172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618171440365453450) (lf 13087703092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482805) (lf 846775145363636232) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756680) (lf 7231844327605877866504) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023655) (lf 8781532972581023940640) (lf 2023655) (lf 2023655)))) (node (node (node (lf 872488965) (lf 3326223) (lf 872488965) (lf 872488965)) (node (lf 10625612834976808796184) (lf 94569274638376) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 882803943187972116) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034775) (lf 103363488743436) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9887652997285959254020) (lf 3408193) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419399) (lf 756690507358601244) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779502624) (lf 936838887815667748) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16174882985) (lf 7231970431693979353102) (lf 16174882985) (lf 16174882985))) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (node (lf 97318524477583) (lf 9372080988917983051816) (lf 97318524477583) (lf 97318524477583)) (node (lf 647179) (lf 999913474472263760) (lf 647179) (lf 647179)) (node (lf 1974481) (lf 8781388854094412939290) (lf 1974481) (lf 1974481))) (node (node (lf 86322065875085) (lf 878296495806578716) (lf 86322065875085) (lf 86322065875085)) (node (lf 9002857885867424759972) (lf 1071931486091722760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 114358336749576) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 7674638258362913259556) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 2617548835) (lf 131952938975276) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472891) (lf 10335739930) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915530088606) (lf 8781532961585907662860) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 927828394254614662) (lf 3424585) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318121824421) (lf 1080949679992864796) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526449) (lf 974918) (lf 12953526449) (lf 12953526449)) (node (lf 8389533803) (lf 8781343814799604269076) (lf 8389533803) (lf 8389533803))) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737416622121) (lf 837768493180338228) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925259) (lf 630578719320277000) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 7674728324857902694426) (lf 2007219) (lf 2007219))) (node (node (lf 6936696433977169445004) (lf 1134999473396146216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1466519) (lf 1112485874379390988) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 999873890375745544) (lf 14295802005) (lf 14295802005)) (node (lf 16980549821) (lf 11811733552) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10134610055) (lf 3408169) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 1112519960179884058) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 6493947546356924235790) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3473749) (lf 14161240211) (lf 14161240211)) (node (lf 6789194545579406164104) (lf 774706005379743774) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7822338331541218279556) (lf 936845484885434416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574823) (lf 9932685332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805780617) (lf 3416479) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607913) (lf 1112466082901360648) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449862223) (lf 81372987424776) (lf 7449862223) (lf 7449862223)) (node (lf 7852564565) (lf 96767761055776) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572614550765582) (lf 94568200896536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825541145) (lf 999897532962947084) (lf 3825541145) (lf 3825541145)) (node (lf 14363033800) (lf 5682263784414951669772) (lf 14363033800) (lf 14363033800)) (node (lf 16980517057) (lf 122059750096976) (lf 16980517057) (lf 16980517057)))))) (node (node (node (node (node (lf 90117) (lf 17047617728) (lf 7674728336952530599984) (lf 90117)) (node (lf 88521357582479) (lf 131951596797976) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 1112473779885522958) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139))) (node (node (lf 40134926082057) (lf 3359023) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499043) (lf 131954281152576) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 10738393120) (lf 4362592315) (lf 4362592315)) (node (lf 7852564549) (lf 8781343811501069385742) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3473751) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 963857188119035934) (lf 4094042157) (lf 4094042157)) (node (lf 56630687899719) (lf 882808893070671932) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567834702) (lf 792714902975676436) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880040) (lf 720650710592782344) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14027448463) (lf 8191020976244990836744) (lf 14027448463) (lf 14027448463)) (node (lf 16980549813) (lf 122056528871456) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204359) (lf 3178765) (lf 1071964470836248644) (lf 1204359)) (node (lf 8191210140627843072142) (lf 94568603549726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 1071955127135223822) (lf 1548349) (lf 1548349)) (node (lf 14698586269) (lf 7674566187574735667212) (lf 14698586269) (lf 14698586269))) (node (node (lf 900812294652502148) (lf 3506487) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3154452519) (lf 7379409281792660979736) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 792723697793630244) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 103363622961166) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 114357195898950) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584211025) (lf 8781650059574266019860) (lf 7584211025) (lf 7584211025))) (node (node (lf 33537319477275) (lf 14362894422) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 98415418064904) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422773448) (lf 90169080578056) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056315) (lf 8781587015776552484896) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 88521357631641) (lf 11275075624) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810925) (lf 135799618715668) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689936415) (lf 130851279847436) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 918828892453707914) (lf 3195205) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575613) (lf 1112519960850972708) (lf 12953575613) (lf 12953575613)) (node (lf 131956832010408) (lf 8781532962685419290638) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14429708439) (lf 3162479) (lf 14429708439) (lf 14429708439)) (node (lf 131403384938639) (lf 9297969755648862617644) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794253) (lf 1112519963803762768) (lf 1794253) (lf 1794253)) (node (lf 958563) (lf 114359544709146) (lf 958563) (lf 958563))) (node (node (lf 12684861595) (lf 954870333855924252) (lf 12684861595) (lf 12684861595)) (node (lf 466983) (lf 1112467182681440268) (lf 466983) (lf 466983)) (node (lf 1531287650685304900) (lf 792708305905909768) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9372081034554964132026) (lf 7674728330355460833316) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 3211553) (lf 1006706695) (lf 1006706695)) (node (lf 1017911383462019235) (lf 117659421818926) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 846775146571595802) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818512) (lf 8781587004781436207116) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (node (lf 11342766217) (lf 1080949680529866780) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 16577593424) (lf 581699) (lf 581699)) (node (lf 7584129069) (lf 8781370836397368541204) (lf 7584129069) (lf 7584129069))) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 1135009369001033786) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679557) (lf 5682236760618164142088) (lf 1679557) (lf 1679557)) (node (lf 1859763) (lf 1071941381092065306) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165847) (lf 1026930679290298440) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023591) (lf 882782500765073420) (lf 2023591) (lf 2023591)) (node (lf 52232641470535) (lf 5460875833932270125068) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816751) (lf 12617039932) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 155655) (lf 3227907) (lf 999895880608301104) (lf 155655)) (node (lf 122608365609119) (lf 94568469331996) (lf 122608365609119) (lf 122608365609119)) (node (lf 864792845361676440) (lf 16577052686) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6107586587) (lf 8781316788803793485836) (lf 6107586587) (lf 6107586587))) (node (node (lf 79791760605869319544422404) (lf 3178801) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341807) (lf 1112496870838009888) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 7231844330904412749838) (lf 15369789637) (lf 15369789637))) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020201997) (lf 6862963506918730334248) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 1071960077420576828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 7231970434992514236436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590831888008332066826) (lf 10470121500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483379) (lf 806234502379896840) (lf 483379) (lf 483379)) (node (lf 1712209) (lf 7231817306008113594376) (lf 1712209) (lf 1712209)) (node (lf 1135041811574325428) (lf 8191147090228696973344) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1335435) (lf 3293453) (lf 999913472794427462) (lf 1335435)) (node (lf 35736342749213) (lf 116558836432926) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311931) (lf 806234503185203220) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553096569036) (lf 6936714439023520940044) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 1155211) (lf 3522875) (lf 1155211) (lf 1155211)) (node (lf 3154436103) (lf 711654509474201628) (lf 3154436103) (lf 3154436103)) (node (lf 35738356260913) (lf 846775147242684452) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175128805) (lf 122055320911886) (lf 16175128805) (lf 16175128805))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61027123601455) (lf 864783495485456424) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712329) (lf 122053777408070) (lf 1712329) (lf 1712329)) (node (lf 1657386792661942320) (lf 7674566195271317061658) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888187405) (lf 15436636262) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916265447589) (lf 936823497270362120) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 7674584199774221926408) (lf 6107603027) (lf 6107603027)) (node (lf 8523833435) (lf 11006427172) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 4630814725) (lf 4630814725)) (node (lf 864779649745649816) (lf 98967589650476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899919687724) (lf 1112503467102568468) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825364451359) (lf 8191147079233580695564) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31338833158153) (lf 8855220867485170778140) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 12617932860) (lf 106115557171377) (lf 106115557171377)) (node (lf 876643) (lf 8191291195521168441358) (lf 876643) (lf 876643))) (node (node (lf 18143619768341) (lf 3342703) (lf 18143619768341) (lf 18143619768341)) (node (lf 1071953480082833550) (lf 8855337969871575646252) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794255) (lf 5460866824533992112136) (lf 1794255) (lf 1794255)) (node (lf 1007667) (lf 7231916395095520575514) (lf 1007667) (lf 1007667))) (node (node (lf 103914654638221) (lf 107212853674012) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515699) (lf 1112473779751305228) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 7231970428395444469768) (lf 14295916693) (lf 14295916693)) (node (lf 1711436586065756220) (lf 999889283538534436) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 2617368583) (lf 3457315) (lf 2617368583) (lf 2617368583)) (node (lf 55528088969251) (lf 102266661453876) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472885) (lf 882790197346467866) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 6493920524759159963662) (lf 1859683) (lf 1859683))) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 101716168319113) (lf 6420223629252828135454) (lf 101716168319113) (lf 101716168319113)) (node (lf 1859779) (lf 15973376110) (lf 1859779) (lf 1859779)) (node (lf 1639371844128374828) (lf 738671707447132180) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 88520954912905) (lf 3473785) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524526761) (lf 1080973869785677896) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465223) (lf 6936615357632695353352) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 90170691190816) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 125357412778084) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543157) (lf 76973800472588) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 6493893502061884063756) (lf 14430134423) (lf 14430134423)) (node (lf 17114587327) (lf 13153910852) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8781650074967428808752) (lf 548883)) (node (lf 122606218076303) (lf 105563585773596) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 882783600276701198) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794259) (lf 7231817308207136849932) (lf 1794259) (lf 1794259))) (node (node (lf 110511187370119) (lf 3326257) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229436549) (lf 14362083414) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 936847139521822752) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318390243469) (lf 6862972514117985091624) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 936856486645727300) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773255855) (lf 7674728321559367811092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6862900449933387776138) (lf 13087604776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532083) (lf 16577003528) (lf 1532083) (lf 1532083)) (node (lf 1513262256791076936) (lf 6051252706886319079432) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974951) (lf 8781496943784004911136) (lf 974951) (lf 974951)))) (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 131951999451166) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064438813) (lf 16577101844) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135026967093543068) (lf 8191093036038052151308) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 1206980094170578948) (lf 3326269) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766215) (lf 6641584557038233780252) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 98417297113124) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503794345) (lf 7674638246268285353998) (lf 15503794345) (lf 15503794345))) (node (node (lf 2080563219) (lf 3506535) (lf 2080563219) (lf 2080563219)) (node (lf 11142112670088899641358) (lf 1134999473396383784) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 647235) (lf 130849870561350) (lf 647235) (lf 647235)) (node (lf 16175194321) (lf 738675005982015514) (lf 16175194321) (lf 16175194321))) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (node (lf 134702859460773) (lf 999873892053663752) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 103363220307976) (lf 14430150867) (lf 14430150867)) (node (lf 17114833147) (lf 6936768495413189017636) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 3162395) (lf 13221568645) (lf 13221568645)) (node (lf 105563922088088) (lf 116559775957036) (lf 105563922088088) (lf 105563922088088)) (node (lf 95509714830349899516968988) (lf 806234503587856410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 882782497476739084) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 81605370723245044522893318) (lf 3342663) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920724715757726105608) (lf 963856088607408156) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559217) (lf 16577495108) (lf 12953559217) (lf 12953559217)) (node (lf 16846282987) (lf 7231817312605183361044) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188949) (lf 3391859) (lf 31338296188949) (lf 31338296188949)) (node (lf 1450033) (lf 1144008871808598060) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 6493884492663606050824) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 7231970438291049119770) (lf 2056437) (lf 2056437))) (node (node (lf 10537312397) (lf 92367030124555) (lf 10537312397) (lf 10537312397)) (node (lf 2023609) (lf 12013633548) (lf 2023609) (lf 2023609)) (node (lf 2007253) (lf 8191237149027105013768) (lf 2007253) (lf 2007253)) (node (lf 2072821) (lf 8781650068370359042084) (lf 2072821) (lf 2072821)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 936847139119169562) (lf 139100905971885) (lf 139100905971885)) (node (lf 106993846205060452603936802) (lf 7674512145478718750734) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (node (lf 12416589993) (lf 7379472335485979164702) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 1112496871911751728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 10268876937) (lf 3219847) (lf 10268876937) (lf 10268876937)) (node (lf 106114751766697) (lf 630578718045208584) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 5682263782215928414216) (lf 6375989319) (lf 6375989319)) (node (lf 8389566565) (lf 738678304516898848) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 85772107743256) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543145) (lf 936825696293617676) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 7674485122781442850828) (lf 14430150809) (lf 14430150809)) (node (lf 17114833137) (lf 13959299142) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 999902477678067772) (lf 1204357)) (node (lf 7010483411371519295630) (lf 131951865233436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 855787295844221082) (lf 78073312100366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 87970325725196) (lf 16846151899) (lf 16846151899))) (node (node (lf 900803497552822404) (lf 3359031) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412526037914533249156) (lf 16107110512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 11006271524) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455))) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768634421388) (lf 7084360464600666636328) (lf 96768634421388) (lf 96768634421388)) (node (lf 1477224663142154308) (lf 1112511166905303108) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9372026984762365821102) (lf 999880487445512212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618172539877081226) (lf 13087752250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33538930286613) (lf 882780298319126536) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823360118984) (lf 720650711867850760) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023639) (lf 936836688792567840) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409359877) (lf 3358995) (lf 1409359877) (lf 1409359877)) (node (lf 10625756950164884652056) (lf 95668786282536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1112496870032703508) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 107761535320076) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112711552966797) (lf 3440961) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 9297915703657241051164) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238511067168) (lf 936847139790258212) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131956832239816) (lf 846754799969337358) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 14429659287) (lf 3244397) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221927) (lf 6862999537914772619308) (lf 131403519221927) (lf 131403519221927)) (node (lf 876635) (lf 1112511167710609488) (lf 876635) (lf 876635)) (node (lf 1974449) (lf 96767358402586) (lf 1974449) (lf 1974449))) (node (node (lf 103914386186389) (lf 783712106397941788) (lf 103914386186389) (lf 103914386186389)) (node (lf 9002857885867424759956) (lf 1112519958971924488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 122054918258696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816747) (lf 8191147092427720228900) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3293467) (lf 11074183301) (lf 11074183301)) (node (lf 6644080675) (lf 11543707692) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 792718200235491354) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915530023070) (lf 936825693676290060) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 927837190347636870) (lf 3539273) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 92919941079177) (lf 85769960816668) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953526433) (lf 2023494) (lf 12953526433) (lf 12953526433)) (node (lf 7584178221) (lf 6051252713483388846100) (lf 7584178221) (lf 7584178221))) (node (node (lf 10330428900450345598996) (lf 3195253) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695688745) (lf 864790090944610356) (lf 62125695688745) (lf 62125695688745)) (node (lf 8634058124478226382986) (lf 7674476113383164837896) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023651) (lf 8191237158922709663770) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 864785690951942188) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 846775145632071692) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 1071931485487415304) (lf 16443416773) (lf 16443416773)) (node (lf 2089087) (lf 114361021104176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 12483035194) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 738678303241830432) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 6936669404126758780942) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 9371720695450234617886) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 936845487502917680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856897071) (lf 114359142055956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416458905) (lf 3539325) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544936) (lf 806222407751811080) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6375989263) (lf 6493920521460625080328) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 103364830920736) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 95667712540696) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 1071955127001006092) (lf 8120639529) (lf 8120639529)) (node (lf 117661972889752) (lf 5903624713299868942348) (lf 117661972889752) (lf 117661972889752)) (node (lf 17047716080) (lf 130855843250256) (lf 17047716080) (lf 17047716080)))))) (node (node (node (node (node (lf 155653) (lf 16913400000) (lf 8191237171017337569328) (lf 155653)) (node (lf 122606352326807) (lf 138548666662936) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526441) (lf 806232303759261710) (lf 12953526441) (lf 12953526441)) (node (lf 6376087635) (lf 666609715362562060) (lf 6376087635) (lf 6376087635))) (node (node (lf 9740061028098481635332) (lf 3408175) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229436579) (lf 12885884992) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 16577200160) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 6051252710184853962766) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288702989) (lf 1080950779504492574) (lf 3288702989) (lf 3288702989)) (node (lf 56629748359175) (lf 1112496872717058108) (lf 56629748359175) (lf 56629748359175)) (node (lf 110620845065368920025317422) (lf 7674638249566820237332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50029859659795) (lf 3506559) (lf 50029859659795) (lf 50029859659795)) (node (lf 1080969475564863656) (lf 806232303356608520) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16040845519) (lf 6051225685288554807304) (lf 16040845519) (lf 16040845519)) (node (lf 16443547861) (lf 130852622024736) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335431) (lf 3195149) (lf 8191291225207982391364) (lf 1335431)) (node (lf 8191210140077751713934) (lf 95668115193886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 806229005626982420) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980287693) (lf 8781370831999322030092) (lf 16980287693) (lf 16980287693))) (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 7379472332187444281368) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 806241101328810020) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 107761669537806) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189316623) (lf 837761897721184296) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646789) (lf 135803645329478) (lf 1646789) (lf 1646789)) (node (lf 7584210993) (lf 87971265249306) (lf 7584210993) (lf 7584210993))) (node (node (lf 15944730714125) (lf 1138784) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025198314593337364) (lf 135798813409288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131955422757064) (lf 6493992579054663139336) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523849851) (lf 96768029491236) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810909) (lf 936830091722645524) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 7231916387398939181068) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786663433) (lf 8855211860285916020764) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 12013928496) (lf 106115691323553) (lf 106115691323553)) (node (lf 131956697792680) (lf 936826793187917838) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14429642887) (lf 3211631) (lf 14429642887) (lf 14429642887)) (node (lf 131404458745999) (lf 9297996777246626889772) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925325) (lf 1071978769118249054) (lf 1925325) (lf 1925325)) (node (lf 958547) (lf 122056126218266) (lf 958547) (lf 958547))) (node (node (lf 88521223348365) (lf 1026927927893983260) (lf 88521223348365) (lf 88521223348365)) (node (lf 466967) (lf 806225706555179020) (lf 466967) (lf 466967)) (node (lf 1531287650685304852) (lf 7674638242969750470664) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2072701) (lf 8191237164420267802660) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3244321) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 11677728814) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 1112492472388780058) (lf 139100906021021) (lf 139100906021021)) (node (lf 193520556818464) (lf 8781650055176219508748) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222821) (lf 9298239962830412316700) (lf 101716705222821) (lf 101716705222821)) (node (lf 811075) (lf 14899634270) (lf 811075) (lf 811075)) (node (lf 8389533741) (lf 90169885884436) (lf 8389533741) (lf 8389533741))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 11216124826914795126824) (lf 8855337980866691924032) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13758931085) (lf 6051171642093026263048) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 8191291202118238208026) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 1135024766928781398) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023575) (lf 1112496869495832588) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248672278) (lf 5903597691702104670220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816735) (lf 114361826410556) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 1071953475719970864) (lf 286727)) (node (lf 87421577519247) (lf 95667980976156) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 1112485874513608718) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 6051225687487578062860) (lf 8255135771) (lf 8255135771))) (node (node (lf 9740205152083657170950) (lf 3211569) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229469349) (lf 13422559304) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 98417028677664) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 720654010402734094) (lf 15369789605) (lf 15369789605))) (node (node (lf 83417800140907063963435012) (lf 3539291) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009357) (lf 7084324435803647606824) (lf 4094009357) (lf 4094009357)) (node (lf 98531217821732469624815622) (lf 107756837699635) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485287) (lf 846758098504220692) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590957989897477251082) (lf 13087506460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417827) (lf 738665113665699848) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 693629114103578632) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 8781442900588476366880) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3326221) (lf 1071971067906097222) (lf 1597579)) (node (lf 53328528793629) (lf 117658348077086) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504365) (lf 9932529684) (lf 33539064504365) (lf 33539064504365)) (node (lf 119860996178076) (lf 7231862344203410636812) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 1171595) (lf 3195197) (lf 1171595) (lf 1171595)) (node (lf 6912598055) (lf 711654511084814364) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010417) (lf 882803944261713956) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023753) (lf 130851414065166) (lf 15504023753) (lf 15504023753))) (node (node (lf 1677910035) (lf 3408231) (lf 1677910035) (lf 1677910035)) (node (lf 61026184060943) (lf 9298023796645367906344) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399305) (lf 135804584968262) (lf 14027399305) (lf 14027399305)) (node (lf 1974511) (lf 90170288537626) (lf 1974511) (lf 1974511))) (node (node (lf 33537319477269) (lf 16107724912) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916265447573) (lf 1112503466297262088) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 8191093033839028895752) (lf 5704933395) (lf 5704933395)) (node (lf 8523833403) (lf 114360215797796) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 88521290514584) (lf 102266124582956) (lf 88521290514584) (lf 88521290514584)) (node (lf 95509714830349899919687708) (lf 999897533499818004) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 69825364418591) (lf 8781442889593360089100) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9961593097067773902854) (lf 3162439) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339370061833) (lf 8855247889082935050268) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171361) (lf 12617441340) (lf 106115557171361) (lf 106115557171361)) (node (lf 1007723) (lf 8781587005880947834894) (lf 1007723) (lf 1007723))) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071961176731410574) (lf 900814491527741484) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925327) (lf 5682227753418909384712) (lf 1925327) (lf 1925327)) (node (lf 811091) (lf 792718201510559770) (lf 811091) (lf 811091))) (node (node (lf 10805813389) (lf 1135014319085289502) (lf 10805813389) (lf 10805813389)) (node (lf 1564857) (lf 1112477078286237708) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 846751501434454024) (lf 14295916741) (lf 14295916741)) (node (lf 2072827) (lf 1071946878650204196) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3522851) (lf 4764852231) (lf 4764852231)) (node (lf 55528894275619) (lf 105565196386356) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557073053) (lf 1112496870435356698) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 6936642382528994508814) (lf 6913040483) (lf 6913040483))) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416524453) (lf 7084306415907579953182) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 882802288551682096) (lf 1613893) (lf 1613893)) (node (lf 1639378441600843820) (lf 7674584206371291693076) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 101715631349909) (lf 3506553) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783085) (lf 135799081689100) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 7231763262812585050120) (lf 6376005711) (lf 6376005711)) (node (lf 8121131109) (lf 6493992592248802672672) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 1135032463510175844) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639465) (lf 135799081844748) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 6936615359831718608908) (lf 14967038103) (lf 14967038103)) (node (lf 140204578824415) (lf 114362363281476) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 882808885755805756) (lf 77978150488493595035746308)) (node (lf 122608365592731) (lf 109961632350236) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 1112496869630050318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056411) (lf 693631313126834188) (lf 2056411) (lf 2056411))) (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 6641602578041397330052) (lf 15435874400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 936836691409895456) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 6493992582353198022670) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840616371656237060) (lf 3408225) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915728511117) (lf 7084333443002902364200) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 1112503470323793988) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017742) (lf 8191237155624174780436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043492070650799079562) (lf 13087637548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466531) (lf 806241099449761800) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099144) (lf 87970057289736) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 974935) (lf 882793492593016864) (lf 974935) (lf 974935)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 10604183582) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 806241100255068180) (lf 68723570860077) (lf 68723570860077)) (node (lf 138552693850268) (lf 8781388846397831544844) (lf 138552693850268) (lf 138552693850268))) (node (node (lf 1206988890263601156) (lf 3350935) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 90167940005924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175112361) (lf 8191147080333092323342) (lf 16175112361) (lf 16175112361))) (node (node (lf 5838725143) (lf 3539303) (lf 5838725143) (lf 5838725143)) (node (lf 11142328850567662002214) (lf 1134999473396580392) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745551) (lf 999913472794427443) (lf 745551) (lf 745551)) (node (lf 16175194289) (lf 7674584209669826576410) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914654638235) (lf 756690508633669660) (lf 103914654638235) (lf 103914654638235)) (node (lf 134702322458773) (lf 1071931485487259656) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 107761266884616) (lf 14295916691) (lf 14295916691)) (node (lf 16980599019) (lf 7231916400593078714404) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3195163) (lf 10000375941) (lf 10000375941)) (node (lf 105563922071704) (lf 11543511084) (lf 105563922071704) (lf 105563922071704)) (node (lf 106115557187765) (lf 1112479278249050138) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915530088654) (lf 7674728317161321299980) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 96217938911367) (lf 3375433) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920724719606218145800) (lf 963856090218020892) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559201) (lf 573491) (lf 12953559201) (lf 12953559201)) (node (lf 137454927306978) (lf 693635711173345300) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 31337759285257) (lf 3424627) (lf 31337759285257) (lf 31337759285257)) (node (lf 26941189365801) (lf 1080958476622889004) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 6936606350433440595976) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 846761397039104026) (lf 2007267) (lf 2007267))) (node (node (lf 12684861589) (lf 92367030345768) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 16577036300) (lf 1564851) (lf 1564851)) (node (lf 1745045) (lf 8781532959386884407304) (lf 1745045) (lf 1745045)) (node (lf 16980549821) (lf 103365904662576) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 55528088969221) (lf 131953475846196) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971869) (lf 1112503467505221658) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 6051225688587089690638) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 11879653513) (lf 7895981169550786134046) (lf 11879653513) (lf 11879653513)) (node (lf 11953940565910645915652) (lf 98418102419504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929895) (lf 103364025614356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416393365) (lf 3375485) (lf 12416393365) (lf 12416393365)) (node (lf 132503030833321) (lf 806221308240166920) (lf 132503030833321) (lf 132503030833321)) (node (lf 7449731143) (lf 5903624711100845686792) (lf 7449731143) (lf 7449731143)) (node (lf 8389566549) (lf 7674584212968361459744) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030431759) (lf 86871619387416) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543129) (lf 1112503466565697548) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 8190993956846249820172) (lf 14430052505) (lf 14430052505)) (node (lf 17114833089) (lf 14898937926) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1071960072789737532) (lf 1335429)) (node (lf 8191075032088930599054) (lf 10469965852) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004373065261234) (lf 135799216062478) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 6936696424625011425292) (lf 14967070875) (lf 14967070875))) (node (node (lf 900812293645844612) (lf 3408183) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8412526040113556504708) (lf 16912449656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 12013830180) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 8191093037137563779086) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516071190661) (lf 3539297) (lf 99516071190661) (lf 99516071190661)) (node (lf 103365905588364) (lf 810740299956912168) (lf 103365905588364) (lf 103365905588364)) (node (lf 1477224663142154248) (lf 1071964475467087940) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762097385646) (lf 1071938082557181972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 64325255864357) (lf 882803942382665736) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912791199944) (lf 7674566185375712411656) (lf 114912791199944) (lf 114912791199944)) (node (lf 206716307161204) (lf 999887084515278880) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 2483101701) (lf 3490067) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516225564) (lf 102265856147496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 81368558493716) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034719) (lf 9395814412) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 774704907278172292) (lf 3522881) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15503515783) (lf 6420241642551826022428) (lf 15503515783) (lf 15503515783)) (node (lf 11806208974138999439392) (lf 936838890433151012) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 131956832239784) (lf 882783596988366862) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10671546515) (lf 3260781) (lf 10671546515) (lf 10671546515)) (node (lf 105015240155279) (lf 7084360466799689891884) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328519692063621130) (lf 1071971067906097203) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16174948529) (lf 103364428267546) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537361557) (lf 878297595318222876) (lf 10537361557) (lf 10537361557)) (node (lf 9002839869819446395028) (lf 639588116323221516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 130851011411976) (lf 1744981) (lf 1744981)) (node (lf 17114816731) (lf 8781442902787499622436) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221666949) (lf 3326235) (lf 13221666949) (lf 13221666949)) (node (lf 10699552943005363372067) (lf 139649520484396) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 103916399665309) (lf 806241100657721370) (lf 103916399665309) (lf 103916399665309)) (node (lf 1144036915261587614) (lf 999876089399001100) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 927837191354310794) (lf 3162443) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11342766245) (lf 1144000075715575836) (lf 11342766245) (lf 11342766245)) (node (lf 12953460897) (lf 13959299123) (lf 12953460897) (lf 12953460897)) (node (lf 8389484645) (lf 87970862596116) (lf 8389484645) (lf 8389484645))) (node (node (lf 10330428896601853558792) (lf 3309941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62126769446959) (lf 8855337974269622157364) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 8190984947447971807240) (lf 14027432133) (lf 14027432133)) (node (lf 2056419) (lf 8781532969282489057306) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454287) (lf 1135014320159031342) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 1112492471449255948) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 8191291192222633558024) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544902529086) (lf 122057602613296) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 747680011046158471) (lf 3506473) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 88255274414894044227608580) (lf 131953878499386) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401697948) (lf 738678307805233184) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 7231817309306648477710) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 7084333437505344225310) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 1112503468981616688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574767) (lf 122055723565076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416393353) (lf 3359103) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320616) (lf 1112467182413004808) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7449731087) (lf 7231790284410349322248) (lf 7449731087) (lf 7449731087)) (node (lf 112434676557187076642734132) (lf 107762877497376) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88521357615247) (lf 98966247473176) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 1112519959240359948) (lf 8120639513) (lf 8120639513)) (node (lf 14363033752) (lf 6051198665889813790732) (lf 14363033752) (lf 14363033752)) (node (lf 139654890127552) (lf 130856782774366) (lf 139654890127552) (lf 139654890127552)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 8781532981377116962864) (lf 286725)) (node (lf 105014166282383) (lf 86871887822876) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 806234502782550030) (lf 12953526425) (lf 12953526425)) (node (lf 8255168603) (lf 7674512144379207122956) (lf 8255168603) (lf 8255168603))) (node (node (lf 9740205143286557491204) (lf 3440943) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 882793492458659872) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 87970459942926) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124849165) (lf 6420241649148895789096) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768226848834) (lf 103366106071100) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332567638062) (lf 8191147083631627206676) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 720650715156185096) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 84671522357256) (lf 14966972559) (lf 14966972559)) (node (lf 16443547829) (lf 792721500045443104) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 3244301) (lf 8781587035567761784900) (lf 1597575)) (node (lf 1318945) (lf 98966650126366) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 1112473780288176148) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980287645) (lf 90169349013516) (lf 16980287645) (lf 16980287645))) (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 3154436131) (lf 900803494800850968) (lf 3154436131) (lf 3154436131)) (node (lf 17114325151) (lf 792723702357032996) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 9530032142) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026184060967) (lf 9297996775047603634216) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 122052099489843) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 6493974574551758274586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537051025429) (lf 1597536) (lf 33537051025429) (lf 33537051025429)) (node (lf 93091568007182266614972436) (lf 936823494652878856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 103365099356196) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570745373) (lf 936847138716516372) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 792710504929165324) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 31339370061861) (lf 774704905868115996) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 16577331248) (lf 12953575601) (lf 12953575601)) (node (lf 1925227) (lf 999877188910628878) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855780697969049742) (lf 900814489917128748) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679499) (lf 1112519964743286878) (lf 1679499) (lf 1679499)) (node (lf 1007735) (lf 130852219371546) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638229) (lf 1035935127148740636) (lf 103914654638229) (lf 103914654638229)) (node (lf 516135) (lf 1112470481216372748) (lf 516135) (lf 516135)) (node (lf 1745107) (lf 8191147077034557440008) (lf 1745107) (lf 1745107)) (node (lf 8389615677) (lf 8781532974780047196196) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 4764803079) (lf 4764803079)) (node (lf 24741763391523) (lf 131953073193006) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138605) (lf 882790193923776538) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457250336) (lf 6051198666989325418510) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (node (lf 97318121808009) (lf 1134992876326813724) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 16577708126) (lf 1614019) (lf 1614019)) (node (lf 8389435437) (lf 6493992585651732906004) (lf 8389435437) (lf 8389435437))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 11216124835161333678124) (lf 1080969471202164800) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1679501) (lf 78074452492296) (lf 1679501) (lf 1679501)) (node (lf 9224480056518695862450) (lf 8781587012478017601562) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 8053850123) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 76970511982604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104419007622332438) (lf 6051171644292049518604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718431) (lf 122058407919676) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 8191291214212866113584) (lf 548871)) (node (lf 122606218076311) (lf 98966515908636) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638710399003) (lf 882783596854009870) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002650) (lf 84671790792716) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 9740205152083657170948) (lf 3244337) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 99517413499013) (lf 131954818023496) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 135800424022048) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 7674566188674247294990) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11068316686594672459788) (lf 9371720700947792756776) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 98531217821735768159698950) (lf 107764152582212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 8781496937186935144468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85232590957988797898440714) (lf 10604339230) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417811) (lf 1112479277041090568) (lf 417811) (lf 417811)) (node (lf 62128917192777) (lf 7674539163777948139528) (lf 62128917192777) (lf 62128917192777)) (node (lf 991351) (lf 7231970441589584003104) (lf 991351) (lf 991351)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1071978764487606342) (lf 1335443)) (node (lf 53328528793625) (lf 10603986974) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 12013699092) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553096568988) (lf 738667309400621068) (lf 138553096568988) (lf 138553096568988))) (node (node (lf 1269899) (lf 3277117) (lf 1269899) (lf 1269899)) (node (lf 11342766243) (lf 9371657643955939688476) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010401) (lf 1112496871106445348) (lf 35738222010401) (lf 35738222010401)) (node (lf 15504023721) (lf 7231916388498450808846) (lf 15504023721) (lf 15504023721))) (node (node (lf 2080579607) (lf 3424615) (lf 2080579607) (lf 2080579607)) (node (lf 61026049777679) (lf 9371810772940340330536) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 130849266253875) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 6493992588950267789338) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537319477261) (lf 1597560) (lf 33537319477261) (lf 33537319477261)) (node (lf 101716973625493) (lf 999873890375589896) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 8781388844198808289288) (lf 6107619411) (lf 6107619411)) (node (lf 8255266875) (lf 122056797306916) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745649816) (lf 105564659515436) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899919622172) (lf 1071955127537877012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 7231970430594467725324) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9961593105863866925062) (lf 3211591) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10920724719606218145828) (lf 837755300651417628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559225) (lf 16577429564) (lf 12953559225) (lf 12953559225)) (node (lf 8255299691) (lf 84672327663636) (lf 8255299691) (lf 8255299691))) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715618958) (lf 963864884700430380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695883) (lf 6051162634893771505672) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 7674638252865355120666) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894365) (lf 864783491727163403) (lf 12684894365) (lf 12684894365)) (node (lf 1515687) (lf 806234502648332300) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 882780298453483528) (lf 14295916693) (lf 14295916693)) (node (lf 16980598973) (lf 8191291207615796346916) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 4764917767) (lf 4764917767)) (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 98416626024474) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806307) (lf 7231790287708884205582) (lf 6778806307) (lf 6778806307))) (node (node (lf 10134659219) (lf 3260753) (lf 10134659219) (lf 10134659219)) (node (lf 11342749833) (lf 8855193846986918133790) (lf 11342749833) (lf 11342749833)) (node (lf 55531042054213) (lf 882803945067020336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441198141484) (lf 8191093040436098662420) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 10805780629) (lf 3539321) (lf 10805780629) (lf 10805780629)) (node (lf 106114751783081) (lf 98416626425882) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 639585918575034376) (lf 7449747535) (lf 7449747535)) (node (lf 8121131093) (lf 6936714450018637217824) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 1135033563021803622) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825639449) (lf 936825693676134412) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951382) (lf 7231763265011608305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773386943) (lf 122058944790596) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 8781532987974186729532) (lf 1106053)) (node (lf 122606218043535) (lf 116558702215196) (lf 122606218043535) (lf 122606218043535)) (node (lf 105016045559963) (lf 78070023610382) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794203) (lf 7674539165976971395084) (lf 1794203) (lf 1794203))) (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855906) (lf 16107044960) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 1071944679626792992) (lf 12953575599) (lf 12953575599)) (node (lf 134705543946405) (lf 7231862345302922264590) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915460010125) (lf 9297942731852075089960) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 999906875724562483) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017710) (lf 8781532965983954173972) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539944263818) (lf 13087653934) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466515) (lf 1112485874110955528) (lf 1466515) (lf 1466515)) (node (lf 1513271053890756686) (lf 6493974564656153624584) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2089207) (lf 7674728328156437577760) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 138549069316126) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 846775146168942612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911))) (node (node (lf 1206988891270258698) (lf 3375425) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503515811) (lf 7084306414808068325404) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779568160) (lf 135800692457508) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369576617) (lf 8781442890692871716878) (lf 15369576617) (lf 15369576617))) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (node (lf 11142328850567594819598) (lf 1144006672785539112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876623) (lf 999913478498795600) (lf 876623) (lf 876623)) (node (lf 132507191877809) (lf 8191093043734633545754) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805813403) (lf 878294296783290396) (lf 10805813403) (lf 10805813403)) (node (lf 6936804533563976614036) (lf 1071955126732570632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 9127378952) (lf 14698602707) (lf 14698602707)) (node (lf 16980599003) (lf 792723699068698660) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 3244315) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 12013748250) (lf 106115557187757) (lf 106115557187757)) (node (lf 1004422578034032798) (lf 8191237151226128269324) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 783713206178758790) (lf 3408201) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 10920724719606218129416) (lf 9371909845535072895004) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115288670369) (lf 1466438) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584178277) (lf 7674539170375017906196) (lf 7584178277) (lf 7584178277))) (node (node (lf 31338296188937) (lf 3473779) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695688749) (lf 1080959575597514798) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794187) (lf 7231754255613330292744) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 882790194058133530) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 1134999473395925003) (lf 12684861581) (lf 12684861581)) (node (lf 1466535) (lf 806241099718197260) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 936823494653034504) (lf 16443416773) (lf 16443416773)) (node (lf 2072765) (lf 107763951239216) (lf 2072765) (lf 2072765)))) (node (node (node (lf 11208302727) (lf 3375401) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 105565599039546) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 1071955127940530202) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 84671925010446) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (node (lf 12416524425) (lf 774706003769131038) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 135801497763888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 107762072190996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715631349897) (lf 3391869) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607917) (lf 630578722608611336) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302181903) (lf 6051198663690790535176) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 8781388857392947822624) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 92369177608216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120705081) (lf 999876089398845452) (lf 8120705081) (lf 8120705081)) (node (lf 14295834777) (lf 8781289767206029213708) (lf 14295834777) (lf 14295834777)) (node (lf 17114734785) (lf 15972810822) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 936856480001867844) (lf 1597573)) (node (lf 8191210140627843104918) (lf 139648446742556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029082) (lf 936847138313863182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 7231844329804901122060) (lf 14698569883) (lf 14698569883))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412526040113757855876) (lf 7379400274593406222360) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 11006828580) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 8781388847497343172622) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136316053) (lf 3228003) (lf 117110136316053) (lf 117110136316053)) (node (lf 103365704188044) (lf 9297969753449839362088) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027399365) (lf 114354578571315) (lf 14027399365) (lf 14027399365)) (node (lf 9372022478413690945710) (lf 8191291198819703324692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 13423370312) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661720085) (lf 882780301741817864) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118984) (lf 8191075019440519381000) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1693419988264583224) (lf 1071944679626948640) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 4630585349) (lf 4630585349)) (node (lf 10625756967207516225560) (lf 105564391079976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311917) (lf 98416223371284) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701911) (lf 114358605185036) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 918820095354028164) (lf 3547567) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8486285992611741450374) (lf 6641602571436743295004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 1112503468176310308) (lf 106115691421873) (lf 106115691421873)) (node (lf 1080990369708572840) (lf 7674728318260832927758) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 131404458762415) (lf 7379508371979579588652) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695949) (lf 1071971072536854608) (lf 1695949) (lf 1695949)) (node (lf 16174948529) (lf 107762474844186) (lf 16174948529) (lf 16174948529))) (node (node (lf 103914386186381) (lf 900827138327379996) (lf 103914386186381) (lf 103914386186381)) (node (lf 9002857884217955877012) (lf 806222408020246540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 6936768480020026228744) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114816699) (lf 7231970443788607258660) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 102266258800686) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 792718204798894106) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 1071933684510670860) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7600842271574514024582) (lf 3195211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318121824393) (lf 1026906485001322524) (lf 97318121824393) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 13960110160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181475885) (lf 720657308937617428) (lf 7181475885) (lf 7181475885))) (node (node (lf 10330428900450345598984) (lf 3342709) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416605737) (lf 1135006070466150452) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712333) (lf 8781280757807751200776) (lf 1712333) (lf 1712333)) (node (lf 2056371) (lf 936833390257684506) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165851) (lf 107214464286772) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023615) (lf 882782497342382092) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 8781587002582412951560) (lf 16443416725) (lf 16443416725)) (node (lf 14093884496544902398014) (lf 130853695766576) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1122313) (lf 3522857) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 12483231802) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401632412) (lf 10737836064) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806341) (lf 693632412638461966) (lf 6778806341) (lf 6778806341))) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 8855220868584682405918) (lf 3288703013) (lf 3288703013)) (node (lf 8412670172895966150788) (lf 999897535378866224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833839) (lf 130851816718356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026328744) (lf 806225706286743560) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14966989007) (lf 666607516339306504) (lf 14966989007) (lf 14966989007)) (node (lf 16980549861) (lf 10737991712) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 102264782405656) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 806225706689396750) (lf 12953526453) (lf 12953526453)) (node (lf 14362935448) (lf 81373255860236) (lf 14362935448) (lf 14362935448)) (node (lf 17047716032) (lf 846773491667009584) (lf 17047716032) (lf 17047716032)))))))
set_option maxRecDepth 524288 in
private def p38046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2b68569234246bc8d851bd925e25a44c151af8ade15b48d491bd235d46fe8ce8e3ca37b15a48dc91bb235a467472e51bba33a397a8dcc0ad2326005c06c51b5a36a24e28dbc367064646da8d7d1a9235d46de396871aa35f02b42b491af0962462c8dac973111a0d9c19180dca36724e437651b19bb246b46ed51af8ada15bc2b48f9d1f3e46b63f391ab8c22196a8d4c3031fc5467e055919ea34f139c2b280590d2a13ea8d2c0af234703c485551a1815a467e03980d8a33b00e48c3519b88a60e648ccc31d0529465e0d780b6a32b03c430e8194a31b14dc8c6901aa327159c0569191839a02fa8c7c5371f22463618186eca31724e429b86eca31300e483851878a6e45c28c2c79b0f2e197a8c1c58d0a7214cc318862f22ea16f488851818a8614fc8bfc79b0f2e19528bec7310e3145ee0e78254a2f300e404451758ac645d28bbc20904263ca28b9c1a122e545d62b58feaa2e7453c072911490b3251c42c50958baa075431741f98e6a1c6a099c18d031e04cc84a81f88fab1f9c32d47cf8f9e1f543b3511b926e24fc4b8891110a620ac88d5171a2c241c28b7c56d1fe945b63968804a2d71bb48b4d051016d459e26484db07cd45962a0854722c70e5c1ca8034a2c34144376515fa29a410a8aec149046e027c1608368a2b71f1437651598baa17f28abc8050e161ffa8aac9111121454e1048656a2230114888417185ee05c404f515180ba158c2ee84f8a29f029402081ab01654536101820707cd452e1528288a293010405c90510dd51976488893e8cb3017c27e441b8cba152c32c43b98726116c1dd83b90836016c14180f10069451e1c8811908060eea899c3932265451639985a0a287021c417c82f12e220628a0c3d1079a089289fc6a7057d239e473853ca27b230c475513b808a44e683891378b2644d641688b511e544ce24f841aa26314ac2ce512fa0e2209c044881d92c2207287ad0f512f944b6418912b92e624e2832d065074944a605780ad0932050c10d51278baa0762015c5570a9e00ac24d8654882b0e2c20a512587a20f3410d512392fe25f2890c60903de062a88fc0e5031544768859070a23702cc002818aa23320c4461c9731185445e2e884f8a22b062c889d0551045444688680b2a21f1754316510d89e2442e41688b5119544264688961106522f645e88bf12f5441e4b48896914f25fc45347a18f1e1e82882c029003205bc09150e3a1c60e92881c52b0b3544060bc809aa1cb0e243b890e4a1ff05e412750fd8b8e1d9a872c78f07e2439287dc11f0c5923f63c7876f20921e7c87a88fca0c30b3c1e4906110ed43e63c183bca12b0f2484a885e874b0e241d248f792f223da87bc39108d60ffc3c183baa1eb25fc4b150ef87f61e3c877489ba1da0b5243dc94f10f5205e1e4889b102e258c3cf50f387fe0a6a878c8bb12cf25a44b343bf87220efa877c2d50f3e43b643d894f12d543ae1c883ff077543a67b590e78616386a872c79f0746438e44a896484431754094421d843a0f7411050e1847620944b98862902b205445e484b92d2212a86fc9031263253c4984951902e25443a750c1a16e211a832c8b9112b25e444a494d902e226c1e4492b92fe24aa426d065209104de4a7894c805b0fe416a815f10f6253c426402180420064860402b8aae153c05780ad005a00ac01080190cae04dc123821aa1bb1e1c1de50db82f2027a427c5131745204e409884ea1b336ac2898da6a1af146486850d587261e5c3df8766a1a70c2c7d550d18a2a3fca867c5131b6d43361c883b8877b0e441de50cb82e6027a864cfa5061638da863c30d1fa9431624587a908270e2c20950c38a620272860c531013d42fe495897f108d42f613882cea17724ac4bf8876a17321dc85bc97f11f90d366ad8d570a2635621a5c34b07b60d3285ac16f03920952859c4f1215e043a858c25f057d42be46390ad928e210a855c61703290ede1c883b6956f2adc58d842f164542a61c9841a8977121425d83c920c222da853c1c90bba18b2852c0f10329428e0e68059017d42860e2909f8156015405f509d8fd2200a84dc4d9098e0f9a84cc93b118b258446250978ace01540e980bea0830164820509592d2227a849c0ab00b215940605091880a1024129508f86260302846c397027a411209bc139026e195c2ab8034a11702b406d508980860bf4843d071210b0d9441289731119420e2049044901b41c4413880d118a13ca840c4e10d0e13ca83fc4e10d0e012c279507d82d6048283dc04b09c213cc13d9079919221ce4888872a0ef0cb483650758c3a156a827c043209e41c2839c5810e5e167a838c0a5016941be02582c90a2a019c044506d814e033a835c025003a41a617a809ca0cf1794832c74f11fe25e44a948cd92e22332831c7250dd541864bf889aa0bf0b9c04e505d80da033a82dc2ef01394166411905792e220ba82ac97110a5414e42a89731061414649f89111055413e13c904d904e21c64b088708b4b160c06d45a38b4614fc2d2504b8eea1f2a48cc91b123141262d485e4a08f161438e50458f320ad41f350438b12037a820c56509f540fe2438231097540f63cb871120770aec35450398df60ab419a50378bde04ec300503585e60b841f3503387d6109425a42898cda1a8213fc27f051200d23cec78f0f39) (ReplayFast.packedGroup 6 0x45ac8e991690afa1cca3f7c7ef0cb51cce1a9831d14b21ccc7fb51699be2461c02280411d7a45a473851d39c7a46746db51d18fce1c6a8e7c31d158947363f38802a2d7396c8b59187035206c40228f5f1e32407c853c6170ac6429a8e5c7b90839470e27587669c43376c1648fcc912f225c22583370ad20c0c8e18e21035e396c6f8855f0afa451472f51c58abe185c88751c3860614e429b86ed127e244441580b71c7946fe4299018915b25cc45651b5880e137a8cdc5390a6a24dc49f89711222214c415818b000a02e28c5c3af024d447e8b382528897112c44bc337112e3fca80cc5390a6a447a44bc5610ad244c2225c44b066e225c7289019060a46748c38dcd006e01140208073202a3c34291816b82d6026a44bc44b066e0c0c8cd819d231646d444b81fd238615e48e28569237d471672f81a91ec5470e72e81a91ec1225e22583370606466c8da819d2316225a8dac5691cb646d40d491a103fa3d7a8c5c303015a15a4104918b12e6223406e825123770c8c2548366a36b396c8ce8dd6912f0d4c44b51b3863a296244bc569234246cc2bc8897063a1ccc52c51b39cba46746ec519b866e0c0c8b590a58ad23b7e2af9130912f46ec6ed444b866e429444b844b203640642b08579203a15a48a2444b912e02b419b835306063b7c0ce91b30962466c0d6819d0a6e473c78c86ed00aa03c430b893d0332251c20688af08960e6411051b3815a3e6c8cdc56122ef02fc7cac0c300ae0c6276fc337112e0c0c85285371efe12c476f81db22ee466c7ca8561015a15a4431888d04720d9c19185a10b4a005c03980bf236615e40e087331ec546ce6ec8f6102a206e478d519b912e3b7c0ed91caa2ef12c418180ad0a6e1bb449e91c3128e3d7c457844f081a159c0e086170332006c05f4edf9efe12c476f4f9592e646ca76fc3032369225e7f180ad066e14dc1818897033a388425891c5035e06b470286ed01e2185c49c893d033225cc4a3840d111a22bc225836907320884027805b1ab20b247174e219f3638840d8919d230e3b7c6cd80451f2a45a6273852322a1225e181853722d212c48bb81db112e1bb42588569127225cc431888d04720d9c1b483232392466a8dfc7332207157c881519b829212c429c893d127e251c48888af1056114c05b83991c2a356416481511c5e381402d80f1037a04828b5c5390a6e45ac72d5177860602b42b48537231625cc446836706d20c8c06f8017004a01cc37682c106060d4c29c893d127e251c48888af105602dc6ac82c9233638ba44bc30322d2429418185370dda14e449f8911105602dc72e81df112d429605683370ad242948e6819d22ee3e4480c8561213e02fc7868017033e03641098f54a2ef47340ce90a5066e46fc10991cf0ac2427c8e89177035a3b528e8c1a3034e3b7a8e7cf9b03463d7a8e6cfe3214a0cdc2b491bf03b6084c8e5918f1ebd472e18185370dda470e29c8535126e25c4429818b01ca02b484b8ef8a37f0c0c8df84b1236b15a429b86ed015a46d28dfd0a5066e15a47cd918f8ac244c2852c0ad231e06747948f911ca206840d58f551e1a084c8d14f29815a429410991c51e5206a471050a5833a46fc71091c5035a18748528e04a37f06740d781a903623ca48d18edea31f14e429b918f1ca20c148b5518f815a0cdc29c85370a6a0c0c8b484b1231e076c10991cb1cb638543768937127224f44b88973128e214c431888d115e062c11c836706d2114c07080e506460e6470291bf238635628dfc149059246fc71751cb860614e429b916aa38701cc2d251bf80b6470a8c7c303231d46be4a388aea31f02b42b485390a6e462c4b9888d22d212c41b3832301be01cc8df916b1ab145a629c918f22d238828cbc8b510590cde19b85711d4d46362e8862ca23714e48cb4337a35e15b419b82091fe90cde05691af03b646a42b68537066e406c7c882130dda3d5449b897110a646346e6911b1ca201348e5819d0ace02fa88dc5390a6a068488d518d8a6e1bb449b897110a615b480d919d1ca2472c0cf918ca39715b480d85390a6a062c072918d9e1a1d06308856703a6443a19bd1a90ada15a419b8f9d231a12c449c8973111a0d9c19187411bb24726039908a8e830cdc2b68f9d231a24f44a384b10ade46a449c8973111a0d9c1918369115e218c694902f015a46bc0ed8569233a0b2472e8fcb00ae1d040ce81a3035a3d8478d821101e2185c0cc841d0f821cb48e3c7e30e351d0611c8453029205441cc8f1b03a6175409543378e820cda425c94710cd0cde8d491af03b6084c7bf84b11096068c19b484b815a15a429b8d8d0dda01cc49c80db12e60c8c4468366866f14dc19b86ec87db25c44454337896215bc2b885390a6a24dc49c893d12e225cc4a3885310c62234457818d031608e41b3836908a6103c07280e905460fb419b815d1096221a8e2c1af034638528e1c5d5024d225e29c8535223638f23a0d1af238615c42b791a90a6e1bb42b386110426076c49c893d12e6251c431888d115e3dfc258836706d20a8c16682c90e8206740d181ad0c5a175476a47418472113c2298151029e0e2c245874112d2221c19b4741913e225c1e48741074d470e8d491bea35f15c42b7856d0ad246bc76491ad1d8d47063968802a35f15bc2b68569235e406c8d6901ca35f)) (q (ReplayFast.packedGroup 6 0x44443c5c5110d89169e3968d3b1a7234d42de8663122e25a43c589550b4e1d3a8f3c5750ad616647fd4337866e3f8a8f2c93912e623aa8f1c82b1222224439691bb900246ec38d51e186460d9a447c0ad235a0864447483f9036023e4b9883e811b023c000808ca3bf14ac2d151db87ba137a8e7c4e723b618aa886c0450a7214cc318862b033a16f488680b8866f429419b46238c2e0d4c29b893f0dd619f48ef8623239d477e273863509fe01740ec51dd8ba218aa3c5c6a5100a137c1e583ff0f161d9a8edc5db0b9a3b5246cc96911b147663f387faa3ab258442051bf8fee094a8dbc967122d24064b48900a3630ac41a4441d8726107219bc3371fe5460e0a89019230308e47cac85312e221822ccc7e70b1b1cb43fd43378ada15c42cc80ab066e1f141a985670b1a07348b78ec71f2a464a8b7c6110c6116362c6916ea2d301cc026809ca24f23cc434c8b510d116362cc85670ade15c419b87c50ad218442c68ec9108746b43f386310caa07040a1821b09321ffa2c6c56f2352166419b87c50b1a076c10c82130ace02ac1a98569111e210a76ac8650ab5223e30887e70c5619543cd85b30ba61ffc26f83cb10ca156c275876721521f0a432c6d30da21d9a421c6110ace3e7c7b184b1034618c40e98f1d2032214c4b8888b10c20da411c82c1029205446ed8073009a02622c6c3370f8a16648d48569235a15a42b7856d233e46c4308856701563e7c25886310c5606740e981c10b7a3c747b1815101ca00ec0878841108625844a3888f10ca207c1b382410646163406f8061010d388605680dc942712c411e4599866e284c2cc8e2122de3fca710c3030f8a14e429a86110c6218ac0ce81c9036e16f47108e5b1e323b547af4e218c220c0c2b485390ae215bc7108df11d9239fc73880b710461f544b881db237d38862b783031c413b5605b804101ca208c413897112c2214c4208ed49c4315a410491a10c2218dc29c8e21236202dc01c8823104e25c44b08853108246b429c85351e3a3d8c0728ed5831e10c408945998b323b548e950f3a2ce201276ac30323b116665098ff30ade15c42b18543060615a42cc8df11d923af43ea804503b608048388e7f104606a44b8885320321cb473881c9143516662b785430a8e15a410491a101b238840118599033a06a40d8824d032a05bc76a4f29802e00948794e218faa397a2ccc5690ade18dc10491b10a8e0c0c1a985390a6e02dc4158911127e2244375867d0b320d9c1b483230582037c00b802521e646b47104599860614e405b882512e6206c411897110a620b445a88f30ad2082419b86370a8e1f14256842b09563ca406f8061235a1662879c31d0531166601c856f0ac6408c2cc8519058a0222794c539016e208c4b88853105a22d4479882b1222224410486370ad20c8c1b282c5235a16662b785710ac6150c11385390a6a34bc6999023026614647b18599036e460a509c303066e1f141a985690a6e284c8e990f31cb63e6c815911b096215ec4158ec5122202b449f88910dd60d9c1b4867d06460b0484580dd002e00940398dd705923ca47e450f3a3a60c0c19b87c506a615a429b85710ada3e747638e5d096202b488d882b122224fc44886eb06ce0da433e83230582422c06e8017004a01cc6ec82c91f963ca68b6829b09320ffc26f4a1589ce014c29384fa94273fcc2b88a150ade18445098303066e1f142b485390a663ca47468df11d9212c488d91ad104a18ac0ed89730b7a218c11e85d10b1a444475e4f298ae228542b7861106060cdc3e28569015a3dfc87984b1223620ac412891112e62244431836706463ca406e50f38c22397c8d686310c56408610991269e53076c109823d2306449c3154a13860615a42a28a130ae215f42bd8e5b1f3640b4815911b096246da509c5630a8a151c18183530ad214dc50991d32042396c7cd901f1d8a446c258882b122224fc44886eb06ce0da433e868706460b047e4872d1e51408618183530ad214cc2b68f9d1d8e397481084b122d2446c0228dd910561464488880d112219f4343836706d23f2c396832305823ca638d8a8301b61fa426f8017004a43ca509c5630a8e0c0c1a985690a7214dc29a8a151426349472d8f9b203e3b1405b84b11056244449f88910dd60d9c1b4867d0d0e0c8c1608fc901ba036c0ed82190426085c00b802500f63d7c14d917323b63c62509ca13142b3ca474681af1be1284e19b85430f8a460450d8f7f0ad212c450987f70c5e286432a858d0be228528c0c56f0a8a0c0c2b4853923023a346f88ec9096202dc8dbc7e71056244444891b6a30346042b785630a8e0c0c7bf84b123b247528edc39107ce0ffc1d78321149d47661a9831d0e5a29628ebc31d149d47562b485390a6e397c6989023016e20ac488893f11221bac1b383690cfa1a1c19182c11f9a037406d82190426085c00b802500f6076414d83af07cd45a6181856d1f3a39740d780730ad214e429b856d1f3a397481084b1016e20ac412891112e624fc44888630dd60d9c343832322d23f2a8e9d177205a15e481551778ade15b4817516b8ad246b28b4c0df00a2076c11c823d0a62457219bc3371fc5225e072810c866f0c0c19b444b8abe167219bc89708960cdc2b080ab06a607348bb4337866e3fca399c1490245112e44b844b066e) (q (ReplayFast.packedGroup 6 0x474c2b98575206102d628083ed236615a4056820901b201e403d806123421c8429c8611235a46e48d58657230a446c3f585e10aea377c69f8e6300720f9c18180b5212220b487988b50f8a14ca49cc5310135219e17b83e68a0302b41f687210ad218448d991950fce46b48ec865504261f4c280819d1be6169c2b380bf003e156a2d3c867035e169a433ce2303523caa280d1b3232a0c0c2b491ad03b60d4c1f6872123b21f1410987e722d618dc2ba821914ba47047c08567015a425c30886550f3642a410b897d0632015c05f86270a0201cc8e4834319be0f9c1758099080e200a280c3030a6e466c6c78ed700ce054401d823910c6219c4b989471272207c37780870cfa144428a85011eb129768548353063a25f65058a5d149a189c3c8848d0fc2294c4be8a5b12fe1dbc4b1879ca38312c47c051bb873e044a452c3c9117e22928d9c72907d921564b98854a347101426f50838c021b1484186ba927f1b1436186750d5114ce29b85331282234c377867d0d8a1af4288893ea33712c46dc91831df546561f6911b0ad615d47fd4df38f3615140ce862d0b6617544328df3192545ae1f687291fe5445e27385630a52014c88b511b8e4a1ca4816510d89ce157427c50b3860a38e2852c81b104b25cc4125025860a46ca810c5bd0c013ca6273805f09f53b5605791949ce718443164d418a5e168a69cc7e9068a1c6a449c4991126088a69ac40723b605fa610c4b123ad107e1c9849f083d24fe34d850c925f0e4c20f489387a2137a448c5d50c55188e425823887db429406e433789620d9a06ec3370ad603747f241338d2a0a6a06ec33707da037419b85730ad6188c09980dd0ad246e2429c969125d04ce06e83370ae615ac099862384123fe2099c33701ba188c2b9856b02660674056916b1cc206a40d88f6523463c7a420c8b5112504ce2b480dd23420cdc2b586230ae604cc8b58ddc82670cdc06e81330ad6188c18180ad0ae615a429c88411cc234dc69d919d016e1f14415891111220d9c19180df00f601e439690f2908345ac3114133866e03740568623060615a48d0813289571f9c8e041338ae615ac2b48133235a3772099c4ab095a12a42b9856b0a7245ac730919d007202dc3e2842b10462094413897112e62584429881b108204cc7b281b70c2e18bc855824f0b7a03840788149021e3c7a099c56b0ae634e469a8067044e15dc29c85350266063c16280e5010a39cc78f4623815a15d42b9856b1cc640c4104893f033a06a40d88622927f14dc2b585750606398c2b48573206208248d08ddf007241c44158911127e1bac33e882712c2210441289731036208c4b8885311224674056835318420d9c1b4832305820b2406f8f291fa134f62d98766984315cc2ba856b00ce34f46a082270aee14e429a84a9095a10ac255843d184204cc0c782c501ca02147908e73829207241274c219ece06dc855824f0c4603840a4810c81bb0cdc2b580dd1fc9254e4a9874e915f01540dc80f10251223e3e285989087009414c46239ece468c79045a78346385a1f6c56b0aee3aa206ec3370aea15dc2b9856b0ad214dc18183ed0dda24dc49e8971128e214c45785a70156159c06e8c21183e3b2c7668e8f0c2246b425881db0e8239cc0d69019089e3a0420681c1033218c401880f90fa63b5206ec6230a6e0c0c376893d128e22bc49c8973111a218c49b897110a615d42b58569108603748d681db04261d046f984b10ad20d9c19191c9111d37ce0d181ad1dad223e11c888f1dae05446c7488fa0323bea06ec4b10ad214e429a836706d20c8c8e48ddf05923f4402b80dd03b6084c7b381a32306062c22982391e4203841cc814903a6048206ec0ab01b9210e2ba856b0ad23e8c8d681db04263cac3a08ee1034e40622d3c53706060fb4376893f122220ac19b85770ad6210c2d38df322363a3a421c5730ad6398488d8fa08b4f0cdc181853707da1bb449f89111056169c2b58569235a076c1098843223638fa421ce231e5606a48cd45a78aea15ac7d1911b1cc50fb619b85750aee15cc2b585690f8a169c2b383ed1d963b34308884287db169c3e2833707da188a3c5c5731ff1188e2b9856b1ff10fb62b383030aea15ac1a985690c22223c318862b1f4606740e981c109623c847b380e50b7a15d42b583ed1bbe188c2e8902687db15a48cf91c903b60c8c80c836707da214a311c0490a66054428a90b28b4f1f1419b85750aee15cc2b585a71d96166476645a7866e478c3e487c70f8a0c0c2ba85730ad615a40569021206239847d084b1035e446c4158825122225cc448886306ce0c8c71081db047a1cb42b9856b1cc222441b482c106ce0c8c29b893f0dd634ec69b8575206215a42d390250c46473a2d3c67d0ae615d42b590310cfe1e2c1a985690a7214cc88691110aaa18548dd87190fd2169a810c3530ad21844318862b111e4084731488f911e084c8d650218ad23e8c258911b1056244444883670646408471051e38f8a0c0c2ba85770ae615ac2b485390a8a479c7658df31d9a3a3c3f381af23c602da8f3c5630a8a1f243e387c5060615d42b9856b06a615a429c85370a66479c8188e61204a3e8402284b1035e41c44158825122225cc396893f1122218c37591bb06ce0da433e867f0fc61fa419182c11c421c640ed823d0b4e) (ReplayFast.packedGroup 6 0x40d426b8382a4ab0b248975253893a246a925d24b0165494685280b2a49f0bf4837924da14a462291dc83110662094461881d24764622925c827103a021a924c1ef0199491e0398529220149164188825016d490e41180b8a483201440189318f661fc2250c4a10f7e1fc2436c93110d948fe06c807907cd487e2be921e8a7b216429e523da3ea13c242ec5870cb5175e30488e710ba062a2e4c5c90bae1d9a91dc0450a2a20b413884f2a4730154094523780ae0c4c05e523585de026290ec72d12ae1f9c90e52338fce1952918c13d028200d2917d057019948b641880cca4571f1437752298cfe452a83ac58520e9489e8fa84f2a44b14fc05f52238aca016405f522189ba094290fc06320ed48762aa8714a39709848e5521b8a62180290cc9211259485e17a8382a42b1a6c909c5e10a1d484626e87350705483e35387188d2f1a3c34b8766a41b07cc452520b82aa0212904c69b0fb61c0a903c0f10329481601c80b2a407158c02e85dd09fd48061a0908aa3ff18244b851d380c603320b6c16302da0f9a8e5c68d0d4a19ea8d6c34123071624710426d84da201a8bbc06320d922f645e87caa2e703c4091515fa0e20004836514b84ba21b28a4c65b228b1efc250841ca2430cb482e511583de2554888c00b0199428e0178120a11f1b24196870685e318442c2865a85bf0b7c17883e6a0c3018c411905720d941262b191faa06f247c3e548e384ba238a819c03920c134e6056915e94bb0294888497f815245ca4bcc19f230525de0529148901b011440649738f3640da4b8c041222925a62b590a292c315ac52e495f860642ca4aec4e123a5256e2c0914492b3162469c4171809e05c24abc5850fa91fbe2c287ee92ab02a489049538f26452a4a7c0ab211d0a263c982888d471e4c35146a18f261a82278c4e109e113d627084f489e7138427945e58f2a17924a1c79520911e7e3c7879e8bcf1e542f347df8f221f7a3f0c7910fc11f763c887dc8a1f138c2874189815206220c7c0a9031d0636054818c8a0f138c283450d89c61432285c4e30a15062e054818a81a3029c06843a987120ea21d1c38907450e9e1c483a68197029c06540d3814e034a066c0a7019914262718508924f120c81940b3814a02ca05bc0a5016d02e605280b892370e4c8e545018a0223962b59176917f16148d6483b917e20ea455c8bf1155222645f888890ff22fc43f4851917e214245ac96911c921ae4b4886a902322d440848b3916a22ca43ac8b510e9217645a885c907322d441c490992e62422450c973114120264b9880890df25cc43748df9236237a407c91b101d241648d890491f7246c47d425d929e0972492c94f124d22064a78880924325e44a948dd92f2237248fc97912ed24464bc892481db25fc076488392fe220a485c911121522c648888b091c32584470480b92c2202a468c96111a122764b8889c900f25c4403490f92e2250a486c971121d1df64af877c921725743be490992b61df23a7c9590e9d23964aa874e91c7255c3a74673924219ca470c91f0ce5183e486860e91bf242c30748dd9212183a29ec8e30a79228e470853c9143237c29e489f91ca14f244ec8dd0a790f2645183c890db22841e4486b913e0f2241ec89d07910976435825c907721b412e40ed907603b2407c83d01d9005640780149013202400a481190220052405c80b0029201e4038014a3fb06cc05f8543032941762bb80a720b947ee02984fa8cb3139c32c50ab815e42aa0cbc0af032d064e0578192833302bc0cc419b815e066a06bc0ad01ad410e056904281bf02b406f4421872610823f8c7970fe1065605781948b7713a42dd40c38156030a062c0ab018902f605580bc89f3139c27c40fb872e03ea1ddc391077540ee3cc903a8d531e64354467b89d619ea27bc4e709ed13fe27384fe89fb139c27e44fb89ce13ea131c39504c5036605680d88b4b02b42d240c18156030205fc0ab017d17be3cd85ee8bb7139c2ed45398b1214e28a8c4e722a147e62c191a0a12f02ac84b504189ce41028fbc5bd0c59445605281a501ca445405c51f59186206a8ecc4e123b213c22edc05f0ac6176c34b84fe87db18541f651f38ac6463206dc0ad216a05bc2ea84d7049a453403d833901b647c629f854b0c5947be19c90b0a3db1f1431751eb815a07f48558251004603d426284d701ae47a619c83e6929324444a451e78d161a443b351e38b0e18448a9426984d204328edc58906821c628ecc107010d028e29880a2a3af016c14c40cf80da029c271881b1062233c0438089019a033c2848131091e0a8c83051d3808a0c2c343880ca39f029c40d8831010e03340a481db0499470603a91c0a147029485151c180ee0f9a8c8c0ab0ace46428d9c6c90e0d41868bc808707f241828cdc7c50c0618aa8cac5850c22195a85dd0bb059d45ae84c86eaa23702ac2b381cd009a02fa6f9c513008a37cc2ca50a38072428a410c8b51041428e6f98a5ca123158c05590a29e5717840a485fa9be723ac41280b294bb145c2ca497d86163e9a051c17905ea028605080170145251e27385630ba2017c27c482d80ce45e23c5c4a910050bb62f69166816b02d48d98fe4853f0bb41f34297853e007414b4539815a01ec1a180da8a6708341f343ed8c261d9a05ac3ed016a1ca43c5916a8a03)))) (q (q (ReplayFast.packedGroup 6 0x2476428891c8f6f18740cb415f825e08bc0af47b58f6a1edc2ad537389221f729b8c345040e38829b7c5130b254db627385630ab54dae2b381cd0c594da6270851910194d9e3b8879e882b1eb420a53658f4a1f729b1c489096d4d8624384b6a3f715748fd447588ea451a20fc191083d4d7e1fb879f21e212da29bc53711da1652995c72912c14c162b88595264641b2945c0a703de182498280cca103209c41288c521024a2c279531b8c2216142ad52578086411e1859070a03b1f9c823501ba636258206dcfe52656036c6d94fff86260312684c4a70fe1036e06d92570ad215ac2b6856f0ae234246838fff2036407475d87310682388429c8219042e40d41f384d90705495e92b8fe2a6bb015c8c953578c5a18d430187c5269f227449b86eca4af144492b934f26ae3f529a7c067007e232c461882125024d3a9adc85312021a843a685e4a69f4d3c2ea8ef4a6b3053c9515357807e42047d3894f80ae253a92bcfd50a22495a945c0671036233c04380890a160fe4952525780ce00fc6678ccb1ef6073491b8fa72102231446188ed239e258475187210e46495c7f440db81b64a2c2b58fe2a6ab1cc43f388bf0d7a200c10b86a721354a2e9458e38a6a748644a9528ba5163f8a549ca93240d4a2e01f851125154d460339251007e138440d88cf11d6021c2848593029e198411980b314ba209c95188c50ef213ca945c06724a23bd42ea934f104a02cc0ce81a125163cf29a7c0671036233c0438509269b05247c8c5e10bf9036e7ea8f9101b63f8a91dc20904a53326398925681b7036c66450bf82b642fc4a940db8baa019c01f8e39199e332c7bd81c902de036c3168635024a3a8c30b86150c22184c3c18f3d1fce1d9c0f780cd106248ec4128fa720e2016c174868d04c20bec14c51eb836e47aa9a5c1b723b3185c3164cc98a2238e477a8cc91ef533362aa862c9993019c8ec89610e4233346658ccf199200fc4ae87231fd2495c75180cf104a230c98793498dc613ca8ecc03f11d623b441288c3103a4764059534780f2426a9a2c1dd245d4d0e3cf90f109694d0602a81d301894a0601d9280a67f06e4903533d8f8a18aa99dd31f0b254ce630b8198a66f05ec0b383e6a66b1f1431852338b0a48ca999d22f10314cc612b8808a65f202c413532d8b0e082406c532b8a4a3f82994c05f264f1a5427f532589ba0952991c83911e548b6072922ca6430774066487590ea250298fc82111e54c760339251807249427c8c5711f214c6e46888eca63323c42ca5317a0a241c298ad13520e1175e07285d69f2315ac2b6856f1f2240747ff8ebb20364c4e10491ac90bb082442e5311a35a0d048a684d705ca0dea987c04120e14c3682b888aa61715ec0f380d0a613008c04f53078c3a088a982c83911cd4c0e01f85770a2a474c88cd11909e53b561098ed4a5d31e1c974530181de0f9a97fc4f31192232c439882104f24bf60068088a0df145401f906e927305cc49c492f8f7224ba44fc2ff113d4bee2ec8126913f1b2444f92cea0f341e413c52f985820dfa97bd1e925eb085c06c506fa0de1a1c91352f380aa159483a489f8cba227a978c04b0d0e13d2977c06d0aee0332976c53101414bae1f08222a5d30a4486650758a4a41d2973c52522a1467e8cf84a323914b9619680d0a5c706649438194a0ef15f483b52e18ace070405f52df87e21e7a96ec3e106914b6e087800b010d4b6631692d78b7a13c254ac0e525692a4e24f8198951b2a34549850315294b563828949106d406601d80632502206c40c885520ae4062969c1dd23a548b605484e300da0774404922ca5a301642b285d10a4a13e2967c68720c71b24831486785c6219a966c17d02d20f9a8f4c0d923d2422a965c40307754b2601780e105360e6408652c786860d141f352c5842e08641f351e9894647a282fc05100e6417a961c1bd258303c40cc47c18ab606643e0841ca57f184431552bd89f213ec95dc68b0b914ae6070801102520e6413d4285850a00d295bc3cd043d4ad60ef92b38c12062a134c269100d49460d592512501462e0ba918aa5630d1471052af8b120362956c07900f60f9a299c2110a654aae305860d25531714953c8fb0e9d4a9615290bb12a54a8e2d485e50b8a23dc47f50758bb213e27cacf9504750b564a6887705a91c7e43290748d571c6c355871ea54305d40b283e6a53f4a5c11d929d909620d2865c04f219545ce0de9172a537014404d52978af64a5a80cc1dd2032033294cc0e5021d4a5e0f380cca52b03c402785d502e6048a949c5e90b754a46036857703ba0684947c0cd20b202ca946c6c90df61baa83ac0af20e94a2e30b920701e24a263198199250f127c48d528580c6021a941d27101654a060a88086a4ff42b4414527d85fa41c2136c26d022525c60f78970a4f749bc82e523580a248d293cc281006949de0908789024549d61048587234149ce2c48539229a4682900c589240149c688584f2a4df20c44129070a4db1e1c1df526b81ca06944aa52698a160c8c34d8718a4cf19f427952658af645da931c2c1011149864178084a49315ec924525f805e0a62926c2fd0592493441651d7a3ae0eea095c54b23e50496095801b024949768c490a522f1496e17d9070a4b307f406f461f8c3e1d9a92bd1ad068214e41038203229a) (ReplayFast.packedGroup 6 0x4e12a14c0590ba250a2a6ac57b01994a7e2bf85a08e3b01cc900471783ce4a7a2a6c71d0a9a1c5aa69c0f103251c4e2f686568e1f1c3c389855aa9a319040b054cf8f12047c96554cd855a1bec14454cb87f61e7aa64c3fb0f41531e45d89670f4153163d68412a94b1234a5254c38f521f2aa60c143044952fe098815aa5bf1dc496f54bd8ee24d0aa5dc49d068d52e63b5879ea96f1ddc1d254b587fe52ce3c190cca96304640ec54af86163eb2a56c2e7053152ae3d287dea5bf43c496f54718ae248be9179204a6bf1f2c48f8964a21715f4a385047808a411c88592f0a09b413413d51298ed64d7a2a7c0af015a08742ab854f22521fd432a54a98fae18c2a53c7ad0fbd52963d686450fbd527ea4f818a90d701a4035886aa4d315dc93454a388e618caa50c86b110e0cd2a4fc535019952768918876a937207404248a3918a228a4d2c9a7134a00d28fec1fd036647f405f80230a7e0362a4cc7eb0416196aa4bc0d1261a0d9aa4ac36507e60d9aa42c1d72909524e0e080c4a9230e7c538527d808649f2a47c7d329055236308857f0cb5522e90f832d29114f4e82b93d292f3069c0ee84b102a225e29fbc57b27ed52269868364a90f45bc3e887d9290d521602b9484a90f184431685c7253b1d9c43284eb263525e64bc8239253a474aa42c3170189063e072808f10aa22b4087818f089e16f48cd54838f9a1d9aa35c0670a2e51ac4b051b98b0e46e2a40c7f904a946e610491b8a8ff100c1db547d85ee0282a38d47120d951ee0808808a8f3006c062547780d20784066547582e60282a39c25100c605240ed9333a666021a421c017108551c641b89490e0d51be2ba94348117022c41f810ca8db15c4031859528d74c7c04454698b2a4c7c8bc54678a2e258498f882c8b4b01cc2d25085a10a02da8bdc4d122f551962b381c1281907ee07a81fb0329518e20083b6a8c30ec414a545f83763b52a2ec2db04be0a52a2dc56d0b2d45d68ba8594a6a315ac9a843a787e20e9aa2cc2a528af19b4351517d8b120d048be545583ca474aa29c56f0e46165a9cac57727295146413881d104623340338575010e3cac284544f8bc217ea794c55d1e5151362b78594a897260c3ef526980da415c466926920d9512614c829704c20ecc3b3544789620da2a22c1af0171510e8f286eaa88300fc28c84f0a71b47248cfd19f271950fe02284f0a87b14942e893f2a87719b4366921905114e56466905700da4e1406685e1272950e62af859aa86f0cf419c9337229a094aa1ac0670a1550ce3e286e8a8630c14838542f87da18aaa16c19d23ed461e1829186a8570364129807900f6459a889d11301650f1626582e50709058609a894282b305841e28158a853159427c5427808202cc89a93aea3b307048ec5425829217f2a11c1a9222913fe02c84fea843018c2b8933ba676021aa0fc9730bf150760338515010d506e16790ed0f3d4d9e1d3889526cd50662d485c4a6cf25949b3541784221072a0ac82524b5504e89b80b2902f0b1440b541180c615c48e9882f27c9503e0d09378a81b013405f540b8a32164aa04c57f0b39501e39e86c4a80b15bc3938594a807158c27f54018472076c821418983ba06229ffc05b024e00bc14d4427884e29b29fec57727094fee4f98a0f0212285a9fcc5710b254fde0f791d2a7eb0c1c05c53f38ac613da9f8c58301b14f262b381cd01852d160ea81249687159c0eb80c4967729542c78a508d2f1a5c02f84fe9593018c999808884430e441cb82209583039402093c9031d2afe1c88ac115922d0c21b8abe95932b04218842f15912b061c98391168a2cec2228ac0a7ab0e4c1c893d4a7df1f4c402447f839e11fa9f6d015060640029f5c13904494fa601f922727c94f1e08f93c69113222449a53e78392177402e8128a7cb146401f8086a7c7011483853e18ae241b28a1c063228641b29efc06300ce30629eec72d0d894f6e3eb8320a4730e441cb9238a7b3073c9ebc7d70c5d4f560e784d50fae11f29e9c8e90b29445682a90570af6445242cc85911dd4f4641288eb0b294f3e031806d1ab14a0e0229282a79b04fc01a53cb80a20a6a9e4c859105202e29e3c78907793ece186830b1f652b361cf81a715994f161ac82a309754f0e2b880d0a78315c42ca53bfa27a16529dec04909e14eee2ca804926f54ee618282ff060638aa9dbc77125bd4ed64538974a76714c42ff53b1808a447427853af8ad616529d6c5550a964eae3cc87970e294ea60318088a74f06a405b53a580b60482406c4e110194e8e03e9162a6330d9c06e915526314e8682b905c92ab414c4aa530180b60494091839126014e7e8e0809ea73b006c00b8146a7371b242b7889ca7331ca42cb522f80c648bc41141f98fce07e29cbc3050e4a1bb29cac1db0cad4446888818aa727013404d5391904e231427885bd0c5d18d6036850a8c5f18bc2a18634a033067c80c538f83420c1405b538d8136027415892cca717160c2ce538983ae0c540615161a2c202e29c3c1b721554e160368508a707135412a53818072018c8bb80cd22f2021c247812f06aa0a8c819537f905620dc8388001019947b60229071104a23ac41388c50a8613c42ca85bd23da461a9bec0670a114dee89e84f0a6f301140595225809a48948e453778eda1e729bac08321dd)) (q (ReplayFast.packedGroup 6 0x41fc025868705fe231429b916aab831b248b545918ada19842c855bf893a0d22a71c6530ffd2d161d88b44a947068c5094cdb8a32144c5d241bf837e338c2898cda837f538c0df95b1294556f6acd8515205a4b3c7e4554d8b0e084caa6819aab774b3c7fd559b9b564b3c6ef41bfa9c6337c0df54e3ab56538cacd55b19752145469054e38a2214642898ba30ec61d6427680ad00e62fa4026916922c60bbc65986990d0e26a2a51d5b1037e56729a7c6c90e4a4d3a459c4530dda22cc4a052b98c3a52148a49592a513215443792b92569215e0a88a9510b6215c439881d29c522be45781b90ace185c9a094a3251156de2ea9485251156767f985151b71563eac787cd0fa643f48ec54938baa4a228cfc567292506fead885112b6e01348b4919f271a0bbc2b4853f0b0e16240608073127206fcace55b983ae3f92acec4e12b7256ec7c4900f20223c14ace8f4eab773fe47a18ffb0152227e304889eab733f447e78f351eea5674776489f89c2227aadbd5b11c7d56d617186a70d8556ce0e193d6ab631464289959b1b6d56be9cd88e8ab5b159c30881d70c590a7e16e829eab57144cad4c5191b6d569e36489452b521c1aacdc5130a22566c2c395a6ab531f6c32d55a7a71a38f2acdc5130a32566c6db55a58382568e30b8632ab3756640268511271a14fc06085890ad2467c8b482ef00e6144c2708939037e566c8068f8720163c0c7a6959d8d9214f2acdc5130e525674acd55a1a8b6567eaae88e8ab3b144cace86c909c24b3c49b8ff52aba3d02acec5131f55566e78e8f9f205e3d8c42c945a837f06fc18c55998a2638f2958c07300a2027c177807325620d0cacbc6a721614ac60be92cd0a664ac2acac1df0c12193a29ec0a90c1214f454a41bb81e206ec9d255938382564630b8196ab1f159c0e09582aabb02a4aae553d8c3a54f2ac6c68705fe1baaac5c67d05f6418aac4c7d30ecd561e24c84dea71b01cc026938c8fb3560c31687d907d95616ac187d307d9560e318862f0ba60fb2ac0cf811b723beca73d4e71fe54b0e30b92c2aaff06bc0d88ee0aafb0cf4710849907010a161498284a4bf006c92f557b87220e5414e526380c2498c42155799b762a546c35577860e3eb297ac07925e955d609c85fcaae7084c8218023033555c60fe8196aadf0cf410380d6aadb15bc2b58ddaaad7135c1798384aad30114ab3d3150b29051e2b7856b1f3d03be03c82170bda03bc0b28146aacb321464092ccaac715d49be513da27a5362ab0cd811b1e2a546ee555f8ada5576304889caab70524160808caab30544940800b021954fe172953ea5ef161c03992f6831b18240ef818caaaf0e5c1c98198aaab15bc77f55538a261652aa8c91b0331553e28993aeaa9b008c06c409985d60262aa4c0f103765522aa5c0f12a93016c1d88128aa8f1e1c0b792ca8c3f188430f416b80e605aaa2dc66128b555162de8124aa87161c1048e20aa83161c06f553f87560a5aa9ec0f1033554ee2a48034aa731e1c866523fa29a48faa9bc79b02860f9aa9ac7990d7954ce0228513227a4ebaa98c13923d151161d88296a0f3012c83c53c587e64f12945c57b251548b62bb922ca57b149495e515f8ae2457a9f4c51927d125c6304897095830694560521d8b0a4872847c725211d41a62979068a70b15dc9c253a780725112863c30d274d3ece1828fb292fb0c1486348e1861a25f2076c38f01d9139627288e08ce71394339480f871e203a41dc38d107509761c6825ca0d714bc835545d80a25172a97c489295518d62bb8634a94f1234a5343a78ee20e9a9c4c567271141d602e9074882b123420a53718b124dc2949c619252545ae8b584f2aa5b161c10c84a501bd4d062b39340a90b159ca4254b588d652d227fc56509fd4f1e20193c688eb1e0c23a51cb8da2472aa95d13d0b29475e8eb8296a27b44f427955298a621b12a93c67d0d8954960de9294aa4704e411155218c2e06dc318551f8e4a1c12a8ec2ef0141545e18595169273013c49c438b86020e2a997c38f071a01149979378a95b0144a56551b83fe1314128546180b65182a8cc7c50de1545e1c68389008609eaa16d43f285a4de2a8ac4e114b9544e2b884e1014e0e3c1c680630a3200fc2ca881111e500568568014aa2315944a751fb82a204328d2c1bd2349148e29191faaa1f49fc086438b87160e240d784b10891543603393e4aa1715ac28b9434a717157c9c552cf85fe4b3aa84c617038618caa83c1b5082e07fc0c9416b809e05aaa82c57f2871484e34d92130cad540e1969088aa034b3404f510180e64402a7fc0530a5241a2912c6d71139467e039804d017e489429f919ea9fb536442cc859152953ee289907ea9f306542a580d8a9ef14ac9c551cf80c6473aa7ac48f054604bc81954f3822e00d2a6cc56d29b153c60319296a9df25444ba87caa38713a48e1533f80c2076c06c52898ace074c078861725124cfa54ac19f152953b64a88974a9d714948d354e983723b5294cc151033e4a62a73c0672501510ea218960a9cb00f4164946aa9c702140068278a9c315bc39185949e53148479452f986464be2794c6951e51537e33e84f6a9bb185c0db91f2a9b7230446588c520ae2084476906d01120d6c2ca51d98ace476283cd07909e553663308592a9af1cf4a1c53858a2a) (q (ReplayFast.packedGroup 6 0x3e72b01d485016a3dfcafec8eb118651042de88ed103a23a446695fc81e703cc949558b8e5a1af2a23c94321be254a5b6cb6d00061ca429b958b265653642ca85671f9602d40eb9446aba33ebc7d88f2d0ada57425ecd34117b2456e17d915aab17000c29b8b6d2c063eac01f88eb118613cca2087790b7a23b440e88e9119a14dc39484e10ad6562c9be950d0d92053c951955d1dca22bc796560391da207429b81512bff54347d554478fae45ba98cc7290606511a5b6c729290a2db498c540184c219ea5b6cb6d2802000aafdc151011a0b0402b80c5052e06741cc9558a803521447588c3288216f4476881d11d223348958729016a5004afd86c92bfe4d040e982fb0dda58063e2862eabff3be4afed37d269a5432afdd58b1fed5006a4285670e5213840a892812a1a00247fb8fe30d924e6c1818603267a1bb25b6c003290a1ca45b69319816a16525b6c7290de6562ca4288f310d2500498c8fe31df256dc7fa8b6d1e81562e2b580672b154c6647588c3288216f489585670de61ca430887410c561f1477a8c2d18620c0c3768ef900ce4c62a00c8f310d223b440e88f122aa1ca40a892812a1a01847f184b1066e06b41919400abb30544aac808d07320b0414d5579806609842ad87b50da9523e2de93fea583472c2cc87cf253b18648fbc5e9246542c63e9862a97bb076c45f4b6d8cc2571a001c0031b292a2630891f68007000c29b8da28dbb1f343e9929c80071ca436e80032ada1652542c6c90dd9000eab688eb22561ca42708b6d00060124542830315121bb445087c50c0635e42ea8bd896db159c47588c3225623a439484e109e216f45b68a8506062a246de8d790dda074c45787c50c66361c30180a927352db647588c309e216f42b3885522561ca4542830315121bb43e28bdd0c552a263648dbc950b52146d946dd8e521b7454285948dbb1b742b58db6950b521405a46dd950a01246bc800511e2455439484e1290a4d046d982fb0962511c16085d526820beca428db311d6215489586dd115e1bc46c387c503462f6495a86111b752a16478915511d6230c39484e109e213cc2de867d216235e45428db3060612c4a2382c10dbb19f45428db311d622b402b88af03a6361c05481a315121b74229839916da0a6a544c8eb22561bb445087c50c062a22858c8f122aa23ac4568855225616243948057015a159ca428db3060612c4a2381ad05822f7454487c50dda114c36383990ab600cc14d4bdd8c22185cabc4bd98ace074c3194a8580ae0c5c5424b6d805e04a2544c5670c552a160e883b1025200bc14e495f8202201a40bd1cb216106e60dc92c08f1b278c0df895f07a60f7c3c6879716f22f345ec8b6d17da00fc394932b0ad6019c837946b11d623c447488ed17a20b0416688c322aa233440e944109e64df4a8692810b7a1de433e813102922f1c9ff83b117ba137c258833715122a142488816a63315ac01f88eb11d223b446188cd103a5104279943526fa02243bc82a50b5250ea4afc95f1c6d42c63f392330b1a17a4a47495f92be42c2931c4b1149d42c60df8e270a6f1ca429b495f9c36257c0df95d921620c8c01f87291c86501447588f111da230c8aa881d288213cc19b85bd0cfa38e471e803f2bf542c60df95d9007e257cafe88eb118613cc33e88ed103a44ac85880d7002e009403092810112498c160831d263237faafed32b280a397a858c03f11d623b4461881d09e619f48588017004a01849408089058257346ff50b1807e23ac46184f30cfa51042de88ed103a23a4466872909c2422c2b485871c861b245e98e3d1c82019ca3594352a1a557494082c10d3605247078dff21624ffc1d78532abb3278c6a8495f9c36278c0df95d906460d146a885390b121ca44af932b0b2216545f48e5d016a4bd43eb83e7099e45b24afc03f11d6230c279867d288216f4476881d0e5238f44af95fb80ce51aca869281058205246ff83b127fd57664f18589037e422c0308d510de61ca471e856b2b1700fc4b0946b11d623a447682c51186233440e84f109e650d49be92810ef20a24a0c88fb1265278e4f1958b19c5278eac58fdb2b1606fc4f195d8abdf3e8cafd8f7493c7278caf78ffb0e4a1b24af38facabf71b2439295e6abf301cc49c49e38b1257bc298804d00e613b4056938d0eb21d8c8b189e3197557de2ea9172abb3562c71f55d78b125762ac5d5d72b1557d636495e6a5bb0f7496e55f3919257c632e86f0abaf57bcaeb45d78152175aaf7c5312bdb0bbc8b455eb887a4392af4c6872b8103d607a8034abcf012c34382ff22d557961c883950535278e34c868713c5578e2fb862aabc315ac2b6900aabbf1b247ef55dd8b0e5762aedc53122d15766298938cabaf01342b3940d018257560eb831885d70bac16d83e6ab17562c71b55d38a62432aac5c1bf1c7a15ac394955311d6230c83f958b1c4d573614c829b07620c72426c50b0a0e1c0c004806f27361eac323884cab1738f40df95cca6330ec4a30829b2b16390a4afc72912be38e42589318ab9b15ac394955311d2233447588c305de01cc29890cb2b9a37faae8c6c92ab9573e4a6887705a557362b58049277a13cc2de867d0d821a6c28395cb8bc217e2ae4c13907cd0cde1818336aa0314c4a8055c783be528aae2c1d50c59570e0d68a128a6f) (ReplayFast.packedGroup 6 0x165447888ed22aa20741b384a904aa0524aff48978a6e1bcc7e580670e5200fc2b5896111d623a447688c3119a2074a20889709e53e2e17d93c896db0ebc0924b498006057c5b68db100062d240af4b6d96922db4394919300ae36f4afa8da29edb23ac461907f1b4534e63cd879708352db65a485372326015c29c93710b122e2c5c78b4da47e4cdc8c993c9039a015c12a84cd06312d2602685312201057e00184ed02be14642898b4d0ada391c28c8513169213b45a6851109c20d3472f807302f244043649235003638bc96789372aba1db470a4b4989da14441a68bed17d205e45a44b4d869a49d472e4b4b84121f9c90e841b10061a9c1764b49a8fa49ca0afc15f1c6d228e451907e968f07240914b3f868a34e2553c16f038e0ec40924aa580ce225a0afc15f00062a9403c807b167e15bc2b5856d016a397472f8bed17d2073c10486110fde0f9c99b8aa6967f0184394859511da20749f2814911d6230ca2085bd11d2233471e8af39f224df244bc03f112e0222552caa50ade15ac72f856d0ad615a472e820923c618448c280df0bda1fbc1a180b517d24cdc1f381cf154f13341274aa59c7a1ca4551d5fd0b29225e9be850b2a1a04c4a2348138b7a3e423c6c61703f51db60fe938682bf057c6a841bfa99e0eec3c1862e82ef1f5c402409980a205dc04c415f800605e43948073037e1e3419093b9127214c444b80a116962d1c55283ef05ee0b8c35a85ff169a2d243cd876d0f3e1a1c4b68bcf102645340af8af28f1b1e340014a9f85c614c4a9b85fe93c718bca598124912f14c40508b3f05ee0eda3c6c179039e4e0a0dfc003030f01cc0bc9234800706fc4f18003030e1e3242dc03f02a20e7c0d68aa320f51cce0d18151073e225a0c3c1871fb5190e279829fa1321bba0c3cf811b723db414f8db9030e5214321881b103e212c01f88c309e216f442a8fe5096201540e995b71ff23d0c0ef81a30e664ad2321cdb9030e0a7ca428fe50606015401f85d503a656dc7fc8f430962077c30481a3154e05240928123073203840c5885b11625804229429f9b72061c14f8fe5007e3fe454f881b1032207c42a88c3119a212c27885bd1df612c40a881ad152a090411c86430c8247649be8f5e953f3fe454f8efa954f077c04382390016218c42a92b4953f3f94258803f02a206b49408a9f00ce3d7c8ec85bd09e242bc96d429f853e52147d64733847203843994aa38022043254fc1df23022a520c3cf811b720a7c2c3818716da3cd4109861d29d23bb40a881c123b2195c2f885f315462a9c1168a9e96db36e40c387411f16232c4108b6d29ce3b5a5b6c58716d93e2e01f84f10b7a47647a14f6d853e3eb2783c8650d4a1c520c3c1871b71323e36485751139063e36485751141061e14f8741030e063c776429f807e41fc34382ff0592232c83c882125f9063e0a8818f11962084940808d00ce0b247e4418f833e05442b38637007e41fc27884f3197232f42de85c10b7e19fcad680b51fe63f94033830309624a0440d8819103e063c466884b0822142411c874f120a05820c3cefb030e232c41094e6830f0544a428fe5034612c418186110ace02a401f84e109e213cc2de867d0c561f1414f8ff3016a019c940881b103e063c4258ffb0472061c9a7429f81ca0544a428fe5034612c402b86110152161c64792811036207c04788091096043412b82390732338c66f81db05361c4c3f7829e991f019c7f94b6d84264ae22e5c0870112052416093fe81e7172c0794b458baa2d123c6ce3f0007278c0df878d00062db46478ed18ade15ac8064c8f80062db46478ed11ef258147834ed19da23e347b687231e4f4efc83f4ed19b623b442ca87231f7a41fc3a088cb1e1220840a8950d20193b463088db111d623b489588c3103a41fca208fbd0b7a1c8c3648bd91dce0544a868fb6991f000c5b68db1191e3b447c58f8d0e461b2402b859509c223ac474912b11865574a208f270b7a0312768c00316da323c7688f07a9b2165439190129da3000c5b68db1007e323c02b84e111d623a4476912b011e230c40e944109e616f433e95790e461b24062919b1da103162b381c10c2e03148ad86329da31b24391912b1da22f64301939b01523cea768cf072aba3b428cdc6c90e46159cafd928105f60024376919b273555e613296072019323e6478f7891bf237c3a74c8f991e16543918fde991f1d046d886110ace161c02b803f015a23ac476808f11862074a2084f30b7a19f4316862b033a55e4aec8ef296db2db40019603191e3de2b04c5e122b1581e01f88eb118613cc476881d11d2233403394352a1a022485dc953054a055c85d4c8fabc21bccb0388eb11d2323c46188cd121a1784a20937d0b7a402c330959523b23d32b03d4d91fb9323eaf0803f09c223ac47488ed11862074a2084f30b7a323c36b91d90bfa0524a86900b2aba3d32647d5e111d22334647937d1fb1323e01f88eb118613cc341944111d22334647941911ea24ac7ec943512a651aab02c8eb118641fc7d25603815a159c45f82190e5a184491985e90f361f9c3fd87d70dba0f2c26f91cca5834df47cfc5e124653e763088cf719ea205a647c15111da2074a868fd896db36c4001c00316da14dc7b5400396da000c3949603265650142ca8c8f191a3e7c2b680b52582))))) (q (q (q (ReplayFast.packedGroup 6 0x516c7fa48df80060114a18882b0cba0c1446f8687259e1bc43e281870a2616647fb48df8c6e000c0229431104a23ac415865d10460c140c385130a32144405284e111ca237c65a8cb11ee63f3436493972736418ca29877309de19fc52e8eeb169705cc2ea860094bb1b24a18882b0cba4e5c3d3882723aa455418281ab01ce043c11b815302960d9c1b4832b064e573a46fc1870a263dfc039923502e6052400181870a22144c0229431105619744728637008a50c441391d51056197441183050a2602942708ff719aa336477c86c9272e4e6c83187730f4e13bc33f81ab021e039e07380e511bd23961828fab05de16643e286f1102f19f49ee41878006061c472881714ba1c8c6d88b4b1fbd33d6300955b0d892d2e4ae8045014a13845a58cff0dc61b6c27988c1119623147ec88cd113a2084476950b105a54349be940b054a0fe409886390b5e0b3c85c85e496971c842b58cf719ea2d2caf04cff808a41c49b486d712ba1c8c3909081014a1384411889d0c06011467b8cf51f6e2d2c8e5900b2abe3d340db95710eda4e443dc80f92b1101c63918045014a13844069071276244ec341867f0dae208c44e88cd0b56181c31c89210a12141c49680710d41297600188e51b7e29747ce895d008a02942708ed119fe16527ceced12ad129763798f9d1fb21b7e4ae80a509c215ac4b49533275e1a0c52e86df11d623a4476943f1142233440e905b8b562e527cec95d008a55a46cb95e11f3a3eda7c6c56f2ad136fe0c388e51b61365e98a93ae94bb230446588cd1042542c416950d07f209c4952481791ca061c001881714ba1c8c6e48f8d0e460114768900d26a24204461934920e12976001818711ca205c4ae8045014a138452e8ed10b2a55a467fc8eb11d223b441288c3119a2074059943f09e61a0c36f88a10b563f645cad4672a1654341fc82a5020e0b3c2e288fb10f92976052956d1b2e370c6d28df3035e06840d58dbf1b1229746bd481799fe011440b86e309e6230c7ec8db126a23de240bc95d0de6011440690710dae2e5440b8da51f6e3e1e2b59080972b209447580452bc22e548408f8729b2402a5cacd9729b2371a40bcf9d008a41c441186f3014a13842b59081113a2e5c5ca8603102d33fe4ae86f31fb215ac9d78db12c0e3de2472c0030e520114a18882511d60c149d88595230e1f142de88e5016a331e0e7862e91cb000c3948045286220944758305276216548c387c5275e50142de8187198e15a429a956d016a23940a386110c5e42540e18f1d1ec6494499f897e998f1ca40229431104a23ac18293b10b2a461c2de87c5016a18bc396916d08da296262ec4d502ed2b061ff83e694bb1754aa44187958229740018187198e34bc0bc853101420bdc880801b00e624e493a905b03b6081c0fe8a9f19fe31748ff8c34a0b7011482d907f1196465c05c919b833a093282dc045014a13847de8fbb0d924e1c1268f2f033a557c9214cc7958229740bc853101420bdc6628cc724e534be1858fa4830f061c52ec07300062b0452e895d1a5e3e1c8068fb70e4615bc2ca88eb104a48d48a781731e0534be4ae8d2f20b61c8c3718f8d1f7a4a0c0d5923502e63c2282dc95d1f4a54cc33e853100a20bbc360871104be09843544d2f8a6225740229071101a209433e88eb275e1c843918fbd05de1b1252ecfd912ba29747d285310b120bbc79d8cc5198e4ac252ecd2f14ba3de25a4c67d10192976390853112ba011405284e1034202cc52e9283104616f433e86d72abe2d246548ca51f7622fcada860104324b32697c56b014a37cc0d08f789583000c022895d0e520c14a18880d2762209433e86830cfe16f44759405275e165429a9187016a1f14211905b11ca34bc69986110c5e42540e195551ec616fc56094c30f5253b282dc56d169216647e54b498a62228e17793dc8e230114a9993af0cfa23aca0a829882bf014482d400382be228c00185110e222d24ace5181836e093a8adc051220141e63648f918af255725a6c6110fdd228e0af80030e222d344519079002e015c7c880d91e6a3d3c2c4907f0d0e0bfc7b388c90cba418a83cc8a300061c448fe815f1e85228e0018711169a057c83c8017006e015c99680d90a7e162445193c9039a0bec8ad4b4d8006057c5a681fd1e852d36388907900ae00dc001820902be2d348c088a389c2228a8c0d3c905f607342b3915b9ff602a427086c90e4a579c7e785792aba4d5c807c8c125ad2d36001871102be338c66f8b4c9147403c7dc90110af2228a83cc00323261c420e2c16f038a048244bc2091a7634dc8a6471182be38fa385c70b0e221af20afc00302be41e444b50af8d921c1283cc5190a26144483c804d1b6d41e68808db69693013488048978006057c44b8b489f171c8caf448a38152182436488a2912f225c83c9193002e015c7c8932d2bbe00fc7c5856d215e1c8c2b6803f09c24f242b381cd05f645ac3438f2f015255749ab88c10b7a5102857c4e11ea23ef4aae907b918241fa7c5cfbb20261a1c39186c91f1645aa83cc5370e52225c27090790c6e15b42ca88e92326015c7c895d0a0f314dc8c9801700ae4cb47d74f91802e006c0fe81b329f1225e44b8cc7198a2d3629c93710b122d3244bc5892326005c02b932d21160c8c29b87292792073417d88970ada) (ReplayFast.packedGroup 6 0x61c14782c11b723fcc239c51510590a3e0c3836521a2061c77d8003060a4ec4406867d008a0d941a2818709c23fcc2de9431104e207441188cd060a02940338087074e05240838257051d0e96237824e851f02c41d28473051e2bcc50581cf016911ce14b93fb039e0c721d3c95f010d0e9614c829b063a11cc6634345800605c40c38539068a127407e84b305f20fa42028401060a02c46dc831b14b6293c52587710f3e259444a83a7074a493c2588f9a8967000c0c38171060a0d140588db9063628e41648fac893b0d140018045030e05c4a188827118a02c429c8305093a36e418d82f91df6102420089f91496054408492f11ee9127600180452862209c40e80b1060a36e418d8a391df60b247ba8fc902a25072245c05b23150d960c381711b710d161a2818702e256721a2c18702e2000c0229431104e207441188cd060a20349d8867d0b7a0d141b282c11b7220b47f944718ae655721b2cdb91fe6019c2e5958b07621a6c05a9434868b000c0c3817104330114a188827103a56020b8c17102f249d4039818700060294298815f12724404050801b05820b8c17b83450a020d94103820303fa225c10c90b91a7e227c6394365860a05e493a804509c246841b2919b017220ac411865d259e47fc3b681e886cb152c0228fd11e421a1c1b280b91056209c43988c504fa13d42de839f23e2073c7f24365833a06940ca8f66868b05e429880a10b124dc48d08cdf04330bdc0bc8a9e83d33f4483c8f3483c706848898ed082e305c40c38f8082e3000c1828187008a50c4415865d043205c40f481e3000601140c38305286220ac10c817123fa07a40b481730a62197403984e100a20bbc69b8149286220a4425882723aa20ac4a48823014a1b041b284711e423c6464786c90d821a6c31b850102920d14362872101f217bc38186470c76192c581447183564b221b2c0ad06ca1aa481d825f1a750d96275826100690d1605286c50e420d147908f191dae182464743458c6e140482a80a503562a547b38f5f0d92323c381863b0c9608ea0f4c073255d078e24e86370a020114a188829109620ac4a4865d10460c1405880a509c21a1c341867f1fa23f2465c8cbd0d921c9464786cf272e557430289511e6a24844b18975234a3bb40d581e30f961e74211832115f105c610c8003008a50c4414884b104e2314411905510561974182818703b60d140a4817302e20d9427a90630b7a3c840d58a95047207a47b34365843218dc0018187068a05c42808045286220a442581db029205cc415865d1046029427086870d0619fc1b28fd11f9232e465e8eed0d92323c36781ab272e18144a8823912ea12c43e5436582e6000c0c3836503563bea1b2c07300060114a1888291096076c0a4816902e618dc41391d5030e02b411c84a909623f941b28211137e3bea1b2c21f094e1f5c3ff4171808a50c4414884b02e6209c462817109ea16f41b281af035606847f295b31dad0d960ed8149047212a42588fe50fae45b20b8c5310cfa228c0b84345843218dc2988cf682e314c40229431104641544159155060a01cc27086870d0619fc65d8fc9197232fc65e8573068a3bb4ae9817105820b8c2998f3503423b440c6955d01d61b3436b88b506ca0da4454848b0962104a1a2c6870a620114a18882320aa2a5479a88170422083485c41e9896236fa0f1c1e903c6192c31e8707064e20f42598153048108660018045286220ac32e807f030e0864624834508e247fc2c38e21064656ec80544718006061c10c8c49068a0114a18882b0cba11c47fc4d3baa763882238c3050162161c71084711a6f19f424ed0631ff511c6177805102d205cc2988073015a1b043cc82bb20761d843b184eb04c24b3401a82990536127407d831d08e21eda1a2c07320860d141a188bf1a7634dc9664c498a620114a188827118a20ac32e807300fe48d462491ff0b0e3884191918720173f448578fc8989322fc7fc48e58bda4eca10cc003008a50c4414884b030e076c8fe814902e64ac411c92a5095212c47fc81871fca05cc0018045286220ac32e8823060a01cc05284e1015a084c10c900b1e3231146248f211dae1b248318c8f272e1a0c33f88e4a01714c40229431104e475480589bf0d0e3eb24dfc67d00a20bbcaf289bea0170114a188827118a13d42de900a937f0bbc02881490a6219f436092c90f324b3412f829b053200d41cc8471137e13bc08a52b18356068478f82131dad4a960a481db0a6208e425484ab1a7634dc39688032b6a1fa496651ffa0624b3c7e751fd800601cc91a8531030e3eb40229431104e23148c3d02125e142e665d8cbf10cd42be0229431105625248aa865d060a1b243928575259e1c1c9cb949506ce1c141b2952f0d3e527416946cf8d9e181c44e500b8fae538c2fc4f9d8bde17e27b9c61703353b460d092b49b7f56cc7f24cff8bda4e7246fc6c90e460294838882b104620944a4939b11d61c0c31d8596830f061c2898fd90e52237a67bd3b30c02050c66cc5b30bdd237e00181870a22144c46f95a922b605e405082c102f201cc0228305286220ac32e915506ca0c8c84580d70b12081c17b8a9f1a624b3c6594b458ade42ba46fc8df2b56061a52ec17316892396306860b29dd237e0c385131efe237c00180452862209447581870a26)) (q (ReplayFast.packedGroup 6 0x336c5d18cc8a8fb19f490e546f814656c491dd543067a082469c932d00f6161c91d541b87f6506a91dd337247e135c91d5447968a252447894e0a88b0c2c7d8537b85f64dec1c2542d99c6337c66452a99ff63ec49548dbca82b31147d653ff8d0e1baa57ccaf90de14f762bd889ca7af0c441be53bfabe220aa9cec6990d814e460518da2998f16f43e28cc6a7073b2c059537b89a22382999c06326654d463cb854ca693029499fd5af29c14c5e40d883127014c569528fc893c705bc0e485d513c54a9602292a4a5fb006caa85081808a3c646c085772102462296dc61127294b5e078849ca57348746d952b1a43a3a8a955c37f09a20c7a954c68726d14a962bb9080a48746248529284a44b3b2c8c4521d862251128cdc7971005433e2b895669d9715f40318823104e415c40e80cd20da3b2c0434af9808a4c5a39fc25502720942286c73f0b451086051850d0842433c39d8af90a22168c6dc4af98e76466c2d18af8a33725742958daaa19f1084867919aa4331b2439186eca3ff1b2439186eaa3fb34ac40251a18616368a8cdc50d0842461e4ae8da28a1b028c286461f8c3e066a286c50d0842144439d85a3219e36e2286c2e90e76137428682fb070944663d59218a1e74dec2ca450d81461cec8ef850c92b741746db450d884243cc286873b05d236e4022907110462334406867d188a1af434d86351bb51436286870b8abe256a286d1cb0e7613749f782e9008a1384385837d0622203483893b10cfa208c41285bd2a6a2334475916d0956562c40187cd0d361a9c3f491450c6a2e8c6ec8767266e17f42dc91190a1a375a88cc6030c12461c6c6470b901a19f438550f38842028c6b34d2b8cea1dfc362480186163a4a286c0a50ae248949e04421a1a21cec26e850d061a108428c88008843143418590d10e7613742108d2b1f5a3a7e03182fb008a11fc191837d058251b404486e3244d34ae18682fb0e761374174837d064611fc400c1771fc911fe03180450ae24c148bb86e322311086286830d06160bec6958e930e7613749f791cb05d23a8c6058c0906fa073c3eb847f07da0cec19f88010f7e10840fd90f29a57143418690d1008a3aa475694e111d6230c27885bd27b23a8a286d0d121ae1432693c33f0fd2153233ac6c50d8619d434c450d808a41c4868880d276219f474f850d09ba0114838882320ae209c40e8063010e0224160880d0cfa0fe44ae882511d623341a980a509c2562c255869b0c6a3fcc2b893c127f203348bb86d7025e123c151889d059e18f443b8d271a562532286c827103a01140318087011216f44ae90d10e760d4c286518b83b6093a286c2c10292018c41188cd0bfa1af42f0869b0a1a018c41288eb104e20744119057206615c4a7080cd22ee33a469994f4a067018c413881d1046415c68f8d23205a15f406691771d9704bc247832f20653a7e4ae804520e243441a98e9f0de63b2c74d8e991f0f01147c34ecb9d3e203433e804520e21374868835305d21bcc41188cd2b1612ac34d8ecb2a163a9a8c3c1b703313b2e0228ec51d963b362b990809d3f25740229071104a23ac8688e9f05d2203433e804520e220944758823119a434439d86bd0d363b34a70950b1d913b36766946f1d891c2e38588029d3f3a6ca708e9ea22740d43615101904a43f6461942ca1a31cec8ef50bf833a09422d0c5490a82168285cc7c50c5642be2e990fca0f31ce42d1500b8f221e4c3814ed58e721b120ddc3b1037536fe3f5880299eb1ce467a48918abe224269dc1bd2b4534de39195c099ef0114279943f0cfa523a624c7230ade4efa622c7230ade559a5a3c0b90cfa49c2581d52d23552be64ae8daa95e706947c89242953f46947af49f98b7621924dfc20924390266039809924e5257e0de862e91c7075431748a3837a3b5244fc2c107320a5a44bc1d527ad2126298815e88b323e40ab887b059d061e0b992348007061c0018fda86cb3c7c7c88ed6851f3fe47c88f4284bb06dcac841718baa18ba05ac4591235000e0c38ff306ca05c41138003008a50c4413881d1046061c14783050a2a41bc0338473101a4ec404382cd0d06052412e80fd109215d405a8fd0909323349be88178b5204c4407c15b10921d3e47b85c484bb000c18283650a2a203433f8683008a50c4413881d08e60b149d8906f030e0a3c270825d2862209c40e8067010e208c466882b0cba02943648c8f272e51bcab185ab0f4e1e4c0988707074e201c62292ab101e1d3a383c38d11c509760c38ffa84330aa412e417180060114a188823119a20ac32e828f060a05c40c380a509c20864acd95bd2bde20349d8895d0d0619fc7e48cb9197a3f4403395630d92323c9cb92510b521e9c9544219830e3fcc001818702e20a3c6dc80b1008a50c4413881d060a14540338473101a4ec4160867d0b7a086402d95cd0b96009412f828307620ebc7f287070692125c9318f808e0f035c52483592b0e293a10cc515043112ce0b781c90c5e093ca5a8124851f0a3c0c38365068b3fcc8378fac851f0d941a2828f02de089c37981871fe602d600180452862209c40e8823119a016c07e830501620294270851500ce11cc40693b1010e0b04166867d0b7a4ffcae683b104ae02d4403850b025a42fa24ec16f0baa2d1a147c003008a50c4413881d02e2) (q (ReplayFast.packedGroup 6 0x1d3c1a087310dbe54d410b47d5875e05d467b42179fea085c84d84aa8e9f01148388353188a3e1c7fb43339f9a3f2c19985890e621f9c38d854d0aaa1a9c3ea87e70e6232cc65b82172136200a39fc04501da41c41a98c451f0e05b47bf46df80f6565a210c73b0d890cce1a08fcc81db01c41a982fb061a03b417483330e7e1b7c2108ff70e9e3f8a39fc30d06a60d0436f84211fed1b7e1a9804529c21b7c4758fe3104a230c8a784f328fa3be2199c2e9061a0bec0b683330e7e3dec7c2874f8e620a8239fc16d06a63dfc36fd4e111d6209490284e12692011446184f10b5613cc34188ed103a23a4466872312ba2e52199c95d02da0d4c02284e106823dfc7c28723269253844b4953311d623a447686831186233440e905b09e103b603880c706a60ed40768333084325742b580672c0e3e1c36f940b240a1b8c11993e8866725747d540ed92ba011427087232692538447588e911da209446188cd103a481427984f10d0616ac5ca80ec8543134c1be40ed808a0294270934929c223ac47888e911da20944618949103a48148a784f309e2068434185ab01da01943a7833281db0224043814f0b8a23d447b80ed06660a8440343b592ba05b47b543338e4615bc364892d110a515c5a2870309220cca038c0711b7201c439f8353008a3aa4031895d0842490c8c4880d2762052441188270d06415c40e88c501120b045238a6924a2053c94b8a9d254a42046928d21205a40ac67b87312396161407983b510ca471c3b34a9d9046233492183530de615f481992a326f929a68c4895d02da0d4c0228c91192a3e6c91292a4948f01148c4895d06a632e465e9225262910864ae816d05f60c347f294af05d20dfc3988063008a33746708f811ff649442be8efb262e4874461926680e31cfc0b68045014a1384210895d1a1215c45238c45101a41c4867913b0cfa208c8cb87210dae2334473860314d20ba41c180710cc2136426386bd0d3618d45d18ddb1bb21a9c9199537117d01c62b88045219e41c44119057188a36845c18b871b364bbc03881db117e367a534cd931b5e19846d68585272a36a2523c95d06a6011417d8da305d20dfc1bd8721278223ac46184f30cfa1a0c3738203052e43dc5348a47054643bc54e4d098842359a400c5ed246510861a98045014a13844ae88010ae2018c2108d0926d2490c8c490cf227644bc1fc8823232e1b5c15182cf20ae239c43e80cd123218f411786649a130bec400857112ba1cfc0b680451a120ba41bf87212782544c47488ed0452415c40e8c8327013426186880112ba1cec74f84d31f4d08a62b888eb11d223b44129057103a48148e98229250920064ae873f02da0d4c0228801188a4ec483885bd104a3e1c4758e991d1a307460c8ec905d253643988ec7070616143f3871b0a9a1554353909b0faa17b4aba480185f62004174873b06fd1cfe39f8db906463aa468491891046415c82e8ff29a133aa41918045061a3f94a578cdb00c649447f98efb252215dc7a19143029206ea66dc16d1f011cfe19180450e7e359c66d907112b7208c82b895a8e7f0c8c1a9804508421cfc62290711f0e3a9a39fc32308420bec186873f1001333e17d830d199e134c7f24cdb92ba368c17d830d199e2d1e2698db28e7f333c2698ea289af04e40bf447f82da3a1a210c0450ae211fc830907084070c3495c416d8146434421084d70162137439d838305d205b4a1684dd100620143d983812a8634241288477063d05b60b6842109ae137439d88050f8a0e0c17982e105d20e0417d8511008a13b42898519291e2e8c3648723040642fc8b044d78146108419e8341067205b428884d705d2137439d850d0e7e2d1ca379240968f144c28c8ba319b64dea39fc3d3127d135e210816d09ae0bcc1b785110a1a56ac66f8ce3286d135e0b6851109da137439d91fc82db028c0b643ad89ba092e39d9216840f4aac90b41e983fa066a0dac1b5049505b6210816d0b121cc426b920100c20d0429c91ad008a137490882c105e60eb48978b9082db43440f4820702d90eb68cd914c83d348fc210833d075a05b60b6923f255105b6868816d03d2081e17484dd0e760e0a0f4c42102da48fc39d84dd070202c418f954303d2094423b88048407081c101914d208a1d443ad86990d7505b60b68421067a48fc1d6c4dd0e76490426e82e9008a4cb4104801704a248ec0ce8b472bc905b68688421247e01140b686871a6e337c671923b23d64dc20b6c0b108420eb418f836d067a0ce491f873f197632fc91d937b197e0f440b681fd036a094239fd23f1f190eb6210833d0d9248fc02283ad0d0e41fc69b916b1196337c6718721232e13741c280b9206a067439f43ad88420eb41e883d907ca4dee26e9436875b108419e83391f1a32ec65f83e70e7655aa0f4c1fd26e105b6364804509c232ec7e78f3507ce07a457988c11dda13c40b681c7075a55127c6c7231f194dc6364804509c25054343907f1a6e0a3c460523fa47e0beca2284dd199d48fe17d923f09ba1cec1c0523f88420cf419c830b05f613749b885830e7a0e14ab582e9193a328491f537189ba0bec667830b1f563eb46d1873b0ad6019c391937b058251a2667c2e90e760e1226bd3710a720d0417d830d0702134426b8ccf199648fa23dc7c508f5523e28c85131bb6) (ReplayFast.packedGroup 6 0x54a2523c63527fa4bbc82e82ad0512437ca68480d901a2b94038816d061a3bd47518a471ef52d1e14b8077127d2b960328ac185ea2a4254ec49b0e352a462989474951f0c7c1bf48e1aafe3f9244fc8e1101b2034442c67d113e019219dc33b11092386470807180ca01c4406895b8cfa227e17a873b2a51132e0d580b887674174191833280e30ecc032807108ff14c482f441987220e5414a43c58b0e084c06c43b380ca01c418582fb194232741d9858323f201cc39e852f05ea0e1405084cb2a610ece185806500e21c747d8816d1ed63eb4391944d11d620948a795f91dc903b60ed92ee80e30bec032807101da0b9c028873d0a5e41ac8348385078a0a5403b8075097e0e441f382978f321b0a076c06500e213b439e852f05ea34ac07642618a5a5022076ca8f0dca2a42038c071113e11fc03282e700a20bec0228a9d01da338c66f8efb0356453c94188270cfa47544218299052e497c91a825f04c20e641d981492a020fb408680e51e86070c20b819881db01144ad819d035606846198c2f1d9e03b427988c511da4f04390817789a605da076c61700ca0b9c02882fb008a19f4371953f0532497c07693c104be066424f953711d61064461944909e216f42dd4a9d9cd23aa40d592830dc6509c753447f913e01c403282e705f605b4022847f1dba3e044ad819d034a3c9454e88c120ae0ccc191905d1efd2a7630b82e700a213cc33e88430532497c076923504be066424f9564913f01c403282e705f651840128186910b0cfc1f34071910a227c038830b1f5a3b94523c1ab12b501c61858e670356453c94188250dc623ac038495b808a02cc94188250dc623ac9e0488580ca0c2c0ea889f110a068494a8f2c910b0c2c02280b32506209437188eb00e24f04a5740719d364ebc74c406580ca1f540384217a0ba1bec31a407180e2291c03282e9101a19f42958ed480e3085c17d80650e7a291c174837d061a053c0b68d951b6601c4941867d0dc61b9c14b846b08d22b9210bc323042e053c6b38a4700ca0c346d982fb008a01c44ad80b280e32e445c9819d034206ac6c38d792a924b0c0388884842f053c10b4a69a06a0dfa2d8c5b129dd291e0a79186913f05b41858f6a853754d414d4879a06a1b123a7c52b20f1177e8d292c3250e34ea14dc3b50535053e032814f008a41c4413881d0a564ec42de880d0cfa33d21dac3911581053e032874f0faa0ba41da830d05f625741a9804510f202cc94188270cfa20748ea814f113e39a42ef92a51df1227e941867d008a02cc1868353256248742ef92a51fc521e617d8045033a06840d588791cd23bd47678c2d1862221433e84f311864c5c2bb8ef8910b157c30b82e9052e497c0cc845f0c6121e60d0819d05d221e44428f3d234a185c961849f12362242442c045243a0ec4a30867d005e13cc9d288cb02922084942487985d2302c6048ea31cee4ac496180712a951d3e032874f0fab1cf42c191028e9f0ed44ae8353008a326c64f8e930e9e02cc9c192a51f551d3e64f8c9b0faa4c5c412874e8fab15dc7d5474f83423cb42af8617193e326c87e93168bbf1b24031895d008a0294270932f01664a0c37185de876b0c3417d816d076a1cf4174838509a63dea2efc82b12923b2c2be900a829f05440a745cf8fae0762147d071104a23ac41190570ae2490c101d1d3045e4fe20a7c08d113e5562076c3110386497c85540718b9e177c34684190ecd01960768db901da1d3c0a7806506a6011443c907080cb011403882030e9e41c4413881d148e03b4032814f02da0a3c07e9580851f1384022907110461bcc14791a51df5053e03880ed04061d3c52380650b0e388402280710e9e41c4413881d148e03b40b69581008a41c44138cdf19c60cf419c82e9118a1f5407783e680cb0114838880d0cfa0d4c0a788851fca019437988799ff221e47f94065808a41c441391d5103a208c9d8880d0cfe1a0c4ae835309c20192442c2e9008a2212032cffb19ba33847fc86c900c90a3e7fd86c9051d22161888884829f0ba40229071104e2314406867d029e0d0439886df2a6a3fcc033925119be3bec3ea92c4829f011440693b120e2208c413881d0c6e1a0c7f9806724a2021c0a78ffb119a4a8cab14a4792ba03b47d64879808a3b32032c1af014a15e444e86cf0c0a24844a8887911ea17140a892512ab20234032839b059d221614b921d07323bec0d5815124a2453c005950e8e9f03b466794ae8e7f233441143338e760a82170c73b0d79080e66d80ed80e20114076820306662574838882511d6536439f85890e9e0ba417082f3171e2e2c6d687e7258a46aa3a7c07101da0ccc39f8203101a19f40229071104a23aca6c8b910e6254d49aa8dba8e7f080c0229071104a23aca6c8823119a203433f86830cfa4ec4622895d014a1384ab68daf1bb62ee45da8de12ace0ba439d85870dae227430886bd0b561a6c283850b0bc201bc32b8943042623fc6c8860d1241080e10183410e624684174874e8407085c1858da305d20c2c6d18db71b7a1cfc39182030cfa54ca3a7c2fb061a2d1c1be473f9b7a35e42b7872327a2453a199c0ed042f05b46ca40ed80e203b43a783410b1238840768045188a0d4c8388f8719ae01c407693690cfa0d4c0228c4520e23e1c41288eb0e7e53644ae833305d2)))) (q (q (ReplayFast.packedGroup 6 0x35dc0208d93035602cc41288eb10561974364872328b636b42b185d1287a4afc5aec67d28652d2628b8067169237f48268e189693145c7b5931d1dc90d9638e906906ca3e348738f8d0a2e42fc37985250e461cec6fd8b491c3a42041cf8b5c9693108c1a984d316d62d941fb8b490f4142fe28b803d00ce15d427180a520e2559c4118827104a465c466881d11d6542cab180870b261bd409888e70b5e18e42f28901122e19927c6c03d1f1a0c2c856c51700ce5384476881d250237fa7c6c5170d921c8ca70944328d623a433e82c1119a542c34d85250e761afa1b2cf8106ca38fa625c5630ba250f427c86910d16006c1f6873b0c5618042fc87cd02761d9c0bf9293079a101c92043658e3a41a401e84e30ac617448568fe51f1a312c6238525287a1a2c27c867d00361b24185906b20e220ac411865d06ca1bbc3e295089f1b52bc0d5803d00ce02e4413881d250214442e880b9104e207441188cd0aea3e32856c5d1007a15d418393a71046209c466881d0a4a3e32840c3bf0f0e420284ac01b2525170e95385c2a1030efc1db84010d7a1d541e786a8a0d31c747c3824b20d23542835d2bf25261f3a834c5d1014a158c2ba84e30d921c8c1859069033a4d5a834c043061602e4819c82b0cba3efe8ff867d28791c76125871d1b4e3f0c7748f7120b638b238ec71d04963efc8198f971c3e1c8c28b905ea067092c38e90331f7d416e28b931ca0671c74819905b1e26380c391905f8616365a82dc067263a3954826c72325024c7ca2650338a2e3fb27dfc5751ba236646be8d570d921c8c8a7830b0356365c415916112ee14444a487c50cfa1cec77ac7fb24121aea045c515263900560548151073e0394045826b002a34da47ac515263a3bea3e4c2132a79132e26587d51f59132e3ea8ef509963e0484b824b0f92145447a47c98d0e012c07e86c909c62eac6ad8ba7014a0c2c838882b1046197464786ef0c061f143e490951fc923d60388e3e8f930c2c052868700961b2427181af017220ac4118827232e197464788c50dde4bc43e387c90b56171447a89510d3a19ce12d86729f1b019c39d85f90c0217840a4850f010a1a6c16086c29f17092c6da44cb9dea132c3ea8f8089971f547d684cb1df63e1c28a885b27123f927c3c24b1b71132e1258f8709961454033907f23ea4a027c3ce071b02145403244cb8d0e1b246ad830b0356019426589770a2220ac41387210cba231437792f10f8a16f440285f90c02136409d817e9deb1f547f64ed58e76549a463c3fb059d216e83f88c7215a1a1c184885a88ff3544125c47f0495132e02084ca8673014c923424b80e653fc19c824b19a50ce61258073015a0ce46688e9f89ce014c8b14ddb83fa03642a5819a8def18240ef81a1014a15e40f180b30026208c412890d2abe23ac32886f728b5368602193f49b3f3ea41858e3a86733a7c19c4d37808e06b4547c39f02190ce6051807305ea14c4050809d00362a3c39d807302fa05a48f4854b25ee34dc966833901ae0dfc1c1821f08da115c0cc4a8f8e760bd429880a11a6e4b3419c8a8e99ef0c341858fbe92b70e7c13d471d8b4a380c0238e2c8b4b010c0208ee88b2306c41cf904d01710cf68f291fe849757e423f871d1b42164419e824b1d3e38d22c8c5910a220bd48b4459189da1694288905f0496376a19ec0a319ee3a7c6d0824b067a11fc718433d867a01cc17a90c2867b36841258037003a014470c8bd1179e37f476a833d0b2238cc2c392f525ee0b7c6cf45918e46164447588c312b613ca76ac24b179e2f4470c87230ade1b2427080732116035c2c38e2f1c6614f42c88e0d11e223a4108820d1292233416f853101424b3415f869b0e06142c283864700124e6a6d0cda11d3f0bd4aed4da19b421c741258e429b43028c27685a505ea3682624cc4920fd36866d0824b1d3e161c97a91c906720cf429880a102fa3a3274fc24b1d3e38fa766c04b1f153a7e125872320fe23144768e1b0b2239025e5cbcb17920f9a746cbd517a60f9a740c0510831378646284f49b43092c6d04ddb9c62144c7174da1ab3238fa6cfc17d25d9366e17a92ec9b2351fc0504d3780e60cf406b8d0989320e0a67bc4ed0b4933d6296938a8b4b14bc2d241b583fa06d2667c79b0bf9092e03884ed0a22092c2d2c5a50672417c38e82f50e7a333c49f4cdb96762962125c51105ea028482f84ed04960ce419e8ccf259a335c2898cde999f1e643a8875b2739092e66784d304952a3e17a8a8e999f144482f8ccf0e760bd40588a8e999f144417a871d06721cec65ec297127d32e60319280996f4c1c0cc44178b8e16ea0ffc1ff082e0972650c5d5112d327e2b5936e99371cf46a04c9589ba49022f5c5eb0b7532462bf92da986718440e4862c9863077c7404c2d808a41c441388c509e620944758823119a415c9d890cf171e4fe2605d057119a2e3a5dcc571231603325dac6a90d792e562bd9332972714ac2ea91f128712e3e10b8a46846708b41199332970f4f0439093a925f245da5a4d0f109792b9619182c106f9238682b9176910b1f1c376480d83ce4bba038c06505ea227c02880710e7a14bc834829700ee01d41c282fb1692501a1c2c41921360e12038c065113e11fc406804502da01c457288e11fca0c3405c8827118a22142794b838cfa) (q (ReplayFast.packedGroup 6 0x48ac315415b8496375c72d8039016620a44258827118a2074692901f02b614441b285bd25e213d47e4867d0ae90d9639d85870bf218040a48c4b03b6194c3c58238842300540a792e72056396c1258dd70072407c1088fe509c21b240ea85d5209a3f24185907110463e44ad98f5e842340ac1258dd700721b2437981af061a02cc41588231162310c7af8a9f2586084439d836509524902621d0551f22004c95a4633861a1bba0a7c6c9002a092c0a78d550e4618cc6bf8d59229e20ac412865d11d6516ca708d2d1bb118ce6aa814f002a38f439186330d923bd46218c3f0072158c30885d1257e47cc3e2819d22c24814185882b1dd6197485f4ef58c661c8c2b786c9229e20ac412865d11d61654696c51116bb158c2e88b5d257d18ce391824b1df21bcc8a7882511d6516c6968d290c652d765ae93f29aab35540a74c4b8e76312a6aac0150de6092c6908d250c6524fe81a893e98970364030807b010a0b0449f46338a4a312a0a7c633002a092c0a78dcf049635e439186c90496356403881ab0a221cec0bb8dcd061a25dc33e868708420ba46d4414f8c661c8c2b786c9002a053c7888e53229e06ac41588250cba252447585950a221cec0bb9015061a25dc376867d0f8a3bd20a7c24b0a32053c71e489f84e609bc8ff4633802a3fca2bac2e90841056e72d814f203d00568dd824b0832365444f8419002a03f42ba863302b635547df8517007246847b54d55861a3dea37ad2190cba23c44b045758832386a0adc039014a145c033857509c644bc83895671046209c41288cd103a23aca859563010e164c37a813107f222740ad85af0c72211c85b85e4913f18cc28b84190496386c0a78f7c908b00e462246339f0210668dd88450831183e39186c922a2177490185630cfa47fc374830d0f8a036c0ea863288ff229430744199f0e106400a857504961c8c6aa847f0a22144c1a690d9173a010c18585d520e220ac412865d11d647fc90c945b0cfa1f146e980ef0e762014263908288ff092c851847f113e0c2c6d350a38e46428c44f95670086369a851cd571d9a353a6aad0a30496471c6e58d552393144c03851c78496471c1868d50a38f0ba412591c70a220d340d780b71056197476aced523fd471e1258d510e4606bc05b913528993e1e20c8f86a2771b2489d4419883246ee84b8014a3430c2c622518b8d2a480a89dc723288510664228015083244ec71d918b03aa00e428b94e1188a23b417d830b103a20b47d4518b8072145c03394e10e4631144768969061a33dc40e81a100b6021c7a985d5029245ca826c05b06220ba41d8904ca277211489d5187846e021289dc4191fd9428e0ea83b10622016c2ea82e9209b04a40179460905b00e41d8805b00ce20b404382c10292428ca304fbf85d21a5490e4b7383aa177490185630d1e1f62422d2e70029106600a9097083111666248e268833005420c835301fa1454624803f0a2a1c8ca70946b11d623a447688c3119a2074a2084f32a161164ab144198a2a092c0a78e3e80cb0ba420c4015908a092c6ca8015108a2dcc03285171ed63efc826487590ea09ea826d2d11ef93efe766830927123dea7b6c67d0d360b041704e1d80ce258498f9280908b0054032824b108a2dde28b851325a236d2422c24b108a2ddc6bc4de189b220125bbc84500ca2dcc00a824b16ee37849118db49bc3019400a8b73108a2ddc39186c92712159c1258353033a0704a7088eb2256023c6f080471c3a03946da909305f61bac33e904109fe036c2de91ba9c3b4b446c54de1a5a2369a5bbc24b1eda5382422c065002a2dcc42294e111d644ac5bb8ef721260bec7df4b77918641fc77248459c3a005600a8f8089971444a1440159df62dcc03280150a2250a4265401596e6019412593890996488c84982fb1b72070401d80671fca06b42b384e30d922ddc3088fad1e86005439988450cba1bbc3e291dc96ef1b242ba84e31ff214f47a14b7380ca113e2b3894e882f03e420b4365881a128422787c50ff506fe20181be80cb019471f806506ca3e1a47acde1104d0d961b2806511ea3e021b2c0651f0e0d940328b7316ee1a547f64b778a223fb402f856309f52dce0328efb263a01947c0484d8072021c852930e80cb01948268365049644ec6a5804904962ddc5b982e90a26538447588f111d2230c4a484f109e617042df867d0cfe213434d82e0909b233439186c90aea138c4264459aa1a1de434f8459283144ee826851329c223ac47488ed1186233440e94412ac6543487ec5bd26990196032904ca15b03e4949504da09a0d94856824b2102355a877c525084142b6877904d215943c628b8e1ca1df413470d50e791da258285fc5630bb6017ca01867d0d1e1ba4834c3ed267941361b2904d20d2092c6bc824b229e209447581ab05d2538428890810d921c8c39d86c502ee19f46e5830d12ed42061748b6aa0d3145c98e8f8d1ded2dae39d8b6aa09b0d947be8f8d8d2a50f25b5c6950a4a1b121b2c24b06ca2dac7c68eed1eea36ac0458e309f1b092c28980651a9e37f470c8e1d80ce41325b5c36509da132c5b583649b271cec0bb4b6b8a2631225b2c0670a2623ac47488ed1186233440e84f32a16022433e8b498d360b0435e471d84963652032c513049601921b2c71d06ca3eb41258b491a9e) (ReplayFast.packedGroup 6 0x15c40ee882320ae033403092ef07aa0f640c0821b01621f7402987dd00a2013c3b187590d32207c5118a0714620dd40ec8a3308ee1b8451b481f8ec61d643ee80510d320e445138a31144209cc65947dd9322263c8b14229829e077408581a11046415c97794711745053e0858cd700da08a40a787dd102700e428b828e8fbb1ebc5c0414f8452335c036810b0ae21f744119057029e03323eec7dd016e067420c414f8216335c8e49117029d1ebe2b88419033a02dc4119057019a076c3d7422999ae042c17d80e905f60c2c5c8808d193903a62b880390a2e08a40748593046648123eed25718a6023418882fb18c606bc05b47af87260e5c7b9465183b6066c30e8ce4847b011c4ad410b8ca2042c11e4651821615c41c98bc90f5e10640ce92c303862f6c3ee90570ca11f765e28861118223a43ee911717c22fa402495530a261c8427982f517051f765e283cb07b20e4c1c88b7502fe05444ff8239084a27f2085c3d507b2060410d85cf0ace4e2408581dd0722289c4a78c9d073e332a032c31300ae01923e4c513222e30423d7c1db07260e5c5df8bc903ce066c30e8bf88ca34bbc5f445cf87aa0f2c1ec83d71d1910661ea83d907260e5c0c993072aad08f65ad8c56829f0e4c1cb81db03ba079c63488a31a3104ce1eb83d900b202ac27393a281d70e541c8813281d300e42b88823104e209482b881d11d62e1a046c2e71d01004e6408cc5002603a411e84e7015a023428888ef0a2e2fa469485870ac64544308943d128e174495f855b187e19f465987c50d8e453c18590510ddd023647784e7015a053c02e916300c203ac2e78bf909ce02b402e916300c2173c1ca8391072e176409381490832021c046803d058204cc5e744198b1610645fd8819119a19422e7c05d07220e5c01c85d9024e04a42e5c149033a492a075c4e7015a01748b1806107262fa469480390f9231bc0d09205104e2074043814901d5053e2e585cf17d230fc694914f03560544928882900c2212c3d78d310682410c0ed814e8f5f162c07745cf8b96162c20c80670b9e2fe45e28bfb25020d0440c881d119a23b4a8589610d361c8480e45cf8b1610641c9931d189a313c1a085630ba2184495f862d2ae6173a2e5c24b0b162ec45b188bf0ac6174430891f30426173c95f423d81d2331412585cb0dee1ebc11e87dd11dd08f611e8be88fbb092c1ec83cb02fe15ac0338071178a4a0440d881911862334a2088130a111ebe37b8b9d17c230e498e8d0e8def1bdc5ce85171a1d1bde28c884e8b9703a40098cc504960e4c96185cb173a34645f08c690c2206849028823119a343c1258b9d0b1610642b580670a2e14247cf8d1c8b97092c2c5823d17f22dd45af8be908322fec2ea8067007e0e4432888cf11a6230c41084f320fe19f42e58bce8ca3019c2b586111f3e142211ec24b0422213c03840e981d2042e84b8c2e81d70e441cb92fa81d3331412583cb07b203f40bf80e92a221594849831507222e440a889fd01d60e7c64e40eb8b16341c06d8517140103a612583d9079603f40bf80e9240201848d681db01d62e446688151072227f428c93e51036207c461884b277a042c0a7c239095212aa075c01707aa0f64970821e81d333ac2c5841919ad004e662858b07aa0f6431b814f043e004c8d6909701d2077c63b841918dd03a65b1824b07960f640bf89f502a22d82009cc5711de0f5c1ea83cb07b23a3430481df0cc215b401c86f703c6068400980eb01d248144118829104a4154486955d109623ac0c695950ca21ebc11e94d909061f7428b89831202179a5b1c24b176e10645d14b61989e106461f414f829e3312477c24b1721053e12583cb07b20e4c1cb92c30c2e056c0bf819b033a07040e181db11de14445af814f16fe145c61f414f833a198402080b31052212c11d823d02a212a45cc814f0c4e18025afc24b16ea145c5f448ef8cc215b45af8b6116ea054411d884b11de53625b0c04128252d7e5bf8bc5226e48125adc1c102b52d6630e954c953f01cc74f492787d610948328926914718740cd46538386056a307c7772985056e30b9556829f0e4c1c8814f02b62d8c2128b5e82b70e4c1c8842b087a2d620a7c39307222d6c5b0843116d103be00a814f02b6194c71e80ef0e4615bc125835322a21844288859523ca183a44bc30b0f17495c1b2d05123fd03be12583651b9e01c4022851101de092c5d188a30baa36340d080b31056197439d88971b9a0c3490c91ff0f8a19f43fd87eb21050d96391856f0de600e41088d1111463d5c0d09205104e20a4412881d109623ac2ca85110baa0d92329c15b029e005471e872304960d4c3c58ba3174a3764a2d88eb104a44ac92b8da90ca6480c2ed868f07da183a329c72304961e2c6ec945b11d620946e79379035e194c6e6478b8f1600e4391856f0d9245442ee92030ac6144433e8595108a4684475830d104a44ac90286e903421f1469d8f551e6631c46378b728f1708447f540098012003c9cd4653a4ae092c0ea85d5209a368a108c51900e1056e10880151cb6092c6eb80391a4a053c37986531fca517c7af81a10166209c414881d1096056c2ec852506c9056e72d86531fca517c7af81a10de6056a329ce5b0496375c01c86c90de606bc18680b3105619740ad85dd2406158c308867d0aeb))) (q (ReplayFast.packedGroup 6 0x4a5a7cad2972646516a696c5631a592e960ef8f948c1f10c430746dfa7122e9216cc2d923dd0b7616e86dea47314ac300447189c611c2697c3051a5d12ce2ea84b2a11f15f48474479839611e2549c0f1152503ae02f80eaa4571234a6244178c26105a2d2c0450b492d361058b4c843319c410c5225839205c290ec01725c1486e1fd94b89927004c64940cf8aee033a136c04704d909a60238268a42f1a0ca1d47c1815e1f02908d5e52891482600d92c8a3fb415c60c51f98c3a084c4ab4f2b8ba23caa8fac61126d5291e82b88cd148d3e5654a8661033e05447ca4b458e462d12647c4e3191d07e62c281f8985b144c61651e9808a144c6cb51e58a6254728eec03d059202228e8c595263e4a128e3c69b058246ee29286c2a33b1b4c95e518d89ba1cec4024a69a40201e41a087312afa29a28c3c21100050a3e01c828ea2eb480429c9346a2c3146476648ef859223ba8afc56b0a2e4cea89bd063225a4482897c6c9272d3b2e02e8eca9dd7157477545218a4241ca870c55f29ed42fe2be92e4a147188c41a50838a3e50a283ec51502a248f494250798a5e41e2832c04320e1413688493fca0873d2c80281ef1d5d406e25193ea9fff1b249454fbf804a007404e4f9f85d60d227c3c4a32a6d3dce729806d1bdd23d602288f501713c4618583051f693bd6a44906c9d97147c7654eeb8a3e1672765c5d922193a7e30b81bd0c593a060d590e1229d387685a81c9024a52d40b843a780760e9a6edc30d036225da6ecc34124213556308918c9a770cb41b34d2d8bba30ca694c82320ae487c76541d183a2427a1e2c3c504262d6403d95bf1c4108061009386991b184491987e70bd21b743fd4c81807e13ca629c7270ade165a626c5bd28a1312e01c80b8988701ccaa04c1983ba4bba602c7930cda4d4a5fcc4e70ac64c6a175d08b0946036207ac0510532100417591c101e903a601c851701d20bec1474bc98ac24a7a09fc5b9027e03ea5dcc0571ffd2e960e086170ace4644318951b25f92e1e03194d4947f291451f835d14752e1680d950a96d3004c0b68a8919a10eb61d6801302da334464e8a8980be0ba407543ad96d21c843918c09002605b41d68d1d09ba4f54185804320e2209c8ea801307220e5c6858b850ac64f9c5ae8c4f18ee06c41cf80e512e2044c5448d44970b20140ce8d0b00260e441cb862727ce2d746278c77073e0394086814916e7149430043ad80261374021830b20e2208c82b8b730646004c0588265075a490c0318827103a4ea4160814917720df418f847722d90eb600983ad17212dce82e8cd696d30c2c02190cf181104960e4816f0249062e42a818a96cb15c48bb4b63809e41f2092c5d502492d862c291d0838b0e441cb805503892d7e28c94052646487a5aec1b702b52a7e2f785fe948716f44ffc179243517ee0bc85310bf51ebe88d80128ca3092c001447987260e4418a84d108f1042e28b8cd6811b0e4c1cb8dda8027004c1a9858b0216000c3d7801313fe0c141a9858b0216000c1c88397011a23ac41280b7261e4624838819d16fe2e7401b85d90251023600983530b1627fc18287290216000c04693af0b2a45d42b68b5f174634a48ce87c50c224772046c511002602343948b5f0ca2251c6594651811a004c995894717150236009872913fe042c056927d1056209432e88eb153e2d7c04685110ca24cac5c2945b176218445ae85870d8e4db2328c6510216004c1a98a9f079609941eb82f913fe49f441288eb104e2074415915500860c143948c8d04522e8ca2d83691a52161c8458a4300c2461a046c08d00260d4c54f83cb04ca0f5c17c89ff24fa209447583050e524ebc114831b14712d7e00983530b16042c00186f7275e343a54fc01306a6162c08580030f5d194600983530b16042c00186510f5f10646684651802627fc394832321120b245c84419815a2a7a085c08d07ae0f541e583d91d1a004c3288c05060a042c4758825016e4e3c0ce84191801042e00986510e523064995810b16f519462b88c810f5e208c82b865100da335a3d7c01319020c14838938f00021ebc62b4a8791d623a4412905722bd2806675832d1811025604a8091006927fe04685ce93ef40f436147c9807e2d92328c393072e1942046c08d19a2004c1a9858b0006302464087c90025263e28985368f93335c2b88393072e01b4394955311d2415c328d297019a19443e449018a3214da3eec43b16310c5e0018cd0811b0e541c880590fba023418b86950539023688b8013193a02345c282c9007a1ca4a358c8c811b004c1a98c9d07960f5c17c8b9100260f641e587dd011a05fc01e82c9120205444fb495b8a2e3872046c1d10119240661f88ef8e5251aa451c51725011f76665801319020d4c1ea83cb09be01642b284b12126488c3ee83190c4e4c9a3eec393072229b453b8431150d1f2606681dd18ad0dd65db82c9198108a65d182c91965053e9868336811b176491c4013998a004c0468c8082171f249d7408d9812042c0a781dd034251c41ba87dd0a220234114914f26f22dfc8a88b9c811b0bec046884f8616327240fd05926f11f76085814f03ba06841ba82fb28e20f541ec8181043601c440f9291006e010c3ee808d222e32b23eec3d707b201f43ee481f9746445c68743758216053c0d080b70452) (q (ReplayFast.packedGroup 6 0x10745898a5f01b60a1406a81170a82151c1488353299e490c986829b06ee0de413182650865098e201947f219a0acc3aa82628537490c14d82e9296a1fea14dd2430056151429f871b14be036c2a085470806045c97d9535076a131415c829b0d790ae620182b3006a51fc028817e850b00ac08b853f211600ac2a085470806297c06d811725f609c61b8836f240e1af208bc37f0bea00ac2a1853f1626297c148811700f6490c32a82851c422aa46738270850b091c140c499043d045e01585450a7e045c24b8371057209c49d58350822f2c4c1408265022e0a441a994cf26390a0608b8403072254e4866875121360af41704271892e0ae41da41179626533c17494b50c5d036e201811715b90356123931480571cec06a94b506fe1fec2fa8403219a1d441c8909b098e1d4ca9c8a3d1626427c1488353299e40d417086a70fe200ac15b89c513961dd44db8271063e26e206ac26516260a441a994cf0e860354174877481ab036c51e816f083a045c5899315015a0354201839105664bec140825f21361ceca9a40db81aa28f40b9837f0bea1d0c13281171626427c1488353299e0ba43ba852b01b60a144da82b30506097c429924315522702142c371240e1af44c5828481ab0ba41328b1305220d4ca6780d50cf2210a06aca3d02de0dfc2fa8117023a2c4c148841d08064ba44c1837105720e14921898501aa4c524c2cd391552339a4c1d4cf05222c4c132835326391dd64db89c30eea1dbc903941b054a271a429cab115862b4c55e4775937a26dc56989c28e8728f4589909f05220dfc20e94cf080617d456d8ad515a22b3c4c2924315d218fc4dd87430ef21dd456f8ae725d20a345638ab913920ed43fc8799294e2b8c57089830df20a9442986a093932b6c56a8ae90c7e126498689c188360c3472049bb85221074589837f159e26149218ae915b617d456a863f299e2b4407e94a7130223dca0c498585221074589837f159e272c4e494cf15a217d456a8adb02de045c07e825f056601ec98a8aad026a53443208905130a529c57487f515ce1dd495149b5938227244da8ad313752c4e52f824902320764227947e94f3100c8544a5f883a4b0c51ec37f0806137453c467986da4c72148c73b05211886a69819324be51fa2ddc25f05310a462018679052254e43c383bb0b760f8c08b8695147a06741bf8511299e425c8f8827d2756137452f8285012614ac03e862100e234140d78c8a94bf15042a8862c8b770e442018679052254e4346878707da0eec08b837f033a533c2fa862f0b76520a33cc19d299e0ba4589862e852354d4148429b8cf21aa2148c40305220674a6783910c5e1e0ca5991d704be426a148ca5f0a8214fc1bb836d06e628f40ce837f299e100c31781bf2966047414882830566024c35e82b7053601f424c8e20a13f48dc84f947e94bf297c0ce8a7fa99e18ba53cc53102fd297e0ce840329660a0c14890f70f060ddc1b98a3d299e0e44a9a862d04fa15441f6867b056e426a51ec5570a8e0674a67862c88674c7451e8a5f14fe2b4c529843314f129fe52d843314fd297e52f8433149128f651c843314794c7e151941aa63b282450b8a0d143a2b4e1518ad2a62f1e6436048fd8d521b021bfc73b06fd169e2d38fe486ff0dfc3c3875107221b14263903486ff100c86682e90d8a1b0c148920706fd193609a864d11f94c5624c90eca61b106c5548fe6a4871e5c24d83b4a40f125c3cc82bb076943b656b821aa153092408c817e996f1d440b783ba97fb0c347f04add87761d5c07d4ad7996e064a15bc2b7057a0aca557c0392485107624a8403083a137c48d91450e761fea463c8c70ed62aba569c76f28352abe876879c8c432f340778bfc883b091c124841d092a188490390a88c43152c2a8862095532aa45578ad30c9a2b72557c6450c822b5a554caab155218fc557530780f64fc220ec403092a0eec3a9841ca5fb4bf4803872320054bf63948725204d4bee142953885670474a7942af85660aba976c17925d94be629892f4a5ef1b4c2ad52f590ce3e1a972c611039a47ca310c5430c412e560f38b94a5b7416494b526f808a49bc94b5271807e49c48c452c9809a030295cc1e7217d4ad626e84aa85db1cb425585ff2b6a0bb2958c5711182231482b88cd11da4aae97793fd0c82164a157c2af00691bf637e84910f3e43d43f0525b85de05e491a925b10854aa61778a90a17b1a1c85e52a785620d3a3c5c6870f1520461c6838f10214a961b280b6a52b006c011849510ce027a666c7eb0946196a13ec545199909de01e8084800f09f40038276a50f1d4c3ae86988f83120c2428a5e8c4342a420e80f10c421f02935c3db079a0be2933c56104c1302ea8a92831be620946059266a4d34bbc9918c9ea4cf23ac64f4c338baa30ca925c1a1222a208ca075247914e48aa829d26b20a64fda91fc33d28a5457e033915e97f321945fc523da72a46762aa92688b3715fc2cd50678262419a871c1790499225e3438896a17b0c2c47a4c0b9816208a7c3c0a1013a01dc9664b538a8a46725a8c27d010604325a7c2a306aa42f2589c401296524c61588f868973129449843c1897a0f0425c4afb8ee2438c9db4af7890a120c5894af595ea2d3c57b864d16a52bd65a88af50c7e2bea5a8c6410c8a2d428f7d4d92646) (ReplayFast.packedGroup 6 0x19f455f831d223616ec5bf82c91855072e0098b5d184a24dc4a09057232e431c5e2911b16fe487c1648bff26ba30aa0e3c391072e2d8a0c1c3930722135423e415b998a1cb43908cdf0026056c0c18423038e09940e581cd0641072e1c9839116162c242128431085e2c320e3c19d0026071c66080eb1a3a000c0e581cd17f5072e5009084838f067400983d707aa1b240e383a3039a2f3c075841317c1071e05b882b0cba4554376862f06d1060e0c181c703960e8e1968c09193a000c0758cd0839733040758d1d000628020e3c0131996135414882650026071c0e5839307222f4c617831b008211ec8b8418387ae0f540c183a3195603ac681841380060d3c51d43a38306004c11383d707aa13541a4839307222c545838af716220fac23b84b7162e22ec3bb91070745060e00983d707aa09940c181cb06920c6c5834183a112004c0e68bda82b71cb40c1815b05231b24675418387260e442148ab7085e060c21884371565060e1c983911632111455a415b87260e440ad818316462c643fb87f916522c9459387a50ee24d7c9db418382b6060c3a184130e421f143fc87f30dda27444e78b2f165624dc20a93b72abe0a42209c15b0026060c3a183930722104c1f893b712ca22543d68b0d165a11f43ba47ad89aa1fdc9158b390eea2c3a209cb2b08261fdc4ba9247166d1d0e45488ab12ce25ec9db841396561fe43078b3483070e4458d87f70ff22c8458e8b1f0f5a12343b58413276a1f2a0adc013044e0e4c1c8815b1632120c58e83f7298e12da0adc4a90026089c39083eb0e86120c25b88bb116e22e44b388a72246247c9db815b0f8a1fcc37689d313aa2cdc49b84152abe529a0adc72d07260e4423e8d0b0ade183c0ad89d713b22aec6318183269d1dd63bb83a304ca0c623a1c72d07262c2c25483930026089c3a18393072211f43af83d5164a1ffc87287f104ca45bc2b383208e870fac3f98b29164a4b7c9b1442987260e443a184290fb91d0e1c983911566109455a467980da15dc1968ef4885f108c1ea83cb07260e443fb87f909be2ce45938b1f166a2ccc21793b71576258c1229123294a2bc215ec2bd0f3918be1c98391085610f458c4621a86241940228cac8833194420c8cee8b77015caf245b5a0ae4f8222ad223212653ac22a4557982203ac60344c5973a2f846898d0f0a2e00e46cb44698026337a22ac1cb0631100e328841917c10ed6415841d0cba16f4b0086f08527146401f80630ae21b8c2ca9305033251b447482a307f2415c5a780cd10ee047e247812f129903d628c81988123018c9f4402b812200ac234846b080618bc08f80f4812305e4048884909890a367eb81bf860a38ea06ac1ab25490246201802b098a0ec40488293051a155c26184d308ce11a422a846b0722008c03b80732382490c06a8ad70f3634e41da8aa91a0216341a781be8aaf00ac23381968a8f06ac77b441d808a447427a43b58c5e17dc04e8f8700ee10741da41bf941a06fc50544c58122100c0b990dc88671f0c8e1441d883a06840d28c28883b309c0d58c50876b2f2c5e6819f178d0e1690d83fb11350dfe3b5921b0f4a4d7a1bcc76f0f390dde86482ff1c4d0dc624c849705650d4628a807085b74ddc15ed1b70cd106662b891d0832f01345a140fb860a4322048c02b08d211ac201862f023e024407ac4d502fd0246015846908d618bc9e3846700a2024416d85ba812300ac26a802b08d211ac31793c700a2047c23385c70bee03d42ab85510c2e185407d809106a103d6015846908d618bc201811f0bee171c2e885f324864f1c2338455072218c429f85470a8215142af86550f860af40cc8197005e497c24c8223295a03d484680031a3634546888c8b0cc22a3215ec0510056119c07d82bd06a34c5c90842bd8a82151c048c051012249e209fc13f01f616d42fc42b99086057a142c07b01b1024e28c95688057100c015809307b6137c142816f21ed0ade4d6899706b6264a142c4030056024c1ed84df049229fa138c645092652aa08ec79d01b746dc3324097a36e199a049c0970126036c13894cf023a285c3b78a1c823b025c04980db04e2047424c9243083a0a1415b42b380e6035a142c2850566284215bc271012e024c06d8a1c85670a6c50f4283a1663f520dfc3551411036e12494b08127025c06d94cf0156159c0df824908ea451c08c8a790eae51fc02892bf0c56154404982b905060302049c0931f3906fe84b81be855f3f946e58517202902ee02b80be812f047424c802b083a025c2a181970336451c08c8a790f0e51fc05d831d055d02ee05d82af85de497a04bd4cf012e11d430b862a850b28645038645143d025e04b841d023a12640c980f90f6e17bc142429b8f3a0a4687a94a6850b533c2fc4097883a047424c840329a600ac04b84c902fd025e20194d307761e1c0c9801b012e02fc18e862084e3067408e8499083a09c414294d305220a6c15781a30352386a157ce0f035e3c9214dce391e7a06847bd4291a12e0a160ce81be84e3132408e42638a7e150c32d411d880600ac26f8cb70769045e1a392af069100ae2018a5f0056151c2a080db022e4bec138802b14be036c2a085470806045c97d8263050a51fc08e82b7055e0b82142c2630056297c06d81170a82151c12f84dd0571098e015837f0bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5437bc0711e7d1b5628c8f3e8d2b0f441e682228cf30fc457d4659807e4bfa32bd26b2345194e3c183ba8c5f0ab4380828882330464a3f4621827617ba2f3c4990445173e2ae84f68b7715c48e7447b8b0a23048ce847a8b6b16f4a6f45a3860a418c49b894120ae465c83b80012861155e0de8617234a2a4c111453f85fe3f5222ac2ff0592115227dc517249913162c59186896f018c2b8803f0a32536a244c40505620be223ec6950a4a19620c5d3f703de1824072818b106111ee2899395118111e601f9227275111ce2c3938c88d314c436044658e4e19e222ac725291510de3948008885f14a44a34429a8da4c142ca819905860b2c4749057019a123c09794a088331624534441586164622201c0a727b908ae1fb822b26c10eb611a88bd26c50e5e25195c882bb06448994145828a4f32084c1310b5204242f390c102b90e56232892e86eb006c0ca434980ca00b466843178a2a50d2032c065052302048ef411b823605fa0f4c6c90afa239a032ccdf198a004c0b6806517a50716031928a80cb00b43b18759198a004c0328699038a11e41c88c9d199630bc343839f14e5064e0408d4108d2028c662402da22e00b40408374805b33141a48a89109e33141a4802d19be2a241ca80130326315c8388cd70ad6138c00980ad069202943b1875f104607a42c393130daa0a4444e860326d907a641188cd17223394a8584710d361b1c8be8290832702941c9839716b207a40fe8603235a064c280819d01720a44411889d09c6335a016ccc508062d74016410ba0b22e1a016ccc508060d241c8839719be0eb401693e70216145c63781a5187d042e5c081a516fd00b6662834901622da41d683950166208c0858317104e475482b882b10e6089c0528391072e4f9c20a8b7b17022e2c5cc8ba316fe138c03692ef01ca0e7c40381eb021a0964a1e802d0cfa001a20ac5171a0e32cc6378c3f287a03941cf867d16a1042e08587c509a20204402410b89a20d245b483ad02160e54059882b0cba208c5bd8b81171644541858bb1243212ac5db4413839e47ca201c34900262ea460f8a891976100c649801318e600e49488d208807004c5d48c9307960f641c983912586194c0bf8c471fca05441cf89fc874706840ee8a06872b00e40218b8a83d30e4c1cb81e886930d243a78cde86eb147c2d14349802642445e9429d80c616d2040c0810e763312040c29d01020bfc64e429d81020c1404082fb07ae0f541e5839507b20e441ba86b506920a721bac08105f60f5c1ea83cb072a0f641c882950693015c7464317862e0c2c1868caa862f2f3c1848bda84ff41848c440818e760202114c3492a85072e01c8515189a4ec2046c039011a41c20b5d18920a2418a0adc31b1491020639c808081d70cb42be8ef4811b4294239408199be0204160872d0e420f5c1e580130d6a1ae404682f902b603ac0e5816b24062dfa0e5c00318720714262416b8e42469c9018c3f28ce2f12075cb9102d6072c02f84fb01d645920e5ccef1a3a30442b7832d00c63bd20b5c03f27be072a0adc7210e5a020435a86b9011a056c1eb83cb05f20b041ec816b00ae55ec37b8229062e01f2114c0ab072e267c13f41cb8a320224a36881d184623b4a2641838a3251b20b5c6f7098a05ac02491e9188a34c20adc3d701020f2c390872d0d6a1ae404682f9234e196402f957b09f614fc2a1916502b603aa0b5cb7517d200eca35415b80261cb4390815b0412195c32d85f3237d056e1eb83d50eca0f642f785ff0692004c710831d0486060c3e282910b9e01048b840eb87ae0f6403e408d81d6412416082ef19d61b242b780130f5e02340ad8ca517ae1e2c677415b870e05ac024815b03962efa0adc6c9070e4c3c8b8882b104619748aa894902b505ae6088cad2a062f82046c419000601cc93a84030c42343c0468d191046138caae8c6881d70bbc6758013209205ac07581c5185d03ae1c380eb17ae2efc5f081cb979e071e00492ce82d7000c0b58c3881d70e1c07586211056208c32e9155129248640adc1cb02b503ae0098ca5186a33bc0e38687033a4a92040ccdf01d60202004c56f0d9224dc487900b1282210482b832d211e41dc0688367292a1224004864b10d61eaca2541cb8ade1b248059057065a423c83b80d106ce52543d284890012192c435944a82b7301c9678c1081d74bb400940818e5a337c0e58cc502b61c841148b9100760b2407586c901022584a2185171b2e23a433e9057243e0dd2075ccc1184603ac0318d1d0a32280498240818592020442294e111d623a4895905723fe487c33e8375977e16ec603408185921464040855720ee0cb44188837225625248ff9219168a1dcca2c866d125a244434442298e5a337c0e58cc502b61c8400183a306ea104c20a803b05922f3c6228517045110563968b8b16ea011c622927d105619748ff867d0a221d8c1eb88fc8827004c20984551739104e00982c908aa32b21d1c00301d62e7468e83a30b7619f489d8d0e8747000c26241cb99be33140ad872d0e420e541c8801327aa2d741d1819d039207346278c37184a2f1436481cb218e4a94412867d11d65134288841316fe412461c958d279630aa209c2c90a3230ac0758c388747004c396872102b633149ea8391024a004c6278c370d92072c37686eb0f8a) (ReplayFast.packedGroup 6 0x1bec84d8ce9023e264494386a9041e1fc21b6c2650e76264c27584e706da40f44ca86bd04de22f434c49d789d60a8c1528997207a26aa3aec9af13260d4c28893750eba0a8c4cb459193621cec3fd880509ba13640198031003e009c4d28993135e486c4b288f712c642dc3b589d113aa1d744cb82a306a61daca0d82650b2127562fb85f51342268ca689419132203f426b49d389d6139c3b487730ed61a644f546a98ff61e5c27584e92a6e08742fe85990fca1aa43b387850d79274600f80272185164639d85510a82139c31595e30ba619d225ac483085612d2023c0470b2126f605289bc8867126c219482f834220ba4e7c03f2839272e0e794a89377092c6d944358c2226ea1a1c04509e50b6621a90c480f701ec16c42dd86860b72067c039019d272639195a68e23144c38848578076215a4e3c04115e5039e1c780e6938b150cac249c38d92485a2c8c3070b212706270932e937b15ac6f949bb8abe57124dcc03b23f51b3e02191a081df089c07745798af21b3a399c03d0e6526de5ad958e831f138c0c749b596ba47aa3aec4eb13ed04162118999132a1d7423681051319262e4d4899f09de268247dc1ef1e492266a0c88fb113110ce2a9855107be1254219498588c245124c1c5530a92125c54e497b892e0d1a1e1c0bf06390b5e5fe8e3a85a30b5c1e182d082c342dc0b043779d4a0ddc7eb47b38f2e1ecc8e149758072145c8c48825019d25362a885490cb524be43686a0923b1c9cab348fda0ae233410b48e780da49ba15ac2b50d511be64d586f9136522f63c38998917304644cc48ab933a26c421e8998858b0b14166803f096e13c4279806d0ae21ca49959513170a4c1447488ed0f26254c1949057119a20745528935241a474a454c7272aa5226e08f8877059d21ae2898577014a302c9bc440ba66e102a429c1790a624e4a428c577251d20be008800d20aa415c417484f8b0e02b430d92f6908f0c0c7ed4845836236820acc91d02b1210e8909323280920be0ee949e90170f3c1dd945c900342bc94947f394b228e41ad8a488fbb1c9418280eb065a000484342aba5b6453a153c2ab054e202a149c40905251f663b587a50f95091624c824509bd197e254872106c628fa004c72500124862244c13b0272197a243c12f090e25321cac36f091106460c8849f07290576230815c8f8709248da47b7890a12d23d7c3ff08ce137a3d6c15126cd1e2e24b846f06da137a3bad3d1016d1d161fe8131297e211c42890b712de17943a2879e81bf4ab406f475d87de52da0b1c16300551d0e3cc82bb07cd1bde892958687e71c5415d871a85ab121415183f305a907e639887e7095607e42a684c709b21554353880107cd184e0de91c48b3b157c8874569a43e0cb42be92d48a9720bc9d44377865a3fc2141c28312fa0c0c71b40fb81f60dda294c6c91fed0e5e3cd85fe870f152c2a1859c85270ac41cb41cb808a50c2095c16f0bb22dca029c1a50256361c0e581a51e86014c0d581a501463c92029c1a500a60a4c394830523d23d021bdc68725e2331c3784293834a0a4a130d431226a4e62029c1a503563c940d88fd500a61c8c7a887d70e85014e0d581a51e4a01040e5834904c239e40ce81b11faa15c40298f4b06f6209447595531e990dee92b8f2f24b619f4a998f4c80a731842b180530a52285427c868b0d2217341f687cf0c61098632882608527445c79f4261a22e3d2a0e5c12b03560694792819d1b0e157c0bc852d21c633d41308255093253042ff400fa0ae1b2444e800f20ed04ae0d581a51e4a01040d8819d06f60a4c09590e11cf504ae2af90e1180630043c181cb1cf205b40958e7c83971d743b09431060a3004601855f0a561b548398e7d1d06072c73f4293852606947a1437b852606947a181a503623cf41bd852b033a069402086131e5209942af90730ad21dd43c58783070e2dbc37b8c768f171e6c6388c790bfe15dc196814922851e0eac187d90b8e1f3a3bac0630ee915a62af852b034a41cc1bd80410c263ca403185690eeb16ec3ba4569834a184c346855f0a5641cc1bd80411e5209942b48c6718d63d7437bcd29286115a60ce81a50c260dec03180410ad2500434d86f7104a50c237bc831119e41dc31a8f628ad309f42de830527610dee295819d034a01040d58f250c263ca437b855f00c6031c2b48783062213448bd940904a205240ed901b019a0dec41982c129351e0e7a585151e991bde132855f014a41cc2b486f71e96317c62d8f4d1ea2138406791010c06063a37bc4d128e645ea2b4c5690b39184e0d28f2d034a01040ce861302561e0c37b8f3a8f07018c3c1412b82563baa3c1c2fd24a914862af85208c271444309812b08951dd67ae85151ec5184e79f85151e8116eea18905920ed0a4e0d280410362067414987750c263d4c28c84c5042239ec2dd8f488eeb184c7a982110e523d22309cc6318ca47cc30986150da90a4e0d581a51e4a0a4c2e893d88dab479ca1e4293834a1b54149474389aa45b22ddc305219d0a4e3a181a5008206ac7928775033a16ec1828c5f18b63d2c73c8571239e230c14984f28b771dd4838882511d616ec6008e791cfa300ca0293b10e52240474185bd23da39d48e587d88eeb162c0018f4b0e520c146cb8f568e8706943a1475f80c64c14572946c8e87)) (q (ReplayFast.packedGroup 6 0x1e8c31b87f0823707444c98117020a26c4139899702ba26741af8995135e1dac1fd879f12ca247c10791570ffe09c44c2899d135e266c3d48483209644a412992dd1342089c14383cf023509c6211842b228a266a0aec9af13621dac0e8899307f61e7c4b19123020a083c019801f004e00c43fb89b3134a09c44c8826f294e266c0ae899506fe111c2118443131a09141ff899882bb150400f815c84e700cc00f802700620d644ce87f7136626944d7849107f61dac3cf8963224609c4a55826f1321057622b815d0785058e28a83f0822f26c40e88993020a00cc00f8027006226bc1fd87a112c625944b79123123e20542c888c7134a045c3fb89b304e226440b1899b294e09be31b863f087a268a0b1c9b1020a1fdc4d987d904ca074410784e70846058c13982d9250e107a0b1c499003e00c41ff90cd076e137c122878902c6048a08bc0330062007c01389a504ca07444c989af07f626c4107899d0ffe40fc4c884b5133609bc455843f022e2652137c2651faa0f0411a898d08c211744ca826f1331045e2a0801f0f7e116c20f80bf064104164028105022e119c1454117822e04141ff839103a2083c27584df07b610cc4c187871769045e08b828b890a26c208bc1d105d6045c107828b0642264c4d8899704ca0a8c46389ae8517041417583ff022e150485083b707760a2c1328769132e4c7c4d742eb820a0ffc08b810503a213ac4c989b10ff626bc4eb903d118e1af41329538851707444c9411783a2264c4d8810503a20a2c1ff89ad06c2265423392e90d51041608289b105d607441458993135a26bc4cc94cb06c225944ca891f022e115c307899a822f041408b82b7935a1ca42d08fe4822f04140e88993135a0d844ca828b056e125c4cc89b1041e154c013854908460b64218899b228a057406c811707e60d2a082c1d1041e140c1328993136226bc4cc826f020a26241c2842305b222ac21887c3092a266a1c2c50304ca26bc4d882eb03a2264c4cc826f020a262490d896f102a26544e883fb041e13ac7ea83850d8611b43fe899d207a1edc4cb446d8aa2150423694a8870b07444c989b1135e486c4b288f712c642dc019801f004e00c440289a5099e13544ea410583a2264c4d8921b12c6448c2c8838512de20544b28895132a0fec4cc820f0d623f5433c810502a212f44ce46b1841e108c18c464580063ada281c1d1132626c44d78999276e258c8918591118d12360018e44888b1c8c72643f18a2637121cac77107e10b664d88999088a2632139c993133209cc4d442938c8a2642145c993135a0d8c4ce41d183a226c4149828b13620744242428b85161aa2129c0270a92094a149c9b103a213ac27382930eb21a643544293891a0b641ca820f092e074400f80270a061adc149809a8a0726c40e886a8890b26b4372899488c3150400f8461017e0c6a149c2b10aa6009c2a4811723624eac149437380064bf216cc1d10ff6074416c849b0fd626c41b9899c85b3074416c89b086db3f6c1968ea885b3009c019801f0062265c4d689a5135e1dac1b682b505b226ac31b879d12c625b44958919299a26a4331858f0d6e267a1b6c9ad0aa6152438c86af06d90b663b584eb09ce1fc4250875313360ad44d5879d12c624ac45394cd13520b644ca828b0d310ad627582b486e7265c4d6835d090a154c2a489af06e61c6435786a886e70fdc3b584a106e6266a246c1d110090fc61f89366887b13a41dec1430bdd0bae3bb876b13bd0a1e019801f004e00c44ce89a5046e26220e8c1d1050e1fdc4d9428783a226c439682eb092a1ad4358820f0f4a0a1c95389ab1352265c3178701237a4dca143c20f050d0bae0e884050d6a1ac404087f713660bac4f789f113da27844f4937712c624ac891862f294e52944ee863f139a24c44f242eb8d6a074420287f713661e9435880810066007c0138031135626bc4d4899b134a12349bb89631256448c31787df04e2265c31f89911262268a143c0270a92422c175872d236107461078541003e0a1c0e880c101f62652129cf9f06950746396820f004e15240e8908b05d646c20e8c99d050e1cb435a86b90d62083c019801f004e00c40e889b11356267c4d789a913a60fdc3cf896312560d2c4cb82ad090a0a24a2b832d0a06268c4d283bd132208c48948e87084610f412888b904a5074635c81d1133d1ab6343900283a3074435a820f0dce1ab44d446e7933a1ac44d582870a0626c44d789a313a60fdc1de879f132225bc40a903f134d1ab62738687200119b675785131d650ef6274814329c617ba0e8c99d13620a1c10789af13a61ad435c86b10a820fdcaf5879f12d624944d589a9133219b4200868913161e241de90cd03a20c6a143c6ad050e26744d8899904ca57ac4d746ad8d6a26c44d486e713290dce215934286d71374402420f841e0d4c27584e713621cec4d682e9135e1dac3ce896f102a1aa43728699132a1e1c1b9836b133226744cb83eb087a1eda354c36d1359164627583c705460a944eb8997135626cc81d86f326c9083e4d8873b135a26bc3b587fb0b2226243ae899f041e1ab41b6c6e11351083e4d8873b100a1fec4d7876b06a6264c4eb941b06da265c2a48027211609942c889890f2e131c26e84d9135a486c4b183fb0f1e139c1a48553006626ac35e8719057e) (q (ReplayFast.packedGroup 6 0x10663cc9350880b480400b85890e621064060854527550f2600983c90e6210147be441fa2ea12aa202c3410a2e004ca7d86870cb2230416088cd0706542c34d854d0f2e45d21e4c2fb190a106208fc3ad007a0d747bf80670ad6145c27182b70792047c766872329c21bd489d946b170a23ac47488ed04d60b0c165879320ae233440e937d010e04c420292d11d15047e1a98517192e326474882eb25a2047a10bc3151685047e7488c99192e00f4033856b0a2e3e64a7d868727d211e446092b1042e0b0c16590570b2641749778665023e244a1e4c51705f60c2420f8c4929c210a45a1805907923a2a214d2d11f1d107e18482fb1d223e4c5a180591f32145ca7d868708f2230416083b3a0ae0eca202c0a7260a4bbc0c78809056a0cc42d781850c921e9c23f4401a6fa14942e8944e87fb233440e937d010e149479543fb9c4a01c47cc43f1807a23ac47488ed1186207427984f1011209ac1d343eb834e062a1e4c0a7007a019c2b5851709c623ac47488ed1186415c46682b5103a4174977950b26fa0224156848f026a1e4c16583c9114a241449a83eb0dfe22742d786490bc90fae7cc895309e50f4e320937c879753243be43b9a992242a10bc8eb11d2230c82b88cd09e63e6410b8e8a875b0ee41d6908106b90ade1ae82b71f090eb61d6835d06a63dfc63d8c7d1c320f2c74290e912e90f2e1d68e1907720d747bf82b71eee1cc403385170a4a4b9c76d85d102ee18047b78149061a213216cc01305b10f1e5c282ad0a2e51ac0cc83f911350ee67be83ad06ba0ee47bf43c38ab2151464643b9a392386a1d6c56706ba253c7b543938c2232342c2917e86bb3de4394835c86bf1844919435d9efe53947bf835f06ba0e4c7c68e1886bf145c01c835e87273dfc968835d86ba0dbc1c9435d8a2e162c1ae835f1c3e4cac001946b11d2379482b912105890e4e2b5851707260eb46448c871ee24cac3649485170a23ac4748f8f0d3a44ac46683030dd64df437a87730f8e1a2449189291222254448c89650bc616bc3ce866513ce063a1d6c56b0a2e2a8a1c9cf7d0a2e162c01f800328d60b147434385a4ba559c11b82c106ff1c8434d91ba86df00f4477435f860a365a1aec039007e387a19ec8fd11810b6600f805916a6159405583410b120b642ad42eb80c615c401e842885b3159402c8525257a41043de86aa857f0cf42ca41418c0205042ff42b78b1600547bf42b5871a0e3c40341b9a22e3b020cac19515da2bf41ad8b00832b0654575835d15dd06561ac836315fd05063c28d3c8243074c9a080ab0c2e048209cc0031d69048600f80f100aa06e40ca8a9304461a5409c814124ee0ee4090416382c6402428c8dc2822b1b2439285688223045400281108537445c7d44293854a0d84167428b91120cd2143c699005a158c8f383ed0b9a18b2139c04100a602e2138c21f01bd09be0d08253a48a3062123c077057d091622d94ce846f542c39f9188846b0c2429f422b821e044c11b889f06d1083e0eb94a883a306bc18680b683231b2421b86ea82bb145c1a6413788820eb207ac03f01e9046e474954e822f000c7544065879601941a984de820b0b14a3540db865a02d6022927a812f1e6c2fc4033879e100465e4031a5e24264ac64027884a52f200fc097133a04140188627134213ac27487d30f9a009c4cc83eb003e10944cd8393032243543b3899113661e6c4d1864d135d007e08287cd0fa61f5c273801e806304142a8854109ce263431687810fae1f3401389990876007e00f8d0301020adc0324027820a1f343e987d709d613a41c8876707a6194c01385d5199d009e2a8854108ea43ea00fc0330062007c01389a5020a154427584e90a921ecc3b389b322fe04dc7f34097816a0414019801f004e00c44d08117044e057406d94cf21ee1fd44c480fd136626bc3fc83fd135a269409b8745134617c44cf858f012e1e8206dc0330062007c0138105022e26944cc82270fea26cc09b80db02350576082815d0a82007c0e880bf084611ac2378999132a03ec13290e5135d045e08280b513421e040ae87d709d613a43e6820f0ece0f2c08b420f87a60f7c26f415d803e02d408285530aa213ac01984e9004e152401883530ff21fd41a489a1134a26cc4d68781026e1f343b38799275645fc0ae41d1820a02d431389a082374edc4d740b582360414019801f004e00c43fc87f5135a26cc4d289af07f61dbc09b86fd0536265c4cd84970169057637c8d46826f09bc149411b8b7a0414019801f004e00c44c9840502361fd415a815d135a1be42d089a5135e1dbc3ce896312d624ac891813703a226a43bf86b7020a00cc018801f004e26943fa86f909d6139c274899f0b1e350c69f872b204e17e430087cf0ece0d4c310894d0276000c3dc8499048e091487641d1856a26ac08287f51366009c2a4862f0512265c1e3836f092e4a9c3f0826f01b105763fc8104823704143fc8993080a16f42a985510a82139c019801f09d2009c2a48031135a260c08d87150d5e1acc2cf898b133e26942c78d13208a17e4300848912e5046e3fa8104822f0f5426f410583a22744082811703a2264c4d88273132e00cc00f8027006226bc1fd876b0f3e25944b6896f123e246440a815d133a046c4c684410456264425189a522ae1ffc11a87cb0cca) (ReplayFast.packedGroup 6 0x23c44a4900b189200fca8983c6818b0314968811f057e17c41ed80eb014e12bc39185510ace09d460c905711d253842888db51fae4e24a068ef71fc2046429f42758be20f6c39185511b6a519479f40eb8d921c8c03680a709c60bfc1969121029e03ac89b910b106209d4340868504d61e44895818f101248643d5838f0b6112be2ea862687b74b447d442bf823e17c439186c907b612bc15f855925a215ac271858b0c1e18bc31f853d1d4a004c2c5801519e65774802463f809a18fc9708e7c8c7f0054a328f4a8c5f159400a8d6c8ab3175445785590c4f4d0417d81d30d921c8c2b3856b09c64d5a15fc11f0be20f6c391856b05fe189c02c94290ba2500c288867d057d189e08f85f107b612bc1a985671b6a4b24aea940c8c430bfc2b395ad257e372c3e2839f096222ca1b8c1c10ace50346da409b8ace39f46c58c6d281a013403985310136075c0b4947f1ea60dc497a460f8ad6138c0098d7d187639bca3285311da611ccad08f148ab302a49738e7d2bf2362a257c7230b160dbc4b0895b11d6113400a84af25a239ba257d12b0d9217544578bd90c06063c0548e76889b11349688f00889b1c8c4b088eb22561b242ea9341115e2f6417d86032276063c33e80a924063d2a1edc6c90ad6138c009858b25a23a5c65785591f6a0f6c6d395f928ca14c42a08ee908e614f47e243db8d921c8c2b584e32656256c4748ee90baa1d044578fc52aba3cc21cdd2d1200d0c3e9739006818b15ac08f80130a260314053806d23de0f6c39186c906ba5384624930511d623c44748331065e44ac456818f1292415c466900b183251dc9fe85af0bca240c47f8907110223743a587a70f62229437682fb061e4d042578ee5073606b422643db87b617164c785070a050f6e289806d23de330c7e987411de201242d48daf009a14c42e287210e523ef417a8f8707b632f22e2c5130ad6553c87988e90b7a415c8ec8c191e7116a6024806d0a264a040a8881b10324fa4a1088c3148e4ef2062c5130ace162c30787230d92538462488eb2256215446185a9212e16847338d65277a01342de80c51cea2a5474e92bf0f8a1bb417d80c08b53144ca7088ed103a23a446688eb11863124391856b0b16019c01f950b26fa4a04a868089288254ac34f81570b521a0c2e288f910f60b3c1a98003212e399a307c58b1f62263c32290970c1e36f41258eac8c1f53ec46588210a26019c9408efe841f159c10745f1a5a23fc22e6c2ad1286437c35045a1802a000a2cfc6110b0e110a2c8c08f022115a61f283df043634e22b2d2d11b81156e8b492c905820bec1b445599f8e005474b455396f207e2222c7290889154624889608a933f143288e9c8a8339d43288f308a7f0e7c39d8a748a0f1c8c036856b0a2653ec8f788c120ae2334977905d28ee18d49fe81e5055a40e49ad88868a0715ac2898f2689d7131c6df44e9802208f2273c3410831137e3c987950a0d12f683a8ee4896b16149d6917e8923145c03691ef007a029c2b584e311d223b482b88cd056a207482e947728aa542c9be93a90f260ab416588a5126a241c2f2874d0b5e323c350448982a22e520a7d121065a053a242c51300ce00fc8af950b011242ec27943c780da538439188e9260a415c1e392ee820b00fc39481048907006c9844479a0ae203223acd4f1bfa05448af437189620e7c1b88a6c823f047c7bf40d98b0e01cc00982f705c64b1406c42a186220a82237c58520e248f441142b78cba5464315411f856e047a00fc01f109d11b600f9230828b007c0a24095803e0252235c01f0e1d119e00f916288c3007c3da445d803e4c6a22dc01f0e3d110e00f855a806b007c01a443f93920c8c621411f823e10fc221444780264b148c14443823e3df422183051ef1110e2c5800323d230b43948e88887f47247be44338e52559a218c5310d850eb61f0802b28b90e16177952885b3518c6c8411f823e386a0a3c2ef08d1047e08f8147222e36520a3c14705b2047c7bf8567129e365402680c105f63a1c7be8513070a144c1d643859efa3e147668f6a828f0adc0a342118e4e10ca0a3cf7f0422051c1c2804d1ef210c47be443d92aa49221e4c11914dd0eb67b583ad07f60f221aec57106b910eeac189c50f9a42bc3164433865a4c1208cc3bf0232174c300443188621ca4289856b2a9e23ac474912b1186415c46692ef20ba18d46418c7f03b60c948d28edd00924ef42df952b0b7a270c06244319e4a1ca4036954f11d2415c977924903b622fc7c144298d3611a21fdc5130ad653ec343804b08f61c84a9543ad9efa53ec7b5438585b23a1a0a3c2d9028e3a1c7c28f7d1efe3de41aed121264622a216cc11f0e3a0adc2c580031ef90ade88b82119b2a047e7bf835d075a047c15b82110e62019c28b82d9061608dc8e3925c85b3047c70d42119c3608447be42b7823e0eb47bf851705b20adc1fd80a7007a019c28b84e30ba24b9ca1e8525070a2a2c33e86cf0e46538489d8dfb28d60664475826728f50e1601e80670ad6145c1c28e2487f73a443678de4870b0c2c1c242d99efe0eb41ae851707f61b3c6248e1e823f0d7408f8f7f075a0b6496887310a2e3a1c2148f7c8857019c30888bf2466076c2f080cd22124df2214d4fb08f60f269588f8285b30d7408f8731075a3dfc1a083c905b2)))) (q (q (ReplayFast.packedGroup 6 0x553a21ec06d08791a7e84b8ef28d13425c73446798e4643ca08dc03f00ce138c95893f7251613cc82b86d7023519661af8ec08ca71b1c22e464d807e019c2b58729265651ac879952b11d223b41668779119a20749be881727c9191697186308c7f02c400f43c989da0d4c2c5839b1b0e01b41ae87291b7a553c4749057119a4bbc92493fd03b60f246dd462f986612cc8a089e28b531f9c7f7456588f64ac46e344af96da4c02248cd6900063702226c58b07cb3f5c0018ea08737359c0018db4871f16142484373a5a2113c02b811f0b160dcc84b92e107360f9497e838e87cb36c407585a91e110e6e39483e50a260d747a38dbd20323bfa1b9c11f06e6425c1cd8eb71ad243c473543db8a26145c6b6439b8e5239a44ad8d6686e70f6c2c5800306e615941cd895b08990f6e2c580030e520f94a4295b707b602a479f43db8ad61d04257901720520f6c7ae46278e6a4072310c5131c75183e17784308be3162c0018e3a8b8b3b3c4ad8d868b63000c73445919fc2000c75145598a623e1a2a9c61d2465124630d86d308850cce188833288eb1c8c075895b1c050fee70980eb1a990f966da895b1ded0e3e780895b1b810dc62c583710005086e01f913c818b0f941ef821b2309007e08f809b018a0e3c00983fb003e047c04d80c5071e004c23a85530ac6174488b852520ea50f427c868b006e12446ae8d490cc2079c51785f90c021a540a1817e8923145c1b784910cc2025c7048e4b0e5a10ec0bb82bf1fcd124628b856b22be164c0a884911bc5154e2c58e571ee637bc8f78f950a22145c1a687210e52391417a853f8cea141e3ab85d3283d11d608f809b018a0e3c00986110b0a45fc71d85630ba21494a1e84f90d22006c00c843e88b314fc2cc443fa5262fe200fc11f0026007c71d8563222e149483a943d0d161a446a885630ba213e401b801b087e1984720443f8a2e1624056856b22be164c0a888e9178e23341f6937d088617844fc401f8b12004c308917f1c76158c2e88525287a007c27c868b0daa006c40043fb9c5a158c2e891170a4a41d427c843f006e198423a438f80260e3c330843f131e140c22c83fb0a0e37d21fdc98f0c2216141fd917f1bd612ac1af81f909b217b419d4459a9f6232c41088c1119a144c2b5858b0ca211646ae80672a1a228c9be81492c12382222cc58b00060d0432886110aa653ec46088cd0a2615ac960443f97a238cc3f385990e5a0d7c2c287d30f9a17a47838766871f144c3798c9f11d623a446188cd29f60e3c6f3806d23de49a49fe8e3303b60f262f09194871f327c476881d11d2233447588c30b1619440018d4f06e30d4c24240c58136047c0628371071e004c391806d1f2a101471d438f818a0dc4391838f002638ec1e48661080b158c36487230ba2445c292943d09f2025c33e868b0d22006c1f6862b0f8a1ba432e88f112c2357494987cd0da90f262b187230b16445c83a943d0cfa48fc17f83c9002a35244ad8de2879338044ad8d52877b161c21f438f9c5a158c88b90751a9e256c6fe43718ad639642b185d1222e149483a8d5f1c16145c03388a31032233409cd5cb26f9031628980c508b2171471a40c58a26162c06285a11892379a062c5130ad6162c71a8df70d0e53ec32888c11196357c466882100ce4fa49be88a3029217848ac8e0a81370314009811f0272026c1c783710ace0f240e086172952026c0638013023e04e41c783710792048430b81c125a201b42b38405281a35f46e98ba11b9619840f391ef035a144438b8149136e17fc555876107791016036851723de3c547f38cb902a206b41cf862d103616f42c843c9a5a2031c08f821d1fde19840f38a2e86e3159c055845d0da21614308917f0da642bc95f87c523b256b436392d10aa208d47eb87290dda3cfc8fe89368137047c84b801302720e3c1e485670ad64b442ac85b10be2075c31084050c1e0dc404d4405862a10140cb8d6c81371984968939910b2026a310d40d1af917c696885f11f163a922f8c66125a208d430793990be223ac47988ad10d218847378eb9035a0e7c2588a130892076c20695928c43185c2b380ab0b1251942218ba10da226da307d2d10aca33ccaeb8eae8be31984968939911d6215404d8a9507b63c2a04dc09b1da516c668d8ec12bae374a2acc36f007a17c42d884050c1e0c542ac45b19d8216c4737460fa43a48022f8cf01200a16c60a8866122bd156601e85590cc2457c0a88ef68ab3019c78a8f5b1fce228c41f873287b719849cc91272b8d0f262b380ab08ba1b442c2861122fe1b4c85786c725a20f242a883da8a7f14c417a8d2a87b7159cad68319259218442b3862d033a1d046be85650e5218821e4c36f0aa23f5a1c7c3db027304e42e28513027201b48f780131f5e144c2b380ab071d04e628980130b16425c29f804b0d0e263c281913d079204e42ac8dbb04963aaa2acc51300961a1c89e94fb1196208403388a31df90f2639083c88a7f425c28986f30ab23ebc33094d911d623a447688551186233440e853f06a612142d8824b1d2516c66b28d7724022a5490e8d848a7f162c29f45598ace02ac009858b0a7e154639883928a7f000c74943c98ace02ac1c9438f8c2216149ca88e92a9e1c841c942bf873e0f2213ac2fb168608d2075c35d0d9215ac391851329c2) (q (ReplayFast.packedGroup 6 0x744a7814c803b007408d81f10ace0aa404d863f039a46441ae80c3006e0bec7a3872322762e147b6946a86bb464400b92011ced0aa62c58e7900063d2c133d0910c7d007600e844f0299007604d811b0162007c848801d1e7e03ac7a3401d8162007c2b381cd2322007401b909103e20d2404d811b0ad610ac1338f3118aa3cdc95884f3087619f435286d10cf5099e79f94fb25623d1204dc11b01621c5404d414d83e23cec08dc11b04ce053408d81f106ba099434f80670152138c072895b114600ec391881b10322024466950b055219c437c414d829a046c133c567129e0d720a6c37903e2046c0a6858b04ce0e4c113837284cf0de40f8811b04ce53f40a682270026162c1bf858b0727445c1f2437f972e371c24885db07910de608d835d844e18fa133c14d03e2425c2c58d7b1cd6000c88b8f00829b046c11381f10ace02c42b5806d183247bc419905711a223a400f863527fa53842ca869b0bc2253c39082270162007c0a6860f1b9105361af8fdc823707c42b39097023e0d240e6835d04ce4e248488bb901860bec08d837907260dfc1cd814d1d4a46e47f7439b86ba099c08f93892122159c0e68bb901860bec84b811b06f207c41a4839306fe3a4c8dc8fae829b45840a6437f8152138c304933f1fe2138c0548609267e3ec41bf9161034e3fa21c9d09706f2159c0e69191002e2ee4848938924020e6c8c880172402159c055873107263aaa1cdce931d4a0dfc0d38ea286f3159c0e68bb92712446c6b389bb1b4609560d3839f141e51fc1db83ff04a9046e133811f0ace073406182fb232200dc5dc909127120d7488d81f10ad60e6c1bc811b23ea45bc8e785bd0f8a230c9de83c71fe1046e08d80e51fde03ac0f68fd286f30e6c08f911b06ba099c9c49091039a046c8c880370ad610ac7f381a7239e28644618665122e259c7f784f106f228721cdc11f22360d7413393892122464401b856b07361c3c8fa85bd1b6a19e46de439b823e446c1ae8267271242442b381cd0236464401b8bb901ca07c41a480ab0de615446e981ed1b59046e0728637087a069c7f0811b0e1d099e96881f10b16099c1f2437f80ce0394054856b09c653ec1f888c10b26415446683d32565099e1ae811f03e2099c1cd837f25ca3f721e3c7230de90dfe01d806d0ad607bc9248ac91066415c16088d111d218d41bf896084cf01b41ae80e5015207c42b5858b09c60e6c01d85910b6233c497e8ced200e1654a3583c711d62024133826b227516c62c8839b03e203ac7ef459187360d74072811f039a07c41a485670ad61644a428fd50856069c21e8d010e0116461cd835d023e07340f883490ace02ac2c88fd70de600ec072811b03da3eec65494868b231bcc1ae839b007603940f8856b1faa10ac0d3843d200a3eec0f6c1ed0a050e6e08f911b03e236c21aec11f06ba07c484b858b0736424477b90972236159c0e68bb91af21ae440d950d0ab70524992439b9cd642440018f0086bb047c0e6911b0ace425c2b591912122030c01b82fb1af20d7477e91f522de10ac8e785bd0f8a44ac461921928823c5a1aec11b1ded0b1639d924083e34b442b587290b2a23a482b81f1023e0b144ad835d0e5207c408f82c512b61b921aec11f06a6425c2c58c190b623bda162c2c5290a15ac394859511d2415c0f8839b0b8a156c79e858b06ba194479f435d9e7e1ca42b5859511e245540f8811f066e4c6415188eb118601249de85c10b7e39dc2b587290b2a23ac46184f3060623a4466912b11e6138c053806d06ba18d44088c5913862214602455b83e215ac394859511d2415c162811f1832156ca4283530b1616422adc56b0e521654474905703e2047c60c88eb10aa171454a912b11e245541cd88c30ace12c42ad83030e523a942b380ab277a16f475592bf0f8a2a1437686531d59171637281f10ad61ca42ca88e920ae0b141cd9485023e425c2c58c190b8a39b43288f0a8b8b07c42b587290b2a23c48aa88e920ae0e6c08f8567096217142adc5310ab51716394856b0b2a07c408f88e920ae3064344439b8e52047c84b85c5023e30641a9858b07350f26055929d17f10b1631f81f1a5a215ac394859511da207488d8227212e1c741e4806703e2015c8c9864d0076022479f8e7700ce0b12326c64d1da507c6033856b0e521654476881d06a6162c0f88003007e1b9c04482c584220b1238ec227212e0f2410c864d1ded08661b782188793446c1e48db48e2b446c6c3470f81ca36cc6dd81a708791c068e5843a843300ec03380e5015215ac271932b0e5223ac47488ed170a2024466881d26fa021c0988671055202a427182191076240c49a86a10d92063c7c8860b0bc91bf699b942a8df320ec49a86a08dcf39d41b78d628d631b2c49741f19b160dbc798414d80ce15ac02480e50152089c271868729f6230446588c520aa233441088ed193e4fa49be950b01120ad4403814902aa05343ca82a504b61a8449989351232229433281f12566067499241ed80da02a427194fb1182415c466880725de417431a825b04b207b435846e5a12e3b3a35cc8c329f63b920fbd2ef20ba18d49fe848f055a04d40fb935b10bd1ade054856b09c653ec28188c120ae233444e92ef20ba18d436581ed055a1ac681c88890d411aaeab78c948d5320c446788eb171e) (ReplayFast.packedGroup 6 0x42248a682b28737035412382fd24fa20ac32e833923fe1a14340921909c6208c052939b0f4e1c9c2b589490d92402c021891d003a237c3028505056a2544a77896308464ddc1908a5a85670c8c159436f848e0354133839a84570bf493e882b0cba47fc342868124321e9c393882511d6516c629882723aa455402181ab01ce08aa1aec5ab0b8508ae393822a8673099c0028ff084cf091c06a826724fa0bf48194267848e0354002927d1056197417e84fb222e2eec5db85630e521744a1e867d0d221a2c83486f081ab3ea4123800501aa3ec20c7d4dd00a50356182828f031e047c973943d222e35dc33e80d4831f4b9ca1e911729ba35dc33e8053254904de36483050e4e02942b5806d22420cb489b8831106e442c54388252256063c8aa9399016e48643d58367292a1dcc09b4247848e080212ac6c90e4e00745ef856b1bde44840c8832d08ca20dc33e82c1129210a4382424783f6007c0028247222e1b241b782ff003a138c5ba943d29ba19f46a69063126e3e442024247803a0dbc88b8d5e8403007471d41eb86723542002c35d04ce07ac226801d0ad63a94123811f040200141db872d073a1ca412a439d896a346a12ac53116961cb493e882b22aa0bf400983e9073a095478a43e98a621cb4ada87d70b1a45b43f484a9099e4b341b383e727660c8c0a19182876f010c3308260800b14c42c58caf000a1524396839d8b32036469540058e52162c330945b04c223ac00285a510aa3b44a92854084030074123811f0ad60e7402184fb05fa1ca413086610402374a123c3b70a6205e41cb8cd1048d0ede1cd839d851e369a1cdc4fb1b690d76133835d0a4a445c00e80fb0636294428b8db0806f331429285630ba213e401b943d0d161a4433e809707da47cc0ce81cf01663ecc415865d07e10d7629285630ba213e401b943d0d161a4433e911728620c14394828f076d0a6e10484ab137e465415484db099217b43a1428f8ad6145c01c80ba84cf007c0f5801d051e37bc5f08be5048e099c6ab428f803e4b9c1bf94dd222e00741cd8d50848f49cc17b92ec83f7007471341eb851e445c7eb81fb073a0a3c88b8f11003a1ca40f5811f048e49f4411905725de076c1ae8fef0c2e255a123cfc504031cb452c832103e31f5c2cc41eb873a15ac0fd828f222e14c403680a70de6138c0bc8397053649f4021882320ae233415a906d25de0c8c192832903b612cc0f886110b0a2d3417891950e261fb42f0850f0d361e4c1f282eb0102219c77b848304023cfc0f580e5100e095c12d82470d420f9c49a83e911490f961cb86d119a20f26857860084ab0c847f381b1073e2b1408c8b4083f70e7414791171e2214c4063863704aa33146798fb524ae208c82b92ef101a076c821811f0c2e06dc9c3825d03f605e494a90fe84ab445c03680a70de615ac27187291f2a047c14d927d008620ac411826122aa415c46682b520da4bbc92483250652076c320850f0f2609541638369095212b487f81b7039e3d4a1cec28f003a0dce88b8e3a85d716140369057119a41b4977832303b61c6490a9194851f0e741b983c91b82145c7da803d19e233b403680c70de615ac788828f05d6204c0ce8721023e4a3c23781b720850f26973943d0a4a19f4348868b0ac6174427c80370036331400e83c924ae0c2c41588230cba415c46683e507e2047c9488813172e36246e3929308b50fc62e88563012e0fb48f9862b039e1f141908b3b0de10f96977806d0ad62034924811f29ba362428b937d0c8244e21e4ccc500da36946538ca9194625d4773851707da3ecc9288413023d0dce1e4872906e636d21e4c5630ba250f4292867d0d221a2c27c8037060a1ca4a188373076f20ac04b865d0de21f145c8942e873b007400f8e37003a0e74716836f1aad0e7600e8e1d0ac61744a1e852529ba13e404b86910d16006c00c839d076e4a4c5e98bf8876f00741cd8d5c873b537400e839d07370dbc1cd439da9ba2dd46a58d4d07da03948f9819d08790e6e00e8d4f1bfa383428b821885531cb415443938e5a0aa47f742ed82f20bb21bfc01d1c6d0de617f8921114a0e7434282c7000d0dce01c85170ad6519c4b0956711d20d549d042a992ae15545b0428f8ad6145c1338f11007246241478825239e047a133c01d1c5a0dbc7224255919a01b4271863d0c8207cc20186b10a1d082e00e8d5081770c14219401d8176113c058801d0162073400f401d803e02ec2b3940d0416425c2c593890dbe007428b90d90a260abc6c582551af9082e05d805904ce0c4c8cf84cb003902ee10583730176144c7eb420b817602c4105911b003e0dcc2898511055257b475242a98176144c15483730416446c08f80b1003e52143948ff1029e3f821b9c4cb01750aa605d85110162082c88d801f2bda02ec105911b222e144c75287290162007ca428013023e144c2b380ab00da3e541548fef0c2211742c2838f0d8e1b441ae883122560dcc06290b886e71bb41818fe086bb306479f42a98e5201b47ca85130382185c2b391d90c621e042e38cd308b63fba105cb77017507c688b8fee8177159c00e81c1017600740e086170ace18c43eb831928f24b8a0aac793014e00ec94282b510120554338914a829b180488f85ff0416336208dc0a31b69026e46092b120ae23340fb401d8ace))) (q (ReplayFast.packedGroup 6 0x19c5e08bbd007a15ac83f86871192230446593e9119a20840a48c5d06d650d49be80891bda1f1415285e10bc60c2432185fd0d961b342de85d50d42378c496892b073e24844b183b8856f145c62442af800a1cec15782b3800a0d4c013801f0692007426e919b19920ada157c005004e007c0fc851706a60d2400e8def1786158c70e8525287a378c348868b07da47cc4e582bf1bd90a1e1a983492475081e00e8e4083f30014013801f003a028c6a84027800a47240fc820720b6009c7d485630979081e0138fa9222e368a0fcc02703f200141a98349023e081c9c84267919a0ad4a1a8793019d09063458237839e1e0a103c517007208da0fcc0271f5106e61208149273d05de909871882370bd414b837d092a5402074ccd303f23fba073c4b503f1035639882f6804f0c2c002801d004e149439d8cdb02ee0c7a037c70d26d9009e0219071104623340138013023e00142b5806f00da03a406a811b0a62039a06ac04320e2208c82b905d06462034074806d0a2203540dc8ba103f2374a0dcc823119a15ac07340d58a22010c838882320ae4bbc0ed80a509c601b415a880d252203a441391d5119a20ac32e856b0b161cec0738177173e362c6ea82af234a06bc06a8d7c81cf0bd439d9529086219d434d87852b96143a037c04320e220944758827103a208c46680270026047c002856b00de559ca6c872101ce019c82d943526fa021c34d85e1029206e432c83410b5215320dcc58b056600548ac8f1681cf010c838882511d65364415865d0d9e039c6b68ba10372374a073c53101cd01be02190711056197400e858b0a22145c03780e707b62e846e980ef0373107c6ea40e78496039c0dc8ec30e761162073c2f51da901be28b8511008641c441288eb0c6e516c39087231b6a092c17a8c151d8654a421892870d4a19d48578757283d009e013806f01ce0012097c39f03620442073c52501cd01be002802700de0d4c00e82070236367c0368043014a15ac27190712ace2abc92e882311fa0b2c1619057119a0ad482e92ef0c6a123c09787932941081e185800505ea010c00e856b20e2559c411872120ae417419182068237010c2b5830b24ae1b3c89c9567104637543909057119a11bc97793fd0c82374a037c51100de039e1a9834900860074a1e85d10d221a2c04b83ed23e606740e780b31046415c82e832309ba1cec143406f8a2e046a013c02700de00141a9834900860074073823704ce1c8416382f78682106466442c78e420ade1a983492476137462e880324821294143c31f0701099e021801d0ad6367cab340e786a60d2491d80e70e42099c2b185d10a4a025c27c8cc9002e1aaa133c24b06a60d245d086cf1992375211bc0670ad650f42e885250d221a2c04b83ed23e60674902882307fa209a037c0050146009c037826700ce1c8402183530ad613741b58c5d23364fbc3e287cd050e304c6078cf71d720acc92b86cf046e4974255882b1046209c8cb869b054a0b04760865d119a2074ac5937d010e19f434c85e10bc60524377866b0bfa1b3435085bd0baa24b44958e6f1242258c1cf83ca850f50f42e885250d160a1c2e5860085671b3c76142678e42010c6b685d125ce537429292571ac2358c413805301ca475462e86011ad60524547406f8086417a013c517000a01bc13380050b1e1c8470e8353069248ec26e836b18ba466c9f7880315020efc54c8cc9094212e43e08a7107ee009c53d42678b1e144439083530692028c6b68b7d0ac650f48a8868b1ac210ec62e8119292235aa037c517000a01bc073ce1d06a60d2491d84dd0e760dac62e919b27de200c54187cd077e2a6c66484a114ea0fdc3f88a7d0902009a037c3530692028c6b68b7d0ac650f42e8830b24ae19f4348868b10560fb415b4005800a01bc073801d1c52144c00e858b0006140c83f8deb0e421114958847b1c95039e073800500de162c0018e951a5e30b20fdd3e3104e23141a1867d104623340468b492869039e002851312b901be073806f03f508ae072843c81cf263c00240d9803a37a201bc56b006d01be2b58005006f144c02280ba800b01bc1bf806f000a039c06c801d222e372428b8067061e3c249288037023d039e06c806f01ce099c1158fbb1b4a18448f9819d0e4625a2115c0e701b201bc115811f25ce50f433e830b22764a940d58d7a84cf08ac08f866101b20074a1e80fb0cfa48fa123c639113908ae06c806f003a00da073d11701b301bc7eb40d5a73647fc90c87a70d021a141ae80e704d901be12380d504ce0ce41b7927d104a23ac62982fd0ad6010c48e85110e4e208c82b91211056252432e80a5003a138c364939b23fe486480586030d021a141cd82b3023e0bdc115858722fe036417e927d1056197490c87c523fe1a1433e84e3104602949cd87a70c061c9c2b589490d92402c46688b122aa11a434d8b450e060cac19387db0fbe19543ff8981130e1784254891f0a1e0da43e5806f058e0e2c452422b85fa49f4415865d23fe1a1434092190f4e303c1ae822b169639ba17bc2fd24fa20ac32e91ff0d0a1a0490c87a71a2e0d741158b4b1e290ace17e817905ee0e5c93a82b285ef1f149128e6f181e089c3d38665122e24544b388b5123e4ddc30587cb1cfa108c0d881b706422b1a159cd1903724bb416082f705c6) (q (ReplayFast.packedGroup 6 0x31c00e92a905de14c40808513004e06fc12a4101804602a400e806d025a1c8c7ca800504ca15aca708211148223a47228e0105a2415c46693bb10ee4bbc0b093fc81b31f3431540a983f203640aa82010202008c113800504ca00742c585130b42000c73280a90cc20614a6c41558c6e00740aa8def003a04046fb851329c223b440e88e9119a23ac4618723004600142b582071bc64aa46a4803f28824df4a86952b0ef24d62103c023003a04046fb851329c223a44668723000a15ac024895b2a56352433e82ef10920184214850a82ab055410041f580e614c404f817d0c22161c8bf92c5160654020aac023044e162c2d0812d803a390c080c1f9003a1884080812d003a008c03691ef1c8104b600e8e3b020204b43908155004600746a887c929b239020c2c8eb11d223b446188cd103a0dc2096c12d020215ac2ca87310f9206120f5d1a5282e4b0a0aac01d0b1605520c2c353004600740f5824b030a35720f5c023003a37d40c2c6610ad6165447488cd11da207447588c30de6008c0028265003a162c2428d5102ab19446f44101803a1884080812d01b2008c0028155044e004c39082dd096a22fc8e684d9258905561a0824b003a35445c2869b0c4d04b600e85f11bd102a600a812c8047055401180a9023e007495a8e4082ab0abc0338517000a047c132801d0ad6138c0c280a7003e4ac408288a103d623a44769057119a207482e92ef249218d415681db03e607d470791a502aa4e1a0f5c2af0a2e001400e89610dae3e346408e3a830b00740c28de882ab03840aa8dfe830b008c1a98349000a02a408f8539235a1cd426e919b1bb20b948a6410581124fe44749057119a4bbc32493fc811318f431c808880470dfc05486f30046081c0c285130209061608f80a900461ca4103954f11d2415c97781db0a2623349fe85e1232a001400e856b1aa205e429882ef0bf6120c2de85d5270e4eec6fc81ef1c11008e0fc801d0b16008c2468dea804707ac28b856b265623a4466937d0bc223b440e88eb118607e400e818503f2047c0548005003a162c00182dd17ca2f8410c8e0302de016c09281c90baa12741d784af00462cfa10cc58b000602a42c481eb265623b440e88f122aa1ca4033851703f2047c00e803b0432021c709814903fa1db40db824f004612a492c828d23c10abe0548005023e00745e98d5117aa09ae02882ef02f214c404f80750a6205e44ff82ed19b217fa0f5c01d1bd202a4002811f003a162c0f5800317c22f9404c8d5681530074721811f000a00742c5826b06a60d2405482af0a22145c4a380a306990abea7088ed103a23a447588c3000a00747c680a304160abc0758e3a855f23342b5937d0bc200740c2c2b31bdd02a60fc87230ad61b2400e824b02ba53844788949201623b440e88e9119a23ac46184e3247606145c2937d0d3a0abc0548f91267e395c5fb85af0c1a00fca20950d2a561de483342af803a092c0ae94e111d223342b5937d0bc223b440e88eb11860acc5f289b51c2506161258b791aba26d40c2426b823e0074135844503f20abc71b81f9003a0adc289828d04a90ade00e856b0b2a23a482b88cd224237bc00282ef00a200742b581790a6248d42418061093a14246f185e1277616f42fd42af803a057415782b71bd603ac722415d8b16057215bc01d0ad6165415788eb11d223b403388c3119a207410885091bde1784159d4412a1a16f4a1242af803a35244218d5284d7162c0018207803a38ec0fccf8d000906167c88d4c825b357c1258df6820322fc1af81db0bc2022682692ee804f445c722401f8ad620c446788eb2555001600e8005004e389a002c089000a009c00f81f9030a089c1a982b702020d4c1a4801d025907b60b3820519fd06160c28089004e007c0f6800483ef161491e41ed803a4ad47214185855e02240fc8005004e007c100803d00ce145c0c28525010e05241cb873b09ba200c3f282c2830b145c40c881d11fa439a096d23b256a37da044c027003e089c0fc82b3057e02241034101811200f428b907f1182415c46692ef03ee1adc0c281ec8113029c01e80670a2e15ac27192b109e6040482b88cd056a0b1c82e92ef286a4df464f81f503e61e4c156864911d623b4450881d0dfe022414482cb10d9040628b803d256213cca208779014e019c271881911d254340448c9f059609ac3548809025a04042d6880e858714941a98349010e02240a482c10c024aec87742bf804e007415f82c31cae001400e80271cca1cc40fc8517003e13749f792e70a4a31747048fe7077e0e7c53742c3857e0acc002873b004e007c0fc803d000a137462e836b27de1f1416180670a2e00742b594210b2605244749057119a100417b42c383f200f403385170ad60b1c40c808702920b0c2e88b72858707e428b803d00ce15ac163881901120b0c0438149000a009c00f84dd003a2f8c5ef8e4f06120bdc41988d105c20e641cf81251c050bde977924903b6460470942e185820b1c49b943526fa1a6c2f085e30c820b842fe92ef0cfa1a642de88310dde19ac36686a1125a24ac490896329922422163d057119a0f4c97742bf804e007c15981f9007a145c002873b09ba0dac3e28723078e0bec3af42b3857e001439d82b2857f0abc0fc8005004e007c00e8df5056e00746fb87310a2e) (ReplayFast.packedGroup 6 0x1ee0f388fa806f16fc2e08920804700747ed401f88ee0e9200ec0051f1a008c00e801f006e026c8c482d7003e145c011828f01364624186807b013215ac2ca8721007248142c98233023e027c00284d101d6206482b905d06460ba49eb40eb803e145c011828f01364624186807b013215ac2ca8721007248142c98233023e027c36d82fb00ce0294002826509c645e404382c107f20df4191905d106220cc45088d1020a50d41498665123221f204fcc5d1fa9026e011801f051e00e40338517014a0014132856b09c6208c4138825119a2074475937d286a45e404394e10b260fe41528131059e21dc49590b70d421d3436582470bc901ee011801f051e0d2401b8517014a001400e856b09c648148c482fb0136206c40c881d119a23b49be94350b2a53842c985e10d361b6c4508639051a027c08f807b1d86478c814409f83423fc47f785531e7d026e011801f231200dc00e82d7013600740028023003e00dc90291890a2e019c01c808702920a3417d819d105a3a9426881b500a63bda04dc0050046007c01b92052312145c0338039010e052418682fb033a047c0d0809f00b620b4afb8f5280f73a94669807b2621026601191890072019c28b80a5000a09942b584e311d223b482b88cd056a207426f9380806f008c00f803900ce145c052800504ca15ac271828f006e03ac61681030dc60d0c46088c304cd00de00f8023239213141478ea0803f026c00f80230ad6144c0228099239200dc080872301763722080c023239201b4289801f0202040a01bc02301324724289801f0de630b40818721006e1b8c2b28342806f00dc011410380460114289856b2a9e54cc4749057119a41749778635091e0ab414480bb051504061088db081d3016c96b40998046144c00f856b00e201142c580988137007c6da40998176124200fc01f004f14c45a5401f800a007c01382e716d5009e00f815d0132008c013914f1046415c82e83230ad606ac0368041251e079415582270136007c8e4800505ce0074298810108420bec0d58353032619f407441018a620c8c0ed82e70202076430b84210d261cec405853106a6064c173805106fa43ac14a802f004a046c0cd40e9a54a03a47f8410185ce01fc5fe835304ca2ac4168887710fe220c4b7810126ee2b1a080cab105460d4c9528334804f026404d8023003e472400282e71e160c340d781d104a6208c769905725de20340ed8f150c3a255c39d9529004e3c5a04dc01f02ba00142178099000a007c188802323920b9c77b914f0766208a04cc005085e007c01191c904963a9200fc0052552007a01ac2ef02f204042419506803f007c2178004804f19f4952401f8046001400f8027013233147808cf3006902660138099003e008c002856b060a027c1778ef70082014c98780bb1046144482b92ef03b605e42419386804f0264036801f000a0144011856b0a26011461680bb0206089c1778137034a009c39186e301360d0a09bc56b0a26008c02280bb1de5040e08f81ab1de5026604c800505de4bb204cc01f0132008c04fc547023d026600f8023000a15ac2c58513008a000c05d8cc51cd6303401ac053036206ac0818fd4803f001401180a504ca15ac27182ef006a031c036886b003e144404c8cc51e0233c4679804101664a3c4158823104e076c32e905720ba027c0bc8483270e3d2c82180e5100e0a9c09b90072736182c30680a91faa0c348ff92190cde1dcc38340a982f202a40804137a3960bc43f683c8813f0c8c0ed80c7023e079c80282a906ed026601a801f004621ac2b58137060a02dc411882520ae23ac82e92ef27320c8c04c809f1fe102a60e784c1049d027e2888005239615ac0118305016e208c82b92ef03b621ac177817909060e5c9c3809f1fde4454634826a813f0e5c82b92ef03b60bc43f683e505d602041e4409983b6047c33083931fe1007e011886b0ad6162c0b08f010082509c0598721003e4bf201ac00505de014401180a50ad6162c27180990a22144c0548cc50cda3c0467980ad00e6456c020809f023e02cc0b4817d10462094475815525fa401ca2d939b200a180c0fa83bd04be084c09f803482ab01cc177805105ba1cb4963950123061fa424c8802815302642898511000a02a42b580230132144c002811f1dee3a940208305016e209447593990cc2004c41391d51056455432e87290a220bbc02880ad00e645740aa90630cfa482401a825f03ea3fba0aac305016e2094475939900a201cc177809f0cc205a40be8ff102aa1e6c1af8d1a82ab0b7400992c7088e3fba04cc00505de0144011856b0b16058466281551e023abc6798041284e02cc97e882501320b74475811f29b207d4802415580460014177815482c31ca4182877482bb028c08f41038206047a0aac9bd25061c845c1412d835e06ac787410383fe040617780510a6205e491a939f00ee13341d5840a8153456c752401f904620940fb801f2009009e01180450a260294002856b09c64ebc879871111d6040c9984023800a3e3409680a900460074013815d29c223a482b92ef1832076c1fd91a508ea082a013c12d003a01fc013800505ce14c43108353004602a403687231f2a029c00282650ad6138ca70933f11d2415c466947727fa16bc2f2890310f60b4439d8b30804f02a4096800500fe))))) (q (q (q (ReplayFast.packedGroup 6 0x36e20caca932a4606ea0b4c0031f023f944498c2082c33e040f38265234a288c09e89f5146a055c21181c32b664394ac88245144d055e7f28d35096228a209ec1e7021605446ad88e71bad042e6c0810b1c0d0346001813d0ace019410e81851466058406882fb060656e406140d1a12e15ec51180d103ae1f5c5038a370dc2055c776819f1e69055e6dc8f431df60b2442b40d19fca12c451486571a6a28844fa835b144a034424b8831146a1ebc42a8a272ac20b240ab40658ace4b840e0801b01864ce4855869500ca0f8417c831908ae52ec0e841618656367209ec00309c20ab409e821d030a288c51983210fae28dc36c813f0296492c94580631ab5052e70b810b1b1d04fe6ce810b1c4504f615680031f02079c09f814b0d2a01941f0813d05f20c6c0b081c329764ce2032c2230bce49ac032414b8636288a09fcfe5064212c45278893144500ae14e82b3004a00aa01bc0e5033e1a1c1cf823d1a6e112412c825b02a6052c208840f006e20f2015c02b022d041629882ef0d1a1b1204fc57b0c12068c08294a2812b1b24018406589460742015c0030056025429882ef2a520a5c34689b7043a0614032809f0e4a3fecada8a2106b60d8c512897b14510196a42856708760f541eb8065068e065204fc1c1030a0baa04ac02b004e14c417791e50a0e025429882ef23ca05a414b80510fae0c3c66f92f8812b3efc02892cb233100ae001809f009a02ac29880270a0e19d40a2819d0382025401586871f923bb41158f34812b4a1c34c875b0ec619dc165809502d204fa0a2c5672819027e15685310a0e19d40a28687013e16f404b86010bf205a44b987610eca1a644338a5727b60c3a0a2cf751c62239c7e4409f8d0e4bc420e88c11c4611e472d40898ace185c8ec86310b7a1f14af992f08057070410e81851461009608b802b039a0094001829d011236e42b380570156027c04c807d87b20f5c03e8466813f018c1a58ffb0e4a1b2412a832d221618ec5ab409983ea1c02044c345005607342b3802505660a745d68ba908761d8433587551b562e9c5d58c5d1fca0c0c2bd84e11bae01b4044851120fe2324460865d10e6415c46692cf20da03349fe8635064a0ca40f986490bc61a84201892d126a1b341bc40899b561a1c62e8fe5058e19d44f182c105f236041f0839f0bde001c13585f880570a7401281450056356c5f78bf31cb602240db81c90131022601f857b014e089c2708515239e230c279867f0d06027c36b88a10c0e181404489511532258c9bb409f952e0b6c54d402b98ba3f9418182650af601148388823104e415ca11881d1b72042c031809f24ca076c01581b71ebd00ae128824d0292059c015808506b6286c54d8a7503620e520a2c2ad044e317470e8321057e295452d876905790096172802185de01440bc92350a620084012814485cb446c14e8e3f22360ab4001804520e2209c46282e5008a446c1569071104e23144118c5d02f227fc9d98fe50b7a171ca1192f10bde3cd40db878c86730acc11941458c0205142ff433582a23bea195cf7520de06d212ac4e104aa487a193c4e104aa4ae218fc67d07090c3e402849b0ff50b2e2ff8601028216cc16541458b66051217bc01d1ca50b961458e9a801f0b9400742b3a5a20aca178c07b05d7087451942e5a11e192c85f42d5803a38f2159c2b305aa0b8614e8729023e0b5e3308a9685ab0acc7c682d18e523174167c32127722962165c67702890b0e0d1928885674b44159812b1f1a0b0a163c3d102f62a7a161c2ad056650f434882bf844e317419083bf14aa296c5258669236e4eda15bc5c90c010ace88b85250ac64b9c2e884f9003217e43008973027616dc0bf83cd080e10240e8924108d6200a157c3051c7d062e017818a855b0bfc1828e30829b053497c42a79f960e7c78d404b8d0e012c0e392cf07120e3443a42a389d234da14ec28f1ff1071e39482ff038d0a4e1968b44851f00747fa4069860a1c94364832d0afa168c3ee9077211e448485f94950e0a0a94a2c8069092621b2145ca4325e10a2627a850f0b7a572a135c8730b7a2324978426782a2280a12fc5bd08f9095641c81e884a7011418293bf2861093e2be92d2848f00746db4233803a3faa089c01d200100de025839f01ca00dc089422586962b2a085c10b2311086e27081c4843305f4879402380463f620e8ca3f0432197c0e8421995060d64533420b8bd2082a109c5190435055e3b881568417161c8a9418b8036062a06cc61501b1081e0b488e4840302944e041ff8e6a349a002c265000907ee2ea88e2801f029c00741f986b20b520abc1570f5904763b7811c83ef0fd4243410987de04220f4c0a703d107d61f181f482030404815857b1d8907d61ef8347083107461ad8a60837f11b411241b5823e3e6a0d2c4c909b605e49cf419b875a4b320c5c5b9028b05142f7418580f630c4747417d807e01240228d4a82c31fcc0b08a4506aa299a0b0c36106ae28ea098c13102c210b4213416194d610e453b415d87e60d1c38d41559ce22e9473f4137a7a64fda098ca4b149a1094527411ba3124974ab3882306b60a72082c86310c2215482b9110820715c40f386610c9d04062b685711d8d03ae3dc861e813f14540fd409b808601047764099833a07346ad8e170316381a032c3d500c9) (ReplayFast.packedGroup 6 0x106433e868b0d220fb49b686c721a646240bcc82b0cba15d208cc38f22fe042e2e88563257a425436a408984660b5409c83490216047c0bc801d183a047c2e88563287a4b9c7c685250d161a447388e9909f2006c00c817d1d8e198404495b308763aec08c949082f315c42e88563003a1cc4a1e92e71f1a14940bc868b0d2213e48c4801b003220ac41188b120ae2d948e994f125a60c8c0ed841907da05f478d8f61035618acad9861f0f8a3f9c20682a708a105f62e8843e82f30c2c7c68faa827304e411941678e76200a09cc139027a3e3400e943d0cfa434c0b341399c860d242b785630d921c8c2e8943d0a4a19f43458691012e0fb431587c50dd224dc4668e3d0a2e04e20b3c3652311055e2ee8e9e829f14948f384f68283162c390814a81ab0d2406a413d803a3fda085c73509ba466c29288030fd21f8c085868b0282059c99b90350d4e46ea085c73509ba200c3f187e90a4a466c43c86bb02ce1a9415b40e78e62166425580e719b613643c540dda59e44b485f40a98e5a052a03ac725029d01ce88b800880d304f4724403581d20342004c0090ca201cc7eb400980e6044c03a810b00e60074723810b02fa00742988179072e00240398081008a01a491a8a5d015200d40308f0303b6014c0ab80dc80d3073c00487211f6e0c2c034410b82fa01cc7598e49039e01140398cfd0012020439081790a62042c7dc923514ba02a401a80611e0a076c02988512011042e356810a82fb060c0be807300121c8409e8045003a3ac44be90ce830705f428980731c8e01cc288818312fa0c740d441839f664f8c41388c50a2205e430085bd25e23e920bec0731fb5042e185810a80e701cc1198fed00e701cc0be911b05a905f60ca807382fa01cc424818282fb06940c2817d034a060c004872105de00740288169060a011486790710a22208c82b93e100c2436a0d4c2ef02f20ae433e902108390696754817d22363fec7f982af01b5060e0c181a384663fb20c1c18322360b540c18195a23638fa0c1c0030012060c396819483070024396818283330e7c0d8810c832b0074022830520e2065441388c50515065665a8cb11d3203a47e6418393fe16f488d82ad083a1a1c0c14185803a3a9a0a6c30501d241c203ac0090102214c03a92ed05c614c40bc804d072e0532074c82b01d2208a0c1cfc91d36036c7e8417d8e5a00220b4c32d1fed058600e8e2e81bb194400e8eb080d31a1c0854009a2360022018c06120ed0026004813f0061002688b814b006249d400e80dd17da394c5f38be91be23174298820705da394472f8303038e002471787c500a201a206ec031003a3fac62e8305008a00c40a587290c6e089c06e82610cca245c4b389ff0b7a107433e93772a522d54177832082bb0fcc8b341578ae24a3a018d11b006101a62988805061e219c0d240318062392462e911720063f944be89ff004e16f478281b111ea42f433e83851f7100c60ae803118ba01a2018d1171caa398c364872502f214c44ff85bd0062055c7184069829649d47f2830102c205e431b82270e4a1b2406e8069222e3afc4ff85bd0a6200c474d8157a46a0bbc5a340698d921c941808157033a02dc415882322aa252482b900b2242347c0344157865a1c940ab81b10449055e392807f02ae06a40b491211e3254947af4169865a1c941808831106e44ac8aa912f08820d9a0b0d117204e4f8c41388c513fe16f4978841d063e3f420abcad902ae2a820aec14b24ea161425a8cdf0fce2d341e1815c82b347dc432415782b2199a0aac01d1cbd052e0108022827f00747ec411382263f6a09ec01d1c8d04de28c91ce82170ed49f140e9a2aa252482b806880cb070c30b806481a30c14987402181a2008419c40d1856600847f64099a846208c8634025807e060a010c025004201f2044c155023d01f600e80031d4d00ae6b789011d310086010829d004a1ca4068802b039a022402b80bd0ace02ac2b6800305f60074053872909c201f404c852926ae16f408582468113008414e80250e520344044802b800600ac1784089804a0084068800318ba03a40e6801d0e52022409b85371f5504de28885190a0e0efc6d48dcd1afe2b346c64089839a00742b38729269616f40448da9021712dca20408985fe1a1c04440e98ace524c31740d181a200940108729053a000c16b911b1d0d034614e8003004a008488d801d0e5203a4a4280d10cc2079c582889316ce12c47f140e9a23601342b3872901a219840f38b05043a185c0e0919f29520c62068d11b023d008601282e118ba03a4012829d0006008400e8df1003a1ca42b68305012635ba010c02500420342074cc5d027a042c0128729053a15b409f80e9003a15b46ac8e150a3204da074c729036e03a450d817d003a356470285190332041c10c413f8e52409209ec0210215045e0d3911482170b4401240d18e520b3a015c003005501960ca91a4804b009408b402ba5c2015c0324025804a000c015829d01a2042ca42909700ae4b8410e81851f0236e40ab833513e9042e14e80250056000c270810b043a0614519813d060a1b6c6ad81c51c2d04f60a5813f249638fa085c2af053a009401580031f02079c30b80d102c21a540b487d70386065408584d70346079c085813d140a27cc37081ab1ab64c0c72d41a384ce)) (q (ReplayFast.packedGroup 6 0x519406280250c220bd43988559067e34243f7400580120014018813d027e00dc03e858b000600740aa8ea7004a0bbc08f81610d360074391802519aa064433e846882ab0074a4291a880fb007401b9485004a004c044811f27da3444800807d2bba3af203ec089003a3434391802502c2064434d867d028d00de01b80250ace075ca06404b81123f5a01bc58b02aa000c00e87230d9200940268611023e01f43a0817d00963aec74c8c17183639c425881c5012a24ec49e85bd23aa21c48d791d9006e39fa025c04b065a0074391856f0ace3f0465884b1086e525c90c81dd0f8a3ccc0cac1c10c6105f600e87230d9215bc7ea8fb71d623c0c34381c5247e24dc49d905723aa21c411e82a3001a08bc06641618e4615bc196829312962524420883911e20d9c85f82312731055600e87230ade159c012804d0026022408f807d202a40046888d0d096214c42398ebd065a10dca4b921903ba1f147ab81c122dd00c6012816100a200c400284450012004c044858b02aa1b2400e8e471ca62fb45f38beb000637c40e8832d0a22057c177855900c2442c3ed87d709861ffa0b0c00502c100c6004800502c2111404480250b16047c0aa801d1c8e39447298be717d6000c6f8832d03a20cdc288888b02be415c01841618112162c0aa801d1c8e38bc7298be70006071c6f84005804a001416a804d042d0016002844f05a903060a482a2800b002408f8005023604f40128567009a030417d946505ea092c2b781611f4e1a1c76691ff0a22144c49b809d1d763d5482b819482c3009417a824b003a0584288809d00c23a9c39186c90ade3eac0e28f41268a24da0b0cecd1f55046e0448232800b009417a811f000a046c0b086870612055476691ff0a22144c49d80a123aa21c40a482a3152238120b7c5d32161046e04482f680130094044858b0146002207ac36904620332049c073023d02463758571128219748cb88f126fe02dc1168596800b38ac0028e508113445c012407d84ea3edc1818fc0806b12a426384d903710096012824680572ecc6b88baf006a360a007d057001d0096015801d1c7a00940be402b804a022400e8305007241c4015882b0cba149401280890e5250f433e868b0d221bc43e285630ba2025c3158cd707d900ae1198025848e00ac2c5851901220d4c03e85710236009484b80f501261654474905723a6076c0b781238382185c1ba92e081eb004c25b94410b7a15c400e85190c221ca407a859511d2415c8e981db024616148c295ad03063f8c08f8ef912f23d02091c11f02a23c72012c02500c6162c1a98123012602a47128f951cc9048e01285190ae21ca42ca88e920ae474c0ed88bf02a9046e048807d096e51042de858b06a600ac08d8093024647640b7c0a90ae214642ca88e920ae3ff49fb8f468247024403e85710a32046c049859511d2415c8e981db01ea0524012801d1cba4fdc12681b71c29046e048807d004a12dca2085bd23ea0b52012c0630ae200fc28c8025023501f6048858b06a601f2017c1c9216a17540b78e1d00b64414091824d22e600bc24c81be8187162c054409386a6162c3908020805700746db80930ade146401f8091280a1c9c47590f3225616f42b3802b0382569406187c504070bec542402b8126162c04883530006159c3648519007e15bc39390f30b7a5014475912b11d22d7c270802b00ae030417d86ed0f8a39dc7c892bf1d5500ae2c5809106a6000c00e8b5f0055074619680a70e4e00742b784e1280a084499f944711e2000403589492a5643cc84786830cfe515c2d59118812700746db856f0b1602445af83530e4e00740018df1060a024a012c03f0a3215c40e893c1004a23a41aa88e083a30d5c1b0854b22ed00ce2888032838b0c249ff4091812204fa0d4c7990ea21d6c34c86bc81230d240448091035207149c48567129e084c0fa873b03a107d62b38617038207d497041d1840607448d68341240214e420c80792136427410f4203803a1464270856f040653843648fcb2b3e3cca109c349011202440d481c52322137400b92012ade0b120e2c567129e02b42c381c48407146462441f3803a3eaa0e2c01d0c2245fc0e2873b191a3fda0e2c519003a31247d54137835e3c32048c185026e06a404481c503e60c4c00e80911f5507ce031851923de00749a081f300ae467c10190191ec1080e031851923de007478d41f380c614648f7803f03e632e480c881b118613c42de91d901223cda0f9c0630a3247bc0488eee838b04dc0d480890406047c28c81cd038a1b7c0f98313062a41fc7d38f2d07d63eba0f9c1cd0ace14640e290a10dbe0c4c0f9855b2821080e0d493c9023d07d600d864483e741fc76781ef1ddd04de0c28349011206a409b8567023e0074048894f1f5504de2b381cd23ea030c8b785bd05f61f14a2088c91186197409b815924323ab20acc567039a45bc8fa87810c2202ac2c2845d22fe056209bc03f0ae204da0e8c01d023e40bc7e68687042502462b885190d0e41fc04888c1118a415c4768202838b15c401f88c3026d06a6044851900e20b52044c089027d06960e78e72832b01849904089848e05f404441838ace02ac22e838f0da242bc8ec417da5a208ca09cc03d00763ba2044c233069204e416a80890ba2158c1a08589015a0074398943d1f1a) (q (ReplayFast.packedGroup 6 0x41ca188c2c523110c0639286c9065a15f4258830300ea0cdca4b888d1116079c0f2912b20ae243c376906320ee0bb4847867f00d652ac8de86a285c309e402280cc801f243c007415b83ba0b8207dc34b01f6056a17cc61d229254f217bd12d20d90bc6039823285b70b6c0208d7c853f1a1c9788309053d0086390802085db1b24a8f420b80e21444286400f8afa003a0c1cb5b030500861a9802082af158c0ab4139807e04e20c5c619041500a6014818a85d7200c25c8804857b487c0a240cd81a6033415e814c85b737045cd8b9f029901ee0ed91a500f508fe03d823e805750c441588231292415c2be908f001e42fc3ed82db00550b9618388451056209c43991d5025f04bc2da804389d2010a002c84524fe0012171c16d034506666d28b8d17120532021c04303310b860f3817c85b7076ca4642d78592498216acd9908aa3dc204ac72501290b461968e368137487c41b894904aa191c84740018002026a167c00106d90b2e0008846858f00042d342c5800252ba15fc0012aed0af60008ba6857300045d442b780022dc2159c00117590abe0008c74855b00047f242a980022fc2153c0011cc50a8e0008d2285430004690429780023e8a149c00119bd0a3e0008d3e8517000468f42798002356a13ac0011c4509ae0008e1684cf00046a142618002198a12dc0010a390966000851a84a700048084251800233ea126c00119f1091e0008cfc848b0004730423f80023e8211ec0011bb908ce0008dd08463000480f422f80023e5a116c0011e2508ae0008d14844b000477d421f80023c7a10cc0011e41084e0008d808423000470341f380023b820e8c0011e09072e0009026838f000481841c58002377a0dfc0011f1106e60008ce2833700047ac419580023b5a0c9c0011e8506460008f66830b000479a417d80023d920b0c0011b1d057e0008f5e82ab00047a74145800236e20a0c00119b904fe0008ff2827b00047c0413780023aa2096c0011ff504860008ce0823f0004816411b800240aa088c0011e3104360008dd6821300047e441058002396a081c001201103d60008d2481cf00046ce40d380023712066c001175503160008fc2818700047e740c180023ee205dc0011b55027e0008f74813b00047d6409380023bb2048c0011c6102260008fd080fb000465d4077800232fa025c0011ca900d60008bf4806300fc90f88311186095430192d8804b15f4418894501a646cc0ed87db235500760008e3e802706c4002400983ba4a3a002c39f008a044408684ef0022011a000c11b004a162c3288185000215c40028729060a004c08d80450396098405d882b1046455482b801d0012144401283530ae204f40af8061019a4f840ed83230552030a00ec02506a60272009c001000a046c0e5882320ae20ac8aa8571008a09841a9858b004a01cc1828729023e004c49c8a9100c20b0407a40138002001439483050ae2046c0228261039620ac8aa882320ae162c012835300e6047c0048827118a4754439865d0176144400e80310152000400e80050e52162c012835300e6046c08f8571008a098418280bb0a22072c415865d10e6209c8ea88c522aa208c82b80090062004c7d54031860a3f346998ce91e3a1a1cac692f104a61b2c36685bd0b7e170430080c129dd002619690bf04620d9a002c13f000a00940c98001003a0b9c018811b00e205b4288811f00124f8c411882520ae23ac01a83111fea079c937945b278601843908323246a0a5c9eb84bf033500d600e816d023e4f8c012882910963fd40f3866124de01840c39235029208ec7408136801300240004031804a00140c98001023601c40b685110012039c00e807127c620ac32e816d023e20a442585290a22009417380510e7610842188105052e32f433e903b00ee47fc37780910542061c3e2858f025a00d44024009803a0c346c98fe2800b000400e80b10112162c0028fb72002257444b830b0a224034054801306362cea002c001004a0bd4004811b00e20014288813d0e62022429f4009804a064c000801d0012434c08d80710a220014073813c80271a1c4478af8800b007444b8faa80030004012858b023619440c2400180620004002801302820b54a428093051e516c47988690cc2079c00e80c70b1600940398fe32b86027c77c81211e8100de2b380368063004c09f4001800a004c0a080010062046c012858b00e6047c00e86510096516c475912b00fa02a4764407d804a162c32892cf1d25012e002858b004a000408d8651003a3b1a018c0010026162c012804b0ca23a82000c00500260504012807f0062024c33081e71f2a516c00e800d000223ac47488f3225621bc4619057121a21a49e1813f023607cc17f807c8127162c0498024813b162c049407d8d0e563413d827925e214ec1ac8103021208fa01bc617032900c6002828e8027004c012824b0309004e002802505aa013417a828f0012047c33085311b3602740a480610e2e06740a2400981460092002c009002600142c2803105aa02ac2b3845d0da200dc0eb861122fe1e0a01bc58b0236000c0c28013027e047c055856708ba1b4436386110b0a0e3c8bf90af03064afc31687c5033a1ca400e80251fc63d0418184b10a6207743768601127a05243114031800a161400480130c22009412582d5009a) (ReplayFast.packedGroup 6 0x40168d2d0252158c2e881a5055a0c340218099105619742b185d1257e1f14292943d09f219f400c86530ddd02661399189042500b605480b50ba21494a1e868b0d2204a4000809700860d4c01683ed23e6073c156819301320a72021c0b529ba000605c813d027e000409a80af0156010c182826e8087055418c80d2800304f409a80ab008602d414981a9000102ae05580b9808602d42ae819e815702e40768135008602d4063861102ea47cc055813303b103b602180b50ba205d4ad682a9015502e605a92d105520462057c0b5008605f409e8165016202d4021817d015e02e415682c7016a05f418680b7104604fc05a817d20ae0d4c0168c19055e03b205cc04302ca02bc5ee80b502fa06bc09a810d02be02e430891f303aa044205cc97f0a6a02e20d7c19d0ac63552086c577245e051205cd22f021902be0b280b5008605f41a9802d039204d4000c2ad035e18740578585016a158c2e892bf071e177c8bf90ad08b61a5c3bf8001057e4fcc05c85111046209c9ca881d021a32e408841c9808602d40d4c61d038647ca0b2c0b5008605940bec55d0a3e1cdc2cd4165816a0d4c0168165015605d60218741003902ae0218585016a158c30885d1257e45fc0ba80ab06ae13fc1c786d10efe4a743b341758c2247cc2b185d1257e07643e8810a82cb02d41a9802d0233010c30e80af0b0a02d42b18118808702d4290813d025205d409a823d0072010c0be92910235010e05a8165008505d60948043016202d406381e7026a059410e8175033a0684163831f29e220c4032882524ae06120baca0703aa0ab42bd8099245e05820b2c5d900ba031c08e4043808604f2080c2ad0ba2158c0f9894709ee027c936867d05ca0e7c003808314dd010e0948135016a059410f823d008206ac031815124a202cc288882b104e21cc40e91d5010a0b0408082ad061a02a48408421018619f40214101825206ac11e815100c601040598827103a0214160882320ae04048bb832301521cc4269838282cb04a409a822503ce15ec0d582ab245e01b40864135a22e02d2094c0b525a2007205ac72d016904768b981650aad041e83c807281e705940ba92a10676483a05ac70b016a03cc09484b5039204942ea839104fa041a079c1290c6e06a409a80b1018e02d42ea80f319420ab41908fb314aa294c2558a5b06560cd40d7811c81e71614308917f0baa03cc063805b2396078445f84ab09320cac8da917283c307540fd82210f9d04a60d4814a80cb175402d826501fa031c21183b100ca075410e823f025228ac51380290ef628b444c83a88353068c09a80b500e22b0486b81448203031c2bb810082ef175421a415d855a08d418180c082b753c4418874f00aa00fc2ea81d326820bec189809d0d0e0b0c0c941178a2a15dc01f91d326062b24419867d0582234408b86be826b1c2c05a9097003903b6308905701da05da05ac0b50e16068a067c6df2712066c1f582ac816b1c2c112870b02b604d405a81a902da1614067813e820f161445f87e70e5a12ac102815c819f1454046895d04a209340678611104a230c9ca9379287e206408389ce8353056c09a8159027e022c04681be82b3435c03841358e1602d40ad8135003a06a41508158835314542c2803f0c2247d49ca900e826b04fc31b86f3027a14542bb803f02a232e4999881b103207844619057119a13cc278905d270a0c5c33f85cc822f1a6c18b40b58e1608940ad811703520852046c03f2862209c40e8823119a415c1828063014e15dc05a92ef270a0ca41928135007e138415a88cd060a1454927808d24e24ec426f83a7059a48a210ac1f1042a05b408142158236018c15581b483e314540388022822f1c2c08b81a986a602a208bc70b027e1c2c112815b003a008c14e8515007e122409e86df2712113c156809d20fe064c08b88c082ef16140bb87ef0e2640d20cfc72f253d056e385814502b641e40d141778b0a18449ca85110e6205da0adc315044a056c0cf8073027a14c403980c7229e06ac411905703520a8407a80a90b0a07c439687e7253a166425591ab2b6a153c3e986dd0c52189419590eb042a4b349fd41a98a6201b482e92ef05560c8c14981db053a16143088d390e261fbc433855901423efc00b913f2599067e0ad819f035107e6343839f08a607e400341a9814604f20cfc0710a2204fc8a788230e620bd403682ab053a05de82b92ef03b61614308865b02ee1c34361415b862a056a0bbc06d0aee415c46692ef20ba076c1918176830710c433e869b0511056e0ad8182831303940cf8188830700740c180a90ace02ac2c2861106ae56b41c7917f0da206a20c1c073018e02a42c2861122fe060c19584aa83530a4c857415b844a0d7439882f503521cc41a9834902b6007405585671919056e051853105ea0d741a98349018e0074026821728ca156415682d9043a0cfc09e815b1442289c512839f07424c7c51a435d889e007211fc15b047d0d6e82e902286b30d4c039814486af02ac2b3845c83a305541f581d086ab446c0a2434d80e6034a146c28d23110d1e18281be868b13849454339815e185c22143358c2e06f40788a93141646d43d793a506410cae37b88be863f0e8c6c3426f84de064a18ec30500390c6e156948501890c562af8314863300e494843158a5e)))) (q (q (ReplayFast.packedGroup 6 0x1ac02385d500f604745c3805b10622094188406b80120894028c1b70c2e4b0c09292251526117c48d404780120892020c1451b6e011c0288ecb1ba60104364806d09c6184c9458d8a80a30104364804700da138c0048d831afa01446ba800929ba4a2c6b9405180da002494b8831104a495c7948d76808f010402290d100da16ec6d84041800201047f88001025a00047fe80010052184c063802f1e8e492c7c2404181da000497380410012086479193f71e5220c4778882524ad010600480c70082011c10c8f230aba537479485d10c2e3b8c778862d29e2070c4188f0f104a0c1c9d340478bb20174853811c808306447658ed88053002477f401f89da02d47c24019860a036a009c65d0c6500362bf861122fe147c00c40098e9e0022005c57f1dbd002605c800900fa007c09e81ab0346033409f4009800204b4004801f0279002603e81a3035600a402084e1229e20ac41188271052465c32e8949118a212c004800d00da1b240f48013020601c4084806d04b6236448b88d51256236c46b81450a22002c030800d23aa138494d82e7029204840a0810f0e7610c42df85c109de1a6c02384e51241011e036806b0afa415ca3b80a70e921d1c3a587ab0af21a8c13087090662032445281530475004e364830b208e1a1c83f825b0b82011c37788d70f4e40da004c2ab053a15f48a7882320ae41b406380af0052453c8cb882b0cba21cc458882723aa23142be882320ae51dc00481ab04020aac8368041251e079419788cd011a13840f480130646031c28880510d361bec04382ad059e051404e82f50665021e364857d005202c46ed80870cfa0b840a380c080a31444014914f232e20ac32e88731162209c8ea88c50afa208c82b9477001206ac10082ab20da010494781e5065e23340ed808d09c207a400983490162021c170824702060304287805105de178420d87eb1f0d004e364830b208e1a1c83f85bf0b821bbc94680130f4e19cca77408d8f261e5428782a2810f021c17a82e90175021e0208145027e1cec0c1842080530234000801f013e208c82b802902a20a5c90f81be805301f4046809f1046415c0148827103a018c03f8041010e058c031809f104e207403e808d1046415c01489cf000241dc08f40298052487c089409f811a007c8c4914f068d02360ac807d0345004e18681ab217a004c0fc85bf02a61f1c23f400983560104004407d8002007c88b85630ba250f47c6867d0d161a4403e82b30572071407380bb07da1b248a7830b02f101f62b185250ba213e400d943d0d221a2c33e801f1f1a00040208063011a022404f807d00ee15f40d582ab251e030c0ed81dd02164afc0758184811b158c2e884f90036007c18584151056208c413865d10e6415c8ea9517011a028c055857d0d92474c37787c5257e542411f40ab80020a5c13394f120d6071a051c001056e0a3c0748348811b158c07e82ad020205440974053a102027200fc0ab011a1b2402080a300c616ec1a480531056197400f830d004b14942b1943d0ba219f43458691012e41a4377401f804a0234051804100c616ec055801f00464204162401f81560234051818f0082018c2dd8227003e0f0445d88b711b20234051857d0156014c411905722ee0cbc8e9882723aa207402080630b7613b40128227014e008c0a0812103ee03448409285010a038c04e825909c609a200fc025055a02342be80a30156014c411905723a6076c41391d5103a20ac32e86c90082018c2dd852501fa029c01184dd231a1f14377867d21de0b0417980850292420487c8601003e027459e85bd13b603fc13640d189764f1490540ab8156028c012816d011a018c02085bb03e2040a057c071059d02ae01281a2811b009405c40538082063c0594029816a072a012c0010a56028c03180b1018e434404680290afe5414308917f0e4200641468823104a415c1bb802506b50066a8280810abe15fc2e8910d257e0064230810a80534344014855f000214ac05180af29ba174479493f300a6025c33e80ab202635147e982fd0592312c4158873000e0e7c1208fe6815714ac05785d1012e4fcc79490d10052157c05583491f761a2c11b8fe705ca052491c40af811a43440148001200a02ac814408d8a5602342bf844a811b43440148fdd0052000405180ab011a40ba014c029015e537406890d11fad03460688029815e02ac01440d18abe02bc9a585bd036e185c05190d101a21454a8a81b129523f52068d0d11fb102be057852b0146414c2868f3a815f02ac05740298abe06dca9086370002028c06883051046415c5c381db04ba4e1c250802915522bd40d884631fd102be051905300023d1a055c0a300c601042dd40a3815e043402086f30156028c0a2410d815e02e6000812c815f000405780b901fa41e486882db0a3e157c05c804101fa031c01586c90a1a0b6ca6e89470ba2014c6c481990b9e0c2c33e897112ee371c390929e81db00046de40b9817243440768144817302e40768db0817303b405c84ed016a010407e80c7005602aa076c0a3020d033640f9120817302e406680a320f20d32066c0b909da02d40e2820b1b9102e627680b506a601cc057d0791b7901ce03981c4815701cc06681c4813309d407782a680871c941b3952f236500b62c383c4800302d429080b5222e) (q (ReplayFast.packedGroup 6 0x1a47268ecb0c261b2472283451c210136007806b00990156364821b004d01360138063001e00042ea88af009a02dc12980af02a90136000812d001e015410b82ad0d92013497981a2809b003c02a91910baa22bc013806309c2056c0264027801e425c00780271d9600040038613010e355c6af8d4d09c21b249e7928a810f021c0074027801e001c0138278801f1d3c00740659f1e521416a4043839a4c942fb936a80374e240fa400f801e04f4000812d0156010c00d80b909c215ec364853d28ca064a00dc01b028a0004096800f00ca04f2042cd93055900de8ec80370b7a1f1414f40658d92018c05580b900921384021857b014e054424494f10a2220c44198835114220744258603010a0b0405a81e7015602e427680430c6e06b411c84a90ace000439d816f0cea0bac189837c803702e40218567001e02ac000801b25c202fc0eb82ad00ca07441f5819106023c92032c001038a039c18080d28037003c05c80430002015c00d81c501ce034c05d81e701b9006e0218057001e02ac05c80490002018c00d8253052e02240a882d729e1006e031804300ae02e427086c92516006c0aa84550309006e021801b001e031c05c863700020704091933900ca127c11181430046026c1968a628173010c058d2d1034501ce968822e801f010c055800f06aa01cc05b9091019d01ce021800f06aa018c058800109c201cc1298fff02a901ce02180b101564e24156819309c215ec00081ef034e175c010c6c90259003e31b80210162010c2b381cd00e64b441ac8455017206140cd948504aa0ab43019335001d02e622a8043015618241f58255063501ce31b800100420d4c0588043015601cc0c8806327ee20c441983eb2256230c40e82ad290a022417f91dd06f61444a1481ca816f4b4408940b18c6e010c05881b30af6000406386df0ace185c01b94a90f8a0ab4007834d04a6018c16582cf05ee2a12007c001060604b4542800f126d02c60d980010e42052c26e951b248102be36483448087010c0044047800e09d400082a7065a1c9495c883722aa252419b908f055a1f6c3eb87ff09520c740574043a1a2010c02380071c6e001c168857b020e4f3c83688371292455484787db0e4a02c425484d5050634ea021c001000e390c0038e1b01564344021800705a2031c000834b0c6e079c98588371292423c05b83270172289407d869509ae3ca44fd81511aad02e60038372816f18ec53240b5841e0ab2058c739100502be3928d3b001e222a055c74f044902860558831011e0282055c57d014705149698192814305143998192813f03dc2f5408d8ac250245e481cd23ea45bc2fb948080d7074c39c8b928077054401d8cb9010a144416087390d85019625192eb069d01862b0804e80b7186c3dd8442809f15fc898404da5163c92023c0070002390a022c0071c81010e0038e368083045c72f402b89ba059a014c93720ae0af2009c04d05be3e1a006c73b09d5002600e80078026002400380410c2222443e2859d033a05dc0068029061a00ac05993790072372a015c0130012001c02086110b3a067444887c500520c340bb897d0afe208ca6b800700820034288807119224052014c007008215fc00c86c9016e20ac32e86ed0e42440a009c007028a0064014800700821b240048039034617543088563240647cc95f867d033a07543e280b3055a004c4154029805207c409f40098012089401480091de6001c020800d00123bdc2bf805a805300642be8007008200240638353065a0c1413f802904260034015804505b500a600c857d065a0c1413f85a30cfa0d4c00380410c2202c4901802905c208ca014c3050b3a22440ce87c5016e4144897401f8afe1cf488140198e9e02e2003c0191936001a00cc027008d001e3a780070086006401193e301b60a2c15180e880330c140114007808613b405a807f000e41e40394007800e0c1402184ed016a3f7a003c043003e0064021804509da02d40148007205e4a44a928f68800f010c27680b50032001c9f1882320ae01ac8068fcd030e01840278f6303ba0232027c019000e010c27680b500d63f340c38061201a013c9f1882320ae01940ed808d82d2032a035c04309da02d400c8007009e3ec402193e31046415c97781db008a4a4400c84ed016a3d1c032c1730afe06ec17c404fa5520222014d3e31046415c27680b511ce4c2c0b4900c800f010c343801902e6013c02184ed016a00a403293e3083a413c41588230b7a20bc43980070732049c07892390321019600f804280530b0400c817300864f8c41388c5068614440504019808600247798045001200a400c8064805313b405a802880cb30f4620814c8087002403e80431d963bcc021807d0a4619f42d1806a8087002477b8fd700fa14b404690cb00c201ac032807f20ee20c441b8825225645544a4832d0afa1f74182872524ae44bc17682a5292a0b4ca4e8042811b0b0403587dd1fad021e2968b4a80fb445c0d1406b800201ac88b81ca80d700047f8800100123b2c77f4065a0f2002403291170459019683c81a302e6013c31b85270bb213f405086b50295016e038851129ad01063a7829d0082016c9fb8831104a0194188405b80b6064a032c009044a016c0c985d5053a01049fb8831104a431c1568aa700c9016e14e8041018e) (ReplayFast.packedGroup 6 0x400e81a1007202cc411905521a22a5411280270032092c000801d0072078c07090d1006a068c2ec848b00be002c1a0858906a60d2400281b90e6a006c2b192030bb61a5c019868f07da027c0184035a1a2007401b813e805f006400e80710496000401c80b31052212c415887306a60c2c34390bd04f6413c3bd8083124e08e2016c26904ed009e868802e80171cc400c800b006900861a980d4803b00643ea873b003a113c00c801d004e464c01380070032005c9008059000a092c0008501053a064c04e813f03461454010907a804f113c00c80270059008627080212ab9009e00c803d007600541a98349000a092c0008341235a480429c802700f20f9c14084a707061534357869b0d6641040d1813f0ae61454a1a88cf118641fc04e403d853a00ee0178019006b00541a98349083d00ce00c8b5312b100c61388018804f0f4495b401b803216243f186d30e35001600c801b000a07f40db9220800b185c86880050346055c00c80270ba20d4c1a4824b0e76149400a85f90c0204ec0bf83cf079a1364179893f100646ec2c4806e800b43440188019007a434404c91f9048a1cd401a80050fa61f343eb83530692092c000803b0066041420b851100ce15cc2f0937d11a620840f59281042100f686880050e76005401e80330a2201c201ec01901de00dc08f403380321f4c3e687d70c2e0d4c1a48589068200cc01d80f9007a1a9c84d88030e1a0ce431492e2807b07fc889403b80321d9c43286a523b5001639d90d10c2e00340d18005006309d401b81b4801b17442b1862a800b00646f090d1002a00ec1a9834904960004006803d0116001408480ef023e0b742c48341061e00c201ec037022100ee2ea895e800b0064125800103560014042400d803243440c0824b000202640828515001a00ec048885b010900ee00c8353069216241a0803322da0b7484d400d801a05c410840378032092c1a88000806700641e883dd041a037a018c0190a66037a00ac01901ea00542738266805f0064016c12d002a04fa015c02d003100a600c8cf50001009e0568018803f0c140b5400b8b021cdc8814001800243840a240078016001c013834906a60f5400f82090b0e0a141144027a3c6082469c8587004e17cca15402780520a1c013818b041234e42c380ad0a4a1804015814f0c36016c42e402b82f614940c582091a72161c2a1826329321f9499b80df23ce0ac415d86c08053082469c85872a8650ac0158ccd094a00a420d402b841234e498385870df900a62fa8386803f007c14d40278006068a00fc291052500663a78006802702b42cf400fa5ce068a004c009028900160a8885b0a2a001408240018002359a006c211037a09aa004c0070ca201f2003c13700030004003800f00390006000800900320034009801f2106499c04680650012007c00c8001004e045434d921f106620740319083002600343a0802900763c2a014c01f00320004013845521060034a428fa8804f002400f9267210600346da401f802600340048611055a075c8f981a280270034004800106a6004c00f802725ca0bc2013c01f001a00649688001045e01d4118401f8026003400c80090002420c933808d1b3201d46e740138012159c027800100321c94196921f106e455419b800d00e6002400692e5034500360048061003200242b38001001a446c0e691f522de16f43e28095003e0bec18180bd055a015c00980bb0a2a00c200fc0010e4a1b2401486ec802700640008009001a47d42de8095290a0422006c0190012000400981b5001a0ab4a4295ad0b7a0254084401380020064009803f243e145441888331186207446884f1139e43f49c240138032004c156800d0279004e00080190e4a00242b381d7290a56b48b785bd22421f1404a8831017644ac1018196801f002c004400d860200060008009801e1d3c14e4001803e008c3088009041e0ab42b380190d92031c96880010f2e08ac0158569038200dc5dc807680031cec00492d10ace18440b7820f069200f40368741003215f40008013001a009c073823304260124017805706260ba48cf8161245a4c8412b8831052a0a6446183bb0cfa00cc279402f80121d0410982330c22083c15680190d9202ec01b80a0801b1cec006800925a2159c308816f0081009e09e800925a218441078741004e0c4c112800900ae467c156803d003215f401781510336273c40c90570145009e00492d10c22083c156856702de00f43a08019077e010c013802f0336061428a885a804f08b40498309004d010e00492d1055a1d0400c86c9008608b401b8092808700248ec85bd03821d049688139055a00f40d6907d018a0e7c5074013801a14c410380128083464402b81ed008640d433a402f834e03940a8824f005e20c40478855137210940c4403d8e9e04fa017c1dd2146093a00fc57f231e00260038e370012007c0078044804f00f436486870a2a13cc19e916a801f003c84b8027001e18dc063874f005e011a013c00f000e0134013806b25ce012a013c069009a009c00786370002001c0638051054e00bc03d873d0a560102028c4e1004e018c364928b00a20154034804d004e003c003861300f61cf429581171c290156026800880a30134007800700aa01ac028826a80d74344034c04d004e018c0078001000e))) (q (ReplayFast.packedGroup 4 0x62012c00102b9008e00080a8804300040a5401da3f20062001c0190002000a00dc0d7003100560008320802300047eb400f8002008a005c5830031001600c855d29ed000686880190002008400284e3027d00160028001003a014c1714005800200740b6800b000a0c2c007815f023e08c436489c70a4a4544088400f803a0c2c000816d00160d4c1a48005001e09cc415865d025a1b244e380250335003e00e800102da002c00781cb02560862007c01d06160994000816d001e3874116400f8d920004002800f02560652007c353069211c449b802480170004003829c80030004868813c8003434400080050325000601390d10036003c04e8019003a06841258001007202cc4119055001606340f1801101c2077c54a882b10e64344185802f0346006402e85d90b12092c000801d21a20d4c1a480390e6241d490180150a8a19f413d8399024e00cc079400f803200740d0824b000200e4059882320aa009c00d800b152a4344112400b8032092c000801d034200e4059800b21a2030c007821f02a2039408d8019104e475440e8823003a0294125800109c6019c016400fa1a2002c01a800e8037009c00590d1003600d40d1918b006100d600e8037023500c600c824b000200740d080390166209c8ea821f04be4a6200dc0190496) (q (ReplayFast.packedGroup 3 0x17442b180d90a4a025c0048023000e324c0854009800650f433e802b000a0024000800f001609d400f82968017000c2e885630a4a13e400b80050c02025ca1e86910d164ca4015800727b2551c01082ad002a020421d83ed04860924006801b24a604c2001c0030016157c0d1400b8016068a000c003002200ac3a781a30a4a17442b193290032002411380010bf2507c300813b0b6e009c00684070fae0ab4012801524c5000600992bf04fa1f5c0ec801d0001000e3a78002801300a4004402b8e9e000c058402780fe05fa007c74f001d00460088005001d002e005913080334b9c00181a28003000401540138026) (ReplayFast.packedGroup 0 0x8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38046 : (runProg 6 (evenMask 217) (s38046,get4 s38046 0) p38046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h54 h72 h85 h99 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s38046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R Z3314 u112 112) 128),(R Z7643 u99 99),(R u1 Z3 1)⟩,⟨Z754,(R (R Z4741 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1422 91),Z6106,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6905,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨Z151,Z3531,Z151,Z151⟩,⟨Z911,(R (R (R Z4852 u8 8) u72 72) u112 112),Z911,Z911⟩,⟨Z1553,(R (R Z6298 u21 21) u85 85),Z1553,Z1553⟩,⟨(R u54 Z2548 54),Z7060,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,⟨Z1109,Z5264,Z1109,Z1109⟩,⟨Z1764,Z6476,Z1764,Z1764⟩,⟨Z2824,Z7228,Z2824,Z2824⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R Z1251 u72 72),Z5966,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1987 101),Z6756,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2978 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7736 u99 99),(R u65 Z24 65)⟩,⟨Z774,(R (R Z4768 u8 8) u72 72),Z774,Z774⟩,⟨(R Z1499 u85 85),Z6140,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2322 101),(R Z6937 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3577,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z938 27),Z4917,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1592 91),(R (R Z6352 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),(R (R Z7095 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z506,Z3774,Z506,Z506⟩,⟨(R Z1147 u118 118),Z5351,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u116 Z1856 116),(R Z6570 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2859,Z7270,Z2859,Z2859⟩⟩,⟨⟨Z673,(R (R Z4016 u8 8) u72 72),Z673,Z673⟩,⟨Z1326,Z5992,Z1326,Z1326⟩,⟨(R (R Z2061 u72 72) u112 112),Z6791,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7463,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z803 u8 8),(R (R Z4789 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,(R Z6199 u99 99),Z1516,Z1516⟩,⟨Z2389,(R (R Z6966 u21 21) u85 85),Z2389,Z2389⟩⟩,⟨⟨(R Z296 u72 72),Z3632,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z989,Z5090,Z989,Z989⟩,⟨Z1635,Z6394,Z1635,Z1635⟩,⟨(R (R u116 Z2697 116) u124 124),Z7132,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u91 Z555 91),Z3817,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1184,Z5439,Z1184,Z1184⟩,⟨(R u101 Z1890 101),Z6623,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2914 57),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4154,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1363 27),Z6031,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2137,Z6819,Z2137,Z2137⟩,⟨(R u121 Z3149 121),(R Z7513 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨(R u65 Z866 65),(R (R Z4815 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1534,Z6248,Z1534,Z1534⟩,⟨Z2444,Z7011,Z2444,Z2444⟩⟩,⟨⟨Z406,Z3665,Z406,Z406⟩,⟨(R u116 Z1022 116),(R Z5184 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6419 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u54 Z2764 54),Z7194,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R Z591 u44 44),Z3854,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1214,(R Z5656 u112 112),Z1214,Z1214⟩,⟨(R u101 Z1935 101),Z6731,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2942 121),(R Z7365 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z729,Z4508,Z729,Z729⟩,⟨(R u91 Z1390 91),Z6062,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z6876,Z2170,Z2170⟩,⟨(R Z3236 u64 64),(R (R Z7578 u21 21) u85 85),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R Z7652 u99 99),(R u1 Z8 1)⟩,⟨Z759,(R (R Z4752 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1428 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),Z6912,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R Z164 u8 8),Z3543,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z921,(R (R Z4858 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1560 27),Z6311,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u52 52),Z7070,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z475,Z3735,Z475,Z475⟩,⟨(R u54 Z1113 54),Z5314,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1787,(R Z6500 u99 99),Z1787,Z1787⟩,⟨Z2832,Z7236,Z2832,Z2832⟩⟩,⟨⟨Z639,(R (R Z3976 u8 8) u72 72),Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5973,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2000 101),Z6767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2982 121),Z7426,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7761,(R u65 Z28 65)⟩,⟨Z778,(R (R Z4773 u8 8) u72 72),Z778,Z778⟩,⟨Z1503,Z6176,Z1503,Z1503⟩,⟨(R u110 Z2375 110),Z6947,(R u110 Z2375 110),(R u110 Z2375 110)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3593,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z951 27),Z5065,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1606,Z6356,Z1606,Z1606⟩,⟨(R Z2646 u99 99),(R (R Z7099 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z510,Z3782,Z510,Z510⟩,⟨Z1156,Z5362,Z1156,Z1156⟩,⟨(R u116 Z1860 116),(R Z6582 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u54 Z2875 54),(R Z7298 u99 99),(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z679,(R (R Z4028 u8 8) u72 72),Z679,Z679⟩,⟨Z1332,Z5998,Z1332,Z1332⟩,⟨(R u57 Z2067 57),(R Z6797 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3112 57),(R (R Z7491 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z815,(R (R Z4799 u8 8) u72 72),Z815,Z815⟩,⟨Z1521,Z6203,Z1521,Z1521⟩,⟨Z2395,Z6974,Z2395,Z2395⟩⟩,⟨⟨Z317,Z3639,Z317,Z317⟩,⟨Z1001,Z5100,Z1001,Z1001⟩,⟨(R u128 Z1642 128),(R (R Z6405 u21 21) u85 85),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R Z7143 u99 99),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨(R Z1196 u85 85),Z5467,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1894 101),Z6713,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2923 57),Z7332,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4178 u124 124),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u27 Z1377 27),Z6038,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6827,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u54 Z3176 54),(R Z7531 u99 99),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z885,(R (R Z4824 u8 8) u72 72),Z885,Z885⟩,⟨Z1538,Z6254,Z1538,Z1538⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R Z7040 u21 21) u85 85),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z3689,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u116 Z1028 116),(R Z5191 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6441 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 (R Z2774 u38 38) 54),Z7205,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u108 Z600 108),Z3861,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1227 u8 8),(R Z5736 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1958,Z6736,Z1958,Z1958⟩,⟨Z2946,Z7390,Z2946,Z2946⟩⟩,⟨⟨Z734,(R Z4668 u112 112),Z734,Z734⟩,⟨Z1394,(R Z6066 u99 99),Z1394,Z1394⟩,⟨(R u108 Z2197 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u128 Z3246 128),(R (R Z7586 u21 21) u85 85),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z7665,(R u1 Z15 1)⟩,⟨Z764,(R (R Z4756 u8 8) u72 72),Z764,Z764⟩,⟨Z1457,Z6130,Z1457,Z1457⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6920,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩⟩,⟨⟨Z175,Z3550,Z175,Z175⟩,⟨Z927,(R (R Z4866 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1571 27),Z6317,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2581 116),Z7080,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z482,Z3756,Z482,Z482⟩,⟨Z1132,Z5327,Z1132,Z1132⟩,⟨Z1818,(R Z6536 u99 99),Z1818,Z1818⟩,⟨Z2850,(R Z7248 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z647,(R (R Z3984 u8 8) u72 72),Z647,Z647⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5978 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2032 u38 38),Z6777,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7435 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7810,(R u65 Z32 65)⟩,⟨Z787,(R (R Z4778 u8 8) u72 72),Z787,Z787⟩,⟨Z1507,(R (R Z6183 u21 21) u85 85),Z1507,Z1507⟩,⟨(R (R u110 Z2379 110) u112 112),Z6951,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩⟩,⟨⟨Z247,Z3603,Z247,Z247⟩,⟨(R u91 Z967 91),Z5073,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1620,(R Z6365 u99 99),Z1620,Z1620⟩,⟨(R u116 Z2680 116),(R Z7109 u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3789,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1168,Z5378,Z1168,Z1168⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6594 u99 99),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2892 116),Z7310,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z688,(R (R Z4044 u8 8) u72 72),Z688,Z688⟩,⟨Z1350,Z6010,Z1350,Z1350⟩,⟨(R u57 Z2083 57),(R (R Z6806 u21 21) u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z3124 57),(R (R Z7499 u21 21) u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z827 u72 72) u112 112),(R (R Z4803 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1525,Z6236,Z1525,Z1525⟩,⟨Z2406,(R Z6983 u99 99),Z2406,Z2406⟩⟩,⟨⟨(R Z324 u8 8),Z3645,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1012 u52 52),(R Z5162 u124 124),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1646,(R (R Z6410 u21 21) u85 85),Z1646,Z1646⟩,⟨(R u101 Z2738 101),Z7176,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z576,Z3833,Z576,Z576⟩,⟨(R Z1200 u85 85),Z5487,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7341,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z714,Z4271,Z714,Z714⟩,⟨(R u91 Z1381 91),Z6048,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6840,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u110 Z3194 110),Z7544,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z896,(R (R (R Z4831 u8 8) u72 72) u112 112),Z896,Z896⟩,⟨Z1543,(R Z6260 u99 99),Z1543,Z1543⟩,⟨(R u57 Z2503 57),(R Z7044 u99 99),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1032,Z5206,Z1032,Z1032⟩,⟨(R Z1734 u38 38),Z6455,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7213,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z605,Z3866,Z605,Z605⟩,⟨Z1236,Z5923,Z1236,Z1236⟩,⟨(R u37 Z1962 37),Z6743,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2950 57),Z7401,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z740,(R Z4724 u124 124),Z740,Z740⟩,⟨(R u27 Z1398 27),Z6070,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),(R Z6892 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3263,(R (R Z7595 u21 21) u85 85),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7697 u99 99),(R u65 Z20 65)⟩,⟨Z770,(R (R (R Z4761 u8 8) u72 72) u112 112),Z770,Z770⟩,⟨Z1483,(R Z6134 u99 99),Z1483,Z1483⟩,⟨(R u101 Z2313 101),Z6932,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R Z188 u72 72),Z3569,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z932,(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),Z932,Z932⟩,⟨(R u91 Z1585 91),Z6343,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u118 118),(R Z7086 u99 99),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z497,Z3762,Z497,Z497⟩,⟨(R (R Z1143 u85 85) u118 118),Z5340,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1831,Z6550,Z1831,Z1831⟩,⟨Z2855,(R Z7257 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z669,(R (R Z4000 u8 8) u72 72),Z669,Z669⟩,⟨Z1307,Z5986,Z1307,Z1307⟩,⟨(R (R Z2037 u8 8) u38 38),Z6783,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7451,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z798 u8 8),(R (R Z4784 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z6194,Z1511,Z1511⟩,⟨Z2383,(R (R Z6960 u21 21) u85 85),Z2383,Z2383⟩⟩,⟨⟨(R Z272 u38 38),Z3615,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z979 91),(R Z5085 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1630 u64 64),Z6369,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2692 116),Z7118,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1180,Z5417,Z1180,Z1180⟩,⟨(R u37 Z1881 37),Z6611,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7318,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,⟨Z1355,Z6023,Z1355,Z1355⟩,⟨(R u121 Z2106 121),(R (R Z6810 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3138 121),Z7504,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z833 1),(R (R Z4809 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1530,(R (R Z6243 u21 21) u85 85),Z1530,Z1530⟩,⟨(R Z2431 u112 112),Z6999,(R Z2431 u112 112),(R Z2431 u112 112)⟩⟩,⟨⟨(R Z348 u72 72),Z3654,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1016,(R Z5174 u112 112),Z1016,Z1016⟩,⟨(R u128 Z1650 128),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u54 Z2755 54),Z7186,(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R Z587 u44 44),Z3840,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1206,(R Z5591 u112 112),Z1206,Z1206⟩,⟨(R u101 Z1903 101),(R Z6722 u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),Z7354,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z718,Z4307,Z718,Z718⟩,⟨(R u91 Z1385 91),Z6056,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),(R Z6851 u99 99),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u110 Z3203 110),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,(R (R Z4840 u8 8) u72 72),Z906,Z906⟩,⟨Z1547,Z6288,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z7056,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1036,(R Z5219 u124 124),Z1036,Z1036⟩,⟨Z1760,Z6461,Z1760,Z1760⟩,⟨Z2811,(R (R (R Z7218 u21 21) u85 85) u99 99),Z2811,Z2811⟩⟩,⟨⟨(R u108 Z609 108),Z3875,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1245,Z5956,Z1245,Z1245⟩,⟨(R u37 Z1972 37),(R (R Z6751 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2954 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z749,(R (R Z4736 u8 8) u72 72),Z749,Z749⟩,⟨(R u27 Z1402 27),Z6082,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6901,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R u128 Z3305 128),(R (R Z7607 u21 21) u85 85),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7644,(R u1 Z4 1)⟩,⟨Z755,(R (R Z4747 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1423 91),Z6108,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6907,Z2276,Z2276⟩⟩,⟨⟨Z161,Z3536,Z161,Z161⟩,⟨Z914,(R (R Z4855 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1554 27),(R (R Z6299 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2558 54),Z7066,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z466,Z3721,Z466,Z466⟩,⟨(R u54 Z1110 54),(R Z5285 u112 112),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1773,Z6494,Z1773,Z1773⟩,⟨Z2827,(R Z7229 u99 99),Z2827,Z2827⟩⟩,⟨⟨Z628,Z3883,Z628,Z628⟩,⟨(R Z1252 u72 72),Z5969,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1988 101),Z6759,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2979 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,(R Z7739 u99 99),(R u65 Z25 65)⟩,⟨Z775,(R (R Z4769 u8 8) u72 72),Z775,Z775⟩,⟨Z1500,Z6162,Z1500,Z1500⟩,⟨(R u110 Z2362 110),Z6938,(R u110 Z2362 110),(R u110 Z2362 110)⟩⟩,⟨⟨(R Z193 u72 72),Z3578,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z941 27),Z4927,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),Z6353,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),(R (R Z7096 u21 21) u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,⟨Z1148,Z5352,Z1148,Z1148⟩,⟨Z1857,(R Z6571 u99 99),Z1857,Z1857⟩,⟨(R u54 Z2862 54),Z7285,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z674,(R (R Z4020 u8 8) u72 72),Z674,Z674⟩,⟨Z1329,(R Z5994 u99 99),Z1329,Z1329⟩,⟨(R (R Z2062 u72 72) u112 112),(R (R Z6793 u21 21) u85 85),(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z804,(R (R (R Z4792 u8 8) u72 72) u112 112),Z804,Z804⟩,⟨Z1518,(R Z6200 u99 99),Z1518,Z1518⟩,⟨Z2391,(R (R Z6969 u21 21) u85 85),Z2391,Z2391⟩⟩,⟨⟨(R Z297 u72 72),Z3633,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z992,Z5093,Z992,Z992⟩,⟨(R u128 Z1636 128),Z6396,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7135,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u91 Z557 91),Z3818,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨(R u101 Z1891 101),Z6624,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2916 57),(R (R Z7324 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4156,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1364 27),Z6032,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6820 u99 99),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z3155,Z7523,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z878 u85 85),(R (R Z4818 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z6250,Z1535,Z1535⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z7014,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u116 Z1025 116),(R Z5187 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6420 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u54 Z2766 54),Z7200,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z592,Z3858,Z592,Z592⟩,⟨Z1219,(R Z5691 u112 112),Z1219,Z1219⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6732,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2943 121),(R Z7368 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z731,Z4568,Z731,Z731⟩,⟨(R u91 Z1391 91),Z6063,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2181,Z6884,Z2181,Z2181⟩,⟨(R u128 Z3239 128),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z7655 u99 99),(R u1 Z9 1)⟩,⟨Z760,(R (R Z4753 u8 8) u72 72),Z760,Z760⟩,⟨(R Z1446 u124 124),(R (R Z6120 u21 21) u85 85),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2294 37),Z6915,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z165,Z3545,Z165,Z165⟩,⟨Z922,(R (R Z4859 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1564 27),Z6312,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z7072,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,⟨(R u54 Z1114 54),Z5315,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1788,Z6526,Z1788,Z1788⟩,⟨Z2841,Z7238,Z2841,Z2841⟩⟩,⟨⟨Z640,(R (R Z3978 u8 8) u72 72),Z640,Z640⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5974,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2011,Z6769,Z2011,Z2011⟩,⟨(R Z2998 u124 124),Z7429,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R Z7771 u99 99),(R u65 Z29 65)⟩,⟨Z780,(R (R Z4775 u8 8) u72 72),Z780,Z780⟩,⟨Z1504,Z6178,Z1504,Z1504⟩,⟨(R (R u110 Z2376 110) u112 112),Z6948,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3596,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z953 27),(R Z5066 u112 112),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1608,Z6358,Z1608,Z1608⟩,⟨(R u116 Z2674 116),(R (R Z7102 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z511,Z3784,Z511,Z511⟩,⟨Z1157,(R Z5370 u124 124),Z1157,Z1157⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6583 u99 99),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7299,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4032 u8 8) u72 72),Z682,Z682⟩,⟨Z1344,Z5999,Z1344,Z1344⟩,⟨(R u57 Z2070 57),Z6798,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3117 57),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z824 u72 72),(R (R Z4800 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1522,Z6204,Z1522,Z1522⟩,⟨Z2398,Z6977,Z2398,Z2398⟩⟩,⟨⟨(R Z321 u8 8),Z3641,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1003,Z5111,Z1003,Z1003⟩,⟨Z1643,(R (R Z6406 u21 21) u85 85),Z1643,Z1643⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7147,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z566,Z3825,Z566,Z566⟩,⟨(R Z1197 u85 85),Z5469,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1895 101),Z6714,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2925 57),Z7333,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z711,(R Z4180 u124 124),Z711,Z711⟩,⟨(R u91 Z1378 91),Z6040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),Z6829,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7534 u99 99),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3483,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z887,(R (R Z4826 u8 8) u72 72),Z887,Z887⟩,⟨Z1539,Z6255,Z1539,Z1539⟩,⟨Z2488,Z7041,Z2488,Z2488⟩⟩,⟨⟨(R u1 Z424 1),Z3690,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1029,Z5194,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6442 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 (R Z2776 u38 38) 54),(R Z7206 u99 99),(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨Z602,Z3862,Z602,Z602⟩,⟨Z1228,(R Z5783 u124 124),Z1228,Z1228⟩,⟨(R u37 Z1959 37),Z6737,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2947 57),(R (R Z7398 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z735,(R Z4684 u124 124),Z735,Z735⟩,⟨(R u27 Z1395 27),(R Z6067 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2200 108),Z6889,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u128 Z3247 128),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z7680,(R u1 Z16 1)⟩,⟨Z765,(R (R Z4757 u8 8) u72 72),Z765,Z765⟩,⟨(R Z1469 u21 21),Z6131,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6922,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩⟩,⟨⟨Z176,Z3551,Z176,Z176⟩,⟨Z929,(R (R (R Z4876 u8 8) u72 72) u112 112),Z929,Z929⟩,⟨(R u27 Z1572 27),Z6318,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2582 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,⟨Z1133,Z5328,Z1133,Z1133⟩,⟨Z1819,Z6538,Z1819,Z1819⟩,⟨Z2852,Z7249,Z2852,Z2852⟩⟩,⟨⟨Z665,(R (R Z3988 u8 8) u72 72),Z665,Z665⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5980 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6779,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7442,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,(R (R Z4780 u8 8) u72 72),Z790,Z790⟩,⟨Z1508,(R (R Z6184 u21 21) u85 85),Z1508,Z1508⟩,⟨(R u110 Z2380 110),Z6954,(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3604,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5075,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,(R Z6366 u99 99),Z1623,Z1623⟩,⟨(R u116 Z2683 116),Z7110,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3791,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1169 u21 21),(R Z5401 u112 112),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1878 37),(R Z6595 u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u128 Z2893 128),(R Z7311 u99 99),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z699,(R (R Z4048 u8 8) u72 72),Z699,Z699⟩,⟨Z1351,Z6011,Z1351,Z1351⟩,⟨(R u121 Z2093 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3132 121),Z7501,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z828 u72 72) u112 112),(R (R Z4804 u8 8) u72 72),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1526,Z6238,Z1526,Z1526⟩,⟨Z2427,(R Z6992 u99 99),Z2427,Z2427⟩⟩,⟨⟨Z326,Z3651,Z326,Z326⟩,⟨(R Z1013 u52 52),(R Z5165 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1647 128),(R (R Z6412 u21 21) u85 85),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 Z2740 101),Z7178,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z577,Z3835,Z577,Z577⟩,⟨Z1201,(R Z5493 u112 112),Z1201,Z1201⟩,⟨(R u101 Z1899 101),Z6719,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7343,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4301 u124 124),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1382 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6843,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u128 (R u110 Z3196 110) 128),Z7559,(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,(R (R Z4832 u8 8) u72 72),Z898,Z898⟩,⟨Z1544,Z6262,Z1544,Z1544⟩,⟨Z2511,Z7045,Z2511,Z2511⟩⟩,⟨⟨(R u65 Z441 65),Z3696,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1033 116),Z5212,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1735 u38 38),Z6456,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R (R Z7215 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z606 108),Z3868,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1238,Z5953,Z1238,Z1238⟩,⟨(R u37 Z1969 37),Z6748,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2951 57),(R Z7402 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,(R (R Z4733 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1399 27),Z6071,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),Z6893,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 Z3292 128),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7700 u99 99),(R u65 Z21 65)⟩,⟨Z771,(R (R Z4764 u8 8) u72 72),Z771,Z771⟩,⟨(R Z1494 u85 85),(R Z6135 u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6933 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3572,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z933,(R (R (R Z4898 u8 8) u72 72) u124 124),Z933,Z933⟩,⟨(R u91 Z1586 91),(R (R Z6349 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7087,Z2594,Z2594⟩⟩,⟨⟨Z498,Z3763,Z498,Z498⟩,⟨(R (R Z1144 u85 85) u118 118),Z5341,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6552,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2856,(R Z7260 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z670,(R (R Z4004 u8 8) u72 72),Z670,Z670⟩,⟨Z1319,Z5989,Z1319,Z1319⟩,⟨(R Z2058 u112 112),(R Z6784 u99 99),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7453 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3401,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z799 u8 8),(R (R Z4785 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,Z6196,Z1512,Z1512⟩,⟨Z2385,(R (R Z6961 u21 21) u85 85),Z2385,Z2385⟩⟩,⟨⟨Z293,Z3616,Z293,Z293⟩,⟨(R u91 Z980 91),Z5086,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1631 u64 64),Z6370,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z7119 u99 99),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1181,Z5431,Z1181,Z1181⟩,⟨(R u37 Z1885 37),Z6612,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7320 u21 21) u85 85),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z703,Z4134,Z703,Z703⟩,⟨Z1356,Z6024,Z1356,Z1356⟩,⟨Z2112,(R (R Z6813 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z3142 121),Z7507,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z840 1),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1531,Z6245,Z1531,Z1531⟩,⟨(R Z2432 u112 112),(R Z7001 u99 99),(R Z2432 u112 112),(R Z2432 u112 112)⟩⟩,⟨⟨(R Z349 u72 72),Z3660,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1018,(R (R Z5175 u112 112) u124 124),Z1018,Z1018⟩,⟨(R u128 Z1651 128),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u54 Z2757 54),Z7188,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R Z588 u44 44),Z3843,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1208,(R Z5601 u112 112),Z1208,Z1208⟩,⟨(R u101 Z1904 101),Z6723,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2936 121),Z7357,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,Z4327,Z724,Z724⟩,⟨(R u91 Z1387 91),Z6058,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2160 110),(R Z6854 u99 99),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3211,(R (R Z7570 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,(R (R (R Z4842 u8 8) u72 72) u112 112),Z908,Z908⟩,⟨Z1548,Z6293,Z1548,Z1548⟩,⟨Z2537,Z7057,Z2537,Z2537⟩⟩,⟨⟨Z455,Z3713,Z455,Z455⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨Z1761,Z6463,Z1761,Z1761⟩,⟨Z2813,(R (R Z7219 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u108 Z610 108),Z3879,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1248 u72 72),Z5958,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1973 37),Z6752,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,(R (R Z4737 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1403 27),Z6094,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6902,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7610 u21 21) u85 85),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7647,(R u1 Z5 1)⟩,⟨Z757,(R (R Z4749 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1425 91),Z6110,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2287 37),(R Z6908 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨(R Z162 u8 8),Z3538,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z918,(R (R (R Z4856 u8 8) u72 72) u124 124),Z918,Z918⟩,⟨(R u27 Z1558 27),(R (R Z6300 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 Z2559 54),Z7068,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨(R u54 Z1111 54),(R Z5294 u112 112),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1775,Z6496,Z1775,Z1775⟩,⟨Z2829,Z7230,Z2829,Z2829⟩⟩,⟨⟨Z631,Z3885,Z631,Z631⟩,⟨(R Z1253 u72 72),Z5970,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z1998 101),Z6765,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2980 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,Z7743,(R u65 Z26 65)⟩,⟨Z776,(R (R Z4770 u8 8) u72 72),Z776,Z776⟩,⟨Z1501,Z6170,Z1501,Z1501⟩,⟨(R u110 Z2372 110),Z6944,(R u110 Z2372 110),(R u110 Z2372 110)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),Z4956,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),Z6354,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2621 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z508,Z3776,Z508,Z508⟩,⟨Z1154,(R Z5360 u124 124),Z1154,Z1154⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6572 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u54 Z2863 54),(R (R Z7294 u21 21) u85 85),(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z676,(R (R (R Z4022 u8 8) u72 72) u112 112),Z676,Z676⟩,⟨Z1330,(R Z5996 u99 99),Z1330,Z1330⟩,⟨(R (R Z2063 u72 72) u112 112),Z6794,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨(R u57 Z3106 57),(R (R Z7489 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,(R (R Z4795 u8 8) u72 72),Z806,Z806⟩,⟨Z1519,Z6201,Z1519,Z1519⟩,⟨Z2392,Z6972,Z2392,Z2392⟩⟩,⟨⟨Z298,Z3635,Z298,Z298⟩,⟨Z995,Z5098,Z995,Z995⟩,⟨Z1640,(R (R Z6402 u21 21) u85 85),Z1640,Z1640⟩,⟨(R (R u116 Z2699 116) u124 124),(R Z7137 u99 99),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u91 Z558 91),Z3820,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1194,Z5452,Z1194,Z1194⟩,⟨(R u101 Z1892 101),Z6682,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2917 57),(R (R Z7327 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z708,Z4168,Z708,Z708⟩,⟨(R u27 Z1365 27),Z6034,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6821,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3471,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R (R (R Z4819 u8 8) u72 72) u112 112),Z883,Z883⟩,⟨Z1536,Z6252,Z1536,Z1536⟩,⟨(R (R (R Z2458 u44 44) u46 46) u64 64),Z7029,(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z3668,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1026,Z5188,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6430 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u54 Z2768 54),(R (R Z7202 u21 21) u85 85),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u108 Z595 108),Z3859,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1224 u8 8),Z5713,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1938 101),Z6734,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2944 121),Z7372,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z732,Z4644,Z732,Z732⟩,⟨(R u91 Z1392 91),Z6064,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2193 u44 44),Z6886,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u128 Z3240 128),(R (R Z7580 u21 21) u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R Z7658 u99 99),(R u1 Z10 1)⟩,⟨Z761,(R (R Z4754 u8 8) u72 72),Z761,Z761⟩,⟨Z1447,Z6124,Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z6918,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R Z166 u8 8),Z3546,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z924,(R (R (R Z4861 u8 8) u72 72) u112 112),Z924,Z924⟩,⟨(R u27 Z1566 27),(R Z6314 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),(R Z7073 u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z480,Z3741,Z480,Z480⟩,⟨(R u54 Z1115 54),Z5316,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1789,(R Z6533 u99 99),Z1789,Z1789⟩,⟨Z2843,(R Z7239 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z642,(R (R Z3980 u8 8) u72 72),Z642,Z642⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5975,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2016,(R Z6770 u99 99),Z2016,Z2016⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R Z7774 u99 99),(R u65 Z30 65)⟩,⟨Z781,(R (R Z4776 u8 8) u72 72),Z781,Z781⟩,⟨Z1505,(R (R Z6181 u21 21) u85 85),Z1505,Z1505⟩,⟨(R (R u110 Z2377 110) u112 112),Z6949,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3599,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z954 27),(R Z5070 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1617,Z6362,Z1617,Z1617⟩,⟨(R u116 Z2676 116),(R (R Z7105 u21 21) u85 85),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3786,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1158,Z5371,Z1158,Z1158⟩,⟨(R u108 Z1862 108),(R Z6584 u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7307 u21 21) u85 85),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z683,(R (R Z4036 u8 8) u72 72),Z683,Z683⟩,⟨Z1345,Z6000,Z1345,Z1345⟩,⟨(R u57 Z2074 57),Z6801,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z3118 57),(R (R Z7493 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z825 u72 72) u112 112),(R (R Z4801 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1523,Z6214,Z1523,Z1523⟩,⟨Z2401,Z6980,Z2401,Z2401⟩⟩,⟨⟨(R Z322 u8 8),Z3642,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1006,Z5123,Z1006,Z1006⟩,⟨Z1644,(R (R Z6407 u21 21) u85 85),Z1644,Z1644⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7150,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z567,Z3829,Z567,Z567⟩,⟨(R Z1198 u85 85),(R Z5470 u124 124),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1896 101),Z6715,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2926 57),(R Z7334 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u110 Z712 110),Z4248,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1379 91),Z6044,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2148 110),(R Z6830 u99 99),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u128 (R u110 Z3187 110) 128),(R Z7537 u99 99),(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3486,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z892,(R (R Z4827 u8 8) u72 72),Z892,Z892⟩,⟨Z1540,Z6256,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z7042,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z429,Z3691,Z429,Z429⟩,⟨(R u116 Z1030 116),Z5197,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1712,Z6453,Z1712,Z1712⟩,⟨(R u54 (R Z2777 u38 38) 54),Z7207,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨Z603,Z3863,Z603,Z603⟩,⟨Z1229,Z5878,Z1229,Z1229⟩,⟨(R u37 Z1960 37),Z6738,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2948 57),Z7399,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z738,Z4688,Z738,Z738⟩,⟨(R u27 Z1396 27),(R Z6068 u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2203 108),Z6890,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3251,(R (R Z7589 u21 21) u85 85),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R Z7688 u99 99),(R u1 Z18 1)⟩,⟨Z766,(R (R Z4758 u8 8) u72 72),Z766,Z766⟩,⟨Z1470,Z6132,Z1470,Z1470⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6923 u99 99),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩⟩,⟨⟨Z181,Z3564,Z181,Z181⟩,⟨Z930,(R (R (R Z4884 u8 8) u72 72) u112 112),Z930,Z930⟩,⟨(R u91 Z1580 91),Z6319,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2583 116),Z7083,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z485,Z3759,Z485,Z485⟩,⟨Z1135,Z5329,Z1135,Z1135⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,⟨Z2853,Z7252,Z2853,Z2853⟩⟩,⟨⟨Z666,(R (R Z3992 u8 8) u72 72),Z666,Z666⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5982,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6780 u21 21) u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7444 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z793,(R (R (R Z4781 u8 8) u72 72) u124 124),Z793,Z793⟩,⟨Z1509,Z6186,Z1509,Z1509⟩,⟨(R (R u110 Z2381 110) u112 112),Z6957,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3613,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5076,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u64 64),(R Z6367 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2686 116),Z7113,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3792,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1170 u21 21),(R Z5415 u124 124),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1879 37),Z6609,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 Z2894 128),Z7312,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z700,Z4126,Z700,Z700⟩,⟨Z1353,Z6021,Z1353,Z1353⟩,⟨(R u121 Z2100 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3136 121),Z7502,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z829 u72 72) u112 112),(R (R (R Z4806 u8 8) u72 72) u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1527,Z6240,Z1527,Z1527⟩,⟨(R Z2429 u112 112),Z6993,(R Z2429 u112 112),(R Z2429 u112 112)⟩⟩,⟨⟨Z343,Z3652,Z343,Z343⟩,⟨(R Z1014 u52 52),(R Z5169 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1648 128),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R Z2748 u85 85) u118 118),(R Z7179 u99 99),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z579,Z3837,Z579,Z579⟩,⟨Z1202,(R Z5503 u124 124),Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z6720,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R Z7344 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4303 u124 124),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u91 Z1383 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6846,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u128 Z3197 128),(R (R Z7567 u21 21) u85 85),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z899,(R (R Z4834 u8 8) u72 72),Z899,Z899⟩,⟨Z1545,Z6264,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7054,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3707,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u116 Z1034 116),Z5214,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1737 u38 38),(R Z6458 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2807,(R (R Z7216 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u108 Z607 108),Z3873,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1240,Z5954,Z1240,Z1240⟩,⟨(R u37 Z1970 37),Z6749,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2952 57),Z7403,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z744,(R (R Z4734 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1400 27),Z6072,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),Z6896,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 Z3294 128),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R Z7703 u99 99),(R u65 Z22 65)⟩,⟨Z772,(R (R (R Z4765 u8 8) u72 72) u124 124),Z772,Z772⟩,⟨(R Z1495 u85 85),(R Z6136 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),Z6935,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3574,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z934,(R (R (R Z4901 u8 8) u72 72) u124 124),Z934,Z934⟩,⟨(R u91 Z1590 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z7090,Z2606,Z2606⟩⟩,⟨⟨Z499,Z3764,Z499,Z499⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5349 u124 124),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6562,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2857,(R Z7263 u99 99),Z2857,Z2857⟩⟩,⟨⟨Z671,(R (R Z4008 u8 8) u72 72),Z671,Z671⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨(R (R Z2059 u72 72) u112 112),Z6785,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7456 u99 99),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z801 u8 8),(R (R Z4787 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,(R Z6197 u99 99),Z1513,Z1513⟩,⟨Z2386,(R (R (R Z6962 u21 21) u85 85) u99 99),Z2386,Z2386⟩⟩,⟨⟨(R Z294 u72 72),Z3619,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z982 91),Z5088,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1632 u64 64),Z6371,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7128 u99 99),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u91 Z550 91),Z3814,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1182,Z5432,Z1182,Z1182⟩,⟨(R (R u37 Z1888 37) u38 38),Z6621,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u116 Z2904 116),(R (R Z7321 u21 21) u85 85),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u110 Z704 110),Z4136,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1357,Z6029,Z1357,Z1357⟩,⟨Z2117,(R (R Z6816 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u121 Z3143 121),Z7510,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z852 u21 21),(R (R Z4812 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1532,Z6246,Z1532,Z1532⟩,⟨(R Z2433 u112 112),(R Z7004 u99 99),(R Z2433 u112 112),(R Z2433 u112 112)⟩⟩,⟨⟨(R Z350 u72 72),Z3661,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u116 Z1019 116),(R Z5177 u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1652 128),(R (R Z6417 u21 21) u85 85),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u54 Z2758 54),(R (R Z7189 u21 21) u85 85),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R Z589 u44 44),Z3848,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1210,Z5613,Z1210,Z1210⟩,⟨(R u101 Z1932 101),Z6726,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2939 121),Z7360,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z726,Z4416,Z726,Z726⟩,⟨(R u91 Z1388 91),Z6060,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2161 110),Z6858,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R Z3233 u64 64),(R (R Z7573 u21 21) u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3514,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z909,(R (R Z4845 u8 8) u72 72),Z909,Z909⟩,⟨Z1549,Z6295,Z1549,Z1549⟩,⟨Z2541,Z7058,Z2541,Z2541⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨Z1107,Z5224,Z1107,Z1107⟩,⟨Z1762,Z6464,Z1762,Z1762⟩,⟨Z2815,(R (R Z7222 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u108 Z611 108),Z3880,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1249,Z5960,Z1249,Z1249⟩,⟨(R u37 Z1974 37),Z6754,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2972,(R (R Z7413 u21 21) u85 85),Z2972,Z2972⟩⟩,⟨⟨Z752,(R (R Z4738 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1404 27),Z6096,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6903,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7625 u21 21) u85 85),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z7650,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4751 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1426 91),Z6114,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2290 37),Z6909,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R Z163 u8 8),Z3539,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z920,(R (R Z4857 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1559 27),Z6309,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u54 Z2560 54),(R (R Z7069 u21 21) u85 85),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,⟨Z1112,Z5313,Z1112,Z1112⟩,⟨Z1786,(R Z6498 u99 99),Z1786,Z1786⟩,⟨Z2830,Z7233,Z2830,Z2830⟩⟩,⟨⟨Z634,Z3886,Z634,Z634⟩,⟨Z1254,Z5971,Z1254,Z1254⟩,⟨(R u101 Z1999 101),(R (R Z6766 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2981 121),(R Z7425 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z7746,(R u65 Z27 65)⟩,⟨Z777,(R (R Z4771 u8 8) u72 72),Z777,Z777⟩,⟨Z1502,Z6172,Z1502,Z1502⟩,⟨(R u110 Z2374 110),(R (R Z6946 u21 21) u85 85),(R u110 Z2374 110),(R u110 Z2374 110)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z947 27),(R Z5014 u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1598 91),Z6355,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z509,Z3780,Z509,Z509⟩,⟨Z1155,Z5361,Z1155,Z1155⟩,⟨(R u108 Z1859 108),(R Z6581 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2869,Z7295,Z2869,Z2869⟩⟩,⟨⟨Z677,(R (R (R Z4024 u8 8) u72 72) u112 112),Z677,Z677⟩,⟨Z1331,Z5997,Z1331,Z1331⟩,⟨Z2064,Z6796,Z2064,Z2064⟩,⟨(R u57 Z3111 57),(R (R Z7490 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z809,(R (R Z4797 u8 8) u72 72),Z809,Z809⟩,⟨Z1520,Z6202,Z1520,Z1520⟩,⟨Z2394,(R Z6973 u99 99),Z2394,Z2394⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨Z1000,(R Z5099 u124 124),Z1000,Z1000⟩,⟨(R u128 Z1641 128),(R (R Z6404 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2700,(R Z7140 u99 99),Z2700,Z2700⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R Z1195 u85 85),(R Z5466 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1893 101),Z6684,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2919 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z709,Z4172,Z709,Z709⟩,⟨(R u27 Z1371 27),Z6036,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6824,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u54 Z3167 54),Z7529,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z884,(R (R Z4822 u8 8) u72 72),Z884,Z884⟩,⟨Z1537,Z6253,Z1537,Z1537⟩,⟨(R (R Z2460 u44 44) u64 64),Z7039,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z3670,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1027,(R Z5190 u124 124),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6432 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u54 Z2771 54),Z7203,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u108 Z598 108),Z3860,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1225 u8 8),(R Z5734 u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6735 u21 21) u85 85),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2945 121),Z7375,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z733,(R (R Z4661 u112 112) u124 124),Z733,Z733⟩,⟨(R u91 Z1393 91),(R Z6065 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2194 u44 44),Z6887,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u128 Z3245 128),(R (R Z7583 u21 21) u85 85),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7662,(R u1 Z11 1)⟩,⟨Z763,(R (R Z4755 u8 8) u72 72),Z763,Z763⟩,⟨Z1450,Z6129,Z1450,Z1450⟩,⟨(R Z2299 u46 46),(R (R Z6919 u21 21) u85 85),(R Z2299 u46 46),(R Z2299 u46 46)⟩⟩,⟨⟨(R Z167 u8 8),Z3547,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z926,(R (R Z4864 u8 8) u72 72),Z926,Z926⟩,⟨(R u27 Z1570 27),(R Z6316 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,Z7074,Z2577,Z2577⟩⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,⟨(R Z1116 u21 21),Z5326,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1791,(R Z6534 u99 99),Z1791,Z1791⟩,⟨Z2847,Z7246,Z2847,Z2847⟩⟩,⟨⟨Z643,(R (R Z3982 u8 8) u72 72),Z643,Z643⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5976,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2028,Z6771,Z2028,Z2028⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7434,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7789 u99 99),(R u65 Z31 65)⟩,⟨Z784,(R (R (R Z4777 u8 8) u72 72) u112 112),Z784,Z784⟩,⟨Z1506,(R (R Z6182 u21 21) u85 85),Z1506,Z1506⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6950 u99 99),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3602,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z964 91),Z5072,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1618,Z6364,Z1618,Z1618⟩,⟨(R u116 Z2677 116),Z7108,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3787,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨(R u116 Z1863 116),(R Z6593 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2891 116),Z7308,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z685,(R (R (R Z4040 u8 8) u72 72) u124 124),Z685,Z685⟩,⟨Z1347,Z6009,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z6804,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z3123 57),(R (R Z7496 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z826 u112 112),(R (R Z4802 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1524,Z6226,Z1524,Z1524⟩,⟨Z2404,Z6982,Z2404,Z2404⟩⟩,⟨⟨(R Z323 u8 8),Z3644,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1011 u52 52),(R Z5135 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1645 128),(R (R Z6408 u21 21) u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u37 Z2714 37),(R (R Z7175 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z570,Z3830,Z570,Z570⟩,⟨Z1199,(R Z5481 u112 112),Z1199,Z1199⟩,⟨(R u101 Z1897 101),Z6717,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),Z7335,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4269,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1380 91),Z6046,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2150 110),(R Z6839 u99 99),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u128 Z3188 128),Z7541,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z894,(R (R Z4828 u8 8) u72 72),Z894,Z894⟩,⟨Z1541,(R Z6258 u99 99),Z1541,Z1541⟩,⟨(R u57 Z2497 57),Z7043,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1031 116),Z5204,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1726,Z6454,Z1726,Z1726⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7210,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u108 Z604 108),Z3864,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1232,Z5891,Z1232,Z1232⟩,⟨(R u37 Z1961 37),(R Z6739 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2949 57),Z7400,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4704,Z739,Z739⟩,⟨(R u27 Z1397 27),Z6069,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2222 u99 99),Z6891,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3257,(R (R Z7592 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7695,(R u65 Z19 65)⟩,⟨Z768,(R (R Z4759 u8 8) u72 72),Z768,Z768⟩,⟨Z1476,(R Z6133 u99 99),Z1476,Z1476⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6924,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩⟩,⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z931,(R (R (R Z4885 u8 8) u72 72) u112 112),Z931,Z931⟩,⟨(R u91 Z1584 91),Z6341,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2587,Z7085,Z2587,Z2587⟩⟩,⟨⟨Z488,Z3760,Z488,Z488⟩,⟨Z1138,Z5338,Z1138,Z1138⟩,⟨Z1825,Z6549,Z1825,Z1825⟩,⟨Z2854,Z7255,Z2854,Z2854⟩⟩,⟨⟨Z668,(R (R Z3996 u8 8) u72 72),Z668,Z668⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5984,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6781,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7445,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z796,(R (R Z4782 u8 8) u72 72),Z796,Z796⟩,⟨Z1510,Z6190,Z1510,Z1510⟩,⟨Z2382,(R (R Z6959 u21 21) u85 85),Z2382,Z2382⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3614,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z977 91),Z5077,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1629 u64 64),(R Z6368 u99 99),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2689 116),Z7116,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3810,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1174 u21 21),(R Z5416 u124 124),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1880 37),Z6610,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2895,Z7315,Z2895,Z2895⟩⟩,⟨⟨(R u110 Z701 110),Z4128,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1354,Z6022,Z1354,Z1354⟩,⟨(R u121 Z2102 121),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3137 121),(R Z7503 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R (R Z4807 u8 8) u72 72),Z830,Z830⟩,⟨Z1528,(R (R Z6242 u21 21) u85 85),Z1528,Z1528⟩,⟨(R Z2430 u112 112),Z6996,(R Z2430 u112 112),(R Z2430 u112 112)⟩⟩,⟨⟨(R Z347 u72 72),Z3653,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1015 u52 52),Z5171,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1649,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1649,Z1649⟩,⟨(R u54 Z2754 54),Z7180,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z582,Z3839,Z582,Z582⟩,⟨Z1205,(R Z5568 u112 112),Z1205,Z1205⟩,⟨(R u101 Z1902 101),Z6721,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R Z7353 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 Z717 110),Z4305,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1384 91),Z6054,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),(R Z6848 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u128 (R u110 Z3200 110) 128),(R (R Z7568 u21 21) u85 85),(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,(R (R Z4838 u8 8) u72 72),Z905,Z905⟩,⟨Z1546,Z6286,Z1546,Z1546⟩,⟨(R u121 Z2523 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u116 Z1035 116),(R Z5215 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1759,(R Z6460 u99 99),Z1759,Z1759⟩,⟨Z2808,(R (R Z7217 u21 21) u85 85),Z2808,Z2808⟩⟩,⟨⟨Z608,Z3874,Z608,Z608⟩,⟨Z1242,Z5955,Z1242,Z1242⟩,⟨(R u37 Z1971 37),Z6750,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),Z7409,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,(R (R Z4735 u8 8) u72 72),Z747,Z747⟩,⟨(R u27 Z1401 27),Z6081,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2264 108),Z6899,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 Z3299 128),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z7733 u99 99),(R u65 Z23 65)⟩,⟨Z773,(R (R Z4767 u8 8) u72 72),Z773,Z773⟩,⟨Z1496,Z6138,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z6936,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨Z935,Z4911,Z935,Z935⟩,⟨(R u91 Z1591 91),(R (R Z6351 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z7093,Z2613,Z2613⟩⟩,⟨⟨Z501,Z3769,Z501,Z501⟩,⟨(R (R Z1146 u85 85) u118 118),Z5350,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u108 Z1855 108),(R Z6569 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2858,Z7267,Z2858,Z2858⟩⟩,⟨⟨Z672,(R (R Z4012 u8 8) u72 72),Z672,Z672⟩,⟨Z1324,Z5991,Z1324,Z1324⟩,⟨(R Z2060 u72 72),Z6788,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7459 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z802 u8 8),(R (R Z4788 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1515,(R Z6198 u99 99),Z1515,Z1515⟩,⟨Z2388,(R (R Z6963 u21 21) u85 85),Z2388,Z2388⟩⟩,⟨⟨(R Z295 u72 72),Z3620,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨Z1634,Z6372,Z1634,Z1634⟩,⟨(R u116 Z2696 116),Z7129,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1183,Z5433,Z1183,Z1183⟩,⟨(R u101 Z1889 101),Z6622,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 Z2905 128),(R (R Z7322 u21 21) u85 85),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨Z2126,Z6818,Z2126,Z2126⟩,⟨(R u121 Z3144 121),Z7512,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z859 65),(R (R Z4814 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z6247,Z1533,Z1533⟩,⟨Z2434,(R Z7007 u99 99),Z2434,Z2434⟩⟩,⟨⟨Z352,Z3663,Z352,Z352⟩,⟨Z1021,(R Z5180 u124 124),Z1021,Z1021⟩,⟨Z1653,(R (R Z6418 u21 21) u85 85),Z1653,Z1653⟩,⟨(R u54 Z2760 54),(R Z7193 u99 99),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R Z590 u44 44),Z3849,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1212,(R Z5636 u112 112),Z1212,Z1212⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6729,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2941 121),(R Z7362 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z728,(R Z4460 u124 124),Z728,Z728⟩,⟨(R u91 Z1389 91),Z6061,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2162 110),Z6861,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R Z3234 u64 64),(R (R Z7576 u21 21) u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3515,Z141,Z141⟩,⟨Z910,(R (R (R Z4846 u8 8) u72 72) u124 124),Z910,Z910⟩,⟨Z1550,(R (R Z6297 u21 21) u85 85),Z1550,Z1550⟩,⟨(R u54 Z2547 54),(R Z7059 u99 99),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z462,Z3718,Z462,Z462⟩,⟨(R u54 Z1108 54),Z5231,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1763,Z6474,Z1763,Z1763⟩,⟨Z2819,(R (R Z7225 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,⟨(R Z1250 u72 72),Z5962,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1986 101),(R Z6755 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,(R (R Z4739 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1421 91),Z6102,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R Z6904 u21 21) u85 85),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z7634 u99 99),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38046 ok38046)
