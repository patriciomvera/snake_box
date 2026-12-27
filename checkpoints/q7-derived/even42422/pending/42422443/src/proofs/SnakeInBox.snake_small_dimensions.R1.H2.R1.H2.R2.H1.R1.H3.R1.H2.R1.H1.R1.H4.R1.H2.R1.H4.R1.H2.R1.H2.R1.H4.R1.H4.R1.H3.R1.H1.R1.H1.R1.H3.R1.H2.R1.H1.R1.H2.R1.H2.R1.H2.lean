import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 9297996777246626889772) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 8190984947447971807240) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925347) (lf 7231916395095520575514) (lf 1925347) (lf 1925347))) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 12483674284) (lf 666607515064238088) (lf 12483674284) (lf 12483674284)) (node (lf 14698602707) (lf 999873890375827464) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8707863089876363362336) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 131952939237420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 1112510063769780238) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218701) (lf 8560081960708442816524) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599003) (lf 1071978764487606352) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397525) (lf 1080958479038251036) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 1153018270220443696) (lf 12819325083) (lf 12819325083)) (node (lf 59930430971973) (lf 8707745986390446866446) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 8265006131814288850990) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14362984582) (lf 8781289765007005958152) (lf 14362984582) (lf 14362984582)) (node (lf 139104127590573) (lf 999883785980477466) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773257) (lf 123154966773827) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686285) (lf 9127223304) (lf 11879686285) (lf 11879686285)) (node (lf 1098999269653364884) (lf 8707863076682223829000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 120958090969136) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 1116998270368809024) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639445) (lf 1044916484390150164) (lf 3825639445) (lf 3825639445)) (node (lf 69825364451359) (lf 1152998479011381260) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719085) (lf 140753058660456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 1080981568782778396) (lf 1302559) (lf 1302559)) (node (lf 4362510365) (lf 120952453726259) (lf 4362510365) (lf 4362510365)) (node (lf 15906676933) (lf 8560289127390813863950) (lf 15906676933) (lf 15906676933)) (lf 3358983))) (node (node (node (lf 2751668233) (lf 3195229) (lf 2751668233) (lf 2751668233)) (node (lf 6912548903) (lf 1135039059975962682) (lf 6912548903) (lf 6912548903)) (node (lf 1925325) (lf 693629114774667272) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 7231916398394055458848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 711654512695427100) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 1112519958971924488) (lf 16040468655) (lf 16040468655)) (node (lf 8255135771) (lf 5903624713299868942348) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 999906875724660804) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407060603027) (lf 139654084034686) (lf 120407060603027) (lf 120407060603027)) (node (lf 2023609) (lf 1044919782925033498) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 9445777877827245113356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985951)) (node (node (lf 122606352326811) (lf 9298275991627431346204) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 16577790056) (lf 8523358271) (lf 8523358271)) (node (lf 8121032807) (lf 96766955749396) (lf 8121032807) (lf 8121032807)) (lf 3326223))) (node (node (node (lf 1206988891270258698) (lf 3178861) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121824393) (lf 9298276029010826690656) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 9445453616455050592264) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363565) (lf 999887084515360800) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810733705035423890) (lf 810734804009386014) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737416605737) (lf 16577036300) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555767837) (lf 8559982881516640485388) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283625) (lf 8707908145663846449220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 7895918118056491204636) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825541145) (lf 1044923081459916832) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490653) (lf 87970459942926) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 8191210140077751713934) (lf 8264916056523206393896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1112516666208354398) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 120956211920916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178785)))) (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 123708011454623) (lf 8265096202707324796972) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 9445363544462503018504) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 8191147086930162090010) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927837190414786694) (lf 3187075) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15704998062) (lf 693629117391912968) (lf 15704998062) (lf 15704998062)) (node (lf 1744981) (lf 120955406614536) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 9445795903220870905888) (lf 2007219) (lf 2007219))) (node (node (lf 31338296188949) (lf 1008905282241953844) (lf 31338296188949) (lf 31338296188949)) (node (lf 8855234388183685070992) (lf 1112473780288176148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298167940976811344076) (lf 107761535320076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 1153049056546455632) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230805) (lf 1080962877084827676) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 13154312260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241507) (lf 990869989521752078) (lf 15638241507) (lf 15638241507)) (lf 141303956250817))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671490523280) (lf 9297996781644673400884) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7047094341) (lf 6493920521460625080328) (lf 7047094341) (lf 7047094341)) (node (lf 9298240007368015970476) (lf 1153006175592775706) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 792721505079378056) (lf 131954280783936) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1433647) (lf 990866690986631176) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9445777875628221857800) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 130853695766576) (lf 8389566549) (lf 8389566549))) (node (node (lf 828746454143238280) (lf 1135023663994601556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16443154581) (lf 792718200235491354) (lf 16443154581) (lf 16443154581)) (node (lf 105785658228184424664121374) (lf 129751768203276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 8560289170271767347292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636831121423) (lf 9150593952646429409308) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389140509) (lf 140749501890640) (lf 8389140509) (lf 8389140509)) (node (lf 13208400238713586335782) (lf 693635711844433940) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3227913))) (node (node (node (lf 92919001391241) (lf 3342685) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419399) (lf 9371954901322555981888) (lf 11745419399) (lf 11745419399)) (node (lf 128657491869900) (lf 8559982879317617229832) (lf 128657491869900) (lf 128657491869900)) (node (lf 132507191861423) (lf 8191147090228696973344) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 83418980840616371454885892) (lf 810733704497758236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745419407) (lf 806225706555179020) (lf 11745419407) (lf 11745419407)) (node (lf 16846135515) (lf 81373255860236) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 1153029265336959044) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 7084252369413516525592) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 792721498770374688) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 666610815545278478) (lf 53332690051153) (lf 53332690051153)) (lf 140204578824415)) (node (node (lf 122606352326799) (lf 7895981169550786134046) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 15973376110) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738601) (lf 8117450179329202356244) (lf 66527500738601) (lf 66527500738601)) (lf 3277077))) (node (node (node (lf 94568470151309) (lf 3309933) (lf 94568470151309) (lf 94568470151309)) (node (lf 15637815465) (lf 1117024664285020260) (lf 15637815465) (lf 15637815465)) (node (lf 1958095) (lf 8191147077034557440008) (lf 1958095) (lf 1958095)) (node (lf 141303419347177) (lf 120957017227296) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087519273109) (lf 1008893187614048286) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1369129474381414440) (lf 1112511163147206668) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12839366271999406669852) (lf 720652911562194956) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360888) (lf 14898937936) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 9150296715071022415900) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 98418102501424) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668572) (lf 792711605111881742) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590881)) (node (node (lf 53330676293663) (lf 1080987067146305576) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575985) (lf 1153057309192093790) (lf 8657575985) (lf 8657575985)) (node (lf 1117024664621465768) (lf 130851816718356) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375401)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 9371909854331165917228) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940565910645915652) (lf 6493893499862860808200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 107762474844186) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417992845) (lf 3359103) (lf 88520417992845) (lf 88520417992845)) (node (lf 59926672416781) (lf 792708304630841352) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 130851011411976) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 8191237171017337569328) (lf 2023603) (lf 2023603))) (node (node (lf 10330428900450345598984) (lf 954865385248292922) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1112496870032703508) (lf 434227) (lf 434227)) (node (lf 9298154428528259072156) (lf 8707745985290935238668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2072701) (lf 130856648556636) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140539) (lf 1112511166905303108) (lf 8389140539) (lf 8389140539)) (node (lf 134706081112293) (lf 120955809267726) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506747171700928))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 15369412781) (lf 9298167918430513791028) (lf 15369412781) (lf 15369412781)) (node (lf 180326886834184) (lf 8117233999950018412552) (lf 180326886834184) (lf 180326886834184)) (node (lf 69826438324271) (lf 129752707727386) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570207763) (lf 702645114417414168) (lf 5570207763) (lf 5570207763)) (node (lf 61027123601455) (lf 1044909887320383496) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134423) (lf 5903597691702104670220) (lf 14430134423) (lf 14430134423)) (node (lf 16980582645) (lf 8707854091473201627184) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 131956428898400) (lf 32437673631771) (lf 32437673631771)) (node (lf 516147) (lf 84667764465690) (lf 516147) (lf 516147)) (node (lf 140202833862815) (lf 8560280119092047478796) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703836) (lf 8781695135152958406748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 52228882882575) (lf 9150611967044938924060) (lf 52228882882575) (lf 52228882882575)) (node (lf 8388976669) (lf 14764925020) (lf 8388976669) (lf 8388976669)) (node (lf 15638257831) (lf 7231844334202947633172) (lf 15638257831) (lf 15638257831)) (lf 3260685))) (node (node (node (lf 92369178402950) (lf 3342687) (lf 92369178402950) (lf 92369178402950)) (node (lf 57727112241161) (lf 9298276011418640646208) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 7231844327605877866504) (lf 15906611405) (lf 15906611405)) (node (lf 140203773255855) (lf 107762877497376) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235091) (lf 963856091828633628) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452239) (lf 1112485874379390988) (lf 16040452239) (lf 16040452239)) (node (lf 14967070875) (lf 9445399575458545303564) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 129755526299716) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952629915) (lf 9297861658262689251352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 1112496870838009888) (lf 2023591) (lf 2023591)) (node (lf 53332689952801) (lf 6493947546356924235790) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106334)) (node (node (lf 122606218076303) (lf 9371720695450234617886) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 999920075568562268) (lf 17114341567) (lf 17114341567)) (node (lf 136904835916005) (lf 8781532965983954173972) (lf 136904835916005) (lf 136904835916005)) (lf 3490073))) (node (node (node (lf 112161730035853) (lf 3285391) (lf 112161730035853) (lf 112161730035853)) (node (lf 101716705222793) (lf 1144050660901109880) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714383) (lf 107761266884616) (lf 16040714383) (lf 16040714383)) (node (lf 1085498367919587504) (lf 130852622024736) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671562903) (lf 1144001176435408926) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 1153057303689166860) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890978005) (lf 8707583855704349605900) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523849851) (lf 17180917840) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521685) (lf 8264898035527627112476) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526425) (lf 11812134960) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652128) (lf 8560081961807954444302) (lf 140752589652128) (lf 140752589652128)) (lf 14167680482238421467200)) (node (node (lf 10625756950164884652056) (lf 8264925065921484406828) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744817) (lf 5239505895649074839560) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255283307) (lf 8781641052375011262484) (lf 8255283307) (lf 8255283307)) (lf 3440943)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 9371954890327439704108) (lf 123705863905425) (lf 123705863905425)) (node (lf 15302557893) (lf 8117206978352254140424) (lf 15302557893) (lf 15302557893)) (node (lf 139104396091597) (lf 8707745992987516633114) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97317584773263) (lf 3473791) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906250925) (lf 74772159815688) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206549) (lf 8707854069482969071624) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 990888681219424304) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1135009370343440442) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 12013699092) (lf 1482931) (lf 1482931)) (node (lf 53332690034719) (lf 999876089399083020) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389501021) (lf 130856782774366) (lf 8389501021) (lf 8389501021))) (node (node (lf 990879889489084564) (lf 8412670146501176623132) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3959791645) (lf 655411) (lf 3959791645) (lf 3959791645)) (node (lf 16443580645) (lf 130851414065166) (lf 16443580645) (lf 16443580645)) (lf 9482761497348356702400))) (node (node (node (lf 1171591) (lf 3359063) (lf 1171591) (lf 1171591)) (node (lf 15302295720) (lf 1080969476167958586) (lf 15302295720) (lf 15302295720)) (node (lf 876635) (lf 8781316786604770230280) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 8560280126788628873242) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10403111059) (lf 954846693550620696) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567594819598) (lf 1112518859460280328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376104027) (lf 78074720927756) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8781650074967428808752) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 1135032460087623780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 16577151002) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 8707863078881247084556) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 8781713150650979549278) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572064459407374) (lf 9150620974244193681436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658900732827557789724) (lf 16577708126) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 9076870068535266394278) (lf 8707583860102396117012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211535))) (node (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 89464347826477860678582280) (lf 9298167936022699835476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 8191075019440519381000) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 8707745996286051516448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 1116978479159509020) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 98415686582284) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 693631313797922828) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 8560280149878373056580) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888236565) (lf 1135039057694261272) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639449) (lf 12013797408) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 8559982882616152113166) (lf 70925010313249) (lf 70925010313249)) (lf 9408965512754617893054)) (node (node (lf 8191075032088930599054) (lf 1080987066475216926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 1112516666074136668) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 1044916484390387732) (lf 136904835915945) (lf 136904835915945)) (lf 3277083))) (node (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560118009301034123400) (lf 2023475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 102157552558725185994768402) (lf 8781532959386884407304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 958515) (lf 8707854082677108604960) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 1134999474738790440) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 98415820800014) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103053766813) (lf 792710505600253964) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833435) (lf 1071977664975962192) (lf 8523833435) (lf 8523833435))) (node (node (lf 1946329101) (lf 9150341751067296202780) (lf 1946329101) (lf 1946329101)) (node (lf 16711622809) (lf 1112511165563125808) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 107761669537806) (lf 15772475619) (lf 15772475619)) (lf 141304359002337)) (node (node (lf 88521357631633) (lf 1080962878158569516) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197695649) (lf 7231754255613330292744) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941739) (lf 720660608143589402) (lf 1941739) (lf 1941739)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 8265006130714777223212) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 8559919828922833928200) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2056427) (lf 792718202181648410) (lf 2056427) (lf 2056427))) (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 15704899756) (lf 806225706286743560) (lf 15704899756) (lf 15704899756)) (node (lf 14430134419) (lf 1044909887320621064) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8781650066171335786528) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 1135001673762045996) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 1044933529370951694) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103322218653) (lf 8707655913298387664908) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1153043558988234832) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 9297933718055750565916) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845889723) (lf 107764152664132) (lf 16845889723) (lf 16845889723)) (node (lf 64328745918533) (lf 8781532962685419290638) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773784) (lf 7084387492795500675124) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15436726406) (lf 9445372551661757775880) (lf 15436726406) (lf 15436726406)) (node (lf 9298240007368016167116) (lf 1044919782925271066) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 720655664502898824) (lf 16107307019) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15906250925) (lf 12013600776) (lf 15906250925) (lf 15906250925)) (node (lf 1098995421161226388) (lf 8781650052977196253192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131109) (lf 122057602613296) (lf 8121131109) (lf 8121131109))) (node (node (lf 6789122479188201341064) (lf 1135012668878323776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363716797751741530132) (lf 1071955127537877012) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418591) (lf 120955675049996) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 130857722298476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18144022454287) (lf 9371909845535072895004) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389140533) (lf 122052099571763) (lf 8389140533) (lf 8389140533)) (node (lf 16443547845) (lf 8781650056275731136526) (lf 16443547845) (lf 16443547845)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 1080987068756918336) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 84671522357256) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 792721500716531744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 756690508969213980) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155279) (lf 1153057303420731400) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584825608357357961242) (lf 6493920523659648335884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 1044942872669454404) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073885339) (lf 1135043455203901560) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564851) (lf 1112516661644951578) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 8781713105571002810380) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887647)) (node (node (lf 88521357582479) (lf 9372062967922403770396) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 15839158380) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 8560081965106489327636) (lf 66527500754985) (lf 66527500754985)) (lf 3178773))) (node (node (node (lf 9887652997285959254020) (lf 3195245) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104447402121) (lf 9372063005305799114848) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989263) (lf 7231916385199915925512) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363561) (lf 1044923081460154400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954848893111279762) (lf 837756401773658142) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11215908654132681343016) (lf 990890333708189708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057693) (lf 8781343810401557757964) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 9445777908613570691140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378261) (lf 8264852999531353325596) (lf 1946378261) (lf 1946378261)) (node (lf 8120639529) (lf 1112518861070893088) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 8117288046444081840142) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808609)) (node (node (lf 1318945) (lf 1080958479843557416) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 1112518865231642718) (lf 4362592305) (lf 4362592305)) (node (lf 9150666052579048063144) (lf 122055723565076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 1080980470344876076) (lf 88521223381137) (lf 88521223381137)) (node (lf 680003) (lf 5460875831733246869512) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 8707655920994969059354) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837191354318991) (lf 3219847) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417261) (lf 1112473779482869768) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 122054918258696) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 882802289357127728) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 131953476108340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855301943827497320592) (lf 792714901700608020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8265136760400524181660) (lf 8117450174931155845132) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846250171) (lf 122060555403356) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 8264979100320919928860) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362559541) (lf 16577495108) (lf 4362559541) (lf 4362559541)) (node (lf 130307497681093) (lf 999877188910710798) (lf 130307497681093) (lf 130307497681093)) (lf 141303956119745))) (node (node (node (lf 9666265043505212620807) (lf 3211601) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 12148121769) (lf 8265006135112823734324) (lf 12148121769) (lf 12148121769)) (node (lf 5436383241) (lf 7231790284410349322248) (lf 5436383241) (lf 5436383241)) (node (lf 9298226494919463764140) (lf 120956614574106) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792721505079361672) (lf 131955757334595) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941189316623) (lf 990890333439754248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1540295949585891350) (lf 8781713103371979554824) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7852564565) (lf 140749300564016) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 1008923973939626070) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098979476296319124) (lf 1112485875318915098) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424395685918) (lf 130851279847436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153060609606975724) (lf 8707863122861712195676) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52229017165839) (lf 9298167905236374257692) (lf 52229017165839) (lf 52229017165839)) (node (lf 3557138461) (lf 140754065293392) (lf 3557138461) (lf 3557138461)) (node (lf 131407277777123) (lf 84672327663636) (lf 131407277777123) (lf 131407277777123)) (lf 3178765))) (node (node (node (lf 756688309946753158) (lf 3162463) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15503581351) (lf 1117024661869101120) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 8707556831907562078216) (lf 14832738501) (lf 14832738501)) (node (lf 131407411994799) (lf 8707655924293503942688) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371656237060) (lf 837755302262030364) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 806229005090111500) (lf 16040452263) (lf 16040452263)) (node (lf 14832853147) (lf 8117234002149041668108) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 120959433146436) (lf 974951) (lf 974951))) (node (node (lf 120409073868947) (lf 7822122132363240767512) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564823) (lf 882793492458659872) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 81373390077966) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824383)) (node (node (lf 122608365609119) (lf 8264916051025648255006) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 16577839214) (lf 12953575611) (lf 12953575611)) (node (lf 7047258153) (lf 8191237155624174780436) (lf 7047258153) (lf 7047258153)) (lf 3326229))) (node (node (node (lf 112160656195725) (lf 3342701) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416524425) (lf 1135039062794535012) (lf 12416524425) (lf 12416524425)) (node (lf 1695887) (lf 8560081958509419560968) (lf 1695887) (lf 1695887)) (node (lf 132507057856689) (lf 122056528871456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 131951999713310) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 1044933529236733964) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861148) (lf 87970325725196) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 15570108496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241361947) (lf 9297870667660967264284) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 96765009854512) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095008) (lf 96766553096206) (lf 123709958095008) (lf 123709958095008)) (lf 70926889590849)) (node (node (lf 53330676293661) (lf 1080989266169593896) (lf 53330676293661) (lf 53330676293661)) (node (lf 8657575969) (lf 1112518865902731368) (lf 8657575969) (lf 8657575969)) (node (lf 1117024664621449384) (lf 140747421515796) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 1080987067414741036) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 7231763262812585050120) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399468076) (lf 8117450182627737239578) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (node (lf 7315234829) (lf 806241099449761800) (lf 7315234829) (lf 7315234829)) (node (lf 117112149942421) (lf 140746616209416) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 8560172052492199690288) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345582600) (lf 1008908580776837178) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483379) (lf 81369229582356) (lf 483379) (lf 483379)) (node (lf 9298167940976408625308) (lf 8781532961585907662860) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 140752253354076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572181645) (lf 9371783744745506291740) (lf 121506572181645) (lf 121506572181645)) (node (lf 3959857197) (lf 1062957276212330564) (lf 3959857197) (lf 3959857197)) (node (lf 130307766132933) (lf 122055320911886) (lf 130307766132933) (lf 130307766132933)) (lf 9482770506747171569856))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 12081004712) (lf 1135039059573309492) (lf 12081004712) (lf 12081004712)) (node (lf 745551) (lf 8191020976244990836744) (lf 745551) (lf 745551)) (node (lf 13503584176538450182222) (lf 130852219371546) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10134659219) (lf 711652313672171544) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 1044933528968298504) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038103) (lf 6493893502061884063756) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 8781641067768174051376) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437539397651) (lf 1135030261064368224) (lf 32437539397651) (lf 32437539397651)) (node (lf 417831) (lf 135800021450778) (lf 417831) (lf 417831)) (node (lf 140202699612375) (lf 8707854071681992327180) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609204256988) (lf 8781713149551467921500) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86440483642843358226989070) (lf 9298185919634883772444) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11658630516849915559964) (lf 16577691740) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16040911075) (lf 720657309608706068) (lf 16040911075) (lf 16040911075)) (lf 3293453))) (node (node (node (lf 92369178460297) (lf 3375457) (lf 92369178460297) (lf 92369178460297)) (node (lf 57727649128457) (lf 9372062987713613070400) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738445) (lf 720650712538939400) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 8117450185926272122912) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516339626131) (lf 1008892088102420508) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384938639) (lf 882782497342382092) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569883) (lf 5903651734897633214476) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 130855037943876) (lf 2023655) (lf 2023655))) (node (node (lf 981886983818403986) (lf 1080958478769815576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 87966299349024) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 7231817309306648477710) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106302)) (node (node (lf 122606218043535) (lf 8412526032412612132894) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1112511168515915868) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 9932767252) (lf 128108608659625) (lf 128108608659625)) (lf 3522841))) (node (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 128105521225897) (lf 1144052859924365436) (lf 128105521225897) (lf 128105521225897)) (node (lf 6510223439) (lf 8117450172732132589576) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837104) (lf 140748226822176) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268893319) (lf 837761899331797032) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783057) (lf 1112485874513608718) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103322218715) (lf 8781370831999322030092) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 999920069864292432) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214830093) (lf 8412471988117571960860) (lf 2214830093) (lf 2214830093)) (node (lf 16711688377) (lf 16577331248) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 8707655914397899292686) (lf 6913040483) (lf 6913040483)) (lf 14167680482238421270592)) (node (node (lf 10625756967207516225564) (lf 6862999537914772619308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744801) (lf 5460866824533992112136) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960235) (lf 9445723839029763080212) (lf 16040960235) (lf 16040960235)) (lf 3457327)))) (node (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 1080989266438029356) (lf 123708011454617) (lf 123708011454617)) (node (lf 125358554316997) (lf 8190993954647226564616) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104396091565) (lf 8781532969282489057306) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 3211649) (lf 88520417976457) (lf 88520417976457)) (node (lf 1417357) (lf 98415418146824) (lf 1417357) (lf 1417357)) (node (lf 134704470204565) (lf 8781641045777941495816) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859763) (lf 999895880608383024) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 1144016569598197818) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532083) (lf 16577101844) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 1044912086343876620) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 140752387571806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 1080980469271134236) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389091373) (lf 1466448) (lf 8389091373) (lf 8389091373)) (node (lf 15638241477) (lf 140747018862606) (lf 15638241477) (lf 15638241477)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 15302295724) (lf 9298023806540972556346) (lf 15302295724) (lf 15302295724)) (node (lf 12175328519692063621130) (lf 5903651732698609958920) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538181550126) (lf 8707854079378573721626) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 1008889889079164952) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1071931485487259656) (lf 11879702695) (lf 11879702695)) (node (lf 6241869851) (lf 8117206980551277395980) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 8707908134668730171440) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 131956831551590) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 990876586591281178) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194702) (lf 8781650055176219508748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634616894) (lf 9445795937305731367006) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357615255) (lf 1117024659453181980) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126092673052) (lf 15570108467) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1908841) (lf 8781370836397368541204) (lf 1908841) (lf 1908841)) (lf 3244303))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 1117024664016584800) (lf 11879653543) (lf 11879653543)) (node (lf 6376005711) (lf 8560009900915381501960) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 8781532972581023940640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 1134992877669023772) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189365801) (lf 135799081926668) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057755) (lf 84671790792716) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 8781641078763290329156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236557) (lf 1144046256949018648) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 16577200160) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 6493974567954688507918) (lf 70925010214945) (lf 70925010214945)) (lf 2105473)) (node (node (lf 8191210140627843104918) (lf 9371954882630858309662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1112518865097424988) (lf 17114325167) (lf 17114325167)) (node (lf 132506789388457) (lf 1062930883168305172) (lf 132506789388457) (lf 132506789388457)) (lf 3326235))) (node (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 630578718045208584) (lf 12550791341) (lf 12550791341)) (node (lf 14430150867) (lf 9445615746041636225032) (lf 14430150867) (lf 14430150867)) (node (lf 1007667) (lf 8781641058972081029152) (lf 1007667) (lf 1007667))) (node (node (lf 10671546503) (lf 810742500590780460) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766673) (lf 9529876494) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709890928845) (lf 96766418878476) (lf 123709890928845) (lf 123709890928845)) (node (lf 8523833403) (lf 1153042459476590672) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237020685) (lf 9297915703657241051164) (lf 51129237020685) (lf 51129237020685)) (node (lf 9150449853405299277976) (lf 1044931877552939056) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 128658297356515) (lf 8117450176030667472910) (lf 128658297356515) (lf 128658297356515)) (lf 141304359002305)) (node (node (lf 106113677910173) (lf 9297969755648862617644) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197630113) (lf 630578719991365640) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040943843) (lf 87971265249306) (lf 16040943843) (lf 16040943843)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 155653) (lf 155653)) (node (lf 106113677910161) (lf 1080969475228434476) (lf 106113677910161) (lf 106113677910161)) (node (lf 9445602264933327044768) (lf 8707493781512778776584) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 96767358402586) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3449251) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124076) (lf 693629112828510216) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698569875) (lf 1071931485487497224) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 9445732852826087604256) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 1144008873016803372) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 1112518859862933518) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103053717661) (lf 8781442889593360089100) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816747) (lf 1062977062656868432) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682651) (lf 1080959578549895196) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001528610971) (lf 13153894451) (lf 138001528610971) (lf 138001528610971)) (node (lf 130307766132963) (lf 9445615749340171108366) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686273))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624773776) (lf 8264979113515059462196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15436791942) (lf 5682263782215928414216) (lf 15436791942) (lf 15436791942)) (node (lf 9298240007368016167084) (lf 1062934181703188506) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 792713258540826760) (lf 16107307075) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 130304007577741) (lf 9127780360) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 9445732839631948070920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 127555160834096) (lf 8121131093) (lf 8121131093))) (node (node (lf 720660063086346376) (lf 1144019868133081152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622741) (lf 1153002877057654804) (lf 12416622741) (lf 12416622741)) (node (lf 105785658228184424664186958) (lf 122055186694156) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 140753327095916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165851) (lf 8412724189696705167388) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362444829) (lf 135804584968272) (lf 4362444829) (lf 4362444829)) (node (lf 9003074085041039229124) (lf 9445732842930482954254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424519))) (node (node (node (lf 84122371432583) (lf 3277149) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766215) (lf 9150593972437638709312) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 8117261021547782684680) (lf 1925327) (lf 1925327)) (node (lf 140203907735759) (lf 96767761055776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83417800140907063963435012) (lf 774704907478728732) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 806222408020246540) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967087323) (lf 7231790286609372577804) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 1062957271447371844) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 1144050654458658936) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466535) (lf 1112518860668239898) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 6493920524759159963662) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358887615)) (node (node (lf 122606352326807) (lf 9372080982320913285148) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 16577822828) (lf 8523341883) (lf 8523341883)) (node (lf 7047274537) (lf 882786896194338836) (lf 7047274537) (lf 7047274537)) (lf 3195157))) (node (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589993) (lf 9372081019704308629600) (lf 12416589993) (lf 12416589993)) (node (lf 7449731087) (lf 96766150443016) (lf 7449731087) (lf 7449731087)) (node (lf 132507192074417) (lf 1071944679627030560) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250813074) (lf 954849992085504030) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1369121227842879528) (lf 1112510063635562508) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725718556701) (lf 6493974566855176880140) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 8781713136357328388164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069845) (lf 8412426952121298173980) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639513) (lf 882803945067020336) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 8707583856803861233678) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 8264925063722461151272) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543137) (lf 1153043558988234803) (lf 4362543137) (lf 4362543137)) (node (lf 1080992019110461608) (lf 127553281785876) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3309885) (lf 548871) (lf 548871)) (node (lf 106113677893785) (lf 9298113870836938735660) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 5682236760618164142088) (lf 1613893) (lf 1613893)) (node (lf 1639370194860933164) (lf 8781442897289941483546) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288702989) (lf 720650710592782344) (lf 3288702989) (lf 3288702989)) (node (lf 12544308438262509879316) (lf 127552476479496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 107763951239216) (lf 2023651) (lf 2023651))) (node (node (lf 10330428900450345598996) (lf 1135006071808557108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827363070096) (lf 1112485874916261908) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9298167940976811344028) (lf 8191237151226128269324) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 127558113624156) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 8412553052910864777244) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362559533) (lf 990899682174271556) (lf 4362559533) (lf 4362559533)) (node (lf 15906676963) (lf 1044913185855504398) (lf 15906676963) (lf 15906676963)) (lf 141303419248833))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 15369347241) (lf 1080969475765305396) (lf 15369347241) (lf 15369347241)) (node (lf 7046995977) (lf 666607517010395144) (lf 7046995977) (lf 7046995977)) (node (lf 9298240007367613317292) (lf 122056126218266) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 131956428505099) (lf 1204243) (lf 1204243)) (node (lf 61026184060967) (lf 1112510063367127048) (lf 61026184060967) (lf 61026184060967)) (node (lf 1540295950055694358) (lf 9445795890026731372552) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 7852564533) (lf 8191345257408394657840) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635262088) (lf 131955757809750) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 466995) (lf 882803943590625306) (lf 466995) (lf 466995)) (node (lf 140202833862871) (lf 140746884644876) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975708) (lf 8781650099156684619868) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52228882915351) (lf 9371954881531346681884) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389042221) (lf 14764703795) (lf 8389042221) (lf 8389042221)) (node (lf 15638257891) (lf 8117261028144852451348) (lf 15638257891) (lf 15638257891)) (lf 3195149))) (node (node (node (lf 83572548509830) (lf 3211615) (lf 83572548509830) (lf 83572548509830)) (node (lf 15503515783) (lf 1135039060378615872) (lf 15503515783) (lf 15503515783)) (node (lf 15906480325) (lf 8781343808202534502408) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 8781442900588476366880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 864776900026302492) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226767) (lf 1112473779751305228) (lf 12819226767) (lf 12819226767)) (node (lf 14967070931) (lf 8191020978444014092300) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 122058944790596) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 8264843990133075312664) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 882803943993278496) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 8117234003248553295886) (lf 53332690051105) (lf 53332690051105)) (lf 140204578693311)) (node (node (lf 87421577519247) (lf 1080958479172468766) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 17181335680) (lf 12953575599) (lf 12953575599)) (node (lf 8121032745) (lf 8560172037099036901396) (lf 8121032745) (lf 8121032745)) (lf 3375385))) (node (node (node (lf 112161729937549) (lf 3162479) (lf 112161729937549) (lf 112161729937549)) (node (lf 15637881001) (lf 1117024664419237990) (lf 15637881001) (lf 15637881001)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (node (lf 141303419347121) (lf 127554087092256) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838675991) (lf 1116979578671136798) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1112516660705427468) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492372788973043740) (lf 8117288045344570212364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1121531563521933496) (lf 15838576720) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 9371657643955939688476) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 11811577904) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 8117360104038119899150) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889394241)) (node (node (lf 53330676293657) (lf 1080990365681238056) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 1153057309863182440) (lf 70922862469153) (lf 70922862469153)) (node (lf 1925227) (lf 8560280123490093989908) (lf 1925227) (lf 1925227)) (lf 3457321)))) (node (node (node (node (lf 1196166) (lf 3260741) (lf 1196166) (lf 1196166)) (node (lf 123708011454621) (lf 9150593961442522431532) (lf 123708011454621) (lf 123708011454621)) (node (lf 14228750533) (lf 639585919246123016) (lf 14228750533) (lf 14228750533)) (node (lf 139104396091621) (lf 8191237158922709663770) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417992841) (lf 3408255) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450157) (lf 1112485874110955528) (lf 1450157) (lf 1450157)) (node (lf 134705007206597) (lf 8191345235418162102280) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 8781532981377116962864) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929301) (lf 131953878761530) (lf 88520954929301) (lf 88520954929301)) (node (lf 417827) (lf 81371847065620) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 9395896332) (lf 1826911) (lf 1826911)) (node (lf 8658067565) (lf 127558247841886) (lf 8658067565) (lf 8658067565))) (node (node (lf 720662262378037388) (lf 1080969474154692636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959857181) (lf 1071964475467087940) (lf 3959857181) (lf 3959857181)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733)) (lf 9482770506746634698944))) (node (node (node (lf 10134610055) (lf 3277139) (lf 10134610055) (lf 10134610055)) (node (lf 125356406571176) (lf 1144046258828066868) (lf 125356406571176) (lf 125356406571176)) (node (lf 876623) (lf 8559955857719852957704) (lf 876623) (lf 876623)) (node (lf 13503584176538450182190) (lf 140747824168986) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10403094675) (lf 774702708455473176) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 1112516660436992008) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 7231763265011608305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 8560289146082511536176) (lf 16712114389) (lf 16712114389))) (node (node (lf 85231410240267290920763402) (lf 1144037460319125600) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417815) (lf 10335182874) (lf 417815) (lf 417815)) (node (lf 122610245099679) (lf 8781641047976964751372) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 9445804943405474496604) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 9371972895929856196636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900736126495391788) (lf 14898937907) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15504007335) (lf 87970862596116) (lf 15504007335) (lf 15504007335)) (lf 3326221))) (node (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 10920940896786848227366) (lf 9372081002112122585152) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15906480269) (lf 87970057289736) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017710) (lf 8191237162221244547104) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670547) (lf 1026906486611935260) (lf 117108525670547) (lf 117108525670547)) (node (lf 131404458745999) (lf 882803942651101196) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846119067) (lf 6493947545257412608012) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 140750642741316) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952621714) (lf 1080969473886257176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 135800424103968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 693632413309550606) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099733975230)) (node (node (lf 122608365592719) (lf 8265006123018195828766) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1044956066809086003) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803303) (lf 990873288056635412) (lf 136905372803303) (lf 136905372803303)) (lf 3162395))) (node (node (node (lf 9961448981879698046982) (lf 3342703) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128104984289417) (lf 9372081032898448162936) (lf 128104984289417) (lf 128104984289417)) (node (lf 184724396580942) (lf 8191237149027105013768) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731804336) (lf 8191345248612301635616) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14429659287) (lf 131952670801960) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 882803942785318926) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103053766869) (lf 9445453618654073847820) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 1044956066809086032) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 8486258964412544385052) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416524441) (lf 990888681219186736) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 8781442890692871716878) (lf 15504023779) (lf 15504023779)) (lf 14167680481138641207360)) (node (node (lf 10625756967207516225560) (lf 7084360466799689891884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115288670369) (lf 5682227753418909384712) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 9445804903823055896596) (lf 15906726115) (lf 15906726115)) (lf 3178801)))) (node (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 1135039059036438572) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503908999) (lf 8559928836122088685576) (lf 15503908999) (lf 15503908999)) (node (lf 132507057627309) (lf 10335420442) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 3309953) (lf 97316510998665) (lf 97316510998665)) (node (lf 1941677) (lf 74774777298952) (lf 1941677) (lf 1941677)) (node (lf 1098999269653364932) (lf 9445723832432693313544) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 1044931877553176624) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 1008911879311720512) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 990873288056397844) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 1062926485121794060) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 129757942218856) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990878240020267148) (lf 9150539909450900865052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091357) (lf 974928) (lf 8389091357) (lf 8389091357)) (node (lf 134706081079493) (lf 8560280120191559106574) (lf 134706081079493) (lf 134706081079493)) (lf 3227907))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1080987068354265146) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 6493947543058389352456) (lf 1695949) (lf 1695949)) (node (lf 110621361574202983892762670) (lf 8560289133987883630618) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7748434236364146507923) (lf 131951597060120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1071955126732570632) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 8781289767206029213708) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 13153992772) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 136355549151352) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 990890334647713818) (lf 1515687) (lf 1515687)) (node (lf 8265145767599913156766) (lf 9445732841830971326476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457101795695841518534718) (lf 9445804944504986124382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615247) (lf 1135039057962696732) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 15570722920) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 7231916391796985692180) (lf 66527500755045) (lf 66527500755045)) (lf 3260687))) (node (node (node (lf 1206980094170578948) (lf 3424615) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766217) (lf 1135039062526099552) (lf 11342766217) (lf 11342766217)) (node (lf 7449747535) (lf 8707583853505326350344) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 10738073632) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 1144000076923781148) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 9395658764) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718605853) (lf 8117261023746805940236) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 8781650085962545086532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2214830107) (lf 6641539521041959993372) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 990879885126164512) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450695200) (lf 7231844330904412749838) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023841401)) (node (node (lf 8191210140627843104910) (lf 9298185920734395400222) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 1153042459476590643) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899561) (lf 1071938082557263892) (lf 136904835899561) (lf 136904835899561)) (lf 3408159))) (node (node (node (lf 87420906365063) (lf 3506547) (lf 87420906365063) (lf 87420906365063)) (node (lf 15772016813) (lf 806221308240166920) (lf 15772016813) (lf 15772016813)) (node (lf 14698586323) (lf 9127460872) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 9445723845626832846880) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 837764098355052588) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607917) (lf 12013649934) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103322218709) (lf 8117360102938608271372) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 1044957166320730192) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361941) (lf 7084324429206577840156) (lf 6241361941) (lf 6241361941)) (node (lf 1531963) (lf 1044933531652653104) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8191237152325639897102) (lf 1876069) (lf 1876069)) (lf 141304358969537)) (node (node (lf 123705863954589) (lf 7084387488397454164012) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 76974940848136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846282987) (lf 8117288053041151606810) (lf 16846282987) (lf 16846282987)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 123705863954577) (lf 9298023798844391161900) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 8781280757807751200776) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 68726792478821) (lf 8117360110635189665818) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927828394321764486) (lf 3506553) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15704998060) (lf 806229004821676040) (lf 15704998060) (lf 15704998060)) (node (lf 981902380739747986) (lf 1152996279988125704) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007251) (lf 8781713116566119088160) (lf 2007251) (lf 2007251))) (node (node (lf 18143619751945) (lf 131953073455150) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320616) (lf 1153057303823384590) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053652125) (lf 882782498147827724) (lf 139103053652125) (lf 139103053652125)) (node (lf 17114816731) (lf 1071984262045827152) (lf 17114816731) (lf 17114816731))) (node (node (lf 86322065875085) (lf 8412526031313100505116) (lf 86322065875085) (lf 86322065875085)) (node (lf 16845856923) (lf 13154803780) (lf 16845856923) (lf 16845856923)) (node (lf 128108474425541) (lf 9530114062) (lf 128108474425541) (lf 128108474425541)) (lf 141304224555201))) (node (node (node (lf 1543626759) (lf 3342667) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671624741008) (lf 1080966177230372916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 126458200178822) (lf 5903624711100845686792) (lf 126458200178822) (lf 126458200178822)) (node (lf 8855504637150434525356) (lf 1071941381092147226) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721505079378060) (lf 131952938606636) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 15906218125) (lf 16577003528) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653250196) (lf 8707908112678497615880) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566565) (lf 129754184122416) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278484) (lf 131955623592020) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16443187381) (lf 720660606197432346) (lf 16443187381) (lf 16443187381)) (node (lf 105784551419033653416149022) (lf 127552744914956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 140753461313646) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022421519) (lf 1080987066340999196) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140525) (lf 127555362160720) (lf 8389140525) (lf 8389140525)) (node (lf 1892455) (lf 7231817312605183361044) (lf 1892455) (lf 1892455)) (lf 3490055))) (node (node (node (lf 92919001325703) (lf 3293533) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503532199) (lf 9298167925027583557696) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 8191047997842755108872) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 8117360113933724549152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 783712106733486108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 1112467182681440268) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832853203) (lf 666609716033650700) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 1071964470836330564) (lf 991351) (lf 991351))) (node (node (lf 120407194820755) (lf 1144052853481914492) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466519) (lf 1153006175592538138) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 7231790287708884205582) (lf 1843297) (lf 1843297)) (lf 141304358756543)) (node (node (lf 105014166282383) (lf 6346436652957855711262) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 15972810803) (lf 8523341871) (lf 8523341871)) (node (lf 8121032805) (lf 107762072190996) (lf 8121032805) (lf 8121032805)) (lf 3227925))) (node (node (node (lf 112710479126669) (lf 3260781) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653513) (lf 1080990369707769956) (lf 11879653513) (lf 11879653513)) (node (lf 1827023) (lf 8117360100739585015816) (lf 1827023) (lf 1827023)) (node (lf 141303419363505) (lf 1153009474127659040) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 954862087519248530) (lf 963857191340261406) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1369129474381430828) (lf 999897532962947084) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12839492374438441861204) (lf 7231844329804901122060) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284712) (lf 14764703824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378253) (lf 1080950782456741916) (lf 1946378253) (lf 1946378253)) (node (lf 12953526453) (lf 96762392371248) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474209) (lf 7231916388498450808846) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 53328528793625) (lf 8265006128515753967656) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362477601) (lf 1153043558988439646) (lf 4362477601) (lf 4362477601)) (node (lf 1117020816129425576) (lf 129752305074196) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 8265105209906579554348) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778691653) (lf 5903597689503081414664) (lf 6778691653) (lf 6778691653)) (node (lf 1639378441399517228) (lf 882790194729222170) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 7315267629) (lf 1112477078017802248) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785989) (lf 129751499767816) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 8117450194722365145136) (lf 2023635) (lf 2023635))) (node (node (lf 10330428896601853558792) (lf 1144013271063314484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 882803943187972116) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811278492) (lf 8560172032700990390284) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9372081034554964132026) (lf 129757136912476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682645) (lf 1080966175619760156) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559517) (lf 999906881429028932) (lf 4362559517) (lf 4362559517)) (node (lf 15369789637) (lf 1071934784022380558) (lf 15369789637) (lf 15369789637)) (lf 9482770506747171700960))) (node (node (node (lf 10134560903) (lf 3260753) (lf 10134560903) (lf 10134560903)) (node (lf 15369412777) (lf 9298023803242437673012) (lf 15369412777) (lf 15369412777)) (node (lf 7047094281) (lf 81372987424776) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 127553684439066) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 131956428505155) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994319) (lf 999897532694511624) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967038163) (lf 9445804897225986129928) (lf 14967038163) (lf 14967038163)) (node (lf 7852433461) (lf 8560280138883256778800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 1144031962760986710) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 1112496870435356698) (lf 466967) (lf 466967)) (node (lf 123710025162911) (lf 8191345237617185357836) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606910172) (lf 9445732885811436437596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52228882915343) (lf 1080989265364287516) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389042205) (lf 14765416540) (lf 8389042205) (lf 8389042205)) (node (lf 16040927463) (lf 8191048004439824875540) (lf 16040927463) (lf 16040927463)) (lf 3244301))) (node (node (node (lf 92368641532038) (lf 3318163) (lf 92368641532038) (lf 92368641532038)) (node (lf 1384489) (lf 1144046259633373248) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 6493974564656153624584) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 882793493264105504) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 954848892573876252) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 1112477078286237708) (lf 16040583343) (lf 16040583343)) (node (lf 16846151899) (lf 8781316788803793485836) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 127556503011396) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 1080949682676662296) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 882793495881351200) (lf 1368215) (lf 1368215)) (node (lf 70925010329681) (lf 8781316789903305113614) (lf 70925010329681) (lf 70925010329681)) (lf 140203773386943)) (node (node (lf 122606218076311) (lf 9150359766565317345310) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 17181892736) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404901) (lf 8707745989688981749780) (lf 132506789404901) (lf 132506789404901)) (lf 3473689))) (node (node (node (lf 918828892453732493) (lf 3211631) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15637749897) (lf 1135043461646352504) (lf 15637749897) (lf 15637749897)) (node (lf 14966972559) (lf 882780299124572168) (lf 14966972559) (lf 14966972559)) (node (lf 141303419314353) (lf 129753110380576) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893331) (lf 1134993977180651550) (lf 10268893331) (lf 10268893331)) (node (lf 97318524493969) (lf 1112518859728715788) (lf 97318524493969) (lf 97318524493969)) (node (lf 12839492374438441811996) (lf 8191075021639542636556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315186360) (lf 15972810832) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830101) (lf 7084306414808068325404) (lf 2214830101) (lf 2214830101)) (node (lf 12953526441) (lf 12013928496) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668512) (lf 8191147080333092323342) (lf 140752589668512) (lf 140752589668512)) (lf 70926620958785)) (node (node (lf 10625612834976808796184) (lf 1117024660258488360) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691323553) (lf 1153052358504087662) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449976939) (lf 8707854076080038838292) (lf 7449976939) (lf 7449976939)) (lf 3506473)))) (node (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 9298167914032467279916) (lf 106113677861009) (lf 106113677861009)) (node (lf 15302492357) (lf 78074452492296) (lf 15302492357) (lf 15302492357)) (node (lf 132507057823949) (lf 8560172040397571784730) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316511015049) (lf 3441023) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686285) (lf 882803942382665736) (lf 11879686285) (lf 11879686285)) (node (lf 121510330671253) (lf 8560280116893024223240) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 11811815472) (lf 2056371) (lf 2056371))) (node (node (lf 84122774184073) (lf 1116994971833925690) (lf 84122774184073) (lf 84122774184073)) (node (lf 417811) (lf 9932529684) (lf 417811) (lf 417811)) (node (lf 69825498701915) (lf 990868890010124300) (lf 69825498701915) (lf 69825498701915)) (node (lf 8658067549) (lf 129757271130206) (lf 8658067549) (lf 8658067549))) (node (node (lf 8117288054694580748428) (lf 9298023790048298139676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389091381) (lf 1153057307447263300) (lf 8389091381) (lf 8389091381)) (node (lf 134705812644037) (lf 129751902421006) (lf 134705812644037) (lf 134705812644037)) (lf 9482770504547611443392))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 15302230184) (lf 8265006138411358617658) (lf 15302230184) (lf 15302230184)) (node (lf 647179) (lf 8707529810309797806088) (lf 647179) (lf 647179)) (node (lf 13503516619794991923246) (lf 8191345245313766752282) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 864774701003046936) (lf 14161191059) (lf 14161191059)) (node (lf 61027123585039) (lf 1062947927477813256) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794139) (lf 639588118269378572) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 8707863098672456384560) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590831888008332066826) (lf 131956697333860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 12013748250) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 9445723834631716569100) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023726687) (lf 8707908159957497610334) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86441664369572614550765582) (lf 1080990364875931676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658900736126495326236) (lf 14899634270) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16040911015) (lf 8117288049742616723476) (lf 16040911015) (lf 16040911015)) (lf 3162383))) (node (node (node (lf 122891) (lf 3490145) (lf 122891) (lf 122891)) (node (lf 10920940896786378440712) (lf 1080987070099095636) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062970472097415308) (lf 8117288043145546956808) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855513644349823500462) (lf 8560172043696106668064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 131951865495580) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715618958) (lf 1112496869495832588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956933029675162) (lf 7231817308207136849932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 8191345268403510935620) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 9298113859841822457880) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 10737836064) (lf 3825639465) (lf 3825639465)) (node (lf 53332555735073) (lf 84671925010446) (lf 53332555735073) (lf 53332555735073)) (lf 9445881518900173848766)) (node (node (lf 7010483411371519295630) (lf 1080969474288910366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 1044956071842349148) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 999880487445594132) (lf 132506789404841) (lf 132506789404841)) (lf 3195163))) (node (node (node (lf 9961593097067773902854) (lf 3482023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128105521160329) (lf 16576544819) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167571) (lf 8707745983091911983112) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586608) (lf 8560280130087163756576) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10671546515) (lf 1116985076229275688) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849681) (lf 1112496869630050318) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510733455517) (lf 7231916387398939181068) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833451) (lf 1062970465587003472) (lf 8523833451) (lf 8523833451))) (node (node (lf 6241394717) (lf 1080956280014962716) (lf 6241394717) (lf 6241394717)) (node (lf 16711622825) (lf 999895880608145456) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 882783597659455502) (lf 15772459235) (lf 15772459235)) (lf 141304359002361)) (node (node (lf 10625756967207516209176) (lf 8264952087519248678956) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695665) (lf 5903588682303826657288) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 7231844337501482516506) (lf 16846266603) (lf 16846266603)) (lf 3211569)))) (node (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 1144046258291195948) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15436792014) (lf 8707502788712033533960) (lf 15436792014) (lf 15436792014)) (node (lf 139104127590605) (lf 990876586591518746) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97317584773261) (lf 116557896908867) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906218125) (lf 135798813491208) (lf 15906218125) (lf 15906218125)) (node (lf 990909030104334484) (lf 8560289124092278980616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056518695862450) (lf 1062946276331094064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094446217) (lf 131954281414720) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 990890334245060628) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1071933684510752780) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 130857453863016) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489035404) (lf 8265105201110486532124) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362510381) (lf 2023504) (lf 4362510381) (lf 4362510381)) (node (lf 16443613413) (lf 8707854072781503954958) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 9298167921729048674362) (lf 3154452519) (lf 3154452519)) (node (lf 1794253) (lf 7231817306008113594376) (lf 1794253) (lf 1794253)) (node (lf 140203907735787) (lf 8781650062872800903194) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 1134990678645768216) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 1071931486091722760) (lf 11879702671) (lf 11879702671)) (node (lf 6107586587) (lf 5682263784414951669772) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 990899676335702084) (lf 16443547861) (lf 16443547861))) (node (node (lf 102814874558611) (lf 138554572406908) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515671) (lf 1112510064575086618) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 8781695091172493295628) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967)) (node (node (lf 105014166282395) (lf 1144046257217454108) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 15570231400) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 792714903646765076) (lf 57731273498665) (lf 57731273498665)) (lf 3293455))) (node (node (node (lf 1206988890263601156) (lf 3457383) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15637749927) (lf 1144046261780856928) (lf 15637749927) (lf 15637749927)) (node (lf 5436465167) (lf 8781370829800298774536) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107241) (lf 990879885126402080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136348821) (lf 774706006990356510) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 12013633548) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057749) (lf 8191048000041778364428) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164280) (lf 9445732872617296904260) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129505521691) (lf 6862900449926877265948) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 1112510064977739808) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450596896) (lf 720654011073822734) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023841377)) (node (node (lf 8191210140627843072142) (lf 1144046257351671838) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751483038) (lf 1153057309057876060) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136905372803241) (lf 1153002877057892372) (lf 136905372803241) (lf 136905372803241)) (lf 3440927))) (node (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 15772115117) (lf 806222407751811080) (lf 15772115117) (lf 15772115117)) (node (lf 14295916691) (lf 990866690986868744) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 8560289137286418513952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642887) (lf 864785696119324716) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 16577052686) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709890928797) (lf 8191147079233580695564) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599019) (lf 1062971565098647632) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361933) (lf 7822194192156302082076) (lf 6241361933) (lf 6241361933)) (node (lf 11585104751532957909018) (lf 1071953475719815216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162520133) (lf 8560172033800502018062) (lf 59930162520133) (lf 59930162520133)) (lf 141304358904001)) (node (node (lf 88521357598865) (lf 1080966176693501996) (lf 88521357598865) (lf 88521357598865)) (node (lf 1153027620231119024) (lf 8117197971152999383048) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1958123) (lf 8560009910810986151962) (lf 1958123) (lf 1958123)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p33449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffa86ec47b0d3d436e3728354a0ef41dc30750d980ca23aa43cc8790cfd435e0ae8cd8a1ab0a2c83350d3a1761a7a868c15d02de36a2867c0f11ffd433627490cba0f620aa828c1d120a1218e431888b105542263ca90890cb1432615482e6a18f122428850c5889641d285ec44b21791f1644587c4a1870d2c1fe50bda17a1422860c495091e17ea85fc3dd0ea93e7e0788f9ea17b125424790b0910703243e3c87f0f8d215644188549077221441d50bb8c02112285cc6030c021a7a3eac7d511121f8285bc02d011e022285ac2d120f13fbe2628feea16720cc3f3c80f0fcd42c622485fb8bfa17ec34f50af87ce07ca856d02306aa1b943cc50ab849e08e2854c2e703e6429e15481a1011942960e0904ea14713440a850318aca40c2850c74f0a81427e34286930e61427635887309f5f112c7d7509b8552425a84cc4c520e9425e2ff909585360a0a849c37d05113f8e0c18fe300d542461b883fca11f152c275508d86de0ffa7f1c43f029d10de21b84331fc5422e08d804ca1130aa4843c3e105cd42162238288a10713440aa508185360a02405c87110151ed640787b4a0ff0b44829507d853601c23f2c8710fc941ee4458840a0f317fc32c485d90ba221444b507790ce3dd427550758bfe1122839c29b046541c62628540a0df022c046906d805a02aa834c4c50e8641a2835c4c520d315842a0506785a241962ff8282a0c700b40478086a0c305dc275505f889e41762cd8416a0b702d43995059805a0254043505787d20b9a82ac37d20a717fc1445051816a413e268814ea09b005c02f504ba01a20c2824c4352051411e36a86d10a89411621f843d20871b54368853aa08311041648282a07f0d1434d85b8a07b09ac028503b813240e61638088a02f072480b5037863e08e281ac15b200202bc7ef47d990e21f62819c5571ca140c63a18540a05f00cc211502d888210f433185af0ca540ae1608282a053407c02f50278e320a4c0bf860f1ea20182812c60f10d2211a811c3f307f20d52810c31d0029407e7a8860e87070e0c387501d9e16155c735501b824201327c1c01704a63e0a80cc5af0845405e168808ca02b040c0f680512027093c17450118f32191c3c9500f85a20222806c84f0ff1402e0e4853ca013115403850079e9e108c2128467002a120c25a500584ee047c02850038896125c20a4f7388a23dca800c055003a05b402e4fff809e01341ba81269ffb070c0e383549ff700740318f510c1921a642788689ff3113c038454386ea04aa29fc543088614fa7fbc445088e14f27fac0f909691ff636883d70ff91d56368875486ef0ddc13c4ff3863203641b5832a9fe333940b48e469fdf158c2874827904e10ea448c7b5101e20ca3d4c87f0f5121de43b88909fdb222c4314e0782ea381a7f5c33f0676075a7f4c89311213f9e25e81af026d10161a584049fcb08442014fe3815e04da7f0cfdb00bd3f7e09b8fdd9eaa1eaa7edc7b5101e20627ecc84b111220a2403c893100d30ee0b48c3a9faf0da413c45858b0a1a7a3e7c6cf06ee1f3a7eac3db0cad3d8619b8f610fd13f4e0be8cdc9fa31b4437e87509f9f05946fb4fcd86320d9c35e832a90ef224c44047ed90ee1fb2441c88511053f2e35c872c8f3f1e7c4434fc98dfa1caa0eec31906ce0caa0ecc1d9069607727e3c1f11f8b1eb47e1c88b0fc53f0635e872c9f7f15d42d2485f90ee217a7dec6cf0d6e0db437448398f9a0432400c8390f991ff6384875484a30d5c18882510ffa0c8a3d1c7a310020cda3f5c8850fd51f3e35886e886c31a5c1aa425986c2096408887ed10ee1f3a3e8c6fd0d3d1e7e3cf87d09f770c6c36887090d3d20e644988389f7317e41414229831e08a23e4c8710f911cce265814e8e5f1ccc341872e9f6f1b5407a847b09693ed636786b31f153ece3678fb29f131aec39844078d9e3e22096c6830d2a1282092c12d067e0492201c4070676100a7d9c3770d6a1bb27d8ca4b14de1d845384faf831e125c2854fad83823eae05a814e9f5306440354fa78d7e16923c0c78107a21d527d2c37504f13e8e0c6806a9f4304ac0e583549f3f0dc4100812a87ef0fdc1f883549f3b0a9c22a806c902721fc4094f9b86de09e47ccc34907fd12b636684ac9f2f114c0c9806a8ddf0dcc3774f8d8d9e3e327cac44f00d93e361bb86ee8c7f3e341a58756894f1b5431f8449090214cc38384b506961d5224fc49f0d0e129a7c9c6830d2a127244cc2a100d91fce44c88770fe53e4607a812a9f1f0c7407b8f4e9f1b1b4425a86950ea13e2e1bb86ec9f130de43764f87849615d42dc4f858d661b9a7c1c05f1f030b947bfc7ad11161fda7bec0870112013c02680fd07b20dd47a74f7b8582195a7bcc5810c193dde3d88f7590e221127b9c5f908913dc614f86269edf046c0704f6d899a1a7a7b5c2b300f13da626884489ecf1c64308405f80aa017a03cc05700f13d9615f80889ec709d402747fd866e1ff47b0c89310013d7e133804e9ebb041c0f84f5b84de013a7acc7ab0f6f22243db4f5782320d527aac8890fa93d4e3eb888b0f713d46434884f0f65215e42c8856819b033400a4f4f8da6091c1aa4f4d87ae1c241c44f4b88e202327a4c44f082d3d1e1b8821702553d1653685bf13dd3d0e12385b89e8303d425a4f3f8076109a36cc6c70db1) (ReplayFast.packedGroup 6 0x479622685a1082d478e1b4832aa3c3106c8efc3690d860caa8eec5a10835476e3cc87970dfa1d628ecc08903f202322c8c3d70e121d622c2c5910b09217e2ba85b8866f217c19b51d7810e00d41aa51d588f612d28c2c465230910ee3ec843aa3a717cc32f8626a3a311bc2a051c1857e3ed28dfc44d0b42106c2fc91c1047608dc1b491bea39f12ec09c4f5782423d5a8e6c4b30201206640c91cb8f6a01728e4c25d05ad471e33585950c4d47161548fb4a3870f4c87851c1889a167431586bb083546fe06f832aa37b1aec39651bb898a119c7b951b9889a19ac2c98626a05b1d0c816518380660132438c66310e21d0c8c151b78e8614ea8dac0af02ca04da8d9c70d071146c61aa91af81ee03ec00a51ad8f6e01da8d5c7d90f7a01da8d4c0af026d469e35f84a4a34b1c4c30946078c0e13b28d1c013009940ae14b902aa343197433187fca33f16bc20f4f6988da3da28ced0f11f85466e389860ea3333edc2105197a1ca0a0c154837d00f23d4c09c51958206031a8c9c83f09d1464604f9186a31f449c025518d853601a28c5c29700d14626227806aa30f0a5c7ca480f8e76203c44b5185804a3daa8c1c4470ca546060b48060a2ff06047d5517d88d600e4154808ca2f70aa48a7517989261a7a8bbc17b003a018a8bac5b30af545ce3079171887213aa7fdc1811ff545be2c785a30d3d45b62688870a2d7122c20851698e861e528b3c11904c145964398636a2c700cc027515d9eaa12ec8ae8136a2c31e8444b515f9eaa12ec09c915d801e1e9a8adc4bb015e04e28acc267009544be1f7912ea2af005c02e51558896125c20d51538bfe454623491098b5e195a883c4bd10f542d60128076823b0a448264115822a04741aa50a188d21082834c589207f16ac2bd5035804a01e2818c46b0072403a80cc46b007202327fdc0b501c53f9e26384c90b1e1a7a7efc05f1f43000403c4f7d8a3a268244ec1af0dbe224e0058076911f17bc159863884e300e440f426184c209c41aa488d88d600e4043488b804a1eac3db8078911300cc00a488581e23e82322c02d1ef9129e32284a690ff016481a487d80aa3fea43dc01d1fbd21e614a915090e311b4818486d88da428236fc0591fcd18fe368863e8b531b2c2d44411881210421bfc31306fd1b7636386dc8db71b1c36d46cd8d8e1b7a255c6cd09551cee364873a8e7b1b2439e47398d921ce209ac059026904e602c8138826f016409b407b80ae01ea191c311064501d602b807480ef015c03b405d80aa0172030c05500c1018e02a806290b30604883484f88e242d2425c46f2211207e2349018902311b483447d390221f4a407c885103d1e8644287a08f4b22143d247db901e1f6a3e5c80f0f951f0640787c0900b222c40244c390b2130a3cec8590f39207642c881c907b223c43c4835911e2232404c88f101100ae449802a904b213c44e480d909e203223cc87108f1004643f80108f4f22243d3479b91121e6a411c88910d92086444884a8cff21f433f481f90f619fa261c83d098511e641a84788877208c21d4805904210ea401c82508751e9e40f843a866f201419b47a190060cda015c7a100551e963d2802a8f3b1e9c01540118f3a00423cdc79b00213fd62418ff48f031b443c04f858d9e3e12377c6cf0ddd3e2e3678f8a9f0f1b4c7c347518da21d423acc6d10eb11d4e36887528ddb1b3c37646e98d9e1ba2373c6cf0dcd1d5e3688756817b0c7405e46eb8d9e1baa195c31906553d0e3698f428b731b4c2dc4f418daa3d0225ac6d509690b4e23882d28d231a4481f4fb5853a3ee22eec5dd1f69454604c82bf037a022c22282829ecb026401c846b1ec93f7e02a8161015e3f7c031514f852a0a0a8a6c355023a452e19280e0a2930a5411b514784661b040ee514584d208da8a1c44b092a168c20d514188d2112288bc4c9222d44fe2be8236a27b0e1c34f513b887a110c2854873909e21ca89cc5870b2e1a7a89bc44b082d44d639b8638a01711bc2628563201540e62389038a26717bc898c2a90c6d44be1fa9126a25b1c0c1435127805e449a895c5a70bc944a61338236a247026c891512780620d52892c09f22453ea6225809f1f51448e2298fa8a243112c7d4511f830a1cca88ec6b90e5540ae2ff902aa2371c64275511984da0d52169c03705a6022223ec47d09ad445e263869ea1af066c462427784ee0d526fccdf902e6435a6fccce902ce37e284ec795213a1e5a3ebc88b0fad445614d9066a227444c0b581771bf1444e72f815d1c3d3f0e300828890833f0c42051118dc21e62884c4d103a244223d6c88b0f59443e32c82891e9b0c6c7a64845908a21c440a510d8c8e414a885c2a920a544260a78013010d38de71b8d2f02d6337a71bc16702fe38da883c1bd20b544163838754a2071c643075101802e094c02f90ff9efe0ba287ecf7f05cd43ee1668354a1df00b40254cdd879e43bc0ef47f9909e0aa43fc82e687130c6c1ea838899a7334c0b9815d02ee33726fec2d11e95334e6fe817f02d6334a6fecced02ce37f287cc7171e1d41de21a84330e3241da87bc1d721eb0f641ea9052a1e7156427550f186360e22877c33f07f943b61f382e6a1d7180c34f50e985363e52873c3e9076d439614d8286a1c71b943cb50e18bfe0a123fdc80f0ff5437e112822106e2)) (q (ReplayFast.packedGroup 6 0x2a2c147923d05ce2b343fb87ad25992a2e545842f16654d9e110843f20fa0c7444480a48efb088c2d584f50efa4d9a9b4d00d05cd4d7e67f935f19854d9e221841ea6c73a4436f8d668efb1df43c786d1098e13147fa84b501fe00523bec44708861df43c486528b571b4c11183f90996132498884f50b56445c9b39363166d4d9e18c831d01c14d8e26286d3222e2bf458c816326c54d9605786dea6c70c644ae81af176d257e0d7816312b916ae829935d0b561bb24aec96b12ba0e5c4af5361815e4d7e0b186dfa45e3d4c36f535d8c9e190c3c744f58446132c2628447088613d4391877b0f0a194c36985b3222e0c640748bb7166e2bf458c81af02c6259a9adcd971e2e379c91a8e3080eb2f0c5b78bb7166e2bf414981af00e94d669ac89ef0b9629a29acc5cd0b8e27aa9abd07d01494d568938050a6a70a2c14353058992132c168930504464c4483f53518bde11743d351ad804a46b43d5534f8c1a4d362be8418a6971d6c2b8452b834212a429553498522183a9a3c893026d4d1604d804ca68705ec99193419eee13a2289c4b908b62012286c50d087e144a03ac2e70fee1fd43d687b700be000403a528d85664a3299fc15b05220182992c7ad0f6e4c9402e40fb81f603c4026533d8e064c3299dc01f25d54ce67ba84eea66f1cdc29453358f6a21d280fd01f00c54cce26881c10a794cc638c84eca36b12ec8da532f853e4cb62fc8286908b2114276532b8fb62122994c45500d54c9e4488474a64b000403b5323803a05ec02e532182d24c7e00f805ca517102400f848b02f601743d587af0f621e9c4098f750c0e10423e1c10702b202bc06387c30f6e3d54945529b88aa4a6a316c7570ea20cec34186ea8c4b1894220862c90b7092c2dc455f8222157c3e9c7d310b51c0637f870108911ce61e38738a63b0b540e3808aa6374c6c04b809918a94c6e722809518c94c66019881ea62f112c224531588a606442854fb38bba3ecc20c46b18f2e1e543588f8aa62717fc8a75311879643c23cfc03908d60222086c6a5021a1e7c36e530f8e0643c41e98fb4a61b04f41c4530b8be618a2984c6fd0ea9423e25c908ea60f13142368448a28b166c8a25305a366414a981c295088e132c2648283050e0af487853018e6e297a97fc7110a114bf62f687110c511ffe3d388610c1d1fb63f687fea53b4a747d552fb888e189a97cc18525ef132c28552f5888e142a8dbc561236d4bce0c98070a2f3126c8bc52f189a24bbe0c38faaa5db005c975c17500b94ba62658152a36f11b48db4fad83023eb2973c0110f5d4b9623781c9010d4b8e39285670a1e111c31152e18a124b7e2fb85f5092a123c34f52dd8f8220ca96dc1a300ed4b662d09136a5af224402e52d5802e4b4e30692d19ea2017a967c4bb100947460e491d0a59b007402f52cb8f6e1fd2964c575002a109421184671fe940f608f903ca58f158428752c588c606ac03d52c38b620d52960c46708454afe0098050a57b13440ef52bb8afa40da95cc09d23154ade11880e8a56b1f04413516584d6097400a80b306a9200e8b28802a5671c0c87852b188820a0a947c4cf251d4abe83183d9216d4ab629384a908414aae23490b0a5530acc03d464588d600cc211864508413dae2328f6aa54f114c952c18b00d54a8e287850b0d761bfc34f52a1815e499294fc70907ae1d4a94ec3d502a54a6e04e9299854a01b294bc47b09414a5601e85b9083d4a4e0d5854d24b54a4622792848b17162c2ce869ea51f180c224528d8346119403d863710e61efa945c025086d433e867804ca513068c85a5287831649fa942c09311314a0e227907ca503166c11c527f852e01c293ec44f24f7027444c527988a2189a93bc5ef0c1909de081805084c7098c13b5275898a3dca939c4610f4d49c61b5832a8f971f2c424526f815a08e418f80c4a1f70b2487d526d83a607541aa49e185be2782935c189016a054a934c0b724cf12bc2435265834a12f409b4037806a00dc1aa5263a2de106a930c46b1ee51f563ea81f0a35712ec0d191ab026d497e08f9126a4bb17ec7b4525ba49e07c492cc7e50f79495e026805104ce029a92ac11706a9494e01e8354a49f118c9274437834610dc03b5251815e031a927c1ab00ed493603b8f5900b9492e2f98f68a4930dac09552478bfe3da2922c283050e090c921c3d305ad49062a584e6a47f164c7a4523d813601aa91dc455053e01c291ccfdb22d548de3e487b0a40b1adc9025235835e21ea919c44d0b26105a918c2bb050548be23181af00f548b605a8014a457038436180e2a45311fc2505227839211bc82c5225812a11c41698ffd20b1403e238900ea447159c287503b88e240ea907c451241d488605781610dbd487e11982370b3e0caa90ec66d24371c9431452198b420a8c8945217816e1a7a90ac7b5104d484e2e38978a4231134224520f8c4e18ac3928674a41b13541c38152a417118c81a52098532189a884c5f308d2197c88451ed88c647b2903c5ad0af548161b686eaa40702dc24352018be645028ffc29d046d47f626484cb21e147ee15491f98bf20a6414151f7837a02328fac4d30d3d47ce1688fb48e4f1c9c88b8448a3e306f48bf51ef82c246a28f6c1af00ed46e62fc8299237147ae2389062a37f0a748df51e98f5a018a8f3c7210d3d) (ReplayFast.packedGroup 6 0x1e143be86530b66445a545c4c709962b2405282d116f2445c2d98a8a9593046c08c8045155f02f400a495d8996111c22182c10cce443a27ac10d09f225720f0c0f103c1043608684cb09922ce4829935d00ea13d422184c51f6e107a545c4cb088e110c8298f4d0cb9178607980ef002913d608680750992132c2868b39041a13d21fcd12700290d6618e8889063a0c641ac83f906720d1c094807487f3063c24b80e686b30d645cd842b170d0d66344844706360a1c34d835907f2414c16882a900ea132c2628a8b26321782543c01f00bd17865578a7f150e4d84541435986720d1c18c831d00ea0de41ac81290bc22a2e08d8aa28bc30c6c82982c1068a043403a803f1f4a198c2d785e08dc3117c03c4379863208e2086c075098e13142218379021a1bb47a0919e89470b2c167835487f30a742d243778b0e40fa086c4cb098a110c39186b50dc21adc359850d02ae063c0c88de3228612dc0864359802a011c11c410d84760a2c58d8a8b021a371c7088d79246a3b32086c0610f5610a47178f15113a365203ac44309961324251818f0322378c26383f905b20ddc2518157021a0fe41ac829100c21ecc806807509f20aa4564908720212b2614880610f66403435b86b321560b921acc10d0996110c22384c90946063c6f183591592131416790f1096e0a1c145935a95930fe416c844309961324251818f0322378c2638377a0a643c4564834b014a02f4444410d80ea111c26584c90946064427c84f7021a450c58d410d83c61d6c33186e10f322ce41bb821120a64d7408686c10bc608ac1434b1b9a123454487c4291a4d1b16414847487f301d422184cb0946063c0c88de3098a12dc48783f90d6e4c0c3624a8b9b0e01843d58e1d1dd222767aa87b708c62272362cd6b19f61b14145823a8d8b3a8c6e092351c090fe648780750d121a04221844709961324251818f0322378c27c84f702ae13143628b1b1672414c15482cf20222a2c10883f922860a1c5a2828b04564c7c8c787ab0f6e2cac5db842b18212ede22f903518d2257c61e4b2b9ad23a6c4af8e02921f0d6403a844309961324251818f0322378c27c8157098a1acc58d8b3920a60aa4545890f1ad23a6c7018e9f0526257a487c4c50996110c26484a3031e06446f184f900ea1acc58d83591672414c1548a8b202208449ae83770d8215f427b8157096e078c3ad8b2b121e191c086490f803a01743d6882b0f563d543db87b310d22ccc6a88d6f1ae60a4c05791ef0272116c309839708ea147c4874b3388be2ccc03c4b399e9a4c443c94b2ba28616646de84291b852c6e1fd86670f310d6603a84a309f2167c595410d921622f449388eb127a0d6406180eb02192c662148d9495ff19849854ac9a61a4c44113437783f64c3427a40758886111c26584a3031e06446f184c51c02414c160837700ea277614e828692bf48bc36f87b9000a47a21bbc4b716722bfc5b98ae116362ee40d7828d10f501d670090530582128c0c88443031e378c03a895f014901d622184470996128c0c781911bc6380482982c113ba0aa40ab84c5044e0f841bb906900ea445a1bbc4430992128c0c781911bc6380482982c106ee277411383e105960aa40ab84c7163245bc26584c500eb01d45644b198886169434d85751612408a573c0f900290dde700905309460644223828709f2063c79f84431bc62edc1bb823895932b2c5648ae726ca2b121bbc28b0996131425b844716320b0416590690af60ddc9ae4bb79c02414c25184f9031e3cfc5db82389e7f0774195836d2021257e26384cb088600cc4449021017a03e44af9116976f09bc22184470946063c0c88de31c020a1c145905309f22edc2bd8f8b26b92ede26584c5096e2c6688b8b3715fa2c6456f9235176d380626584c9094613e47a690f126221e543c9833b0cc61bb26f1c2d100724762251d3050945330e3ec87b100c52de622384430da61b4432e44a38996128c8d989dd899613144d991af03c1274e39186bf0a19214e7f4885293670f64829498788be01ea4afc5b31e7d257621f907c89eb1e4c88687988947131427a850d0946126424a86bf0d862cac5bc8663198638044ae8de71bc6352c6e38581035e25944ee83af13a525761118cc31c02132c2649311098a2574766895f1af125760b1895d26a616044d98987072e26329a9cf17035e365a700c4cb1c2210a470e4cc38446132c2649311098a3c547178cc302c63792661c95d035e36525bcc4f50a1a128c35a822309961324988878f16f2193c8294b7989461a24340822307e60fe422384430cae0b2c5848354968b38049b180af1b792cae223843f0cc2188a251c4f5087e128c330829d261526de2e189b6951733546598cc3015e4d7a3bec447088616ae36986d10ca5128e27a822307f6088426384c5088e110c2d5877d0cc61dfc32e82a909462a2c444801301662b4625a842695170fec59544a38a1a088c26584c926220f84110843f26ce2a2c9ab843f247a131c26484c5096e111c5a284a315a20b9c3fb87f50f5a1edc5868ac7245e2ba2586c16700c12b465bc8b0d15e648d45684b45888e4d4a599c02308452cae21f93569517131c26484cb088e2a2c5a184a29517131c26484cb088e10fc54584a3a22e128c2bd4b098076108a251d16f09452a2e5958b09168a))) (q (q (ReplayFast.packedGroup 6 0x61428749b38376007c1898311175a2db459a8451099606144d98179051a1ecc441880d118f12241dc87110a21096605082d903c600fc00f8335062e0ccc1888bad166a06144d981790f5e1f1c21480c504b22eec13a88c284c3098458b4883803e0c5c1888883263d09868638b6703762e8413091bb174509861308b31244205843ec87b1263d09860dd8ba114ee0c3c2658fb505520aec15e88c70f721eb498f900102ae2d4c9b680a104c1231e2318a77061e01ec0d58b53014206140bc88c7057a459a863c1bb1742114400f831706260c44a0a84590886119c2348ba3178e504c15987b900f648bc0d58b3116a606144d98179051a1ecc3d7880d0f8e0ee486380c8a82b06ec5d092751ee62e8c26591c528262cc43dc922ea827007c3d689b2a82306ec5d6540f87da0b9aa06c3cd05ad502e33482e707d22c92a04c5f90c51501e1378052a7ff12e429353f98bde18da0ddc1bb1fb34fbc58b4a798972152431893531fb214a20ddcb9926424ffc206830f166a29e401993f916ae060408d922b037e06ec214805104c62eea9fcd3f9178e1194a02d33b28071eb4a00c82b27014ffe550840900ae00940bf92e6a7d30a349f453f997324fe40198429103e2eea9fec02324594fe65cc840900ae05fc9738023004a207c2148ab0a64305a49908fdd27f14fee5ab8fad17693fee08d8ffaa7f30c5c18991cea5cf0c5c18a801f25ce4c7a7eacfd50ca54fde2ba85d31e854fd62b1850aa7df007c18b83112646122c9f75239803e48e499153f38aaa11d29f8c59b08314fbe0bd888391061eba9f6c3170622041c062505b8312416a9f5d23701894fa6189831102e60f9c1d95167a7d201348b3804ea7d300c401782619eae098402953e784de4f962ca8236a7c74e044489394a7c3119c22453df88c2200a9eec0cf002913ce2798448a4f317e493c53db804a493a9ecc5f9238d4f5e229829b25e54a860ac92a0a7ab0a9c315525182b249429e9c6b50dcd13c624784f121613dee2ff86651ef53eb62688faca397118c8e551dd889a47729e8c31f02ae03126e1c4531b8546ce0a491b290a306ac231854d09722142939c46300ed496e25c92728cb706ac92d46558cb6111432a53cf816a05329e6c03d00294f2e04f8f9c8ca303d4093464d8c9a1944224531385824c4a06ec6c301ba49c29e4c6a30b921b6e1b186da8bbf177c7c6419581b206529e3c3db0ead4f16378873aa787117c8d6d1ad22ad4dce2329372a7834b749174dab82ce05e46d553bf849e01429b2c4bb26ca3f7403046fb8df61cea9dec1ab1c594eee35b93baa76b4ed409b47a1804e00a43d04401879e10021b6c36d06554eee1b686eca773018c1dc93b790161ec29dac43300ed4ece9d98dfb02d239a29d9c15b02ea38aa9d8d3b102b605846da53b19b5605b46fd53afa75e35840d28d92a75f06bc0d18e6aa75b06f40c18fe300d6004c21e8086a7570f64026804f01f6433c08f824306a94ea61738f7f00c54e9e1748f7f00c14e9635a8406a747092c16b53a18e8e072c2a0539f869612d2428c8510a4d4e761ba8354a73701ec96582e6a733412c173539787d21c5c3b9539582ea01829c9c5470a814e461c090a2a71f0b941ae82e69a230a34688538d831601c29c5c28d02fe01829c4c03900294e1e2db8354a70b061c03549f388c627ca9c1d2cb05c94e062ab8474a6ff041c1f381f69ebb05c47ae536f87d24dba9bec71d0d3d4dee2ff865ca6bb00e4418935d10e610e43195373a6e601e29bcc38105014dde86584eaa55b0a5c9565375804e069c03b522b816a45fc26987332456127407153738f7e21cc31c485190a21f0403b537185663e04030536f8e2e0eda43dc4bb10f54db605c81bb029d465e14d9196a6d705dc857536784ba08ca9b2c169026d4d8e7bb8060861b099c050830ca6c3167c2c6869ea6bf4c9c991535d88d620c44148873104214a429281a10952023421382a90b4e18ea9adc21303fa22329abc08d040e02229a9c5492683116c23a530d88ba116c76e52fb887e4bea982c7190bde407a2b9c2410ae616a297bc1a921694b0622e8474a563225c39d52ad812601b415f92b0a4a712ec0af8136a46b05dc2a684b9223547a60b98062a39712e441087b70a9a493c0d580232559467e388860aa31f0a4402f50c78e22431a888c2912091443607e84b4a1571654312508d81ea3ffa843c4eb23962122834c4d1095e02ec243503f812207244464fd7846e08ec1238fd6a0233f7402e4113a6820182085c113065e042a79fd0f503bd380601d92529bc7113c20a4dc383164bda6dec04906ea048a661c89d0f5531a6229907c98230bfc84647ed82ce2272191c7ed06452ede7768b7995923b425a2c5ff22812ce60ad931e965700e42358420963711a48cf4ac98856323a545c3710801281e1a5833b02552806177828093fb1084233856e93f707bc0d08f4a93eb0bec20149f3835e42d24d9c17900b9257614d806c8e47112c20d46dd8d4a1b72298c53109f30f743ab44f5a58212d2068c0d100290d66057801d198604e20f0c723222104360868a0713f60e2c500410d821a27f41cb89f4821b0e441d189f280eb01d4086872303c2257427a84f906b22b2454541e1899613148d989b320a60b440f04a8b95160892564c10d0e460d6422384430ef6) (ReplayFast.packedGroup 6 0x108c5a48b6116520a6c8338fd70aea4fdc5bac5a50d8208ca5b0cb4916bb2d1c68a4b53879e0ff25a4c42b08522d2464643d587aa40625a4cb471a4d0f56140814587aa05140ed4b47805a023c83193ab216d2d060c393ce967705dc2a69235108242ba598c45317692ca65fd842d1a352c9e41187f4964b05cc0f94b21899649aa58ec55916170fac0f94afb82e605e46d94a81805a40824e7c19f260a066a463c01f02d2231c4e3cf7700c5231e25d816909d520de21f84470c5120d636986d50072109a3f8c1bd02a11fbe0bf81791b6d1f760bf8e7a8f9b059c0bc8c248f4b12ec25c8c468f3b117422d8f2c8f3715242aa8ca48cfb046c877467b98c2155462b46798bf24822246c5490aaa3a121dcc6d3084d0d060bc8db4866b10f41a04333897a1e9a198ceeb085a31f218bc66b21550c562fc82bf050906de18e831b02a506ce2a8855b1e5d004614e80108057068439a8528802300440158afa822309ac025402b97320ee40f181b70afa4e84008867d066a0cb418b8333066219e418a8311003e102402a8b6d085610a4146805f0f561ebc3cd87c710261e943ce802b08221f7c3f788870f9a20dc12b86cd022206cc33d87dd09b2059c062848c8367078c09781bd0366271c2ee89ce8e3f13548fa467b8fba4c8491743b9836e4e8400f867b2742007c1dc8429051a017c3d9880d0e3d0ee621483b88fbb16545a0471fa7d216545b043b98b2a2dea0dbc1b707721c7a3ddc28723860a0a38fc4510bf218ac7da89dd0e3e470a38dd30f0c550ee69d081b707722db422893e706260c4400f818509962164146805f0f664034406871b02f2231c441471b851a11442fc8f73050618ac23882a90e4a502c33a467b96ce4f645a943b9a7422db400f828d00be1ecc40693e916ad06e62a89340836f4e840dc81b716ce2e849dc932127de1c445988b13282247c20dbc1b927ce4e843f881b726420ee49dc8717168e19a43dd43b9a7de102402a81bd07720a340bf93b925ce1c4438b802325e62c9404690590cd20aa45408f8316410ee68f8843f088e18ac38893b8836f078c0088335062e19ec198867906260c44302801f051a017c3d987ab101a3d545858b3b02ce04d409c83b9076612f41f481b70e3620d43ee4b0b803e102402a8315062e0a3402f87ab0f36008c3d9880d06260c440de8b0b163a05e41dc83b30e220fa49798bdd20b202343348aa905523e0c5ea4b0b803e102402a8315062e0a3402f87ab27fa1e6a3f8c01f16ea2ca4585817f1f5a2ddc02e41b9a7422d740dc8b6716a64cec9db93e883734e845ae932127ce00440dc8b4916fe1ecc40687f127d22c9a3f8d3e716fe1eb44159353003e102402a8315062e1eac3cd87b3201a4e845a48fd900221fc42ab93fa8fe30cd41968333066211d422e842b08521e943ce87f10fde0ae412b828d05c92dfe00f805f076201725a4cb490e2e4cec5c087ad0cc220ac5bf941388ba4e02585cb0b27de2dd2594cb2926422dd2a08c43f088e18aa5bbc7ad16ee4fb64159352a7cf4e8400892fb0c4a1c4493c93e716ba06e49dc8b66a7cf4f9c99093ef27da4ee61898311003e4ee29f6cb2923e22c2a0dcc3130622007c5ae81b916924ee6146817f27714f9e1898311003e2dd4146805f0f6620341dc817902ce2c748f88b3a96bb007c5ba8b5d27b30a349f493b700bd06e621593ef26420cd419683330662102402a933b02ea155c3d892e70fca3dd427584b90f4a00ac3ef87cd0372043c0f853ad837e4f348a653a18022470457d5365a64e017298ec46f01194c1605a8154a5e710f4222862aa3af3ff48eb52e38daa03f41aa52c9904620a289ac461226948be2ca8bd4a45703c409351e98afa1c443124a79886a29e28b3c0a122cd474e0c0922aa39b0a4c98251c98d1a4b2221bc159086d46ae0af91aaa2bf01648af515d80b245727efc45f1fbd471e0b4936486b305841ac516d88a24b8a438c46d10e1409e02a9026a2d700649f6515b8aca4e82863c01723d11f0e00c87c2961b0a4c58640758ace01d27fac03b239911e615191c68817102c23c46fb804245aa2dfc09127590f161e286fa8ae716fc2b943778c020dda5e3c29522892e8e238931c966b07048b64ab182ca456a548c45325e527762fc89dc9367113c20d49458c0215ea492c6bd1fe5116636a8ff48683111431441bb928a24943b5894680230d045d181bb166a26cc00f840900ae0c5c18a8fb505520044146805f0f562ac43cd401196522a4426580251ee611640084341853a2e8c0dd8b35136601cc18787bb1f6a17e44ee83d308a2132c1a0920123912e8e14e85f90376114459a80730b2a3ed44ee91d307a60b5c12f823684b30a749f341bb966a26cc0dd801f0812015c18b831516762dd4146805f0f561e6c0118025155248b412c4b359f6a4c4c1548bc7166a2e8c232801f08120044558c025156210a454c4ba385322e8a5dac4cb22812e8e59a89b304ce0c3c1a087bb966210a45a0434191122e8c05a8341243d004602b8317062a00443dd8078974717e444489dd017608dc1c39360966b0a64a08845127b12c5e8e290349367059c98f87ab113a2ed40dd91bb175909867ee813484b32c5c0bc8073162e0964019801f00b60c5c188931f0f5e1f1c062810324ad09661308b17037609644d94a778996)) (q (ReplayFast.packedGroup 6 0xb421185b1178a2f0c73783d5003e017c3d987ad201a20ac0dc84c11e2d203e0d081e921924062260c02d08d6108425784b311122dec80c82a921d912fe1ea801f00b61034a358291231e1ecc3d6900d10e620ac214842b191a2efc7368bbb005a06e423584231e2a169ca378e2f097e3c7c5de8bc128da4c3c6f244bf803e463c3d6882b03721ecc43988690f560a4402a840908ba17bc960927726a20414319855b0b0615fc25f84c1101d4c3e235802d261e4c82a37c5a703a240641548105281e3c7c790864b1022115c7b4546d817e11ac0168421095e12cc0978aaea0a30624828546b88523c72a34c5ef1ef131860c28c60a663122c25c9330a8cf02ac81841db8166076aa32c18f0a191fc60c284cb0fe141ae0bd8713203d0d6625e8358a02315f4207906b04713e060ad90111f01518e18c80e4a76f132c0aa4f8182b64992429c1d107111cee2f7805500be1ecc3d587ad10e64d4441586330a2e11d2261c01f0c1a130c30746f38e76214c2ae42ad80aa11d4945843909b6183a0f6cf81231d041622e93f8816317bc8c787b310d24d2437987af0f8e4034148816d0162031c0f68109020a0b9c17482b1055a4eda261c6a70de6103c2bf80c7016302c405784c2a8bb180c141545b86ce0d52a21c5d70ce14f7e22d8f38a0830c6c82943d5881a10241ea944328b602442df945d20822edc777803908d640fc211879f0bde169c1548ee927be3872820c3d52082516aa30c039103e0cc29efc059097a4f7aa2fc46b20b1517688a945ba8863452199c4610665516605b849ca8af158c262886ca8ab11bc0e4808ca893191c32785e2a8870f54a249442a8a717bc4015449885640fca298091081a10242df945528a2310ca248c91191600e4235879f0846016425e85ef0552169c4015455976e2f0c322532ba8964cac8da5453885210ac82082711919514601690210c89513e23d80e2a89b063403453ff895206849ff544b8976122c0b284e8a08316fc0489040a893117422d903f1945511e36a86d10a7d511614787190c254106820829b0d1601b422087baa8870f54215842917fa2b8456f8d27005a0254a20c46b084622342d881c7287f070c1318f5700a550f60e482d1203150ee38c816b09d5405e2379016a87306f488f543781ba0cac35e850ca86b11fc00a4ffd88d61e7c4468ffd002a092c22c8426a8670f341ff54318342416aa17c1071ba550b63c68402a8570a3c38c87fea8530f443ab467f88ba3aa2261c4c30cfd509e2ab8ea0a6734ce440a41db816a076a015c47105a2213c015808c9f23116407380e306d63e42a12c3e7275645f40fa5423888242528f8c4a923e150861f393ab02de45f40f749fb855227eaa0ac0592829507e2a48c58a58f1314963541d8b5e109aa0dc45d19215066147871927fb17bc30753fb853608da9f7c5ed21294dee147871922e705dc8b952af88a6064c28850b788e21b44369906385a24dea820c08f005a0a6c0369041087a4abc83190b7002a03dc9f793fd27f6012aa0bc7350cb9452e15493aa823f047c8a5541589764d42a05c8690c254ff6121826b27dd4fee1b59072a7df40841aa53e9817200529f3c5571d594f660168dfca77309ac12e8354901f0ac440743b587d21c541da49e585c20b744f253b78f461fa412b53ab851e43b29d0c015016643ea080c117016604029c9c089088a11bc00a8289010a051607b8144a68306949a04277849e09da9c6c16f215d4b0e2a8901ca00b401496184229fb309ac7ec538785ce45f60d0917ca683057485753218842108c81e84b3270d4c3e0ea82d585aa40621eac3d5106b11ac41a5305851e440a973c40f09d946a60ac91a8a41312ec904526b885632321eac3d5173610ac5408aa28fff17bc3ff522fa04a184a904c15f09d1464e229938ca2330b540ea8f4aa0d70c7c0654f77897215340b8848b23252f5602c84bb27024d44414425f84be44625aed38122ba20a231cc5ef105621bc9608b5d0c712dde26881d108de0b44046808b0026053c033907496bb1cd49c94b2982de07da1eacb2916ee2d7468a8e9700720f5472e82711dde10345db846b084212bc25984230b4e3ddc01c829b17aa005487d80bd04da3f6619282329eef17bc0e8808d05520a3c1f382e70fee1fd47f688230c1e18d438c87150e6a3b9c8358ef087ab10345db8e971dd211ac01c84230b4e10841388eef0bde3f647bb82a9203203f41ea4f7788c2102470e80591eed47c60d284bd0a4d3f6672e85ef051e3f6477391c388a643be0c5907ca0df016425e843b254140967eb82e89fb348d438c90249faf3fb43fb4f77897a200a796c18b18c3132c0a84b5d96ee11ac5ae433380b20cca5eec4d126092dde594842b16ee2ff4632842b081a2edc23580390846169c2108271176a12cc648845d0bde0a6c5ea82a921f618dc136886f046e3fb42be828f0c192f5614d9019212a0a040e881d50c0643c25dac46b007210845d0c45900290f5601c829b07aa00525c0d2a308912dde594846b168e34a42358b4704e22ddc695845d16ff17bc01c846b084212bc2598b47084616c42d3826f111201445bd906f055243ec31b836b10de08e41198fed0afa0a2c93b4b7b83a2075405e903d06a92dde01c846b08422d8622c8888965311ac5944b49811e2572594c40d0072) (q (ReplayFast.packedGroup 6 0x17a2a3ec319046551ee23781d1010d45ee15f917aa8b70c64a2d54798582414aa3bc74320f30b0483c5475857e4062a39c0f1024551c6a178e5ca8df0c6c14451db82fe059c70f4f8ba3b61ac47c586830eb143ce0c090f2a8db1c549fe54619dde10ac648544f9dd210ac64542ad9eca0ab27edd1771fb61bea990cc2f1f5a310a864d0c90c251d562d78b1b1612194c7ea84b50d2a1d525bdc4630f4d18f638993fc855b4c4c15643d59e424c6464942ad855a0f547af833087ab0f54156932087ab0ab4149863d003e361c5bd8ef0855b10a421582ad19224c3c78f42ad8526007c156857d24d610ac149863d003e017c3d9886907aa4ff23e4c8150f92032aa05d40b0f65509643493fca8431b0493853ad9eea13b2990cc7d261f09a40509162a5a700cc21247298d2a1ca2968c5890b5a2512935c26722912ad655a8ab306a9489670084b3084d44be8979158a42f17bc30551cd82fe37b2273c4b909cd37ce0bc817f1be546a621c84e6a2f70a54184514d852a24028a5c715127d43ce05a914ca1db0a54143501f8bde1c540bc901ea1d70c947005049a29a06fc82d4b7b8e2a2dea808c4cb26da40425bdd04d20921ecc3d588690f6e2dec3075011831e132c8bf80b5275918f631e8f5f814200cc7af47978d9e1b443cb463da02218f419850c9803e4b4285fd3cd06a9404631e8f7b885249aa5b9c3a311f51956773848b1ba518f633783fb16e60a4c32a8f7b07f619bc1348567182e404454f8a9b058a321423285ef003e0a5418382a900be1ecc3d587af260621a443987b7102601e4011863d046e15f42e886110822108c3888489087a142231ec7970bd21cd431e42c584d219bc162501187f64c4c149845f0cde007c02f87b310d221cc1348c91052a17bc183860d055215f489586369ef719bc1fd8b731ef53f0e38f81549ef70a4c13486550cde007c02a840926263dec02f87ab1f862a7c63f8a9b190a17bc23287a724b612dc25d8c81188215947d681c1185a48e42be85eb0bca1b9423385b10a7a456c7fec4b306a93f0e00f805f0f5a20ac3d988690f5601542048c910bde4d44960860f09b632227bdc655182d08a608d822896ff05fc8e64b73852a0c3232acb73052619525b9c42b1b0d1d162cc86bd046919565b68b72858b11a42d7881f0bd22c2401e86e506aa0b143a2865496e7007c02f87ab0f6e0fec337826916e52dee2f6917b20692dce2158eef08ca40d41548b71852a0c1a5b6c4690b5e3dea31ec5a70c792d6e8a08659260e132485f49fb80721082441c1750c8b1c4c87946358d921b2c31944c39872122c64d43d58e2a324a08bc2891f8643aa058c0b1022e3a9a0b0c16100b90ab62f792d2822f0f5414980b11d2e0f5408b8dc1055a10ac2148c65101e3a92156cb7116da3a5c00f8055081239140b690010f661eac3d787ad10d21f1c41584291d4a10ac632802d04de11ac98c805108463aa408185a708ba17bc9a8873b055a130a260c42b18c9045e0588b7316de3a5c1ea801f00aa102402f87b30f561eb4439882b08523a942158c65005a09bc81e846b263201442118ea9022e169c2d8845d0bde4b049a883550e7618cc2a384b71d461cd40ea854084ef513c25a40b181623bb426080b128c20f5414884c104ee02c402a840918fa3bbc82685ef0f661eac2168869201a21cc7759349007211ac21184210c6a3ba422c833324b63874a1c8ee68c6b169c388945505520b9c31a83e10e6a1d8477885650f2a180e2ea8792898309dc25fc095005a406c913883515023ff21d9c26f1112033c028427781620f5400f805b1cba3bb48c787b3201a09dc055914b0f3d09de1ea801f01623974776918f0f6620348068869052200b413b8eef0bde49dc7bc857d1dd609bc1d980511ba6040c25f42778162397401683d5003e02c4776918f0f621f943d9900d05220f9c260827705d113060b983e713f64eaa25fceed003e463c3d787c702da40421d9ceed05222e6c5cf8239063e0ca40b983e727560ecc154837d05123f0c3019217002902c626080b107aa007c2068409085609c425f82910c8a203c6488c8b08ba00e423584230b4e1cea407c02d012a3d6a322c01f231e1eb43d58055081211bc91381c91922406422e9351055212dc31c44bf976e2f0c25f44c1816210ac2148c8d177a12fe04a864488e700e404a901b15024892058c3d5003e102425f84c1052210ac0588b5b16b2315401c846b04e2108c73885a708ba1cec5bf8e6a81630f54260801f231e1eb441581b9085600e42358421016211644448c8a81630f5425f84c104e200e400f918f0f5a20ac21587b10fca1ecc80680b125823244137805102065092058c4bf098209c441a842b08e6155c0588f1119122ebc5bf40b18ab611cc2a383d5097e1304138846b0072108425984230b4e20d400f918f08561ecc439805b098a02c4407810505521e7c0558a8116fd203e41a846b00722f247938c911bd240140ea87470a8102c62ab847307aa12fc260827108d600e421185a7003e463c3d6882b037210ac3d887e50f5e204c3d58f550f6621cc8068869052216ec02a840902da203c44184110b0615fc5bd85ef26a202c4364863296f700e4648826f00a2040ca10480f901e103c93b860d087246a471981d122964062260c3d5051a12fc235840d176e) (ReplayFast.packedGroup 6 0x1a5e0d186970d120c6c18c8b1f013a238c470873129c12c7e95e8b1f29d62a0a95ec1a308be53b4555855702be12ec95e87e1107e07c427481030912518aa76cbaf29d7117c0d190b50f6e53a64149380a9c30e5c4774a0195be114c44c831b05422804a3e54df90524b02a3cc31b28f15326a648b6ea57b1edc7aa8892a1070d0c1a3831b063a053495e81b697a30c642d0823a965b0c6c18e81a1034606ac5969083171d2cf618d831d167a420c5e854dd84d251f2a64c31b05324cb2a62c29529854a0618c9280a987099ca3e5389863a4e22a12d4e91eb9500e2178bbca7271134a615145a28a2e1a8bec451240145162158aa2a1b712d45954f5183162aba6f7c0332041242648989090716247264fc29b11fd2abe26581b693f7038c1b580e687ef3d4493b42c387ee53241fb8bb5058627ec55794ef258220ac83d8d2309761c646f784ea955f53e466d49fb955e0b0c1fb900321b50fde5da83f705862abc04b89fb2006327ca62882b0f5a53e461d9480993f400c22e940316bb10bc78649fb812e1d063a094e118e11d0621594de8ba731d42148c9e87ef0b0c557874120060fdc2e994f9007253bc23584230b4e11742f792c1106221cc08282a92032068466d8d230f23057c5ae45d3955e0b0c3a083f72006025ca7585d322fa30022e9c03908d6108c2d389fb2006025c960883110e60414154901901fa15ac25a849308323e442e785d302ae27a402094ec87ef00e423584230b6227ec8019021106a025c9c994f909660fdc8a294c487ef1e4422e9403258252d42a38f13276619bc1fb91570e8e1ecc388829328494e4ea6e91452725537601c846b0846169c4fd9003012e4b0c960882b10621eb44399157020a055c1548f912032124c886474185861d04a6482c30e82436a004c009001a4d4286dc42b1a111d0604b90db29ba1d04a6d94c588ba53123a0d4dd29b600e4235883508ba025ca5a8c93154619bc4fd874108455376215845d28063b2c3c8803908d620d422e94b51daa27ec2118b870cde1d0625984af0b5a16c43a050dba1b64e4ca6dc82b0f5a53060b99481852601829c9c09729e5436e21594b30f2320ac3d694f085870b0ca60452d8afa122420c42c385863452199c17727250b0e55782c3002e0ccc00b8b7f1dcd0cce199886b0f6a05cc02e4333a2aa15f42f782930c190b0e55785ef012e0ccca6e8ebd007211ac41a94db1dce2e6c4fd842325da05d425985b10f661ec44348f7529f2387425d86451de219bc1fb94810e8e14bc29690190f220b0c86d54818e2213b42079480a9f30744a3a54dda9ba3b0475f92ed0f623dd491a54dd80aa17bc204944f1dce4bb492d87aa86670ccca6e5481852618423a3c7990f2a1b943a3835486670ccc8288e1d02b600e423589fb084616b42d8801700ba1ecc43494810cde53dc7785481895e12cc41a94f717363bc43a0c3f70ac2078434f874129010cce00b809729ea38740ad805d0f5617bca7c8ec10666383aa7cc5ef289e0ccc70e54f5807248b2199cf5529ea0ccaa7bc29328d953d6204800f24ca383aa01d40325d94c062b79300a9e706e4645517d97fe12e4960803908d6108c2d389fb09521174418882910e62084082917d0a4d53c60b99156a9df155c69154eda58220c441987e710e607c48be8104a9d7155c2a88d2ea9c7538c77445798af216e2557c46b28ea27ec5da84af096600e40e88aaea9d30684a3a54e79df6153478154e58b3644daa71c54d1dcd53862148c8ca9bf10bc76754dd9d7a536e04b8330864f0c9c2cc8234a9b30e2c0f754d7885e39b28a2c82b0f5a53541459144a9ab05cc03054d38912378aa1bc36b286d53460e8808ca95f52bc3d754cf885e349a97fc44b22861c8c2be858f0c16445c97f54cd8aae4d7a8cfc57d233d21360d292a1097a2132a65c5f92421532604b8bfca98f11bc93a54c5a7023222a61c5930835530604b8c7ca533115494c54bf849e17a2a50c715294152f64a0853111d552ee3899216887710ec8da53938e3213ba04bcf65012d45861f29160812f00b404b82bf272552e60c39188862b0a6418a54b782b601743d6882b037152d62ad8474a43b111421e921ca96706e476654b18ade297a566c86324ed2b2e5668acb06a921363eb884d0a5152be4098410900712dc40154ad8aae152467754ab88ba116c69d4def82ba33aa568c1791bdd1a4634e869115a136b60b3817f1b5906ce2ab81b2a953156477954a782ea37521b0c68b06c15296993805ea94705cc0bc8c26987730ec0ba815b188952861f583b6a023063c808514784ce451c935549f89163c3a12dc26504b60d529bcc2bd26f1224e0d1889324a55276244913aa93700541248354a93311442ca86789bdf05fc6f7549782d22272896d12d0f751e6e3cd8c950a9e3272a4ac2990c514fd6262818f27e9271e00f817f138e423e38b908e9aab06946aa5493888e1442a48c45d1b4544be08d912ea25715f4895548f8e2e13baa46c1a324a5522e05082672913046c02952fba5f6134c2c254878b2a4522347c68f093930ee61d8c56a66f119425e81af266d1a362be926a87f30a54133947d24d608cc7ec86c10b4a1a3434985770f760a0c05a82bd07f1497e027925f00a5521614a82bd0611520e1e88658a9031c743ca5463863a518aa3fc6d30d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4243d08896a517015425c8463251543e62fc87ba945313542699138944753bc0b48cc28c9f193c7c34a198ba2217a508c31906d20d52507c71521f127461d6839b1445272e1c381169393272450789cb0a4628624e4ca111392146c4e84a118a3a147c508438d871a0e9c1cf8a289f6354747d8951b149d555619e834f0255554e0199183009e3edc9fb92d2aaa33e54aa7c1910151553614b8a90aa97493c96e81b8aa93113c047806aa8ab00e43cf945501554fd622593f4aa4300cc02847d5834a1f52a8ec7352a3954663b29518a44711449114b5383f62d4a961c1e3258512362ab848c911f119444753158ac64c522bdc58d0af54a7605a929c8d373e7434d432784da0c9a934c4cd24d1515e0e59456820300bc080467d812a19f218bc2a3062d13ee07e952089e313ec27850079c02401a9aec46126b94a8e22392a2aa8f0aa48325545815e059436f55438fea0b92aa0c6bd04713f167e2931eaa7f1afc2504f6381423d8a98ac4c5262954be04f952eaa7b0aa48a951d788c6015c3db87a7001a493a5d1c2d31746475a3ead2a10aa2056408387d4a00b00cc80252eb8bde118431b515d82d211940d1915d0f564bac000800523554d3e08987b3091221a49a7553b85a207448b8521b853217e4228921aa33300cc137859b00a2105c20c843d233154e60198f5aaa6f4af4a9ac08f1f395436415950d105115ee2d9857aaa67114ca98c19120f954be0c6918aaa5b194c7ea9104aa57055c27753498bde4d22809c3e1202554a634c86850941549e1be89dca55311949545525883e475658491d4aa47088411283710251548629791d4aa3f004c027551d9f625474a8dc7652a3554763ae8a4caa371dac53955198eba1d8c523469d868e1a7425a551785da0dbca19481d903a221aa57c6930f754e0e00f94af00c5206600f8819082147be9c180789fbb05c494945798c96092c2bc4161803a47bc7ee8160a24302448904fc782da3f1c80052238e4a488a91ec183247954562be89b2a66305f4998462193663fe4310851090fb0a4c0bc887caa2700cc2ba8422aa2302c405249cf939e428a9f0c4d127c1543e0c6923aaa1b1f5c3db8892aa17119ca84c03308464fdc0275507803e102402a84bb2a0d4fd624b93f4aa0f1e9c3d594ee91670494459547788da51da8b4c56522d1430686094fca6f7155c9c0882b20f63fb49bd488385224e543d987b110d23dd48cd843911054c7629b8658a52f005c0315171805a4c72308c0610f661ec44348f7522e21842347c6b5252d1a2624f80b5023e1a3c3449127245a127a347c6810d1d1a2634e8689093954162a785f481e703c407980869e373c6c78985491de1540e3ae89229e37152c2a78ee68beb3c6c77485551e1515ee2fa857aaa0347cc05854ffa1e241faa7ec44b260d53ee04483d9010d53ce11b83692772449c9f454f1831a02a2a77c16900b953b60b3828d00c5538624180f9017949ce0129272a9bb110421f83d107961c3a55acafd156a07ac92982ad170d2ad6a6e8ab5298710bc5514ab5a9ba4f0c22f834506860ce41a38ab5004a53843d587b7298601e2a70c01724a60a4c02f54dd9ebe07aaa61c2a928c70c6c50053c384d24a029dbc03908d6108a997c7d7026d3e8e2278fa2a65b117c81a504189a20c6c18e9040a64b0a8c134859504694b2e22a80911f452abe0c28aaea57b025c058525397a22f0a820c1c102a92d66154904095d710bc57541eba71207aa34bc31b20fd07ae57e81eb05521a5c18d82b320a62f225a6c82b10521eb43db8fde83d72d645a6869705b23d441458afd08be07ac7ef807b0f661eb4806882b05ce07a423a41eb8f721efc3db87ad201a20a403082e703d611d25a6cb4d15bd41b6023801497af11c45eb8f4aa097412ca074c9fa16607ca5ebd06d01152f4618d89dc97270c6c9964b4d9bde40845a6829b17ad2d3634b82d906860ce41fe8bd11f3a494c5a68b9307ce0a3c64f52539f3a1a5c16c80b121070a6c7a8508180da11048724bd78d2e0b6418d8bd69ea30d141a1831b05020a1c2ff82d697a31a5c16c834320420d1418d8bd10bfe3d4401682d721013d4634b82d90536408418d8f9517af0a0403f80a897a30c6c8724b8da5964eaa59ec31b265d2cde05490e8965b0e8c1c88a26963f0a9c5e84b0f887213b234dc69b0d120c641509187156e169411d469796de4e245ac94c90d2e2bf255bc2a129b91a5e34b8b0f156d2aae415932510511a5e34b8aab02b6018422f81a30f561edc03b802320412ade55581a30d2e056c9e18aa295572cdc6f786972106055c55b87ab0f5a1edc4158aa308be00949e1924f03422aac9c08b3c956f055c8ab806105262ada587c28b29852aae18d831d276d2a5e1548a01852a0a0234bca0108be0c7434b8a970046005254bc7b706360c7403b807903420aa484281548d2f1a5c59b4a0194022b7c34b87e1107e37bc54b9083166d2a5e54b8aab085610bc5c6905f17ad2a5e59b86890d3a061c54b84a11bc52a5e7a88a97161e10ac5414a978aae2c7c5968f5d152d3d465c9842b156d2c7e2ab848b0665280656f86971ea22cda470c45324f51a5e5008adf06860d1c09781d70346117c34b80af11c2494c3ec882f270123860ac80bf034604bc4708aab013a066446048e18f8610ac2448de31719) (ReplayFast.packedGroup 6 0x150c8aa878f01620b5a4a2c36b019e25122facf1b0be926b63ae89ac93471b54a2389611771267e670816b1a6125d6220828492c7055ca1b898a926b05cc0b38df685fb0bf40bf8167167d0bf61a8834d15ca05ac56542f582ce05fc71c412382460bd417e892b84fe0a0247ec44129250fc646288cb0736236a198c33112320e64481433187620e7447e42ff8e823b0c17dc74106610bae21e842282470bac34086c10652048c18c836b133e0fbc12d82fb2a3e04a217dc36b05d61a043608329133e0fbc4b1412386d6085c17d914702450bae13f89dd06d60fc410b832b07f64814495827f1fe608049e7918b07de033c17f89350e5e25d417589a328b62f645a18aed02d22b824d1c249002925d613f8a00926b0fc413f8ff3043603744ba492b84d217ac2f4823113720c22291c9351256148c4744975a5ea43b23c7ce1702ce343a2e2c6cf0da21e3a243c5950bd50fc61f885c4883b1074243493b92ea37fc0b58e768b8b24ec54583cd04fe1714a42493b95160f3413f89a287e30dac1f8826702550fc617f83f128fe2f021f8c36b06320fc4195827f249224ec92f497582ee057471c42ff8b764eec17f43618b7603749ac85c10aea169420a8361087a11042e186590b710bfe13f82ff12770bcc2e2c2fb050117062e285c10b9a27b2180c5b70be611a42e1865885ff09fc18082ff05fa0a0247bc5c10b9a25d2243c4870e1e1a7a2e1c6d107a2516a17fc30105fe0c2447b8231126d0c0618082ff05ea26e447a85c3127526e61e686d30496516a180c30105ea24f22e2ca6d0b8a27ba180c27f06020a024bcc9790b8a26e2180c8f704620bf453442ff845e0bfc180893711ef09fc47b82ed13470be4140499386d6049a47bc57d26b20c0c47b498b9316264c65f816b1995264e0b18fd2931705e46d648f78b96171c47b494586561a1c05e45bd82f237222b0c98b13221d8c4c945438b7a3d145344361849a4f7213fc36b079609fc1fe82950a860d8415d945c8a870dac1e5827f07fa0a54a0089c9128a2a2c2a1822f159e2b1c3c6856103be45ec03e93dc8ac30f2c13f8a8b159e2b1c3c6836b07fa27242a1822f0ac204ac95c89a30d9e1b4c2f48bc1136f25dc4db89ba95c32f645768ae117d52b3e1b583cb04fe0ff414a94011392251418c93dd224e3e7a563c3cb04fe0dac1fe89c9128a1b44367854326222a2c563866d238217e43c781df0c3e4f82563c0dd079609fc1b583fd139225148d98ac70da21b3c14a940106522a2c398878f02560bd404b914f03be11148214ac7a2764bd4821914f057e077a2a1c3fd052a08dc935854293930dac7f980d90d82267e9358122928b267c1b583cb04fe0ff414a82bb280251744a29310933f0dac1e5827f07fa2a2c06e810328b60d84340931106563fcc82d8fab052a10fc22384d105064f7493f82f5057e0bb401191490afa268c4cf85470f0e20dc4e48ae9159e2b945638aef03561c644b54ae995d22d7c32d8b0095d32ba432d8ae116c52ba65828ae185261c644c149c993462ba45e98be305261c64308499fa4fe268c36886cf0d021b543c789610e62477423c899e9347268c567817715c9268e0bf817316bd267e5d28b9108522f824b1d3cd28b509fe13f82012aa6033c10b836b0796258ca2d836126223f8c5704963aa16554a4a2c35106520c647d5870d09a6267c9ee869f046209344a2427f84360804aa980cf04fe4f344b1499f888e4f74124828292c70f2ca2d9447177109fe06e821b0402554cab0820d042e0f2c28a896304fe25840bf899f1766516a4cfc96102ce05fc19493dd0492558c4cf89c9076224cc477851f128d267e194831904620d44126899f0e1a3eac715499fa6223eac4a291f484ff0f2c36887fd1e9a1dfc832945b04f609fcaac93dc92c7554c1e586d52a16516a4b0c96112c6267c29189ac92c7147c28e89a292c3258c4b0851b12d9558e3818fb50e61558682d94650e064c42aafd55d11a6137c467555d91b624a42708932aab700745bf5559802609340a7844309a2195c2c855578bde409aaa9c36b06561a0418c83cb042e554c1158129224e013aaa9c3cb06d60cac341868126221b0418c94f3025134461478d10aa17033c9e6540186d60cac09186c1225141961b383190da216442519064848b091400a4fa381223e8a9cec08f28a14abea859552a23b117ca004621898a114c0c99155092e188428592af0ac21c0488e484da1764a8a084c45f0812213439b810890a3009442850e19eb2493a169c08f00d903ce0d592a8809b11c401682d3009a013ca7d80f327390b0616090e0a1030a6c840551d8e0a1d42a8dc48b268553f612182d6a9bf0a6c7a4945d22dd18068a7829528ba110430094b7a2de498c34f93bd8d8608ea9d7c3f700c14bd622092f4a443110430092a29c7b4ebc6fd93bd1aad03de3fe83dd03b2077c88280f702a5299e38687ba8d3328c41c58a468d0b1a64342849c93d706ac0d18e3c8b7b299c4f585bd13d9299e2e485c314cd41be22c841d002941662339098838b07140e593b89ea706f482c458b8b16105a36fc15b0dbd2b3600f94b68def4d44a6f46df913a1eac59c4631a4423d4c4f941f1959a4b020acc5fb29f904260d1845f015e05642a892a1113a41bc42686df0fb21f8437b83c70c621ef40f88739249e)) (q (ReplayFast.packedGroup 6 0x1ae270875b029a05440098443087e021c0358939128617249e486c7035a0d8c44087a30362239465d40d986d6048c022834907fa085c06e8929008e0dac091804506920ff413f80dd042e0e74488404786d6048c022834907fa083410b80dd119e0dac091804506920ff4106821b0256036402383ff0402085c13f81950efe235a0d6c6d910aa15720cac8d311b21c440ca83c4825703640238123008a09fc1b5834907fa085c10083ff041a086c06e88db0ef6234c1f986f481b30dac091804506920ffc1fe820d042e1e2446b40478b764eec023836b024601141a483fd041a085c46a40478b760dac091804506920ff410686c106564eec9ee824d11ed011609585bb277604ac271804501b2251414282fd069a170c091827f01ba011c18081ad087e110418c897311ee1b0400a857508390c062dd906d1f4906b609584e3008a036414289730d8208c40918047025616ec271804501b20a1406e841511ee3efc42f8aff0806085c46c85cd1185011e0958fcd024606b42dd8fa5008e4f720d6c0dd0a860a14271804501b204ac35e81ad26b216ec2e1822f136e15d42dc83011f7e11a432c8441082906b60918fcd025616ec271804501b20a143c28403035a185433b41ad8b760dac08d827912e504ae271804501b20a1417e83cf069a150c091836b063204ac35e83bd035a158481180dd0d4e0fca2b0c36b024604ac35e83bd035a138c02280d9050a0374201821707e7233c35288d8877b1e0c37541ad824604ac1de84e3008a036414282fd079e0d342a185c304fe0c640d6856120460fcc353d019014d021601680848ac3048c09583bd035a138c02280d9050a0bf41e785c304fe100c10b83f391a60f1643b83f311950ef610d8787080506b614284e3008a03644d4828505fa0f3c271804501b2170c13f85430256264414089691386147c353821713ea1e144dd412b81ba09fc2e182fd079e0a14271804501b20f1411881ad077a04ac4c68965136a26644d889a50a3e0654354412b877a06b4271804501b20a1417e83cf0b8609fc06e86ab0256158436e86db135a26a2355c6a30d5626723c5cfe927891bd646588770d4f23641f9c6a911b904ae0d6812b0d4e0fca36ec6f513890fce271804501b203740d6850d078a0a2c14282fd06d6040c18f812707e61b7237ac96b13561aa44e046dd9c6a34b46f58f13015e00749f591768257138c02280d901ba143414282fd06d604ac7a383f32abe3c4a353c03327b90ef61b584e3128a0bf41a683190d6e1bac8118889025506b61e284e3008a036414282fd079e150c2e1812304fe086c47684030eb61e2c4c28231135e0ef44de86a71376263c4b389bf035a08ac4bb41ad8dea0c4c0d646a98ec61e321e2c5431255065635286a9138103661068194808b01142298947041a3fcc06c86c111e10d861b186dc808b0a1406e8045124a48ec39787851336011435e892524761cc434a872f0f0a1e0c3c3831905fa0d34811875b1f9a0a141e785430b86048c13f8807131e24bc1b0896113761a941e249618a2a3d044b043618a860d821e2c6d911023fa41e289be925f012480c80a8900f249446b4045850a170c09180450806083410b80dd119e100c10682170436236c90288d309be3c4c36dc7690ebe270a022c4e306320bf41a69023125e01148c641ad847e1b241b186db1102201c7f487a306fe06b49e2404589c625e44a280450029268e115828092f30c6417e834d204649224b5c9ab12d6147c4e249758b9625da47bc8f712f1235646a88d90b92230a4b9c9730b96484a4b9c9b10b9a25ca497c0d90331138e17e83cf04fe0dac271844702a2083406c812691e323c49fd48fd8a9a152472148f1845636f403648ed843650b240ec81d086121de46988c10a3e23723c7ce530aa23afa3c6c6d910ee0f12271c54304fe0a22142c2fd079e150c13f815711e2138c091821b08061e1c0ab854304fe03743c7828508821e34038428584fe150c142878d81ba09fc091854309c6086c20187870f1e0bf447682310246138c10d84030f1a1e2c115892e91db0dac0ab8453140e049c035804527b91e3e0ab8cd311fa0a22271c15705fa0f3c2a1827f01ba138c47693cf12ea1e3c6694993a58639a24bac157128f09fc2a1829b12ea01c249dc93b1ca60574709493b82ee05ac6fb492fa6b217ac49d48ed9326138e0ab82fd079e150c13f821709c623b4478d08502a123b60ab94372102262a473c17d02d636a2472c1791a99148e622816717fd146e0bf816b19a9138e13f85c30a860bf41e7821707e624bc9028157279e037428d868111ca148c27181311f82119c380413182ae2464aae81311c55138e271839d122e1da478948e59226239c2a084cf1f822392473c44505111a0621e843f0a81146e0ab93cf0a3638dc994872f0bea239a28dc51b1e821a1c34a872d0d02239e48988e5873a24ca340c5230a3e246c1ce89468a47239447688f109c21d8c789451b8a461a04478851b11cd24be0ab80dd0f1f4bd414446818a3a147c49742fd8a86170c091827f01ba0dac1fe945b0436085c100820d0d020cac9e790810512268c97a82fc8a87048c13f80dd06d60f341fe821b042e080410683cd28b61a0419593cf0d9e50cc4dc85c313ba42044d182fd0a1a4bd489d912d0f0a08c411585e30b56) (q (ReplayFast.packedGroup 6 0x23562258415091e125420b80330886132443b8def23921a7a469c45b0a9e230a465cf8527a61c8a461d327231d222e3db85ef0f4e00347b54887891e220688b8b8090ef1b54369841e90af463c7ac8f6a90ab112c26384c92272106c24a8447240e445a428c7fd0ca5209e5318a650ed6292240bc33f0676077a350c29b0d424fea40ac36706de08e2403cfc10475200640a8f75102e21a40be871909da1f2621c860a8f8712e438992408f1b0b247dc4789853e11542fc862b24763ed44ee93fb059a4acc11d818706d21e1635e832a8e3711540c393850e3602a23c1c349067609e23bfc53522190b7e247872284ab08fc16f82548eef1cdc89a863b0872169c29284a925a513ae83d880525fa13aa38dc2a520111be625c85008de7027495c82a10de51bd68ad8f568de7099c894805304661b047f946f1852249dc430886b0f6e1ed47b58001231d1bae17991f88dbb4cec3d6911c8db715249af46d98a520aa439a86588d9b0a6490e8f728d8f113ca9846b7a2fe10fc51484168d5b44b431446ab830e48ea354c5f908aa1122353c12d13651856121861504f11a964f981af097a02bc99787b8820303b408046a3895e109a350d1e304751a6e2fc89dd1f6a11542ca83d3256618aa348c5f9089a27742d0871a8c2b0cec16b45b7807a16dc21144f788e213da2fec4db26911736159886110d621a400488230ff620c444782e70ece4b022b0c09d0ac1170e2f0812689ef13fc27b8505217915860cc918889e3125427845438926038a280c05716f504ae3af812a89e7140427944ab8eee4c22100c201245511de1b986e886db0f648d8410f8d6e0db207fc6a30d9903b607f8ae6808b178402240c381da11dc06184ab1002043a191c6ad0646095a27ac47b09e9147ea8e8fd10c51143622e93f289cb48ec22985a123ba4b7c28293d489c709d48b144e18912545220ec45f08ba32f21cec39d170e0f061e094c917850fde2548850878717bc232882687832e6c5b781eb055a0fdc1e181eb07822dba1fbd4c516dd0e765b7839d27862ef21f9cf5924e50f163a1909c877b0844526439d96de0ef41ce8ab517350ef65b783bd01320f121dec5bb00720ef497283c583d62e6a1dec347007211ac81c8690873b2b7c18d8319052e461c14082ef20e50d8ea6987c284ff0ef41b1827f05160c641ce85db04750e7613f828b28f90d8e1b1827f05160d1419c839c877b09fc145947d04de0d8c13f828b068a0ce47a8947d150209e21cec27928f90d8e13f828b06360f1213fd389077a09fa180c88b209909fe180839d15b22a6c13f831b06320a54a3190ed05e2494c2f6836304690f16a3e82f105010e761ce827f052e09fc18d8f9505ee0a021cec30104fe2adc5c18a9b085a2e9a180c27f03d60f0418083bd04fe2ad41ce83c3885629f2180c27f27860ef413f8ab503d60c041e0c09f0d350ef6a62827e873b2ad456a43638afa4b521b0c3f720990c4e159846523dd09fe5cd8313049e09fc92986050ce2510c2ed826f276e0d141a182d706c210ac1ce8363082d0e765b28b9515ea1174159802523dd0d861a2834305ae2af45498a7f05660d84aa14363888251ba189cdef0625002622e85ef10c2208c31a886b0ff61edc159888f1ed601ec173938f0782002429087a10df24ac21b0c2b324a60c6c3db88231ed6041401185a705121114211431384fe2e6c92986050ce24a048a2428586320c747b7427fa8f20a146f7827f06720d1413c831920e50a16142831b20a6190c324902e850b09fc1428ad906032bac53e4285a4a60c0413f8285174e2d647c18a9a850b09fc34b83010636530c5598b03023a009414287aa860309fc6f7947916d22df42178a9284ff1994331931904fe1a5c84142fd88be47ba142c7b7050909fe929869704fe2da456c8ba915362be400b904d004a1eac3db82fd0e2a444217ec31b221601e213fcadf04fe2dba142d10b0dc109fe18d905305522a8c826842b0f661eac80687b705ca093c996928115e909364318474847b2c6c22085fd082a105c23d9138843715542ac8e4e841b392447e8e468363007c7f08410835b008437d848b0f9106563838f6c829b147449641319a7a0a4479d412382463f3c6d8412382be05c46d340d981564af40534047803a011a065c1af2655021ea538db2808f05ec99192370195011613f8045008e090c4d1404786d6011418c80471f9a033c1a4835100d7380400a4047808e0dac091804506920ff410b83ff04fe01ac3c48087073a2452043c36b024601141a4806b07fe1e241b58123008a0d241fe8217127d01ae1b58123008a0d241fe821704fe0364035891906d6048c022834907fa085c13f8917008e0dac091804506920ff410b827f010e23ca095c6f10a3e0f24379408786d6048c022834907fa085c10d827f122609fc091836b008a0d241ff83fd03c6085c10084e511c61d6c1b0888710ae157428f836b024601141a483ff07fa085c13f891b0efe2452035c047073a0dac091804506920ff410b821b12660dac091804506920ff4100821711de011c06c831306d6048c022834907fa085c1e188f904fe048c1b5804506920ff410b8201041a086c06e850d00d64f3c098406b84fe048c1b5804506920ff410b8201041a086c06e850d03c60ffc11e832b0d421b04035918d12c5) (ReplayFast.packedGroup 6 0x3f3e14d826f046e41cc2cc832b13320cec16b945d21e20a027dfcfb513ba04fc1c08fbb802a00c416b4faf813e3e960c1918a8b4b16943504f9f897215249bb93529f33060c04f918892bb26dc4ae43c597b20f127b8c0911f393dbe23690750bfe020a7b6c09b21d13d8604890e89ea3367404b8c969e8f11547a344918ac612427a3c29f0d593d160c190a486db0a9c7ce807f0bf20db27a0d23b031a2d92703c18d1c0d3cfe0588d969cfb489c6bc4e538162305a727d36d21e5392638c91a9260938e626784489c0f026c8c64dff8552508c83e4df7831a4a0a6f5c46f29a137263eb813494430b6c51040dd8b360372660c557270220ac83d8fed0f930d4c270833281bb09bc20c80dd00a10d4e38c87c91981075e1a9834d03ae411a6dec47120e936be22590989b5b156c2a88d3c9adf132c83a449188da13148218453260e064c24892f49a9b46bc79f4d3188a64162687cde506c638ba670c3e707d63aaa665c7190aae4e04415907b1fda45ca1aec35d1ec20952660c71920c132fe0e88c748efb11b43be9042893305dc24c4beb88aa17e47b84be38e2e32a2026c08f00992f8602c92ce97b311b494740dd81ba08e23a5c55526c91c3e3a5870e90c720a49a9463d8c7a218c2864bd3891a39f25e1c2591cd92ece016829d1f6a3f649d04ba999a6435a333c66728ed2e9e0579196974b3f6425144e9891613a25cad1bf24751616266858486db1a2c3dd41019f6a3f6416584a306da0402443d419051e17323c4c50d0e2e15549bb408394ce0a1a03fcfb513ba1e24041807f0d52005438684f7890a4d82278d143089611c420b84150b1e13dc27888868d5b17e43564b91832649fa5c1c1630d492e062148e6c96fb0a9413493e496f713148db4b69a22a2cda5b2c0a91f392d8e0bf911a96bf4d4433788a496b706840e891b51bf52d6634384d6968706049e74b3f812a021258fc1af08c605a49264b1d8d860772582c28d150d135626a92aa96071afc86e487f897621fa580c56b12612be674880b11add250e3b0876512852bd696e80f295df15449b24aeda5ae27121d7c3af0756240a41cc91511ae0e5448543bf8b823e1c9ac435f86be0efc41c45fd80aa17f49a84203898a080a575caeb02b6381a575cff11bf52ba60478d0895cf17bc2e6860c95c3155c765470982ea1c22567cc9b1932223c63346578486195a565d49f1bcd2b1e19f90c2956f39bc0838de6956b05bc0ae8dae86070c0c7f24ab3a84208ca549c20b00a1201673685511dd5136e26d88049517329c38c8c9694fb0cfc1a7827894db0f4c4ee4a6984865032191c3570645281e38c8d0a93db0a145034347868e27b234dc29b0d3509561ae825489cb2c7c27242fb881a0bea0cac6d10329299622a93d493a30e9c4e849bb8eb654124a2c01d137503fe2e380fe8b131624903420186e20802348c29d0d211dfe0778944890312043bf45b788d216da531c31929e51d1e3cb8746945311a45ad475588d21d52503c0a1225d27be00e906a93db0cfc91249c988824a8a4e2c45d29690b0e0f182c293870a548a349c1955e40424ddc293203d0ece01983b2937305dc58e49b7816202a24dac1af1bf50d9e1e58366879b481411c4365879a520a07fc36501fd26c63818fc0935f0224102808c8ea70cf47cc46478c8e3ed210dc21b1d7e156c72947098356493235cd44b24a2079c8da46b3a14e42ba2dac557123114f635c85a4880b4b0ca71431d867e1012107c0330841080e21f84cd082e54fc20a40fb823603ec2b1820f040626c44d78441087e10f49c894e10a7a151207dc467063a046c08c80fb082e10544d7849508fe131498b80bd208615dc0c2888081f7110407d81cb0d0214f61eb83da81f71134822843f063a004c08d81211eae459c07d89b5041607fc10b853d29c2120c21185b70b62428c2da86710e123eec3a986b308324e9435d87988d671acc35c8798936b411418e801302324ee402740fba08a0c74090868103fe03ea4d8c31d0026046c08c81210ac608640278f4f135e10f481749af882e105435f922887b70f6c14447d3899645f22aec4c5092a123c48d410b8aba1f4c08542298ac608a24d6c38713b926a62aa948e81bf142406f850e934b03a4a2c80e093471084234885e933b0c7405d936093330cf419593668fdf1fbc0b9817702de332a422c8450df5195632a8ebc9323133c9b0498d8e8225e617d8ebc92e72e4c88b4313851a3aaa01bc47105a200da0f6c29106260acc00081ec8ddb438480046b38d6644e4376496b9fda41ec2aa87132352466a4b4ce67030634824b2c3cd05e6085c848400980124ff23f7c7ef198205f467649638e061cc24b0c26b00a6251e1b58232805f00bc9f44939879e0f3404543bf81d60efc3d1492f867a217a094c3750bc241b409442f986de0be41ff492d898a143a495ce01084d00de01b808c86cf0d9c1ff424b8da6092c1aa49298ca6092c32c4925889a1684313491ba51e434a07dc033009e03ec803458b889a162a48cc45f2a1a11d2472c7130aaa239248bc5f30cbe194a24cc559291d12462488499216124461f38173274d23f69899500849b155412691a491f34f049a948f7a2aa3ebc8a18fe691e7007c8c748f189921c0428848ed88be5292472d1111185238e52d8a5d0ed6290a46ec4291c5d)))) (q (q (ReplayFast.packedGroup 6 0x542022c03306d217cc30e822b002a480402580450efe03bc0a389431ed2090c09341bb837625a2253c03308d219042538426873f050c019869900d61f441b487850e590da6135836b0095050e1ba814306d2186c23486190e02201a1b4d1ff0be611a49898bd10f06195c1b487d084f30e7c4854245923e24f43b2894082871cb4989837523fe3e347cd806b0d3217cc4cf819f033a078c4ee81430c8e04fc8a081bb0c3a23fc1b4824504f123fe47f8313123923fe47f8b731205267e396931306ea47fc7c68f9b00d61a644b48647037525a61c68969119a236c11583a3119125a61c688cd11b60e9c462476b927e24f43b5891e923b25a4604842f1a81244e489891d072224ca330c15106ce08e21bac06b08d217cc33085ab142a28dc01991ff06ea097485080f50ca2267c6f79022933f28dc50a806b23fe0dd401990a10ca2267c3309169174128ae22c90a0942b1a640358a2b146e00cc50a804a946f44a44c64a338fde067c46b4a2b8cc21cb217ac2f5144b28e451683971499285e1ec8f8e904f007c8434699a3fe209c0358699142b09ac4cfc7850fa1250e2f9861d002a05048a04921a9c20052413c72d08d21a641cdc39b205d1cb614e862485ab11a41ec82d48d334c4c8f980a4877330f4518439b8c863ed20ddc1bb1286540c490438b87360e9c51b4379942e28543b58a02848715a4112406b80d609fc121846900660ce40804345904e5464530876114890ce636a83b882a702d438f815284871f44192931323fe09e41218fb486330fa4521406b80d611a42f985ab0fa20c64080414f829e1a6451f414f829e0e8c1cb8a36829f28941c88a2a80d701ac23485f3262615ec0a783390fa20ca4069918b07b216ac1c08fc286734c4c0a784690be616ac3e883251c0248b48c5414f868a053a17acb2d14660e2c52042218f321cfc8f3414f867209e41bc406b88d217cc2d587d10632040403540cf85ea267a035c06b0be611a41ec82d50fa20c9419483190b564c4c2bd8a7d014a053c05b80cf0d3e087c11094dd0c45053e2bd87d1063211a42f985ab00d60f64194814f0be6462a110c221043e1e1c3968c7a94fb4c4c03585f308d20f643e883290b5615ec0558a7d016a334c46b4a7d8632053c8c5406b8fa20c9418c84690be616ac03580b30b6e0d52035c7d106320c9423485f30b5601aa32bca7d0cae09e263dd4330cb10f661ee83d90cb11f4614e823a8caf3d3c32b46bb8d761f42627cc4f1a2e05f46634c4f82fe05e46ea4a3ba3b6461c68b4a2f9a2e44bc68c414f8e3e053a4e8ca5f14b61d94521438d9be633440be8d36821b0e3408689d1145e0e4c51d4c3d885e10a463d4a31995210ac77149f793ee30f4518839f148d30f61d683a7145527de4fb8a170746280a1c6c3e1071a04325e9c55118ad06ce0d98bd288fb1a9c23e89b28cf7155c33d4c299852313c9508c3c9fbb041c0128fdca4df10bc7524b598cc22d6292fc17702fa309a80ec455201253c40364993a03a15244c952519f2a3fe40c180a8a493061c80452418aae507a91bc1bd1bf948ae0f2835ea4531d6c2b4497b8e3e48024b8c97b0eda25c2912c0390f3e47dc055503b807240ea90ec1ab02e62c2a909d11722f9481e2408dfca3eb155c67551ef8952149236cc45f0f6e208436c8986a3c705ac44e51d387c20b8a8e6c0250e1119f6127867ca153155c85446df9dd2361c36f8e1c8a7314e432e51bd8aae36423f1c7e30fc21f5c3db9346a3734c6475249198aae24647084cc382ce330c98f51b7801649328d8c817080146a60d58fc6a097412c9f951a588523a927edcd891fb63522422c48b1089466e15481a1130d1b160b386c4a19b05fc9b246c588be153c44e86c49ff7152425c90cd26a51a2608d8ffb0302474c0df8688a32f115414f8f47030601ba585c5531615462e14e912d0c49461e0b58cd8a2f713ac3f149b5835626d28b9c17902ce36a28a3c1bd168545160bf936e8397072c436512f8a963482894c44d0be616848ee89dd053a189c31587030cc246f2324c64901061122854c175272a1ecc3d8900d0fca0fb485445598ab2397288ec31f0775446e7de823289af02dc05a84d68e5b1bf43bc872ca21b1de49844b598e022d6439650f395963b420edc1db002943a62458cc8a1cf023c7ca48f191e2498a870c5fd258143760bf8c308a47310c0b48522a0932e2c8248e108c2353043d88f750526155c3084e939d2602c46b850d78f623dd458750d38afa4eba861c1791b8d42f600e8dc6a1631c5487350a78afa49ba852c59b046d2dc60bc91cc9387270c5b85099870e26720efd29d03bd421601693d9002a051483f506d88562ff2273c54909cd41ae41493f2a0cb4b749a950618afa5112080c29d0201411e1c884ec9c7312eca1d45459e9a15122fbc5f71c7141166038097197908a60508228906f11343928567106e1714970862893db068425d81608453063c4f682288c2305d438c83330a5a184281cd1b9191d407e2aa88ec83bf46bc0ef50119e22152478c45138a264fb23a6c54f19250e0e3a68382a00f155c0ba93649fe70ea41734b0f8e322c3c81346c38d8612827f8cfed20f61c64982817d161d3fa64028f149fcf4d4c6c84fe5834a21fa7f1c18521bd3f862ad88ec9fb305fc8474fd38596408a6e4c37d1b91) (ReplayFast.packedGroup 6 0xb5c1a78351067a03bc93c862b133a526a077c9dd0e063f2c1e740c3818652640774245802e007c63742098aaa082411ad08708661d2a104c017003e1e943c48c78818701ac07792d90412114415180451f6a0aec15e93030c7208d40c2936d01860fd41aa8b9717da10a45d540c3830a4c0c9b682bd061a09141df80c304b509165188f08841301ac0778451054601147e88fb50c7208d412283f505e60bb490f86b90412416a122c2a31f6a0114186824505de0efc17f42358f9e446a077c2a300d627747da87031f823f2c11a951705de03bc48042158bea15a44e8406b86ea01ac22881bb8bf20a7431441419f6a03b653694fc80d701ac22a82a7281101ae14e806b008a085419a86252a1202843a9885f205d01ae14e833510ee01aa061cbab172e10ac561406b8c4a163419a8215008a01ac7cd83ef01d901ae022821528520c1c3a980a5281a050475580c303760d9c03543078c4a163419a8045042a0fd41f78e010846216c3758308842b085436786d11f622c1c5788bdf17562fa422f817f0a924d947fd801f091247745cb4215853a0852136c7570ea20cec34186e8842b18942cf8215060e08bc13643078dce17d42b488e3075d0856312858d066a011410a822f01da04341e991f8842b01143128307278e0c342cf85a10dce3ec40a140c3842208540614265873e2772076c2651e86096c076892a8d7324c449e876312811a662388ba28cf7136433d468b888654b2330c28d2289197e14790b08caf17e48c5452380b6148a323c17921b918e614e86ac8c5711443564627a48e3dba1b6cb3d06d90efe2dd83be876b0a3c1da461f80b62baa30dca81176501fe59e807e8c3307245ad44838d2a120a1c2c1730fb90c6e18d838484873e1412141518eb60542223c44714cd180636886ba8ab315542ac44058a2a10122f9c26f2149178e36a8b028107111c04140378d2e00da1a3c467068d1336266926685db0bb4534457b88c21dda084c5510211157622d873a89ef117431c44b18b8a42b2255c0210d71129e02b888a891b112c2ae4485851a2442241c68b139511de22e8bd4880f01149074037a16e00da1e1c05707850fc6a31860087b309bc9aa91271eae029c7ad43cf93ba26c43e843cd93ca28844f343b9814e24c21d7c2e11d5509ae135912722c90eb611c80d70d8509e613c844885f3100c3308c6107960be21cfc36704650e6e1f48a24870b1c34242869e84db15a42fa89f684433ef423b810c808b01141c28bd108d216bc48b865f0be63f542d5859504420d1c3a1825f079a178a110c65f08d217cc2d78fd5122e16ac2ca91090af64c2488684ab0ef65124110826d04be12c44954385808a197c1bac29d2155058e66d816319910da62a7834d9d9a0d0e2148f14808b0d0c14e80450fa617cc10684510af611a4313862b04fe1c9a106c34d04190d0e14e859f008a15ec1b4834d0686484a1b4c59f008a1f4c2bd820d12e645f4022420d8d1643c44ee41b38366054410694a91cc10d964da8d551abd0d6e19f8d7d1caa068c70a433f936a35740d28d52860711a401983390b6e3d5c02842e19486284c17089e885b73c842148ed484f313344c842439f7a3e3411a421f8036008400f8bf2836706cca738e66841b154c2a58e5e82a3156c246854f1ce9050e1dc8f09190e10b4764414191ea240416d8906825308342a893e68187030c4984111927a25043ae893e8203297c52e87611485030e4a0875f127d01162bd8469008a11547ce923b054e480451b80331bde026c19c80c3249613345ec819926c21a7c194823a818701147ce8a37013648ec22a9201018606640a0888881873e74047809b1bde115490082a7247611a42f9924914ce0764061810126162bfc253830308d200cc19c902f0b6e40f432183df24aa0cc2080c4690e020cfa061c2a708aa17cc5328b590c4d01160a1836908d201142cf814302a2087c080803306724c4c2f9812906ca0444061811922c608b45c993b8818700cc23483390b3e07742d0804b045a2e4c9dc802f033a262c24f803f01da232446c88b1119e23441ad80c2825301140a18151020204a41ba421f880e00cc2ee804a8253087c08c8033048642840948483070a02f2121c59f0066406c1958278843f00cc80d84690672167c2bd85f3009609741168b93043e0674121802f0e3e005430f8355133a04fc387421f843e0f648d793b886eb05440808a32867f11a401983391bde005427b920082a304040a1804502a200cc2cf832b067e08c42f9801506ea0e162348033067226b44ce4375817a1a543dd4151828605441b4c469073505460a18151009209e614e823282a3050c13c8101006601142cf857b02a206740fc8213048637bc21f801521420cc4436845882a311a401983390be60a745c9823304d6005481790a10662120c50b845929c24d84268838502a10cc623480330672014485080ed277104461fe9091022109e698991f3014d04060a1846900660ce48108100848711a401983391bde25ea0ddc33107e1051e0698232828701142d0898c81df09e448f406b80d60ebc48683b111f501ae46488c5075a236a022c14300660dd434c806b26260e7c3e8804501de067400a813f13b903be019836906561a0c2f991ff0f7600cc1b487852822043c234833914c6191c0dd8367079e)) (q (ReplayFast.packedGroup 6 0xcea1e7ce41008a359c0d5840319c20dd44eb853107610efe02280850a9e0824060806f072a0114042854f04120304037873708a21d6c1df82a507250efe39b854f0eb632d467381ab07d60c241d894290a62275a1d8c9df2362293a169c29f05a610ac636439b9c9a116c6ba829f035640248c981571c1a2c2c25e87e2873301cc022842b20890aee0838b2880df11446898e5b1d2a4a6c1528c791522374408387d51c36062c03780931b0600940b7865a818308242a780850eb601142b680c105760d9c1bac40319c2290a1b3c045072a393215dc54f0eb60aec1ba433b8a9e1d6c19d8e411d2a1cdc67083088677153c3ad82bb06ce344a060c54f0eb60cec15d845b0a9e03047598d751c9a06ac23a88330fce26e2060c3990a9e22bc060439999e64a6c1b8433b8a9e07ac3ad833b0e6e297c3ab8751278e0f7434189d909060d6a1bac54f1a560d9e0498930818310ac1b3929b1a6a32f40d58177018226e21b3c45b0a9e301c64d8c2107d605dc22a82a50972015c0d5917b03e50cee22d8d831a263b6c72d8e9503564a6c63c90b50f7a1f944dc420988b6153c042804504120cec1b38395003e0dd21b3c54f008a025c1ca8366821b11ac01c873708b6153c0864367803e116c1b383718856317a19dc20908b6153c022833b1d2a1cdc1b8433b88b6153c0428045012e0cec1cac73708b6153c1b8c03908d611d4086c829021a4d7441082a90b4e406429584268677396c63c801706cd0826104808506760dc439b845108b6153c3ad804508ea20ac3d68a8705160e4e28f94b086e30214104833b0e6e016c2a7875b008a0dc46b38e41014e0ee41c8c1ab29790dc639b845108b6153c042875b06e211d441588330f5a1f9c800921d1a8e05cc58581a120b60d6a1b8c05b08b601146ae8b5108ea20a43f68dfb0546147c4a080a30cf2277484c88888677153c022837106750dd61b38e4c86e3007c22d854f008a39c41b3c17326c90cee22d8e5b1b0611d40d5817315550af690e81731f8908262a780850eb601142b6820905771cdc52f83090b223f4451e839114b9082610480451da63aa4022809728c10826042845b0a9e0114104801f070a4d92104c45b1cb6360c76d9353035605d455540c19082423a042c375010a0304265926081830bbc042c08506ea03042df82091d823bcc68c801f02fe470474d828d00c61ecc40695270cc108261ba80c1010a011410482bb037a16fc215945f18010aee0228375010a030410481bd057610aca2f8c948577007c2aa871702fe08d2104c5bf1a1a3b5c43c8e912716224410440c1810a0dd40608ec11c420aec1ca8d1885773bcc38b875b23823a6c14685f5118d03060428375008a030415d83951a5d0aee06082bd072a38dc15d8cde857b3dc469d42bb89761e22060c75b00b638dc06083e9051a01843d987ad201a20ac17382a904123c64960842b0f3602543cf4209a61a4fcc76b40c18412030415d91c11d590aee22e801f05d9082602d8e371d223b5c04b8717041108860b493648183470475c408586760af4228839305760b64042873706ea1d6c02281850b7e21643f8929f137e0fa4527836707960ffc51a83710442256c0608cc684430114146829d04410cee15e82ef88a218e215ec2bb010a0fa415e83930e6e0dd43ad804505de16fc517856906110bbe39b82ef072a345a177c54b272e226c83d908f14764b2c47342bd87260aec042873706ea1d6c02282bd05de1d5c2c894290ea23f4419d91470d060cac1cd42ef851a0a7450f42bd87d21cdc02282bd0b22277215ec05b147626fc527821112810aee042837523823a5a086c46b0072153c2308737106220a49ae88731042169c89a8427087247ba042c0850eb60114086845105761644a8e94291fa2147c311823107350aee04283930a9e1cdc52f8941043a0fa4527410d86ea1d6c022810d0eae4f1c0e39018821b0af41c94085810a0dd47b8839919f5021608680848443147c50f410d808a0dd41c987370eb60efc1e7873708c2153c1d88a95053a11444ee92790c7206ec381899d28710216177804506ea0e4c39b84610a9e0ec43ad83bf021a0a2c4e38c67012a021415d410d87260dd43ad8045057a1d5c2c894290ea23f449e38349038e1a0c34990ab0c4a04342dc8b3f044231ac11785c0877f0e4c39b83750eb6011415183be85df01141ba83930e6e11842a783b10eb60bbc8e08c63079f025414e83ce810b1d5c9e381c701090f3e228851f12810ec600b847526ca20ac41887ad104a017c1d2c3b1074a1dca177c0450eb60dd41c987370a9e4704747871705dd0efe04c894128524f1c18543ab8612297c1f08fd10c5a238a1c9c2f307260dd4022845b0a9e0eac2a7845b075e3dc469543af88ea20ac3d68b0487570fa47b88d13051a11d441588310f5a403482692cd05d231e433e8dd0873f05fc7cf4399a3820dd21cac091232d0e4e1ba804523823aa219ac28d06690dd63ad860524a601aa19ad0fd150d0c363b3875f07750c2652f942914850c1e1f9904c85e7011477742ef8ad229747e88a5e85db155486642bd8eb6153c39b82bb8ad2297a077c0ef130227e41ca89fe81df03bc1d58399144d03be4c783931311030e4e880c30ede1d9c53840c393a2293c3b18a4a80d7030c022806b13ba0a747da870307a6) (q (ReplayFast.packedGroup 6 0xa44378857d0bca169c082886f10ea1eb43e08fde873702c404a879f111a20d45c782cd059250fa098cea31e2e39ac77483cf073604c41f680a907df4a9c0ec8e3d11d50fb614793191b263c64159826f27561fdc3fa8fed104649dc8958104879f3c5c77483cf02610f761598104879f15ac4c983c9851e0a6c50943bf81520eae2b5899312610e6e0588ecd20be04c213ec44f08d6378c7a48039084616b459585e30e0211ec2d88271143215ac25a8ac70f3104c67518ee907363cec0988d3d17ca2f9c742827d1b4a117c9f18f2f29ca3b7c543842b0f661eac652900d10e61edc98c82411e7909f61cd8ee91d0a2fa469e813103d602c423580391dbe207c79e845d27c63cbc1d5885501564c5c3cf827d12010ee620b9319075f4abc20a439b87360ebc05395390763513c76643af81623b321cdd4e507350eae0f5844b082a123c20b859711aa20d423590b9262d0e6e77483371dd2466405581eb106a11ac01c8b2b276e2234a7d85b101fa4b8c372859b04be17aa19bc56b13260ee2120c2910bde0acc23286f103da3dac44792a9271e18dc1208573004e0f2419b4395820e22f21c8c0c90f9613b21b8c469067701d483a42f38f820f0a177c01f0522502c8c7426d889a105c95791dc81271d6c52e809304da1d743778a5a857715bc049c75b14be50a47e8809284db1d6c080809384da238a037c75b010a01bc049830905de0aec1798f4685770aec73042ef86120cec17982ee8613024c03780850eb60c247308d191d360fb41468403053a281215dc1b305750c2604980850eb60c2419d82ef0996100c670891f24c2029a177c2ef06750d9e0b98394867702143ad856d0612156c1ba809380de021419d845106e20a9454883671cc2375c1f592871cc205bc94d8c81020e01147808e21072207bc73081a10346024c6c543918fc21edc1c892851b150d9e1b8833b08a201bc022830907364a1c1528a9125360fac55a83670ab6271441987e703e606842158c470346306c049c09311190d9e94d8366873701bc766437180de0dc4774439188ca4a221b8c33b00de01141b8830907220e6c0b9816f199a02d4215888918010e6e0378309008a0cec1b8839107363c621c8c3eb0ab6343476e8173138a2bb4419801d0fce372ca188b2486e301bc04280451cd6156c1f5837107220e6c0b9815d19bd0e6e1ca8d248733156c0d18c9f13890e5600f8aec872334ec71f8b390f621f9459281a1034651d46d1437187d6156c6868edd126a2bb44e28017106631d43f3809706b62c921b3c42b19450cee18480850eb615b40d983eb14861bac4984309810a01bc73542f3853e062c804406f80de021419d836705e61d6c67087370aa601142b7830886cf0d9c228833b0aa601bc042875b008a0fac1b8929b054a0e4439b928508a20a945489287008a43441b281d907360e621c8ca91190a37740b7839086e34704022806f06760d9c1b88085072a1cdc1f585530eb60c241d5829908a2011428f83b1034206ac82d8cb715f626fc28181ba875701141ca87370eb637e41b281d905320e6e228851f12da140ca04439986ca07641cc942913a90e661b281d913b50e561f585531a3e05cc15e8d8f012e321498f87b10fca2c940fb81a1034a041c713905b1bb90dc63ad80850ade01bc19d875b0aa60114763873707d60c221b3c33b0aa602143ad856d06ea0cec03783eb010a1d6c2b68553008a0dc422a82a50a3e0d9c77c873714924ab46c481ab2362276a1b3c75b008a0fac2a9836702ee4a6c0228c8507230e4c9568d8e86e30dc419d806f1dce0e4423087370aa612e40bb908f107e212441087b50a5206ac8e08177263e32da1c8c553008a3be468f84b902ee1c5c4134371867601bc042875b0ada011475f837102ee0e4494d8c6f07264ab46bb439383564f6c92c8b0a87233afc0bb8d07211e21243f3921d238235da1b8c5530eb63a2c76383ed06cf1cdc184433b810a01bc72e43198ade0dd2169c75b057715b41ba4209aa3a1d443838448818320c44148873104215ea037c085018201bc22a82d90a9e1d6c104840307d2290c2fc829f2476140c314420985b21d6c2b68403063103060378085008a030416c854f0eb615bc3ad83748183116c2a7820905760ebc0608cf28577153c0608e5a84130b6422d854f0eb6029c104847510561eb45828cf319621cdc1598941278e241a104cce71aba396c14682b3169a4b02060c10d258101be042875b008a0824060806f05760e4419d836708a20114169436786ce11443ad804507361cdc2018ce1149e1644a8e8fd10a3e188c11883aa86cf0d9c0228e4d1ab60a7c39b84510eb6147c1b88a1e87231d6c0228d050e6e0e4c1ca8ce51966029c1c842bb85764ab4042820900de0aec1cc875b008a0cee39b856f07250aee03780c108a2153c042875b008a0cec152851f26020aea1b8c54f08b611d439b88311052209441083a5266e26fc0c58dfa85770a94548929b08b6153c1b88475105220cc3db87e707d60efc61082bb1a9d0efe0d593db161605bc61c433b81820824042833a87570fac51243938a9e1d6c1d5433b85321d6c2a7804506761cdc22883928677116c2a78cf3197a11d4aa581ab1066008c3f38b0b02de0574667922d19c501be06082090a9e02143ad804500de1cdc1df83cf0ade) (ReplayFast.packedGroup 6 0x154462a46a78896116c00b88c3085e4174402464f802e230a326c54917a5039e0738d2d0112039c0988c930522116c08e80170c9a1ecc461886910e617d45e78bcd0c9e366c1e78f27047a1d52327cbcd0d7609c4793464d885e3c822dfcb2b27fe40620dbd3490e2212c2073c0e7011204c42cd94e520ba2ed421e843f083202941f988a5114606dc1cbcd231a5617bc28941b790ee116c148839708fa11d441595250f5a16c403081570a46191c0db929d1c9d11f62a48c88872f116c08e80170f5a230c808882b079e3f9a073c08901ce0e5c5fe94cf072f0e5c148856708962a8c55388f7185e4b343d98869226e15f493b837119210e5e148844b023a1ecc434842f226e15f493b83711e3d039e0448131072e151c23e8d230a8e11f45fe854708fa116c2a38475106221cc80680e7014a349c129828f12020ba447a822b0e32242c1d08f9e81cf11ac01c80e726ae00541548459084e169c0828d2a88fb116c23a882b0f5a0a448268c8908b6118623a840590561eb49c54397811204c41cb854912622ed4052439796ba32221c4c17d1f3d0d660199434842710f420a408981123bb20e3c44f053641d4928808281cf11a401c83888113022407386c7080a31f404480e7051e101423081c71df61cbc38c829b1439071e0e381fb889e0a6c83e82131f29071e77581c7051e113c129829b20fa3e5492889e3010608445a2870e838f02442df8fa308d600e48c4879f111a53ec9ad81fb0386071c00a8459017a109c34a864f2139071e22786a708fa4274326875881cf34540988089080a039c147844b038e321c54f8a9d15362a642b388f7185a00740bc80630f661eac80688730f6e0d641b88c15048232121acca9b153e23dc6168179051e007403187af0f8e1ecc434844b00720b5400a8c85015a17bc9a492ff0e22122453b80c918820e5c1ac41c788c2022420280e7051e112c08e87ab0f6e071c0528ef10ace0dc438f8d8d230a3c1a38fc253220223d41f0870f8f063e2a0e3c46101121014073828f1de24e2441a844b0ace23dc7758567007211ac12991011f060f841549019244a47640e3917312ee0cec7c540e7880a31f468a8ee7023a1ec47ba87b310d214aa070c45901c2039a295c17f0a550f260bf83c8880b0224230844487934d8c5b141178552045a044ce5d01120f24202871f0e1e125c092862d051e0a6c4a9471f9f2e049431688bc8e1f02244d984050792113c054883508d64e248a1858f222e0a3c1f386d1024a18b44a9895500ca27d428887870a151b468a189b30b1e445c22781931f22480c478440582620f245da80a90da10f26044844f08c204c46f78033082e10548e4840507922d54444829b20fa035423f812d296d10162278417273a00cc801828f0d8608b400a952108b2170c96990a1125d0f262b5840507911bbe22784171f2a08b48b146d18ad61b42361d19306ca07644e6462b851e284a2e0c1d913b1022623081310e1e345405580890b82125c3154089852202ac48085c12286112c39186ef0afa163c47a80890d86398c1298c528d873bac1298c1503561bc44758d4d1909022641a846b007202249c48015222e11642248579084d17062e086c28e1f1c3c2259137082a2ed4053851f255d1c3e098856b0b8224c4386cbb5014d1c1e20c9163045a2402377c22d08351bae2be91368dd3112c20a46d18b8224c2089c4b902ea15340894145828a0052367cfa3073519e69c4827c88c3417c2304153870e054a230d1990262166c20c83f329ca19e45fd8d1f1a2e11842f784b9176a029465b88a3114a4ad48c246c381562c0233ccc7d176a19e235dc46b106a215498b93b70b5a169c01c927725d615f415482df23b24d5c4e4467d8f561edc3d98873201a176233cc11d0f561edc3d98873201a176458d86d50d3a08f48a882a92416361a070cfb701c119862f788a524b5196e3888a768c5b50bc63e462b824a22f4a388c7c8bf706cc49845dd83562cea2eccb99173a361c1208eee85d700cc2ee85d905d6105a2e0c4051cb913c627883ae8297052c00a452ba88a14b458741319dd204c429585c085ab11ac01c85ff109e0e2483a82d522090e2642782d11bfa41fc39f91f7071115ee2fd91748ae70a3c14d8900826304c42b943ef8bfe443a098c3ef0262111601988891bde116485092d308421b4c21e8445082e10542ba85a327ee3e1c42f847f0d3e5484144834f070e046c05e43ef87de15ca1fac1d913d627321f7cee907ea04c42bd8bb501520fbc1d54623806624822bdc44f082e105401981eb177215ea2e0c1311e2915ee444845908fe10948508f8729bd0fd61fa85739dd204c41a64531890a172c9d743f59dd204c41fa8f150a5710bc64543f59dd20fd41d7cbb5014e0cdc22583af226d0fd61fa8073014e0cdc28fc0332306400c252d08d21410fd66c98471165641bc81742fd9f6e1062098cea307ea0bf409883ff0761120e8d393bd09490ffe04d953884ef116413b43f5a0be0bf21f9c5af08d2475458d439ba7123d246f18b2b0b0e04b42f142fd9e2e0e6c1d88ee9176a364c69283cf05223c642d78469103e2c6c584887700461a7411e875522a20aa425182fd0dca52fa1f6c2e5164e04121cdcf171dd204c48cc839b07da364a1e7c1ed049e0f3a1f6d31904de3c6469283cf8566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c0be898083fb04c413e815300560194327854903fa4d4c414829b0f6e1524141800d114a22bc453821d11520b743708d7883fb0244446893103fa4632141cd7905364d4c41487b7097214042f6828321ca0aa447c86e10046009400a8c3f027e02d4147898102fa30aa327c09b0a7b229429e45e9894e4dec72d45dd9c72386a239d39d2632360a1d5d3191da5054e13e813100ca02c42398153075617a42ee4607a7f641cc91694208bd309bc9fd90730b3254841d992708bbb17742148d9c8bbb10a422d8e77037206ac41487b701e601ec84d8f3082a711cc13e806502a610ac644459788523c3229ec8a30a260a6c8c6890102ae18247cf447384fa04c42398065016214f49a98829097210242cb85ab8856305a2cbc7b708b6140425385ed212a0aa43708023004a005464884590b0f11a4a0e453d80561d02239c27d02620194239853d04de4c642c383b320e5161e9a9882b1fda41ec22d937b28324cc46dd453d88b60a3c6658b8088e74d4c415907b013600cc1ff842921164cc46f243ab936e0eaa16ac72f127d09f60158ebd1dce107c13e8131097202c416a8065210631f41798eef0bfe11a42d7847310a24392239d0970bfe11a42d782cf0b56207c5848e0104be1b942f442f388120bcc8c2427d80ca0b54015827d085a3baa13ec29b1906160413e441f8162361a13bc41f161209da16ac02b05aa3af213ec28f0e32286c13e8a1c871305f442242d59dce02c4032802b02620b5414787190712357c91a817707ce2cec423884303420d94434880d102650641db8d8f06fa4c645a08d8d1a92160437d43898972102402b84630bba50ac73293191cc61604a22886110ca478c40988891bf61bec05a8db285ab026c1ff87191dd6160449b893f04fb427c29e4153813615ca032c3891a46054c1c482d5016201940989353105212e422d871f26a620ac7f6931904fa349a1c4c2d502a60194098845b052210a400f8a8711861ecc3d58549201a21cc3db80b1071210166c88f11175a2ec41204389a6323c3216ac15300ca04c401582d51a164d4c41484b90a9200cc22d8405196a129c68984690bfe1b640d78cd7245a33145038388880b342c9a988290a9210148428d130bde15ac45788ad0a25101656b8473012a344c451866085ab0194098802b05a9054e032802b08ae04c40a99511080a161c2158bfe8b0f228c20485130bda15243a08397126211a42d791410ca61a2c3bc84f18e3224fa202c45b003e10ac23e88c282a70194015813102a6029445188a505aa342c65a8bf90a9212e49a98513004a1bdc41485ed1a261edc37082a922a21d0216acecb080a4d4a0a9c02b1a1204c4032845b0056115c0a982d50f1e193c63942d58522116c2a493e31186005c62841539d96015422d85490972230c00380170dee0b5463c406580ca00ac0a993191d7a02c468a82910cfa2a1a1dfc4f1094d054e032802b02623af405881531a3632dc68b858111120efc05a858710c251122c3ccd9147622721dfcd17198e122c122c8010df5054e0198ee705222a1c3d988690f56054c1229497077e48b471143bf85222a1c3d9886904f9091613e8d8c82a712e41488a870f623dd43d988690f5610240a98501048a376413ec581288909160bd92390916181a0a9cd8d0b023f6a032c065005604c40a98d15048a463c3d987ab201a21cc3db8c7d1b0e1764231953d2069054e01580b11d790226231875080cb25e4015c02b0112417c2278417082a1afc37780330c56400c8e4928303160194311899925a642842dc40d58066035400a40898eba0222073c4970da10226098808901ce494c015875902a61a9c1df856b24a609f41ba8e8882a7378c1f986cf1e1e12247a485870b2e3fec9a9815710521edc3b084930e762ae460f8cab22720acc47c815318951d863678f0f1bc612247fd935310521edc39d817d186d1cee39d91851b2d0ebe7fc92b7136500ae01594e500561d840739253011211141d787738896105424784170d7e2354234887725551d962a88e6e8ec300ac3aed4e50eb302240738755991e1cb62178f1c80571cb48cc802a8ea715242a88e788057039c78780890ea61cb40158130866f2d84850402b89721524019845b26a620a4410833700560eba3a9c4450e591d4600b91cc8e770fcc791472d8112039c396813108b611d441587ad0e7634cc64c873f851a413239dd38b1a511cb604480e702621a9e2a48f0e83f706ac83e8157215d039e0fd80e70d4e539422784152006105c35f803311120a6c22c899913464b4a353c0e703f618ae227841506b2105c35f888920fa035425040038006001c28943a387520e8c4c444f1911e148495441fb81ce2ed459b80e7089e54c4073844f20ba022409884f1053607ec31544e1a88a138472444f18a922d7423e4395867a0b5a073c0e70d4e0e54044872d09e2029c19b851f075d13c60f5883509e2348a396c4d9176a0cda383d4db03711a9e148839501ce00cc39680a724ae458c3838901045a3edc35384168e5b039c0448395210a0eba1cac39501cd1c9ea8482fc8e3f32e42538d2a8e1f2b9c69546a7887a10821cad1990889039e04480e70d4e2ff467580ab0756400c092839519911a9e04480e701560eac09886a70522116c35d847510561eb4030900329451b1e8018c2e8d77) (ReplayFast.packedGroup 6 0x4bc1ce8e8d19f612fc22588d50066105420b848f088a0e8c1c78d6a8747112c2b3818514ee4db438e84b522720e7e3698424825f33ec0978e9684fb00ac09881fb19f609f4260438f82a6381213ec293150e1ecc4348429003e102475293191d52157493b85a70afa09bc2f241fb80563a5a097c0491d4101968dc8ea880931c641cf402b805601240328ed0823f041c6e3406584fa047c015804903f604c4032812f071e0e8c7288551037220cc3f385e910561f5c6348157032600e400a80ad24ca4dfc6d345e9a68230fa1d1c12f238601921c7c0a923860e8a13ec0652a6604be098802b0092047c0fd812f04fa019219fc5a7276d09f60558d11067e09f41c781cd0f5a20ac0dc8e5084fb339c0dc83e704fa1e7a1c7c8a5071e01843d6882b0372314401c93b7002e403c2d3855d1cb50e3e480879f055209ec59089150d161ecc806838f05cd0cfe1d182dd0bd2339c5fc833f196917a6345864f0f661eac2a8900d10e61edc5a78b4b18a23574120932d085e396c15491531cad04be5da811f009200ac03281310bd202940c288d7025e430c684435ba01a21cc3db8240825f132c0c2936d155e04bc05a922d007a412208fc065023e114c5a48065023e448c024802b0d4e07641ad828f05362732353c0652386047a327c2910c9d198614892cc866f4ee4181411f83f604c422d804900ca00ac68883370cc2047c2908475105620cc3d687e7039a335c9a08ce6839b24d4030411f805a07ac688845b0996148423a882b106220cc3d6900d0fce20d4353818920b602d494e81cd023e42fa353c46b0d16339c66293ab02de1aca345d2cd298236c2330c3370056012468881fb0262116c03280a707460b74290847510661f9c3278cb519ce33140d5938c8c9f116c23a88290f6e20ac3d688c3259a00046d8924f1a8d0cde015804903f612fc19b45e99a1238440a98d78866f342419b853d9af23b4c37881ed079e172c767433780660cda290c5511ca1107e9548521094d0e8e0ec835b11d50b7629e905a83f700ac0248ebc82a71fb43d58b0c8093054c024802b176d054e0248f3f0092054c032813105ba07ec1d1826f026201940a9804905ba03648b143a382a60124a3541fb8eca114c22d847510661f9c0fd8e6e85bb448ca35826f0a2e458c08d820b043207fc6948de7111205e422c89a71efa259a100c55105b90126032804908a60804a99895c8743303c0d28c0c840308040a9804901622c6413780330a2e4c641b2907307663f3a1b2c26f0c0d0806098806501620124147829b2246464c0a6c1d9136a2732024c13102a601240a6820120d90cfe012954a8403116c00f88c308561aea0a6c15301620124098814d1972116c00f88c30aa235820a6c04901b254e40a980490262243c06c82910852007c4769539100901260a68153016216ac0a68153016201946cd80b11972159c1488429003e017c3d988691b2a4c64a9c85171b32046c10594370092085c9a48dab074626520a6c153029a54440328131051e41b400f805f08561eac55387ed188606144e088d702f230ba0b1c3cf1e4d05360a9813100ca05340b1828f1a5a007c47685470401058e2b38201067e243c28b9539041607fc66d81af02c6259a19fc11b05e508061488429003e017c3d581bf0a2e54e408d820b067d06fe3f68e2e829b054c0988065051e0534696828f030a10a400f88ed1e422f3c2a389c1067d05362b38185037e046ca1b804911ae24c4485814d04020e8448f40498066046c0c28567286e2abc0ff8049042e447c63082390f2e02ec4e991c92279053688f88eb08b205320dfc45b05e606fc8c142f38a2e243a13ec2a9273106fe2b3818509964db4557801f00be1ecc3d5900d0f6e0bcc0d081bf040a01dc3cb827c85e7061488f822320264afa13ed3b9004601420a9ceed083e04c40a982f3016226dc13e813100ca054c17989b706ca02c440b89b71cba33741f3853d0c5a51cc45b453d899606240ef43659cba06ac82d862d11650bce098806502a6107c058836508a60a3c179907c8a2f09bca9045019bb24c646ee436581620d9405880d90a02036472e81ab111204ec475450184fa00cc280922d219d14062658fab0e6602e47ff43659a2a1b7c72e42f383160d940ec90d90d8509f60ec836511d5054e77880b11b0e0194a99813100ca09f40a995111a2a159c148801f00be1eac3db8c7d05e6482c154850085e700942f782f305664dcc28b89308a03454c777427d85f6054e0a9806504fa02c4148801f00be1ecc3d5900d10e61edc98c85d8867f09bca909437111208e422c857d041e52740d8415380ca054c13ed1231a29054e00f918f0f6621a47758291006651a419b8eee80cb00ac0328ed100ca3c3c032802b176e02c40328d9704fa04c40a9854900ca51ac98c8e6f067e4b04791433f835620cc3f3936a85bb2bd4960427d82a6019413e8ac883fb07f46f342838066422c24f8acb124d09f6098815300ca00ac019854908523c74137953900a2046c10c849f1596295a0fec6891c61054e77680658056054c765815304fa00ac032813103fa0a0c9a9882b1fda116c29e80a9222a0a3c66594191cb50a0e141808f0a790a0e22d828326f63572141c88900660a6c9a988290972152422d85e90bfe11a487286d903560cfc916813f1b62)) (q (ReplayFast.packedGroup 6 0x7b40e58f108013014c035800924a64fd42b28fad023600cc233902f2a42108419c82470966072c81193f7082e10fc8ad82631e86427c17a4009818e014c035810b051e1c6401984670672489c56f8cb915ba072c0048d2a8217014c072c719271605fc81387b30f6210e44348f7509da14b4a22405380a607f403585650a2a046c05f81e3007e22f4085893080a707f40298ed109b20a0a029c1fd0236031c02982f31a11014e38c828f271605fc81389010f6210e47ba84ed0912468c029822b01c909ae8178f230b5e3c720fec1fd00d6031c01984670672046c28b8def050a13148ad826b00a10a162cb8eca83fb136422b80c7023601ac91381fd00b212ec28b8285068651ac7684343851e1c641a1834d196a344c5698008869b409c2f78ed286871c6414784090686107421487ff1a7d0d0e00f842916fe3c7a0fec4d91f5a046c05f8517050a07f446e8cd72aae386a142c4d9111202cc2b28fad08da1df41a683ef078a0a147e940c79d2e031c04d919706850ea649084208687031c7b6806b018e448c7738e0700660c8447386092246127c1a18ec5051e0a6c50543439ba6008477687191c3a12ec05784ed10864d143e391948643026c0c1923d0382428c034844104f64252063ce97018e345217ac7950f323d349dd82f4818f0ea403580c702ae0c8426292230a510c8606385c500d5031e1d4806b2376031a064c34910bd031e77883a90bd20d0c03583a90bd2489c6c380451dde127c14680610f561ebc3db87c71ed6000400580271dce01ac2b2851503c600fc3048dd30192031c190855f053a2822304cdd309163af22f4c06b0752479475e8ee7051a17a400f8063008a3bbc3d58f550f6e489c6c38f6b0016549c8e745e99f5a38721d4c3a91d2d072e2b2859d0b6e046c7ab820303950ea61d48d148b8b28ec7d68c4e8b8300cc8179137274654249fb8a931309167698c874300661594a9090a10b6e1ac4259902287530ea4778452982ce05e47148fad1bbd0ea61d48eec89ff112c250c48d08290ea603592271b0e01ac250829109fe059c0bc85290bde0acc232838f00f200048c790290f660ea49b445299c4e3eb46ee42eb85d63eca27fc291244e19f403044a19dda01ac1488b3509fe12843d98061161a45cc51d90031c1d12860358291166a1d0c2b2877d08da40340199021094113fe98c806b0e8611b42b28291150e1ecc8068869081a3bac27f8f790e2217b484444ff9dd63af42c082ee89434c642ff83ef12520aa41678f572a42093c8e986b0871f0acc14687b90f7e3fb48068ff326910d3610883c480d7039c035809b232d01ae07391e500d50d0e2268415082e16741ac84a080d713fc0358d0900d6243c0358d14837700b404a8835288101ae25f80e704b20e3c073834d00d611440dd8ed480d701ac1a141bf88be5242035c0e700d6055c0c2931f0f5610a40df8d9480d71814929806b0c0a494c2b38725244645b44e985c50886544c88b434d871e0d342948ea31d1a3a8425c85492a3637042aec11b0a2d14a61a683b9071d0d361c780e70a5209641a64529871e039c294855d0b7b116c6e386db1d9515760228d791d963b4c15988f90d123842294c0e704b20e3c2cb801f08b6152486644ff84b2039a1d1c095276e2cac235879f111a216c24090ba871f12fc0738ef11d2e09641c7845103771c940dd438f9b0e3ba40228eef1dce0acc1c78eeb1d7a0acc1d18e1d2a8a374a1d1cdd30bf20a747df817b247249144ba438f8d1228ec146895f1c390dc6159954486cb05fc2de41fb82fe059c7094131828247fa097cf7f05c5039e073802b1d4d039e1c78131005604bc1b8836503f63a5c9ce8e45073a039c1d181b910561f5c6148dc10faa38121d1c371071e04bc1b2802b03f64e741ce80e7024a39140c5864f129e05bc6e040e788d620d49ce80e683f70e3c097836506e200ac75581fb273a19e41d144c1905641ec91a438f825e0d941b8802b026213046b58e971c8a06ac1c7844f082a4a0c0c584ff0b81139e1d381f2898300ac6b583710ad604c4015812f06ca130472281290356139c054918911d2076440b8b53297204f448487851225139e097862b06c913061b8802b02622dac5b38e431d320ffc6b4436580563a34098802b025e0dc474b80b11ad61304204838f00ae10a41b283b92632381475484bd0ded0d96752803306ca145a1ffc4630a9a12e491a83ff107e17bc8eb43ff835612e491a8177107e21243db882123ae1f9c927937500f614a42f881f300521ce41e3916086e304bc0158eab02623a5c1ff84e71ec215741b88ea10ace3aa46b58609200617a2304c05703223fe4145844f1b86132c53b848f26da1c4425a93fd10c221a43db883124e64b0428e851911564d421b8c44f06e23a822f4cd6b1b822e0c70244e7826200ac0978e9707fe15742f48de309120fcc38c854909ce3dd4754882f258117a69378e968abb3db463243ff80560ffc74b84c11d190ffe015812f1d2e0ffc1dcd1a51d190e3e2a88e44800705d42a8845b27c64d947cf8609000509f68c1803326320ee421e8727084104be0158eab026209f40978e97071e17a42ae464f9c8a31940838dc08bd30e742f4844b082a1dcc20b870d255d17a667b87071c810e3e1c7812f1d2e157674694e507473a942178c64871f) (q (ReplayFast.packedGroup 6 0x9bc95e92530eb6151c2aa854f1e1e2f1478b85172632458c2338121041607fc817820f20e216b42d884af253e0f644e483da81830acc060413380d600240998d11039607b45698ad5263206ec6898cb50b9a51b20f6c06b039604cc98c880f0a79072e0998d0900d604cc6888009039612fc6bc41cb8e2a0fa422f81cb118611d4000801d105620c441487ad1fda403441287b7161a4e2c30982e90eea01dc2e481a11b9a385c82d8ed883971c541f4855506d23b2c5c38b8b1d9e119c01984210966072c2e581ed018e515c19b41cb8de2072c917413380d6095c14792bd001204cc65c800902660fa438a823f04de145ca9c93190236082c10c8217286e08e4516857d06221c3a11fc0090eb61cbc526893f042e145a099c23f003e00fc476854f079e04ca12bd2bd00d60024147890f0852007c1558a870f6621a480685971b2a23b45de836907d253dc17481cb818e093c0e5423f950e1ecc412900d10d2007c1f4871529ee0ba41739111219240a4127823f118615f42f8854f0bd61b5c3b883c705721fcc39e4133950e1ecc412880d201a1ec400f85bb07d21c5419a82e9219240a411f82af049e15f42bf8583081e10e42f885eb0dae1dc4364873d112a225c40487eb1076095c196832f06ae20f425683b5061a102c099837e8557007c472428382f61c4c8bb89ef0f6210e49d6406b9d2e3bb4035809b0012448c3ad872f229501ae0358eec8397515c181406b80d63af495e8d8680d734540048715051e0fa40e5806b22e601843d98869201a203430982e9077615f4127903680d7002438a83e900d6072c75e818500121c5414783e90eb60cd41778a87056615f42c087b3201a0ba412782830a0205e44ca8fcd04710a0e0c284cb143a24fc526820505f1072e004803f017e3af438a828f07d2007c19a82ef150e40a415482ab0b021ecc2f6900d101a0ba41919093076901ae004875b0e5e072c49f806b0d1228ea0e5c72f189e01ac49f41b785522034085d05306fa197a035c3bd13790026004806b0136465c891809b1e261cbc2788f2480d701ac00484671c0e159404d8321053642044448f4d088e538429d4009801201140358467244e40bc7da8a6d2745031e76984291e3d00260858009018e01ac7558467036e080c8ad846700661084259833916de072c44441b78066119c19c8b6f1d1a10a47528889041e145c81794e10b62134437a410b801201ac08581b724a63c942338033084212cc101833922b600540e5d3b901f64afa0dbc0c70216002403581b71a5a119c01982030672489c2b2915b03960a0c1798ac509fe32ea179c467244e00cc21084af00660ce456f8d2b1a460acc22585c1226e11240ab858f13910a0e9138cb90396119c81785a71a560f74437826b9fda50620dbc06b018e002408581b7244e0394233803306722bf427f8d90839700cc23383392042072a0dbc1b70066119c81783390406169c072826b050619843d9887307ba3cd45f784fe85070a0c6fa426ba18a3c4a0dbc03308ce40bc2d380e504d619843d98873036e0f74142c46706722f2427f8f1084d700cc2338339036e0a0c591826a85071bc40f683cf0afa172c89b8dec84d713fc6f841b78066058e2338421166a188a085c0c700d6042c0b192531da23c942b2803308ce0ce478784c50852456c78e820f084612cc257826a82c7031c0359227036e34b46cd82db2632058a0dbc06b018e042c0db8d091a461314233915b04c700cc233833915be10a4693820f084612cc123c5b104c63d5ca9041b7818e01ac0858009036e3b2c1238e7c84d716c42d68282848f119c9138dc70cc21eac29e87b7166a20448cd83ee836f0a449138429150e1ecc4348247098a119c8ad826b08ce00cc2b2922715fa36541079319084612cc6cc85b1036d09ae262846722b600cc19c8291150e1eac3db87b310e6403421485650842108c25984af04d64c641e785b10b5a2f24141d023096207849be426b977e2eec1208f1f0e8620442ff919b0cb1091e2cb93191b220f3c788410b8012031c03584d908ae042c9298f2509b243cc7688d2909b22b44146856509b2489ca3588190b7615f45e28d970066119c107842304d612cc2d8937120461d1c12787012a821cc2085c4d908ae0024035810b1a5a13641c6872f0e32409c4de85ed27c20672085c06b0aca1364004849f018e115c01984670672042c6848247121e410426881c127c241a4999915b0a821c14259902f04c616c42d690231eae0d54258869f0dca1af41bd424789b206744c590e91335042e2b284d9244e0a44085853d03fb0a442048a870f661eac3d887ad10d23dd441590e11bd205ec2458b0e821711b459a898b00c20f143d983ef07c21fe2004c06b0012042c9fa8ea100123a9c004806b1d563eb428d811b19f61c645b7829300c21ecc43493fd0066119c19c859d1d51042e00480c71d1a046c21485171d4900160b491c7000a46da029c45f24990026035800900a64fd47898f2501ca34b2029c009018e046c28b82da801301ac02993f51f5a046c91380090216494c71d8d3317b6367ca908167051a072c12793711e65042e00480c700d6014c9fa811b244e042c5728ae319760a3c233902f2a42072c2d3824f1a6a0acc1f6410b801201ac02993f502365484127803308ce0ce49138d91175e) (ReplayFast.packedGroup 6 0x6c40048141008e09fc06f8469205e190413f811a8233011c004827f0ce219cc0fe95210232071436985cf048e105c20c843d087e083c8ad8fb6838b00cc81792d309ea084a08dc4450066046c0288469067242842db8565038a12cc3409023082a0354111420b88ce4a3a0fec5d70bb640bc21e841681bf111401990a108d212cc101915b01bd06fe8138439079106c68f2867082c7125ca3240ef82621982074d3b90095011e0b18047013603bc70380e8808f03bc12c804701de16ec67d8ea7003e0194149805f04de22242f787b30f5e145c10b88690f8e040c6e0860d02f2429a077c0ef02c7011c74640f988ba35d2077c0ef0852011c75240ef9d2e011e25f8046819f01841c78fde808f011c067826f001254e428b82170232086407c40cf808e002407780ce81f3082ca1b80f90b9e08e209cc45b037d03e6019902f25a613d489d40ef80122224019827f214203e406f945708b1037e019846906720cda067c27f028219c42b384510bf20a747da8725080e491453682d70b3e16341198351067a445c06f921e808f011c04d8f9d008e026ca9c80ce81d309bc9fd90732842501a067c047013600243388e070361011e25f8046810b117c9a984b9094e20a2023c0471a12011c6bc80cf008e021400480e901de04e40198467067209fc2fc8fb5053a03b411b861704f104e62de8ecc81df03a4067804704b2046c04280330d1207ec063828d277e4dc2074c0cf008e002476886710aba42f4148805f0f661eac80688730f6e2e145c482411da5033e98c8009008e02140a080cf006616f40b18ecc819f00240a08047008a115c019846906721a2408d8ed1052209fc444907503f602b405980b704ba12dc03082570f5603a42db90a1205e40f48458e111eaa07e41088355096a14cc321813906fa0f7a023c0471a4603bc12c80ce81df03bc0238d91003e2ec45d68f0f047e3c42077d319019f011c2cb8084808f021402380cf04b2243a067c047010a0024067841d0ce634a465c8d2b0bde102402b82b3072e34942338263205e456c2d38802819f011c0429319121d011e077825901de0214067826f2632145c08181fd1bce2b2c91c92bb008d08fe148813100bd03be04280cf047e011421480ef1bc908fe0428b19001219c422b8085019e117c132823f0516189a11fc429003e2dc49b285491e6e0a3411f42af9eb24aa2067c2af04b202144878085055e0114146811b0d122c6421480c72a42033c127937084cb0994a3542af8aba0aba11fc17f0e324e2c11f90d684cb05fc813843904c90abe04286890b2e002433885ff0282115c08d808504fe00cc23491410672222425b80830516095c12e80e902ae51ac132c71904ca13b442487b52716243a132c23f121d097605984690bfe0ca419284a320a63d3418d85b30cb9095e05b80b31f261a1406b849d1f12135c7d382390d6a15943a1825d20461e4a11fc40f21910216042809b1f3a08fa0d8d081212e463416781b0847f3b9c776823f010a026c137828f0e32381c32a849f27f6420414d859912c6283211fc0090ce2021404d85ff210242548c683d3031a06c60c190f10d061a4c2d24085801202143ad814104b206c210bc11b2a4106c600480850eb6050498c8672828319dc0228674810b021475e41318f660d6c3d540858012021409881b1016104c668a828d001202140988141036319a47784141950e1eac3db87b310e640342ec8eec8263198c7784085810a02c4022809500120e8c3cf93b708d6110430e82c90b723d4ca5740859a2a0a340a08655010a002433881b10afa04c20a0c085001219c408d81412a4102160228eed0522021432a81b10b023baa042c689008a3b9c51d8a870f623dd43d988691dda2c3c207944480d721a4a22400980124794035400980d60024042846724ea085a118c3e90669085e004806b010a489c022875b1f6a277414e825901da4a7c119824304ca26c47d841ed851a43f403041cb851a00740bc93a88377158c0e08c6107023f8a07dc28d169903be7da829d247203b489f406b81de3a9c077925300d603ec22588d5226e105435f848f29ca00cc22284670672246a07dc06b1eda03bc25f8d971a52002407780fb1e1e04cc22f84608267155478740ff8aaa153c79540fb9dda03be035800901fe04cc5b780fb0e2a03ba07dc44b082a105c019918322c64abc12e90a10daa3edca2b8f5681df112c20a848f082e163c801875b29ca232c8a180fb0e5613f428286010e06030c10b8fcd2a4208b407740fba9ca03ea099c0090e2a01ac07f80090eb604cc49f91430e561c0c37f81bb1262140c27e8723050e08c441c41bb826601ac07f80090eb6539446591430a8e06ec39586fd0d7106ee49f813380121c54004806b01fe1d6ca7288cb2286112c20b857d11aa1d6c14783e9245e093ca90820b0432085c2878fc9018503fe0048a0f00121d6c397806b0066037407dcdef0066103401f8889088a119c07d833908422564a9084b3095e0bac9dc8a6f01fe29ac2d1916f2172133c1c140ff8b8e207407f406b801201ac891875b01361cbc507893e824338e46a9406b82423a9c0908e8d024233ec0358009052610a400f805f0f6621a4a7b8064824304cc768813300d634a495e8009003e365ca35826f024223b4145851722c6086410b82e08243)))) (q (q (ReplayFast.packedGroup 6 0x114704836902d21d2c1bf422188b615241ae801706f608846a8437b86ba005c25c8549004a2c7c0fb8e0a86bb32cc66a906513e50be617c869106af0d5c1ae8cfb1ad6005c022837b103e004c1c181c1166a413c7558ea702ae073a1c1c0451d6e0a4c80f837f836a3aaa1bdc017008a0da459a8eab1d4e0a4c80f4369885e3ad21aec35d0972152422d8469073a17fc1b4881f163616bc01188770952218c410835b0a4e068435b935f1a890da625c8549008a07dc2178eba86bb32cc9a98829004a12e42a4845b08d217fc2178d01163616bc254835b8f6e208403c85250552505a1abd1e505f333ec00b8ea716fe3aa2174c0e7245224c207cc45f01f109ee7da85a1053a185411b41db84f60ffa07ec7b703b501a607e806905d24ab4989806901fa0d5c17c82e886a737ec1618c4a862330141618bf685f33d9417c8c9106b6323c235831128e90be617c883505de0afc1f842f99eca0be41a98c07189a317c6518fe518710d4e1ad835286af01a407e82e919223d94a7a835b29f20d5a1adc2c317ee556c6134357a9ea0d4e23582bf28ea0c446508c37180a09e499142e985d24c4c6484049980e32ac0248ca28667011464842e985d211745ca833323220cb41a6834388ea20ac83d8fed06850d361a68c1e86871f241a1434d98ba16d4625433385d22e547cc832d08ba11d44158fed20f60cca1a1ce391bf50cde9208475105641ec197817d1ff613bc38c8ca0866731543e48c8e865f30cc6139235186d076e0d581db058d0cb62ab8c54865326d41d043238026109a190c54919150c360d1887e85d32ff4aab82eb191d09ce2fc9494848f19b464941db94f2261a07ec069048e0ba49568069048e0ba41ce80fc829311ac01c94fb03b6223207ec0fd05863d94aab8cea81fb3d9426c82f9029251d40d0832101fa34a47378de710fe38c207ecb2b01fa4edc2d88835272619ac186847b04e649b425a4321885e37946938e6d0aae041c7e34311862a46cca65430da726164c34785ea86071c8431241499eca049426c819f0fde11ac26c947503a2264c2b5894d156e0c540a494ca81c7038c4fd955511090be615f8039106a005405b83f085e31a4c8ce42e985d2417c17842f5a582432c19942f185d20bc48c8845d1982535a179c42f1a1d0bc682f82eb0ea90ba61748265178e533a177c49324d10ba61748d2905d70a642fc85a11f6a0bac49242e9978e0ba409042eb85e24522174c45d0e5a05fc8ab82e18f561edc58b42c98f6e47ec81a42b7852606fa13dc7131f3d09e62a4845b0f5620842df424780d24c4c5e38235885e3c7a0fbc2930791073e2aa87130469048e0228d28824310bc6ca40b9808a39ba04cc0451b2d01a66388247013202e495681211f5e117404f82a1279654bc44c80691b0238646e7844102ae009413d41219f5e35e401280570bde027c22e84d9054254bc44c8441229e1eec15486950d061b8424186a10f721edc2be8fed1052182c96084db09be227a05cc099255a39441ce8099048e02e426c893b073a048448c8d811aa6115425d87891b0a19b431c41218aae4b04415907b024253ac19984891fda0d4c2be85ef10520b1c13c8b2f039e0aa40919095054208ec93483292171048e22e85ef0aae4b0441888730c6a20cc3f3882d0f5220a43db882b0f8a048c6bc81cf29d64bdc9ba82b503ee369a05cd2ad1ca202e415b871b1da10ade6bc80b91da2371c0128171020e4a4c15c8ecc81734ab405c413f88ba0b2205cc45d0172073c1708e51030e055c15b82b5055217bc22e8557270220ac4188829105a20cc83d8fed0f8a21cc3db87a90fce18d49ba81f716220d4c2be829705024de409f80150076096c9fd41f7804a0064083916b008607dc217835c85c337fc0e7c02505c102e657b8d5d0542155c9c081770e3220ac7cf907b1fda35f41a9857d26f2452412d81cf017217847fa42e188ba1b843db882905934e0472842c78972475a15cc4550bf24f8213dc4bb174d09e672a8d7d29d63852131c1650d49026604c8d0918e2091c1318269290e09e2131c2470572098c0bf91570f561edc13d42b985720b1c16191c116f10b1e15c874123824bb43d88f750aae09c401c8ee5245a177215ccf651ca1098e00b842f04c502666848099048e31c40bf91570f561edc13c827b0cd6095a13dc42f1afe47ec99642799da2099600b8b7e84c72dfc7704247a6263b4a04cc09908ba091c13194cd1855098e2ab845d02fe005c9b2425784d2121c0879324848f091c7b28c50848f026400b8f6523822dfc72c40998132155c1238c2b18f24c8c01c8045058e1ec47a58c771eea068491a8cbf04ad091e04c931325da1ec43f28557284a374204cc099048e40ec6284247858e05fc8ab87ab1eaa2084123845b0a9216fa123c2c7207640646d886191ca902666e88e5b013221e4123425da2be1eaa12bd3230f621f9443f8f5d187d091e70d89ed1119088e0a0856d0bf5086622a85f9053e2fac314857d0e224ce42084217a8320acc43587fb2755084e3ad81b58cc6039a0d8c02d245904660e8811904f645c20a3c02700160f8c3d087df036a12ec82391ce82370a341478d1c805f27741c3802f133a4ee48ff411989a2273a06fc2a724763ed47df80ed14da06640a38fba80130024023923326320462004c0470012) (ReplayFast.packedGroup 6 0x10345db82ad20d9032e2a480ca848f0fc49e5824684af19ac184424780a641b412383b5191205fc029931f0f5a20ac9a9944e848f014c1da83f1080e41b4644804519223eb4323931f0f5a20ac28682fb048e095a203c05307e20bec33585950cad0fee98f87b11eea20648f484ec87e30ed463243ef830648ea1f6c7430cc6194a1f1c45f08b62be21efc67312610f6e7da87d1064a4e821ecc45d08b63ae21e7cfb505ee18e2139c45104e50f1e5b68d2a878b119c22a85f717d6161435443bd896e1aa21dac42b00a50b7e02b851280d3450c234844b0bfe41d426482de80a701a40298c6480ff01fc7ce405380d2014c74643af8bf23ed47c3840687470a744ee8f7301060e048fe43a1a0fa4f44839439f821a039a0acc835007211c4225930728aa056432586a280eb00e42ff82d1201e36f46fe80ab00ea05045144361853a101a0e1c44b0f3e406405581c3040e07e41b0850a872f0aa419f4369889e41f414d955085bf131c88b916f22e90a062258b1b0daa105486083f280a7014c03494e524dd04d61f993f080a701a40298ea080d304d40348c70828b12f46214135a62604d41ce805300d232240a28281191e2a9c272428199223ea494882a12326450c350844f24fe15f462a930302ae450ca728aa7182e310c0d183110a8e1aec645846705be12347c3850905024cf41cb43118bde4b040f8882b10663fb43f384e70c15051609a805300d20e8c6444135a626014c0348c89026a051460b416185264b3209ac39d00d2014c64481610269078662a8aed192504d60f08bfd026a117c64791bb062107865fe8135207230bc0f08c8b003a117c647829906d2324c2a7817926c907868dd875482c301cc1ce806900a6322409a816101462ff422f81e1062330bc00e825b29464d920f0c295154e078212dc6bb191505861ce813517fa324408b8161030a132c9b6829526f230bc553817904b60a4c869914882c3322c62184bd035e058461742f397e20c446034135817e1b1a08fc47d192901a69898068818b2f64177835c80d301a4956806900a60bcc765954d1af2114c22f91251ca2047c150927f2326055c6e38e110032068c94480af0f721ef43e287d70fca0314a6c8134871b027ca2642f387420e3482f839f07460a848c982f31a96364c3ea8d568747113c5c8438d87420e347888d9125864b0441487b727b63c2a1d0d05f16ba119c1509193073e18841798120873f4494a6b439788ce0fc450084af0a890e3e6f1844f03163cb449692c725d213ec00989fc871b46447344069a62601a2191c44b20b10c562359475062a46cc7b942738e4a19b41394069864601a43a0434196ea4522191c05300d23b4c76583230cd646ec184921b1da90c8e6848ed104d20c8c8a4406980d2014c1a0438388ba4f7a1b0c48f21b50d061a08145828a112c23582bf28ea4a3c4298a0086830d048e08f0e86833c441618340828b00e415f94751eca051450043419eca39a219fc7b310e60cfc08243238afa0a4c1b0406980a60c8c03441e1a2865394262844b08ce42ec0f082de86470e7408b838285bf13142258467091a246c2578323099907867a1885b04660774182411788ce21dc2258467094101a602980690706045c21794e51b29054e225849722aa467c2884117871a0e0c08b8f190bde0a4c37592d4822f04e408b80a302a60094aa58e7082a70094aa5801700aa10bc8018e6d1b6a0d044a2936522ae493473987ab0a322d7a08bc39d022e04e40128017089608d48018bcb1bd20a4c0a9885502f223b4719924d0a8e153c0c292f926da1474793848f096a19bc4d04117873a17bc00b844b022e0a4c0a988ed2052151c2a7871114ee38d208bc38f0bde005c2b383fb0cde07843cb8293209a4b5481487ab0afa1c443db82df0f2a4cb42c88116871f0e3c21790031e4225146f2438f8bde005c2258567085e400c6f28631052638bc32d9028871b0e0ca7294ce87072f1c5ae437f8daa0e7a1b4c66d106d05266d68cef0a9e33d2034c2eb178e1d52029c06900a63192086c10d1389014e02980691d19014e034814900a50d76931916f093615ec8bc414986ba0da45b4814881a70054069877f01ae0eba1b4c35d28ce05221aecf61029200e480b835c85f311ac01c879f203247640e181ff05f10d760a482d102920114235922506b90c76682810d19fd052693793b70b5a2cac23584d9073a0da407c92330292113c7a48de30bc61c04947839b1bc6124c9db8f490b9e1744595856b096a19e4073831d11c505269378369246602ac0a4888d01f22cac0e8852f114239147028ea908ee3a9a1b4c36924dd0dee947913886bb0dec415835c86f7146c3d6907b22ae33fc66a8d030a9238e21b4c4d90d9e48cc7548cfb2aae3a9a1aed3531d450d5e0bb816b1bf50856073875b080608520a4c0ab09b204a40a4856b024a193c45d42238ce2039c3ad822285f311642a184b48443011475341cf88be15249a9835b105103e62ab8e4480a701a4029844f20ba49ba029c39d00a603e4022846919f6005c1108d7315e6356c0ba81cf1d5610bc6b885af047a198c329874301cd088622f8017044103e60298cfb002e03e4110d0071c89014e1ab82f9008a088467d8d6b002e117c012835d085e3a942d78e0502d2014c3a581a110e23aaa1aec45f002e)) (q (ReplayFast.packedGroup 6 0xf6a0b7c5f907460a7422192f3225a06149b6811e82d711ac1d1415da70e07ba0a4c5571ce1050e2ca8f87276d047e14e89dd1f6a47fc3e8878d07a62842084c6c90d9618ea07bc1d1111901c622f807081c70c8408f40cb881a10245db94610762305c64485ef05bd01c622d8c1a8093103464b8c1d0ba631240658c3480430fc4010804900e2114c943407180b2014c1da83f102860084024816b18aa03dc0a480a302ba01c460084290aa206ac0dc8c03105220cc3db87e7130e0aa414a8269060a0b741f080e303e501c602983b502d60fc40a180210092315407b8149014605cc03881890211057609c8bf11836007c0b98aee8293518420682c3176d03de265831505321b34051816f0336301c6008c09029206ac39b89c502ba20c40ab80e3104a3eac07b83a51209066e0b781390336328c15e8cae833705cc98f87b10fca1eac3db840d06ce10a46528a310aa206ac0cd416f97e230841b38c2282d70124010814307e20ed40298c5529f246ec051816b01c601c610f840d191e2ff464881e108520a4c03882fe82d706240b5817320d905ae0518109881a2ff4214816b05fe19bc46b40e382e605bc5f9404987e201248158053076a0fc40a180210092038c0848c4282bb27148598b0a82134ab414b8a9118aa305c6488c2f19162a84552810881c70e7402983b507e2050c01080491886119c0718c5519224ab414b8a91182e068c0ae846708a6131422481d7191e10a46468269046e08cc2be859906560c4448d8feb0a8e12bc7fb40e3898a1aa2024c04900b34c4c1f8404980a60ed41f881430042012402c80a320da10341848429176e0bfc0b5829300e319bc8a64059a3760a6409c81d9014601645fa8bf718022fc40ae84bd034a154415b87e311d2237c0f98503074e23ba02cc309263e1eac03880e3189a0164623419b8cd6066a071c40d159a0ec2038cc0f1bf6227462c404980a623f402983b507e2050c010804900e6102418a82f300e20b046268ca31672116c2a887ab104247c4595407180aa317c6fd8c5d18b211742f784bd242a2c3202cc55108ba007c1849364809300841f882bf298e0fc41da80530f3e323ca3082c3263500861da8c8907e24c4c02c804902860fc41da8053255a315401080710272038c9c083371056122c83d832e81c7061c93f843f03be4bba038c05328c200841ce8053076a0fc40a1804900b23154038840d185e122c5db855705e901c662a8177016a061c90692f1081a1d0414b8071087a103443b80e309123e2407e8bb719261c6433789bc8043014c1da83f10286012402c8c55255a0a94924925f004103f628690cb13510086152924908aa17e49f0802109863fec65140218272155c214821901fa302c0108c1c843310342e98c33004319ac010848b0431076e0d084f680b30ed4644804902860fc41da80532626016207ec0fd29d1066e03d81f305520f84185405998aa01640cd8c070dba30820cdcbfd08ba501202cc8fd00b2470415f807305e64ceca3a827903a2328c1618ca080b30afc5fb817f28ea074412b4049876a050c1f88053048e10240cd84290092311464c8c95192e016425e864d16da1bdc64d404980924ab4214835705ee0c5c19485b515122a1462381db18950ca65b68c1c862f2db462d42f78f4a490420483170eb60bdc194805706a61bdc1a64353994632ac55f8abb07fd0ca66068c1f08ee308217bcc0f18ba317c02b86f683370bdc024c3570336012415bc0a303b223041948c59188e068c60d4049a3820afc039842900920d4c15b82711ea10ade9208271056e300a1a9c271194d0126039835705e6012462b82c11935012603982f304ae0124160c35305862b34650425797ee316413c931e848f0ed40a183f100a6091c1ea840d05824ab412b831685830a5c23682c11e9a41e43328740862f0d5c1cc8317071a313461085b518bd0e3633d838d0bde20ac83d8fed0e32102c2774317989631746558c1f062e32b212bc66704ad0d5e1ab8c5702ba31121eac3f1048e0bde14b845505ee4a621e2caa707890bde8fc82f70d590e6662b8c451936306464e831787d60e62123c14307e20ed4029819b19a610a412383170146095c333872f11b62db4545438d8cf64b0212bc40d0812518412b8c42862f014c21483f1076a01cc18b8c0304e20bca18bc053081a115c21483f1076a4c7c18b87b128c23dd43338dbd096e31545db8c890c8a0f5218bc40d08120d4c12bcc55176e11dc64442478852334c0cd91c10146091c2fc8299225a0c5c46d8be3192d091e33688d682d7007c0f09460828705ac1f8912500a60ed41f8816b0286091c8368407030a132c911840d05f6095c649414382d60fc489281428613059c621414387e20ed4029830900a641b402983b507e205ac1238429081a3d949818143189632846618c1e828711442fc86cd08f2174c6248c1d0d8a050a123c16b07e2449402983f1048e0ed4184c2ad17f9091e1da8c8f237605aa0c7c5f908a2063c8968fee82d70fc4184809f1f4a0ed4123805307e20c24644841108521c6404f8297071a05ac20e8c2f084e31345b68c48884f122c25d84ed107e3d54558837d2101107662185ef081212eca0a8861107e4b9c305416b82d605f46124411881a2eda205c40f0c15101e20682ad176d0c2602983f1048e) (q (ReplayFast.packedGroup 6 0x461499682a9022e23b407f82811e4503fe16c80ff005604ac23485af0bfe4684829412b9e664d4c79c4117802e41343d587b7230a494c08b88ed1e4616bc2ff81d702663c92084d1e51a12011476980251ed61ee43d6873e804f0b6414e89dd1f6a009c1e993a3084500f601e8271013100f601e81090256365c9db85a71a5211ac41a801100a60e0c92982d9051a41343d988731da2215498b85ed1e4644c40e1412b807a05ac00894e51af1042601e9253022e46ec5bc403d807a042400880531a520e0c146904d0f5a20ac23a8f0f0a923c5a084c03d23ca0044684801100a61cfc00887ad10563b4c96080111d9615241d8403da4a600f45bc859b0832119c43b92530022014c16c8d9728aa00e41668b2b002a12bc259825f075900f6008803d08ba4794769405980223b4a01ec4670022014c16c887723ca342400b803d0156042407b80591af504268f28595053a334c32b8ba926ca19a410d8312807b4794968859513ba0a740848fad070e0d94765849f26ca15548348ed5007a1a7a084c1fb1e9a111c9b2854723a235e202cd0071ab900f63348302804311a422985ff20ea0a6c598808280233dec0958469004200f4008845320ea131c024c5af08d22c6c58484b4804300f4008845320b204aa008c011025616bc02c812b00420124084842b0bfe075c8368c551926007c1488fe080b3050c008c12b00420b6420680110426042422f842b00b211d43a683b0828704ac2d7801100420b64a888049007a10ac2ff81d7037641b464988f3061208c40db87b280b30084024842b028500f62158c89007a0124084818908be10ac9bd8c54807b0164084802108be01240c4842b007a4dec62f41898856322401081d9031210a4084840d07620bfc25c84690b5e2c6c40f85ff0952008c0e741898212015c215803d0812328c28993530bda20ac7f6804902120b640c4807305364914830823683b310a409580490856103417f85af03b230bc24580210212117c21585ff03ae324c9f98ff110550766214840d05fe04ac2d781090092117c2158fad188617fc0eb8c930aaa4fcc415907b1c71075e23683ec834b1edc84d86e08313008408481890092117c21581a517fe007c0a388c2834b042422f842b20da501462a418983120084024810908be10ac83680e3003e230a0c4c42b191204ac024840d0022115c214846d004210ac206906d05fe0aac2d78b1b192641d429a8870828720ac3d688f317f904ae215803d1921032e0098a2a807b00f4065845300420b64008895d007a54cc065c02102560044065412b8022008416c803d025626dc0a18453254a008408482b3025601242158c551886068c5c692a88287008409580490856050c55088871911050e01082d9002202c4024842b08ba303c9bd8c18825700f4a99842b004204240958c8903823eb426882b3009230bc233848b1fe213da095c10900420acc02b80490bde10ac22e84091912310c23384bb17c2514c3dc85a716650426008802105b202c42d5403da0da004401082d9016210ac01e845d003e012414885ef231e230c3d987ab201a21cc3db8635182e0acc09892a905ce07a454640fd9672068c157403d804200f42158bfd09b2078c22e801f01fa042414885ef231e230c81487b30f5621cc3db888f02564aa2084c011191d03f600882d91ca500f62158bfd004210ac01e801108ba0b64058801f182e0acc204828d031223b43d987ab10d2403443987b7021201242fe80fc807b00f47d680110042032e16c842b016218bc06540fd95520902024c011159100f6008802105b210ac058803d0092301453d888717fd0126159845d00221034291931f0f661eac80688730f6e04245db8aa1048100f65f88c1f2aae3062008c03d002203f401082d916ca11ac1d1804881fb00440248191247501262158c89004200440a181d7002203f40a183ef2a1e10a4215869b0091050e008846b0286069400886ab06d9050e7b8801081fb008400880fd0286075e16c8b64828703f423380110856050c64481a588560cb492f92c1105641ec61783bd09d103f6008842b0c0a494c17d8c892a1e30bc245817d01fa324c33483c4828f0cb46444011808a10ac648814700220084215840d237606941d88c550402305a0d2c16b028f10ac5fe845d0022007c2158c55200e3222008c011007b10ac199401188562ff40088021007a46ec0a3419b87d2072a0a3c01f08a210ac20683b1182e0a3415988ed150e08c42a387ab19261fb43928a77188500f60b58010804f17e401e828724863ee2008d06d08ba007c21580270c8e4d940718021033610ac01381890f623dd43d58f550f6e1ecc80686470022078c28a828d182e30bc6448aa505663dac954848b066a4e3c0a3419b8856009c22e801f0c8e066c9b2402780420b640d280a508ba10ac1468a870f5a20ac23a80e3003e11740f1842b1f5a148c0138c8905da324a013c28d150e1eac3db80bf0022305c17d8aa505663dac9548669066a008c014802706be235c06688bc834b008422e842b051a2a1c3d6882b08ea066e071802108ba0a3454387ad105611d42a387b310e640349db85a7165620d400f82d908561814929840d0e8251542598c89055243ec176863b05ce324c39a83e10cd2438a0c4c647263d050e01c88350c0a494c0228fb50286) (ReplayFast.packedGroup 6 0x1c4008805305b2009c3028475106220a443987b703b2062464a8c9b083e2b3a0dac711091a14220a5c10900762ff40da84670295076601d8c16836b113c2338027036a076426281910ac64c547f7904308923fe424a848f0e2217b4145860f03be22042bb8f4883bf00ec0088053004e0c3c53f85cd1579076601d8c890076324401d801100a6009c60b8aa1110d073e01d825a828f00ec0a341c780763242084cbb500762ff4595846b0072113c8108f491bc6472494785e2807710bc008803b021106ee8de8d60807710bc01d412185b2519a036c45d1a5500ee03681c7024211a401d81bb280621dc03441bb8376009c0088053007603945ae4121804e0044029811d0f561edc01d8121230a3c7a036d3b7165601b4008805305b2073c168945520dd073e0e380270022014c08e806d00760b645da8235072e51520e3c03b00da533a0ddc03b00da349a042c33b028101b60368084821300ec767406d821201b40d2c4690297004402982d9038d04d614781ba82134454036c0270c0a00ec008805305b219c40368453021215cca9880a88213076403640fba76e0ea47c38dea810b00ec3a0406d80762d74042802700760044029806d283221843db91850241021601d874108d6009c302803b0022014c16c8671089e0214073875b137615a4104829b07be090c0488214810b00ec5ae903f007601b4a6b845d004e00449bd805280db00ec11a405996361a74140403b80b2042401d813501f500ee08480fb29ca0044029806d0076009c0a581a51972021469141a5821200ec695414b8212016401d8d24827f052c4f84109a0be01b40e7813f0042009402c905f0762116c0848475034a20a20e7d05f00da01641d881cf027e0044012954b08a654c472841cf80b201b482f83b10022014c013813f1da6021476541c98536073a036cbb500b3016407d803b004e539482e93f1091201b40e4881f205a008c65c8d231a5a117c9f9882b105225ac3db828b2a8e01e20e4c06d00b203eca72803b0022014c0138d2b1972348c56e888680db016407d905d087e5394233803b0022014c16c802728aa09c403682a9039234ac691826b09ed01b60088053004e0b64055888d01ee06846958d2319d6336c2f7845d0f21016602c84530022014c16c81df053601b20efc05903b300e414d8b2b039f050c00a40598022417c0e785af0bfe425c0eb82a900b2009422f86e10f6e3b2c8358ed480b3004402c905f1af1073e82f8059004e0044029813f1d962e144438ed2827f00446bc405988ce00e402c85af027e161a0ddd37b02ee41da09fc5ff05a214e46fe4059837601640e7903f0022014c013813f04d620aa0e7c0111d9506ee81f81eb106a119c227839b082e0bbc1bd41b78022014c16c8368836b004402982d9166d0626013801100a611d4415907b1fda1382041c46d053641d492380828213004402982d9004e18144dd81b50be900ee02d80270022014c07d8109007653949f883f3031100ee00880530212009c07d905d0882162421f93f10b3653942338877023a1eac3db8291002e062440f85af163606dc01d845f11da42d4996854703420aa4340886d22a21d2413f917904be1a3c2f34189823a1ec47ba87ab0f6e1ecc439900d10d206220dbc5af08ce21dc57e8d91047a23940eb8d9a831314ac2024109976a03ec5958039004e0044029811d0f66403414882d928aa12bc15482e5049e53942cd93f1075a005207dc0111a1203ec0088053004e005c08e82910f5a20ac0db8109023a1eac3db8291002e06247698e511af2117c85a8fe1200e068476a88111d9506de013801100a6005c16c80fb014a18140db81bb0426009c00880530762234c76a41bb8022014c01381891da506de0c4811d0f561edc3d9880d0522005c16c84671da616bc6bc845f11da42d4996854703420aa42ff905310e219741be83d71daa437c0ab865e831304743d587b7230a35e207dc189002203ea0c4c1890022014c01382d901561e7c1548d09067e04720c4c0111a12009c2f7845d0c5e00e4235801100a6181416c8017023a0a4446190290f660cfc2a3871110e60aa49db9455135e169c31987350ebe039c30186728213042407f88ec821335740dc8d7c81f709c4769403d8af21122013c027007a323a013c027008a0424008805305b203eca72827a81f70114008805305b217e414e924523fe16543a04027808a042401e801100a60b640138f9d24763d04054818301f6062491f827a831300440298c1318f231cc63a8c2b06e230fa07dc01100a60b647ce80a92476060c153845508ce17dc87c4027808a042401e801100a60b6401380fb089a417413d40fb8022014c0228c1317f231e46398c75056603ec9a9402788ce0114008802700a505ae23a92c10267117c6104109807a323c235803902660424a65414b93c2280a099c01118e103fe2908ecc807b03fc01e875480db01b483e403d807a417c099406daa9e01b20a1ca9123265382099c0111da203fe01e801100a60b64022829f01fe4074095cfb501da29b408bc395243d03fe01e807f906a01fa03ac01100a60b642258074807b03fc01e875481ff00f407f80450022014c16c827b0bf211ac01c9211021327740a5869081ff1d0401ec01100a600f40848ed11a52494c00b828d209a1eac3d687b71056))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4244805901ce1d6c0a8856d00be0dd473d405f849a1c4c9f9828b10563fe483d952a80b300046f18f49006619c40fe85cf00a23edc9694011800e0b643028001006611ac9ce803b01ce004422e845b29561e74741829121510046003860505b200ec073815108ea20ac3d68fed00220a44030946d07090046003860505b200ec0738001273a004469a8ced021a34ba01dc001276e2cac0198671288600ea008c28f00024e74a5682d9276e2cac302803300b218f40f880e70afa510c008405985b200049ce94ad08ea20a44108831201a4edc5958605006633cc69d85bf0552412c17280e7049e19c401dc5cf00230bf40284007851e000416c81eb000a009c053800708ba00cc01d8011050901560ea82cd2031004622e8149002100ee00081eb000a0b6401380a700da001a013c00108ce00cc21084b3230654247ff80d10831001e147800103d60014013803b000e39a400081eb000a009c01d800700a605b49d981b11bc1014e000803300c21ecc3d8900d0fca40541f3815c800f555c003403ba3ea348a013c00108ce07ac002902f0b4e00cc23a882b10621eb44398027259a018401d80531b6e06c4669405388ea20ac3d694d5004d00ee966800127c646046fd81b11bd644cc6dd4027800207ac0028d2308ea20ac7f68027283233ca013c00108ce11d44188873105641ec019902f0b4e34ac2f781f10c6e15f415484191bd612249048cda8023117421a84331ce24e540ba934e800f4f8c73840058066119c21084af205e0dfc2278f491bc615d435f928f0d3d00060008011007631c2000c00108b600ec64580cf0002117c003803b000a038c0a3943d03b10016000845b0076322c002800108be00ec60b943d000d001600080070022014c084805b00760b640558005206201c2002c10900b6004402982d90156000422f8007007600148188c18800b000422f803b182e042402d801100a60b640558001086a10cc0138291007600e4a3d8c3b269e0182000c0070022014c16c80270c0a11a4000805f000a112c02a81df00b202140734055819e001601d8c890022014c01381090522001c23488770b6e015400081d90076038c02f854700b60b6405285551546324c3a18b35188600140d0853f0d0212cc8118225044e067406d841480bf00040038469039e36bc0a34001800e11a4084805b0022014c16c8055014a009c30280750002112c6d78059067617fc83a814111961324073893109e604443c0876a800301d40088053004e0424148847510561eb4030815710521edc461801d0002016c16c8055014a001c01d8605024203dc174827f00be2ab460c8c3100ee0684099405f804e0044029805f021104ce05a920d1f5610fc269835c82430044029802702120a4441587ad00c200ec29140f79f5a191a03ac01100a6009c08488c3003a000402a8007007607ac03a80cf01ee2a3c03440f78076400c605954b1865033e191800680eb042401d801100a6009c148847510561eb4030807502e6315a03ac01100a6009c02fc291037d0156003810900b609c403a805500be001c01c803b202e038a02fc0070212016c008805305b207ac0e781472286056202ac00704e2042402d807500aa0044029802702120a4423a882b0f5a0184003803b0a4600e491b40558022014c084800700b60482003c03b00aa001c22e8132800f0424008805305b2015400380270c0a071c067805f03be039ca72867080bf112c02a80070a8e00440298109004e0a4401d8467098a017c821815700c24ebc07b857d083629fc24640cf8022014c01382910076038c0ec84670566033c07bc01100a60acc01387ab0f5a1edc25392a9096e076a02fc4c5089617bc148892d0a161c4424b934920522184000801d0f6e3dac6054055800e071c02f810900b600ec008805305b2009c302803908d620d407b80e303be039c13f86710842400c42a845928721f340e182a900a903de00880530212017c02d82d928aa0aa402a8179021203dc0ab883508d6151c01d8145201613149fa9317095e2a0c91041458076322207bc03b02d205ec990405f8a8e073c23781eb0212016c008805305b202ac01d88350f3e223459580f7055214d4257805502ae30ec225884d262d01560088053004e0a4419f8060800f051400880530212009c1488055007605ac41588290f5a3fb43db92cd00be0184000800702a61bdc610845f0076009c008805302d60a4402a882b0f5a017c00386f7259a30e4560806102960f2418489c11935054e0ab8439096e183c26e81631ed6302c0a98c1882c730e40a98c9a828b00eca0d81890022014c0848027052200ec16c88c308ea007441588310f5a3fb48068061036e10e4307871109ba05141548ff2828b11ac01c805b28aa4d5c0b192250289058e64a8163186506de0088053004e0424148847510561eb403088c3003a001c02a803b0dee30e401c922d0611062600880530212009c148803b031210cc21c84b7118611d400e882b0f5a3fb403081b729ea528a0dbc157188630ec99f8153184d062600880530212016c01d82d90296117422d8c5f194651540b983e7055207b20a5c01100a6015401d8027118611d4003882b0dee1eb4a608c5e821304240a5818900762ff20c4c1b70311077e01d854f191506963db83be8313069401d80e30076) (ReplayFast.packedGroup 6 0xf7206dc0c101b602c407c80fb234a001458c40fb80b2165c06d40f9800203de0048b8081b7000400180db15d2514206dc0590182036c06180e101a1038e00080091c89038600180051af1031600480c481b7000c00080091ca1030606980c08133027404c40d580aa0002069c6f3000103460018eca8193000c81940c18002030405ec517017a015202cc0c900b1033e0018ed28193000423380330392083a062c0031ca1030e0018e8c814b0004159902f2756169c3fa882307b90166052805900060004060953901b23422060c90f007502e61a5834f068e217c11b40a58002238400080b9014a02f61338295076608ca05cc0010076243c02a8516814b000400183f881330154a03405980060004023803301424564233833904520156133926b052a2aca01dcd090007000c000803b001201548428001007600240f58003006616dc850837f095e12cc02a911901490156001805900aa026202cc00100b2000c01d8009210a000401d800900b2000c019837f214216dc0f59119095e12cc052c355207a01b6444953b017901660008003007600240f58085014e458c127805900da121402c806d000200ec00481eb00060214053851f00aa03946b1406d800200ec00481eb0006021402a8cb880b30004001803b001207ac04280a70a3e01546598d5b0c2235b202ac00100760024039800303d60214053806d22c6093c02a848500b10216234902f0b6600cc850844f1e92378c2f1835917b23edc9cf833080ab000c02a812280db00ec00080090006015405c4059800600ec110805580e6000401d800900aa016402d80a722c6093c242800100760024039805900b6029c02a8001000600ec004851f0c223a8202cc003000211a481785b300660dfc850803b001207ac02c844f1e92378c2d183590bc62f6426a862301a60354070405980aa117c039800100760024053805926f633ea02cc003000200ec004851f1a450156039800100760024001805500b6029c72280e50a3e39a202ac07308be015426c8003000200ec0048469205e16cc019837f214207ac675844f1e92378c2d183590bc62f6426a8993068501560008033000642845d0800100760024019837f03d6000c02a900319da113c0624055800200cc00190a1095e12cc1bf803b001207ac7ff8203014e113c7a485a3255500ee9898002804f112c80184172a42163c01340118002002401d400380aa004491980030b4217e41b04027804e194407a833d0b720712013d2d3004e217a02ac011000200240f58003089600cc80188d5082a105c1bf8495091e4abca72916f0ce20154053805901ce1d6c20186e70ade030c31f875701924b4a02cc44b08ce1c041d484490e160e3a02ac46b01f62ed201dc0e70eb6156c18c40118002000c2258415082e4abc0508084800f4864004400588be4dea001d1e50022001c067800500063ccc7958e7900aa00ec1cf4055800e0014067801100063ccc0368eb11cf23cac6cf80a701e601643db80e710522712008c005019e001c000805500b60044386826c8023004402a805b000e033c002800303d60004019837f1d020e0c743875326be4b040368db91052029c81e8821274216fa008d1e50aae015402d8007019e001403680a70076004202ac05523ca001c0678005000600047408cf11c963a1c3a9939d00b24b0401580c11ac901568f28557000e033c0028003014a01546a140a5800a033c0038003000202949ce803b073e34e2052c005000e155c067806d014e015602c801185a6039a002c0070006029478780a5000e000c73780a5000e000c79180d102ea0294000803308ce10842598007019e07ac002837f08ba036c02a93e305164ee4119801100a1036e000803308ce1084259902f014e460c8b195091ffe510c20c80db11ad034606880a5800200cc2338421095e001c0f5837f01490346003800103d600140018d28819f001c0008085812e0212052c44d0bee162a013c33d0b85001e000803306fe00247b194c50142459c845916306960d240e2885f1e8654a420c40038006009c09c80070c0a033c0948475105641ec7f6806d014e016407380a50eb63acc7568d6d1c8e15b439b81ab13b213e452f40a58c0a01640738de3091202943e18eb880db01b400040a58c0a3d2402c857d2976039a042c033010a0292067c001010a000c01980a5a4ae024e14a8267006608cc2f0801186d60042042c09d1e924abc6f14075a462217a013c00300ea00040f58005014e009a03ac29500e901de20986bf123501d6000803308ce1084259902f03d600141339257046e15d42cd85b904660cf4008d3dd024d000e00386050002025c9ce801107b200ec094847501ce0c7403a8eb91d66000c72640758002025c0948475105618140738fed29ed00460008097000e19fc008405f80aa4012008c001012e4e74003801100be391c67e942700e3536c960405f8bde00049db85a7012e4e7401980f9258220ac41887ad10e618dc15491711bd6068402f861f2901017e672879119a900460008097273a001c6828eb30c223932003c60500020b64003801100e20b64008805f000e04e43028f4900b215f4073875b02a215b423a882b1fda485c388905f0125017e008800705b21814000805f00e3029c036c27d0445017e003801102720b643028f491bc6)) (q (ReplayFast.packedGroup 6 0x4b04a63805880ab1eb414694d480a70004062800280770004002803b2a6a0132001c0030772000404b80111632000404b804d80220192023c003018d00c61e6813e8023001400082590006001402280c7008e00440184047809a001402a803180e6013402381e3014e014c02e800100e600143029253008a3ed40768a6d04660b5c1a7835100624f74074405d80a60172036c00315c10046002804d008e078c008800080ab0a9c548805480bb013402ac073000a01140954053853a0012026c001000a0964060804d000a0a8c000929b04ce011c0f1845f00e6015402e859700664cec92b87ab00a61edc7aa8893245a38ba02ec4290099015602680c1000a011c214827306ce3c82029c1031782078c002804501aa02e44a38126809b011c00280c1009a05cc22f8055238a014a02ac0470006504c7654053905620a43d687b71f420172026c0050546011400085f924d601d40198889237611642124047808e00140008bc30852000c7288047809a000c0008047014200cc8ac800300020154023404d8002000c02380a104ce036a008c073008a037a002c001000a014c16c80090022013402d8108809b0014026805300020b640694005800a51ac0084053800a014c753405f83464932029c011000210a400280bd1e3901360028d28802300140018ed0800b0014026805300024af402d80112a7202f40534011809a000495e80111631014e0018001055a011a026c001014a0014008800300ca01341d580010b760344001883505b200240f5846b0a2e083c9db80f50b4e030c03880ff00be371a026c005014a004403280d1000620d4000802d05b200240f5805300da371c76994c10f5a20ac0268b2b0b6e40f488c8ffc80db000400180d105b2002414890010f661eb4434882b03723b347678ed300da11d421a860d0b961212036c003017e0004064855b1d963b544088b7b03a612bc0364053800a0294008806501a201c400080d100a60a4422e93e300060b640048ecb01fe3b3c6e39051126a14c2029c29108ba00740b680531185030e2f7845d0522000401f801d200205b446190290f662bb42a8887308620414319881b05621e2a052c0030022000403280971d190046002845f01860a44008801f085223cc46187b30f5640343db801f000201cc02d82d90012029c0f5845f000602949f18fe1019e00cca9c837f24ae013c7f48f1f0b2e0b6c40880f121ea4ee2052c0012a7239b2008c001000a030c01982d90012117c1488073000603449f180a5002203642ad8ecb01fe3b544448811245a02cc87b40d9800200cc16c800908be0a4423a882b0f5a000c06c40a5800a030c148845f01a24f8c000803300e6016c16c8009014e000c00880a50ab63b2c07f8ed5219e2042052c00508be536c23a4011800a030c068800100e6016c16c8009014e54e400186710022119c0528ed281b348b40e640cf85664aa40f482e681870014039805b0002033c00480a72a72469406180cf800202f406740d59bca3c547f491a8819f000400183f9000a000406782ad00e600cc02d80d524ad033e00080bd019e03640f1800301c24b0407f800104ce00cc001846708460a5493585750681038600294db01b1033e98980ce81b3000c7288f5f000101660f1800301fd013600194b2800b0004002804d00b2034e004851704de41cc1d9836b0b8501960018d7880b30004026809d09c60012026c001009a002401d80d9000a54e4000404d800200ec95e8005009a019465c83c70356154496088330fce000413a805903ea040ca90405980021a342a892c110563fb42f781f1074e182a026cceb000a4c3c0004005800a000c000804d257a038406980e301f210a407d8e93021a01646ce410d837220cc3f3855108a64d048778d5881f703e4002804d01c2034c0718429037220a43db81ab130e0aa407d81110402043484b8f3082233abc086d3ef058d03ee00080d300124af407180fb1d4903e602680e101a603e207dc28f053600848c986710299038e0698001257a03ec2148eb501c600040048da11d6a0a3c14d8021232619c41fa40fb800200242148e7e81c7016479440e1921e013206dd489000101960028d24809b0014000806505b200240f5803b01b6264c070808f106a0ba4026867081c3036c00180d101c23b2a06dc2d901a2004433884530536425c2ff91930c91034600080c585b20312032c0050006000401d806501a600240948e911c820f8c74784c108e901960018e8d11c2000202cc55702690016060805901b6034405884090002038c03280fb021a00cc98c826f0a2e00146cc84770c0e355a086c0c100b2036c06880010012042606c953881f7038c03280c100b2036c06880b1000203ec01984672632108c2d3826f0a2e364400080331e2217bc94686071c5503ee02c8d2280cb038c060805901b6034475080fb000200cc20485bb04de145c03284770c0e381207dc0c119f5038e060805901b60344058800100124c6407180fb0212358423380010066108c2d3931908be11d4418887307ba39c2084c1bb16ae221c73840fb8002002473440d1800200240f580d101f611bc41a8b47007503ee00080090192000c061810901f60014239845d26f503ee00180011aba00cc233931908be108c72d84750b4e03ea084c0010012029ca9c40fba592) (q (ReplayFast.packedGroup 6 0x17fc0eb80d50ae21564389872f126501660d881630026222414d909701662e92026c005025606ac9eb8b3b0075012697687b11eea1ebc3d487ab0f6e1ecc4068175002e00941498719204e10d421c91ad25ee4dd40fb84ed03d2079c1dd80430d5e0942010c1732941006e0b991ac80270114086814d01ea004c010842d0171004e010801300b6012401f8075055a544400885af003600ec0e98059041e035200dc01b055a00448c787ab1eaa1edc2368025007e158ca2b804d02f206dc05793b5034241c4408874901aa43c4885823080eb0084009805b0092006c012803f00e6028c0b181b1000a04940e0816d200222c43d587af163616bc3db8f550f5212bc21b8043036e093c100859924ba115c816850701aa1c5445f401396da0124010801b00ea000c698803b03a616bc40f8013041e03543898f45036e02bc25d8165108a0e442be831f053608ea03ac03f00e6000c0028d3103a6127c0fd405985220a0a024c0cb0042006c0248059020a040c98980f7085a463c0b587b104263dd47ec80fe80b30124065802100ea0ab402c813f01c60294245829104260a0c09a4059a51600ea024c02100920164216816a80b3012408280cb02064c4c10980ff0a96008425c85ff01ee041401284690b5e2c6c254822103de0aa43fa80da809304ac03a80cb0042012421680c300b2051425c817d04c603820bec48b030605f41478719071215f414d81db12fd030e012803b05b2084c231848b0bfe061410484690b5e0884154954500f2030c3dc907b0f85082616c821303061cbc38c817d051e0a6c4c141858972061423485af1636152c3e184a903de20fa06dc28f20ad01260108049041210b406d4209885a02f206dd02b00b101261e080cb002200ec0b18049058a08242b48f1b01aa1c4c10a40758256032c0108075163600ec1fb800480eb10b403a814508d2087a065c0f5004210b405c8021044a089c06d812b052218c418381a10196447c0db40db8042089411382d90426006c8c787b3201a0a4406d8133026a503c15484690b5e088206dc01b044e463c3d587b70f66203416c80250dda482c15480da844f089c1568010844f009400286ed0255089601080f5000604ac22984691ade088e5c181b6844317fc1448203840619720e1d3130021042e201872f132d036e10980db0386042a10dc0570976068c21d41e183c206da010c021262601b402d80730012029c01984a524ad008603693190436008210fd1cb1eed086e26c814d017203d408681d30b020912010c03b0042000a10cd3d31f0a26ca10ac49f03a629620a1c7150e32050a052c123085a0292107c5ff03ad08263438728840707b43fe42018bca179c11c8663240907f69898b68805317bc159846507ce0a3c9d5939b0fee1fd40d581a91fda1edc411860f28da49dc7b593f9111e15fc01493c510ba16a20fdc0a9024a073c45c41a590460692049c267012654820fac295046648b49bc90ea83e72f843dc92da83e30a3494b41178bf20a744ee8fb5248a0f4c08b41df8976077a0f7c46306b5069623281a481d703ac91541ed808a084a042cdef010900ae16c802a83d70d2c1a341e1891612aa0efc465094d076e11b91df047505a60b4825d29dd07662f782932205063e7d6818e82430484156815c804f014c0ec80271319076605c845324f6009c00882b3021a07640a6923b02ae062c0c981b701ea068c05792a90f7237244ee41d9851e4eac7eb9468804f009c1b4802708a649fc0c5819303b1009e31781e3004d076607a81b706c601b208dc88913ba0e0401740018002046a0e9c0010ca9073e000862c839b000462741c98002444a043c001010d071e0008df8838b000447341c380022bea0e0c001285d06fe0008f068377000456c41b9800234720dbc0011c3906c60008b9a831300046744185800234820b5c0011bb1058e0008b9e82bb0004782415980023bfa0a9c0011bb505460008e9e829b0004776414b80023a620a4c0011a2d051e0008ef6828b000477a414380023bea09fc0011de504e60008d18826b0004781413380023982095c0011dd104a60008ec4824f000475f412380023b02090c0011d8504460008dc4821b000475e410980022c52082c0011bad040e0008dd481ff00046ef40fb800236ca07cc001162503de0008dbe81eb00046e940f180023b1a076c0011ddd03a60008ef881c7000474d40e18002388a06dc0011ccd03660008e5e81ab000477840d380022e62068c0011739033e0008e0e819300046d440c780023892062c0011c3d030e0008e288183000470140bd80023a7205cc0011dd502960008efc80eb00047314071800231fa036c00118f901960008d0680bb000467c40598002346a02ac00115b5014e0008d86809b158c262818526da0704a91404780023b9c00080471cb9009e0198453082e009c2c7822d002a3d0c0a192d2808f54cc001403b80023b9a008c0011d2d00160008e5c80073454000c003000a09640004003800a0114023845d000600ec008801f00a60134803859680a7000416c80f6802300ec00080112a6e243a008c04d00060b6400080090022001402280df19710136029846b0099014e01d8011163101361d180048077000c22e803b00a60134036805508e90136001803b00a6013402ac055105501360268053000a) (ReplayFast.packedGroup 6 0x2400380f501a2034c086800523ca05343788291026215f49ca91550075013e7da8a6d002a092416b404d80da029c317804d014601bc0279003004a3b3482687ab0f6e02148f681a120b63842027c06f009e029c0a6904d0f6621a40ec803a80df013c149814c809f013402792330219013e027804d0219013e053862f00e6013a026c0a3014e119405e80110256020c02680170076288c0db404d80de013416c83c1010610340538465016a060401d8299241a058c0bf91ad034226348bf866b25f501be0268083014e01bc04481731cd1022600b802508ca1c24050406fa63e1eac3db91fb2415013602682ad02990136053808300de119402685ef011205cc050c17f1cd10226204931f235a1eac0d586f91cd101be206840908ca015c7858f17014217bc735950725da05d471687b30f561ec48d680b510d220343d38f75034212dc03782930e320554207808909dd020e0958083034206bc051905b036d028e00380f48107001c07a80a708ca46b40b38173000a058c4e081b680f34a54210406f8bde0a4c7b340238ce2039a003c06f0042001c05f805b00e6001406980d101da043480087b30f5621a443987b701060534077801100460a4c4a2946901aa02e43378079007e041c0518125052a22d203cc0b9055202fc03682751385008e01080ed0bde119403c92c5004604ac23384230b4e18da041c007000a020c01d830d036e40043d587b7004203b423281630362471481a811b00d9020e003800500de043480087ab0f6e008407691bb025603cc0088273057a0352037d1e5029a0084003800501a6034407690010262030a003c0a7000e009403780111ed6020c3dc406f80de2f1c052406f814a02ec065806f0021032e0538465000e02f6159828d060101be08682ad029a19ac13991bb00de035205dc10d014e1194003803b26461eac3db9185206a004415482ad1f6a0532052c0a701760acc05e80a50187007405f8011029a0a542f7887d16fe15f401d81db0e4502f605d91c5017600840038025003a02f4061842d01e1030e00382b30022030c216812881870ab408640bd8042057409081bf10ae02f205dc007014e119481a87b90f5a02940b0814c814f008407640838f5a020a052c007007e47944c640a19e2e0ab47664085a16a49cc2328f18810705e40f8404f85d609ea003c06d009e020c003810c809f020c027814d021a17bc00e8b7f10fa1bac01d404f829a013c076408380da002413382ad029a02fc15180a112c2487a03fc28d218d01660b88058806b014c01580ed006a001403f814d255a0b0a03fd1c1005500d67b2802b8056000c01780b1021a113c01a912116920014008814d051e0a6c0418a91010900d601d807f000a00ac001802f0162043400880ed029a0a3c227907d02ae00d2042c125039e254a041d05f0ce100d6a0c871907ce00d4433824f10164474839407f805e02c4086802b1ec2000a01ad41907ce4092017c02b00fe000a015c0110362058c076802f0c0a0a44058810d005611bc01a8085010600b426291430896123448d8015083602ec05b857d27624eba042c4c50896004414885ef0362058c004856300da005c0da9028806b00bc07685ef204e00ea015c02f0c0a02c4086801101da04ac01a8005010a00eca72867100561d6c39b85530575020e148808300d902160088035000a04ac01786050162043414888830226039c24493f10ce100d6017860501620434004806d006a00ec008829101da020e08e87b310d21bac93b4035805e0994076402f8362058c0a6802f23ba168414e803503b500be0a68085014a001408681b102c6531c4ee8fb500760f4c99d87ab0f5e1ec47aa87c71eea020c016861b002a03d401781e08107531c04140a5810a0014086801f029a04ac052802d0362058c4ee8fb507a60054056802f1f0206da052c011000a01b405280050b2a06c40b18fb5006a0aa407a83e7039502160a68163010a05bc14e8595075e4eda042c009131a04340a68085025600ec25c81b102c60a742ca803503a603d40bd934307f619a42fa4085a98e0024041c98d007616540d881630bf20a744ee8fb5059a0df401a80f526461eac7aa8b2b276e162455884af0966092c0db8327227900d61ed8035023d0086010804fa626013c0b181b10022020c00180690109029605c825309090216072803a81074c4c027844f20fa02140048083031a060c036812b044603d2042c04f262602145b4408986fa07a41db407582ee3f741c98153021203e41ff405982be0322027c10d0027004c010404d9cde323c78b80891e1d0086022814c8027013400f8021055a0024008806d0522463c21687b30f5602e4806880d0f6e16bc2ff8013036e27cc09581d701aa059c06d80338cbe0aa482a40138b5e0024036846900263eb4095830724160684154820316850086026801f00b601cc00293130022029c8c787b30f56403440687b7004202e4216806d0066013c1278484804317fc14893190b5e01b49ed812b03ae0354a0782a920a60df4010404d809a070c16c801302c606c40018009031a01b421680b90b5e016424881eb031a0a6c84b82cb059e128c08a8325064e269202cc5af0362058c23480130b6e09dc11082cf022901360e182d90c0a004c039800300b201b4054842d1f2e013405c803b0b5e)))) (q (q (ReplayFast.packedGroup 6 0x1c04b8028800300040f1800f800e00b4916800f021a4af4106861a801f001c0168015016e02cc00480d7245a408424d800d08e2421485b93d905a241fc87a93b905e20c6c03b82388003001c0168001201e0032000c007005a025c004808f001e0a2c0ed80210b4200040a8829300b9003e003808f0006001c04b801103c6001c047819f004a002424483e7006a1ec47ba801f001e25f458e8027021a4af49c1857d0fa1009e0f18007012e0f9c012897d08061d6c2f98013210a008a007c007005a009c06e801300121224003809703c6421400784990045009e0138006803f001c0478025006a1ecc80683e703c6067c0178007003e25f201ac063272a0074081402f800e00b4004800d025a446408c94fe804f043414e92bc803f11bc0168097004e01444b2801f2121009e237824f06de0b8c01383fc8053011401740278552007a012c17302ee0522010c01508fe120a00fc1d50119006e01c800d08ae36f490390a08013001c0068045257a0024086400ba73a001a004c007012e002401686e9001a002c047954913663e548f5822d002a012c09d80cd0331002e9a6800d23ba1ba400d8149000e025c0a58009001600b484282d127b254ec82981c7002a0684062837d00c202b4130401b800e00348ee8097001200b4842906727b254ec0e3828b002a0684056800300c2471c3d980c100d6031a00cc17b010d005e003809700120012003c00700a5003e00780e88027001c0228034801f18bc006c0070069002e14582d90162051c093829121ce0522003c00b0076004c007800b000e029c023800d0b76005c014905f0219005e008800b000e029c0238013001a119422988e124fe09a403681930316009407a81c1036e006405792db0f721f141d04013800e000a007c14d000e000c007923b1f3a00840398013013e063408b40138042002c7ce8073002601c491d91bf024e17e422a80a908f210b40a240139f3a026c009400f854e2a440108073001e238408b400f854e464c91d81911f3a115403983cf01510036005800700e6009c023400b800e000c00680432796002a006c14d014e17bc021800b013e11948c8952f1f5e1c6444c8441038a0a84876837d0f761a0c350857d0c162184432915f1026005a005c005001e003400580a708ca016400d801f097602bc0d181370fb21ef485a806c803f00340db401b801a002c0078043014e119426c929b0ac205342f7801b043606da00dc4090219003e00580f4801b006c2688043001e113c00682d9073a0084233820b2176378c7a485e300f1006e021800f24fa001400580f502563f74036400f801a00140058043001e013c006898c801f1c64302804309b2263495c809d04ce006a006c00b001a01b404c8042801b002c002800f00860a5c0bb8049001a048c0828107003d00362688005007e002c007804d0e32010c14b82d9073a13640b18125039e127c00681d312ae22e4033826908ce41a43a2891a809b010c027806d009a0ae40a6404fa5360532026c043052e01245be8158809305dc02180a708ca015c25c8fdd0a9a4f6c03a81110f721154335840909d5003e5e38042801b136407a810d024a073c24f81710916252a005c005014e003c00581b7001a0124021927f089e00fc16c839d02c6013c4c6404980864ae4036400f80920532006c187036e0124053814d0017002c0068465001e002a024c04325320a949248455079d010e053801105660124232805f009a010c97881a100f609ac3dc4043809a004405394190086085c43081a50265017e00880a7009a5064021821710c2077c6fd404d8092008426c8073029a0a7c91d901d031a037a005c4bb0bde11940f983c300161f6ca464049809a0124008814d014e085c002404980920534026c02100e6045a024c01100870024053941910c21edc8c2806c801f003c8d5401f84d208cc11b831f0afa06b200dd08127f641cc09e86c1284207744b188bf12460794477401781921bec0674013a536037a003c0a70026013400380f500da005c00f8011230a1ee43d6801b29de4bb40db8fad0009006e009801b009a46ec01d401f809206dc009806d004a001c07a801b014e11940268299008600ec0c78005003e017a021c049036e004c03680170086006a024c01300da001c07a801b014e11940268fad000a012401d82e125d90126009804d2376006a021c0a708ca53bc16487aa8037053405180490086029c232801300da00440129003021a0ab4002801f036e416c0d0801a803f056c00f405fa0060432024c0a708ca004c00382b3029a0a441808c2f029a029c378857d00864554053846505660a4418082d9002631c402f88f28087029c2328013009a001c06880d3029a00ec03680f50bde009400b806f000a05d4976915d235a1ecc3d587af036e06840d381a9101a1edc3d48bdd206a0df415a871905260124021406f814e0344069801300da005c11f80110bde001c07a8465009a3eb40db94ef02d21eac1be87b7152e40d202fc0a700262a84552813118c9010e1db83e501d61e8c02187e904a9013e13481f48027004c00380f52916024c009401f803e017a009c00700e601bc2068013010603d407680090022001407e81b7016a013a041c0a700de00440a682b308ca007c04186cb01a608fa041c8f3266a4fe2037c0a70022) (ReplayFast.packedGroup 5 0x463404d801f11ae0a2c016809b00aa4a5c3d9880d053a013c008875b00ba01ac1be936e80ab008c04d829d00fa007c008875b00aa06ec04680650e5e0fa44de8099132e0174030808f0b36205204dc0230111013e009802300e6007c3ad807d028e049c8c48149004605e40a1872f11b5007e011802d051600440ab829b009e052403992970f66203414e8147003e008c027829b02920a740a38073128a03a2027c29d00460a6c003809b00c606740cf804b00b2013a04dc71700461d6c02e82d48127008c914408d8046052438981b880ff01fc080876d0ece29ca03fc101149e1d7c52640778ffa01aa034c07f000900f603b800c8047008c00681b102c601a2007c053001d00b6016803c80db00040024067807e002e00081888013005400488b10016233201fc03f00cd014e029806c8087010c036402d805a01b2017c443005d022e7c180108033136400c4027804e0042044c00703990206003898a80ff001c0e0407980c6197201ac063006901ce003810280bf001c07d404d800e03d200bc015009a37ea007c06d005a01e2005c08b0111001e003808d0019001e003800b00720034007803f00ce01e2007c007001e01b2003c00b002e004c003800d00b200540498080807b01e40064017802e400c02f803d00f9005e04d800b002e078c000803f00ce01cc154800307ce0a34097807e8137005c0008253017100f601e83a2804f0a340c44017a006005c00d800b08a2009c03380150121002e009800b00fa04340068df700fa07f40864023801a011400dc07d0219001e00d80068043008401140998042042a04bd031000d025601081ec81270be40034091976a001a047c699000d00de01b8006811b09c4003408b9272001a044c0212121021e003802117ad02168fb800681071a5c00340819656001a03ec007004202c203dcb77000d01e6807800680ef44540034075a032001a039c79f000d01c6446800680df213c003406ba0fe001a033c0210155018e238800680c300840a040118042004202fc0211d190176010867280b30b4400340578042100a016c02d000d014e04a800680a30244003404f8116001a026c1d1000d012e0de8006809301f400340478102001a021c08f000d00f62358006807300e40034035a0c6001a019d0d5000d00be003931d011900ae833800680530d1401487690ec61dbc52a402980521d9c3b68a74805329443af8a52804f001c2358b2b276e1e7c4468481007900960038015033e212a010d3130019007e0bc803303350056003943d001900262378006800301b4003809700020054015800903c6001c95e810d216e2a048609084802b)) (q (ReplayFast.packedGroup 4 0x5e00d8093002d006e00b8023002a4d2a00bc01b004e007c00b803f00f6003200dc023004e002c3ad80290ffa001c02280130366006c0a7844f045e4782014c00b0eb600a2013c00b0eb6005401387fd005300a42ef807e804f008c00f805101120044013802b051a00ac00f805300220fa4005824f21fe4a5a015c023003e014400a81390a960522013c01107d2001c0058a47029e0e2c115810f06f1002e011875b0016009c00a800d0ad200ac03b80288057008c00f8027042200ec011801f004e00543ad85f50ad2014404487171355009e00b801f007a00fa00bc01f00860112005c01f0eb600d400582050055002e011801f006a002c02981ff00a2081c0fc804b0102005c020897112dd005e4a889490eda2532005c0230026007c01a804700221d6c00580450ada06cc14d80308017006c00f8035008e01243ad800d001600fc2278b450bfe086429b802f0baa01e2005c0230342000402180d900be005c013887b001500d63ad8035006e1ff4035800c808b007c01f804e806f00d400a875b001a011400d80590e9e08642278b45010600dc1bb86e30329016602c808680ab008c3ad81990e2e0262027c01f00a601b201ac75b001a01bc01a85d500c100b63ad805d134e26f43af89be80570dcc200401f803e00ac006401f803e) (q (ReplayFast.packedGroup 3 0x14007800d0026002c00a80210006014404b400d80160054006400f8016001400a800f001b003404a80d4801f008c002800d0066003c0a2801700ea01c4154808b00a5005e0118073002a04fc0d0804b220e0312007c00d000a003c0068033007200140068063209a1eac7aa804d0172022c1548075010a06848da81b68017008c005875b00261cba005c0230eb6006c00f80510026005c108821d0016304404483cb07a201ac016401b8eb6015c00bc023002e002c127800700220fa400d8089033a265c38b80730292031400e828d21fe53b200dc02300220fa4003801f0eb6014400981c90332026402a8715028d) (ReplayFast.packedGroup 2 0x46001c0488015000a000c000803d0292019c0bb800a8003000c0008091002a01a2002c091002a01b4011805b01220054003803f001a036400c8005032e01a4004400d812200540348023000e05cc048801500b600fc005c005032e002600580090121002e00183e70021001601180248007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33449 : (runProg 6 (evenMask 217) (s33449,get4 s33449 0) p33449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h66 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s33449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,Z5452,Z809,Z809⟩,⟨(R Z1655 u94 94),Z6726,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7333,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5961,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u121 Z2102 121),(R Z6858 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),Z7480,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,(R (R Z4809 u8 8) u56 56),Z560,Z560⟩,⟨Z1245,Z6148,Z1245,Z1245⟩,⟨Z2369,Z6978,Z2369,Z2369⟩,⟨(R u121 Z3137 121),(R Z7810 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z698,(R Z5098 u56 56),Z698,Z698⟩,⟨(R u85 Z1487 85),Z6489,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2553,Z7134,Z2553,Z2553⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z825,Z5535,Z825,Z825⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z6746,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2797,(R Z7372 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z396,(R Z4023 u8 8),Z396,Z396⟩,⟨(R u82 Z1133 82),(R (R Z6001 u44 44) u108 108),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2166 u108 108),Z6875,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2946,(R (R Z7667 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z608,(R Z4856 u8 8),Z608,Z608⟩,⟨(R u30 Z1319 30),Z6217,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2398,(R Z7015 u104 104),Z2398,Z2398⟩,⟨Z3195,(R (R Z7829 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z724,(R Z5168 u56 56),Z724,Z724⟩,⟨(R u30 Z1512 30),(R Z6605 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u82 Z2586 82),Z7163,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3340⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3743,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z945 27),(R Z5703 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1892 101),(R Z6771 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,Z7424,Z2837,Z2837⟩⟩,⟨⟨Z471,(R Z4751 u8 8),Z471,Z471⟩,⟨(R u85 Z1178 85),Z6024,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z2296 37),Z6902,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),(R Z7743 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z651,(R (R Z4900 u8 8) u56 56),Z651,Z651⟩,⟨(R u91 Z1382 91),Z6277,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,Z7033,Z2432,Z2432⟩,Z3240⟩,⟨⟨Z754,Z5190,Z754,Z754⟩,⟨(R u27 Z1560 27),(R (R Z6640 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2655 36),(R (R Z7231 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1021,Z5850,Z1021,Z1021⟩,⟨(R u37 Z1972 37),Z6792,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2887,(R Z7463 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R Z506 u66 66),(R Z4771 u8 8),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1212,(R (R Z6076 u44 44) u108 108),Z1212,Z1212⟩,⟨Z2342,Z6928,Z2342,Z2342⟩,⟨Z3089,Z7763,Z3089,Z3089⟩⟩,⟨⟨Z676,Z5065,Z676,Z676⟩,⟨(R u27 Z1402 27),Z6333,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2464,(R (R Z7075 u44 44) u108 108),Z2464,Z2464⟩,Z3268⟩,⟨⟨Z776,Z5320,Z776,Z776⟩,⟨Z1606,Z6676,Z1606,Z1606⟩,⟨(R Z2694 u100 100),(R (R Z7272 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z813,Z5474,Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6730,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2762,Z7338,Z2762,Z2762⟩⟩,⟨⟨(R Z349 u69 69),Z3866,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5967,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2117,(R (R Z6863 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z7487,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z577,(R Z4831 u8 8),Z577,Z577⟩,⟨Z1250,Z6172,Z1250,Z1250⟩,⟨Z2376,(R (R Z6994 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3144 121),(R Z7814 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z704,(R Z5123 u56 56),Z704,Z704⟩,⟨(R Z1496 u94 94),(R (R Z6543 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u82 Z2571 82),(R Z7146 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z829,Z5596,Z829,Z829⟩,⟨(R u36 Z1830 36),Z6752,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2803,(R Z7376 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z404 u104 104),(R Z4539 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1148,Z6005,Z1148,Z1148⟩,⟨Z2170,Z6880,Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4874 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u82 Z1353 82),Z6245,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2406,(R (R Z7019 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3205,Z7833,Z3205,Z3205⟩⟩,⟨⟨Z732,Z5175,Z732,Z732⟩,⟨(R u30 Z1516 30),(R Z6626 u104 104),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2618 u35 35),(R Z7180 u104 104),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3353⟩⟩,⟨⟨⟨Z184,Z3749,Z184,Z184⟩,⟨(R u91 Z979 91),Z5737,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6775,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2842,Z7429,Z2842,Z2842⟩⟩,⟨⟨Z484,(R Z4755 u8 8),Z484,Z484⟩,⟨(R u85 Z1186 85),Z6034,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2310 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7747 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,Z4910,Z660,Z660⟩,⟨(R u91 Z1387 91),Z6301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R Z7045 u104 104),Z2437,Z2437⟩,Z3251⟩,⟨⟨Z759,Z5214,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R Z6646 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2662,Z7251,Z2662,Z2662⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3816,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u82 Z1028 82),(R Z5857 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6824,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2896,(R (R Z7468 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R Z511 u66 66),(R Z4777 u8 8),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6084,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2351 u38 38),(R Z6938 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3100,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z680,Z5070,Z680,Z680⟩,⟨(R u91 Z1422 91),(R Z6462 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7110 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z787,(R Z5399 u56 56),Z787,Z787⟩,⟨(R u30 Z1621 30),Z6688,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2698 u100 100),(R (R Z7276 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z817,Z5487,Z817,Z817⟩,⟨(R Z1737 u38 38),Z6736,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7355 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z381,Z3880,Z381,Z381⟩,⟨Z1111,Z5981,Z1111,Z1111⟩,⟨Z2150,(R (R Z6867 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2938 121),Z7647,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4840 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6196,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2380,Z6998,Z2380,Z2380⟩,⟨Z3158,(R (R Z7821 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z712,Z5135,Z712,Z712⟩,⟨(R u30 Z1504 30),Z6552,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2578,(R (R Z7152 u44 44) u108 108),Z2578,Z2578⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z927 82),Z5636,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u44 44),Z6758,(R (R u36 (R Z1842 u35 35) 36) u44 44),(R (R u36 (R Z1842 u35 35) 36) u44 44)⟩,⟨Z2821,(R (R Z7380 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1157,Z6013,Z1157,Z1157⟩,⟨(R u99 Z2211 99),Z6886,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2973 121),Z7675,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,(R (R Z4885 u8 8) u56 56),Z621,Z621⟩,⟨(R u27 Z1367 27),(R Z6261 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2418,Z7023,Z2418,Z2418⟩,⟨(R Z3209 u94 94),Z7838,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z742,Z5180,Z742,Z742⟩,⟨(R u30 Z1520 30),(R (R Z6631 u44 44) u108 108),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u99 Z2630 99),Z7192,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3757,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z999,Z5750,Z999,Z999⟩,⟨(R u101 Z1939 101),Z6783,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2852,(R (R Z7446 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z489,(R Z4760 u8 8),Z489,Z489⟩,⟨(R u85 Z1190 85),Z6056,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2317 101),Z6916,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7751 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4919,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z6312,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2444,Z7056,Z2444,Z2444⟩,Z3258⟩,⟨⟨Z765,Z5221,Z765,Z765⟩,⟨(R u91 Z1586 91),Z6654,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2675,Z7255,Z2675,Z2675⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3823,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1032,(R Z5870 u56 56),Z1032,Z1032⟩,⟨(R u101 Z2000 101),(R (R Z6841 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2908 u104 104),(R (R Z7472 u44 44) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4783 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1234,Z6100,Z1234,Z1234⟩,⟨Z2356,Z6943,Z2356,Z2356⟩,⟨(R u57 Z3106 57),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z684,Z5081,Z684,Z684⟩,⟨(R u91 Z1426 91),(R (R Z6467 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7114,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z799 u8 8),Z5424,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1641,Z6713,Z1641,Z1641⟩,⟨(R u37 Z2708 37),Z7281,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,Z5493,Z821,Z821⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6742,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2793,Z7359,Z2793,Z2793⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R u85 Z1125 85),(R Z5997 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2162,Z6871,Z2162,Z2162⟩,⟨(R u121 Z2942 121),(R Z7661 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R Z4847 u8 8),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6206 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2386,(R Z7011 u104 104),Z2386,Z2386⟩,⟨(R u30 Z3178 30),(R (R Z7825 u44 44) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z720 u94 94),Z5159,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1508 30),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u82 Z2582 82),(R (R Z7156 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3316⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3716,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z5659 u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u37 Z1885 37),Z6762,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),Z7384,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4742 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1174 u21 21),Z6020,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z2278 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7680,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,(R Z4892 u8 8),Z643,Z643⟩,⟨(R u91 Z1378 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,Z7028,Z2427,Z2427⟩,⟨Z3233,Z7846,Z3233,Z3233⟩⟩,⟨⟨Z750,Z5184,Z750,Z750⟩,⟨(R u30 Z1525 30),(R (R Z6636 u44 44) u108 108),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2642,Z7199,Z2642,Z2642⟩,Z3384⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3763,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1014,Z5800,Z1014,Z1014⟩,⟨Z1958,Z6788,Z1958,Z1958⟩,⟨Z2856,Z7450,Z2856,Z2856⟩⟩,⟨⟨Z497,(R Z4765 u8 8),Z497,Z497⟩,⟨Z1201,(R Z6070 u104 104),Z1201,Z1201⟩,⟨Z2329,(R Z6924 u104 104),Z2329,Z2329⟩,⟨(R Z3073 u44 44),Z7755,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z672,(R Z5052 u56 56),Z672,Z672⟩,⟨(R u27 Z1397 27),(R (R Z6322 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,Z7064,Z2451,Z2451⟩,Z3263⟩,⟨⟨Z772,(R Z5294 u56 56),Z772,Z772⟩,⟨(R u91 Z1596 91),Z6660,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2682,(R Z7268 u104 104),Z2682,Z2682⟩,Z3446⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1040,(R (R Z5926 u44 44) u108 108),Z1040,Z1040⟩,⟨Z2086,Z6846,Z2086,Z2086⟩,⟨(R u57 Z2918 57),Z7476,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4797 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R Z6138 u104 104),Z1238,Z1238⟩,⟨Z2365,(R Z6974 u104 104),Z2365,Z2365⟩,⟨(R u57 Z3117 57),(R Z7806 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z688 30),Z5085,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1430 91),Z6476,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3293⟩,⟨⟨Z805,(R Z5439 u56 56),Z805,Z805⟩,⟨Z1651,Z6721,Z1651,Z1651⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7299 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,Z5457,Z810,Z810⟩,⟨(R Z1656 u94 94),Z6727,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7335 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z336,Z3860,Z336,Z336⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5962,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u121 Z2106 121),(R Z6859 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7481,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,(R Z4811 u8 8),Z565,Z565⟩,⟨Z1247,Z6154,Z1247,Z1247⟩,⟨Z2371,Z6979,Z2371,Z2371⟩,⟨(R u121 Z3138 121),(R Z7811 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,Z5100,Z699,Z699⟩,⟨(R u85 Z1488 85),(R Z6538 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2558,Z7135,Z2558,Z2558⟩,Z3303⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z826,Z5587,Z826,Z826⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6747,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2800,(R Z7373 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4033 u8 8) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u82 Z1134 82),(R (R Z6002 u44 44) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2167 u108 108),Z6876,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z612,(R Z4857 u8 8),Z612,Z612⟩,⟨(R Z1331 u18 18),Z6226,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2401,(R (R Z7016 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3196,(R (R Z7830 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z726,Z5171,Z726,Z726⟩,⟨(R u30 Z1513 30),(R Z6609 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u82 Z2587 82),Z7165,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3341⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3745,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),(R Z5734 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,(R Z7426 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z475,(R Z4752 u8 8),Z475,Z475⟩,⟨Z1182,Z6028,Z1182,Z1182⟩,⟨Z2299,Z6905,Z2299,Z2299⟩,⟨(R u121 Z2982 121),(R Z7744 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z654,(R Z4901 u8 8),Z654,Z654⟩,⟨(R u91 Z1383 91),Z6280,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,Z7034,Z2433,Z2433⟩,Z3245⟩,⟨⟨Z755,Z5191,Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R Z6642 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,Z7234,Z2656,Z2656⟩,Z3412⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3811,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1025,Z5851,Z1025,Z1025⟩,⟨(R u37 Z1973 37),Z6819,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2890,(R Z7464 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R Z507 u66 66),(R Z4772 u8 8),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1222 u8 8),Z6078,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2345,Z6930,Z2345,Z2345⟩,⟨Z3093,Z7765,Z3093,Z3093⟩⟩,⟨⟨(R u30 Z677 30),Z5066,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1403 27),Z6340,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,Z7076,Z2465,Z2465⟩,Z3270⟩,⟨⟨Z777,(R Z5323 u56 56),Z777,Z777⟩,⟨(R u30 Z1608 30),Z6680,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2695,(R (R Z7273 u44 44) u108 108),Z2695,Z2695⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,(R Z5477 u56 56),Z814,Z814⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6731,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7340,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3868,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1095,Z5968,Z1095,Z1095⟩,⟨Z2135,(R (R Z6864 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R Z7644 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4834 u8 8) u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1251,Z6185,Z1251,Z1251⟩,⟨Z2377,Z6995,Z2377,Z2377⟩,⟨(R u121 Z3149 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨(R u30 Z1501 30),(R (R Z6544 u44 44) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2573,(R Z7147 u104 104),Z2573,Z2573⟩,Z3309⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3690,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u82 Z920 82),Z5601,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u36 Z1831 36),Z6754,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2804,(R (R Z7377 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z405 u104 104),(R Z4635 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1154,Z6006,Z1154,Z1154⟩,⟨(R (R Z2194 u35 35) u44 44),Z6881,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4876 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1356 u94 94),Z6248,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2407,(R (R Z7020 u44 44) u108 108),Z2407,Z2407⟩,⟨(R Z3206 u94 94),Z7834,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z733,Z5176,Z733,Z733⟩,⟨(R u30 Z1517 30),(R Z6628 u104 104),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2621,(R (R Z7181 u44 44) u108 108),Z2621,Z2621⟩,Z3372⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3750,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z980 91),(R Z5747 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1936 101),Z6776,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2845,Z7431,Z2845,Z2845⟩⟩,⟨⟨Z485,(R Z4756 u8 8),Z485,Z485⟩,⟨(R u85 Z1187 85),Z6038,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2311 101),Z6911,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7748 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z663,Z4912,Z663,Z663⟩,⟨(R u91 Z1388 91),Z6309,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7046 u44 44) u108 108),Z2438,Z2438⟩,Z3252⟩,⟨⟨Z760,Z5215,Z760,Z760⟩,⟨(R u91 Z1580 91),(R (R Z6648 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2663 36),Z7252,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3817,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u82 Z1029 82),(R Z5858 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6825,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2898,(R (R Z7469 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4780 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,Z6086,Z1229,Z1229⟩,⟨(R Z2353 u38 38),(R (R Z6939 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3101 u108 108),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z681 30),Z5071,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1423 91),(R Z6463 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7111 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3277⟩,⟨⟨Z793,(R Z5404 u56 56),Z793,Z793⟩,⟨(R u30 Z1622 30),Z6692,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2699 u100 100),(R (R Z7277 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z818,(R Z5490 u56 56),Z818,Z818⟩,⟨Z1755,Z6738,Z1755,Z1755⟩,⟨(R (R Z2779 u38 38) u56 56),Z7356,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z382,Z3881,Z382,Z382⟩,⟨(R u30 Z1115 30),Z5982,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2152,(R (R Z6868 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2939 121),Z7648,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4842 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6201 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2381,Z6999,Z2381,Z2381⟩,⟨Z3172,(R (R Z7822 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z715,Z5137,Z715,Z715⟩,⟨(R u30 Z1505 30),Z6558,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2579,(R (R Z7153 u44 44) u108 108),Z2579,Z2579⟩,Z3313⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3696,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z5648 u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u37 Z1879 37),Z6759,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2827 u56 56),(R (R Z7381 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4734 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,Z6014,Z1158,Z1158⟩,⟨(R u99 Z2214 99),Z6889,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2974 121),Z7676,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z624,(R Z4887 u8 8),Z624,Z624⟩,⟨(R u27 Z1368 27),(R Z6264 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2420,Z7024,Z2420,Z2420⟩,⟨(R Z3210 u94 94),Z7840,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z745,Z5181,Z745,Z745⟩,⟨(R u30 Z1521 30),(R (R Z6632 u44 44) u108 108),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u99 Z2632 99),(R Z7194 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z3758,(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,⟨Z1008,Z5751,Z1008,Z1008⟩,⟨(R u101 Z1940 101),(R Z6785 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2853,Z7447,Z2853,Z2853⟩⟩,⟨⟨Z491,(R Z4761 u8 8),Z491,Z491⟩,⟨Z1193,Z6061,Z1193,Z1193⟩,⟨(R u101 Z2320 101),Z6917,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7752 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4962 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),(R Z6317 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,Z7058,Z2445,Z2445⟩,Z3259⟩,⟨⟨Z768,Z5241,Z768,Z768⟩,⟨(R u91 Z1590 91),Z6656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2677,Z2677⟩,Z3439⟩⟩,⟨⟨⟨Z300,Z3824,Z300,Z300⟩,⟨Z1033,(R Z5871 u56 56),Z1033,Z1033⟩,⟨(R u36 Z2016 36),Z6842,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R Z2909 u104 104),(R (R Z7473 u44 44) u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4787 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1235,Z6124,Z1235,Z1235⟩,⟨Z2358,Z6944,Z2358,Z2358⟩,⟨(R u57 Z3111 57),(R Z7803 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u30 Z685 30),Z5082,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1427 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z7115,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z801 u8 8),Z5431,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1642,Z6714,Z1642,Z1642⟩,⟨(R u101 Z2729 101),Z7282,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,(R Z5495 u56 56),Z822,Z822⟩,⟨(R (R Z1763 u66 66) u97 97),Z6743,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2794,Z7360,Z2794,Z2794⟩⟩,⟨⟨Z390,Z3888,Z390,Z390⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z5998 u104 104),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z2163,Z6872,Z2163,Z2163⟩,⟨(R u121 Z2943 121),(R Z7662 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z602,(R Z4848 u8 8),Z602,Z602⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6208 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,(R Z7012 u104 104),Z2388,Z2388⟩,⟨Z3179,(R (R Z7826 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z721 u94 94),(R Z5161 u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1509 30),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u82 Z2583 82),(R (R Z7157 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3317⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3719,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5661,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6764,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2831 u56 56),Z7385,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z6021,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z2285 37),Z6895,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z7682,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,(R (R Z4894 u8 8) u56 56),Z645,Z645⟩,⟨(R u91 Z1379 91),Z6269,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,Z7029,Z2429,Z2429⟩,⟨Z3234,Z7847,Z3234,Z3234⟩⟩,⟨⟨Z751,(R Z5187 u56 56),Z751,Z751⟩,⟨(R u30 Z1526 30),(R (R Z6637 u44 44) u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2647,Z7200,Z2647,Z2647⟩,Z3385⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u82 Z1016 82),(R Z5847 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1960 37),Z6789,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,Z7451,Z2857,Z2857⟩⟩,⟨⟨Z498,(R Z4766 u8 8),Z498,Z498⟩,⟨Z1202,(R Z6072 u104 104),Z1202,Z1202⟩,⟨Z2332,(R (R Z6925 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3074,Z7757,Z3074,Z3074⟩⟩,⟨⟨Z673,(R Z5053 u56 56),Z673,Z673⟩,⟨(R u27 Z1398 27),(R (R Z6324 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,Z7070,Z2455,Z2455⟩,Z3264⟩,⟨⟨Z773,Z5297,Z773,Z773⟩,⟨(R u91 Z1597 91),Z6664,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2686,(R Z7269 u104 104),Z2686,Z2686⟩,Z3449⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),Z5953,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2093 121),Z6847,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2925 57),Z7477,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4800 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1241,(R (R Z6141 u44 44) u108 108),Z1241,Z1241⟩,⟨Z2366,(R (R Z6975 u44 44) u108 108),Z2366,Z2366⟩,⟨(R u57 Z3118 57),(R Z7807 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z689,Z5086,Z689,Z689⟩,⟨Z1446,Z6477,Z1446,Z1446⟩,⟨(R (R Z2537 u81 81) u97 97),Z7131,(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3294⟩,⟨⟨Z806,Z5441,Z806,Z806⟩,⟨Z1652,(R Z6723 u104 104),Z1652,Z1652⟩,⟨(R u101 Z2738 101),(R (R Z7300 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5460 u56 56),Z811,Z811⟩,⟨Z1657,Z6728,Z1657,Z1657⟩,⟨Z2753,(R (R Z7336 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),Z3861,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5965,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R Z6861 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z7482,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z566,(R Z4812 u8 8),Z566,Z566⟩,⟨Z1248,Z6160,Z1248,Z1248⟩,⟨Z2374,Z6980,Z2374,Z2374⟩,⟨(R u121 Z3142 121),(R Z7812 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z701,(R Z5111 u56 56),Z701,Z701⟩,⟨Z1489,(R (R Z6541 u44 44) u108 108),Z1489,Z1489⟩,⟨Z2568,Z7136,Z2568,Z2568⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z827,Z5591,Z827,Z827⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6748,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2801,(R Z7374 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4035 u8 8) u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1137,(R (R Z6003 u44 44) u108 108),Z1137,Z1137⟩,⟨Z2168,Z6877,Z2168,Z2168⟩,⟨(R u57 Z2949 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4858 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u82 Z1347 82),Z6229,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2403,(R (R Z7017 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3198,(R (R Z7831 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z728,Z5172,Z728,Z728⟩,⟨(R u30 Z1514 30),(R Z6612 u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2588,Z7166,Z2588,Z2588⟩,Z3343⟩⟩,⟨⟨⟨Z172,Z3746,Z172,Z172⟩,⟨(R u91 Z970 91),Z5735,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),Z6773,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2840,(R (R Z7427 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z480,(R Z4753 u8 8),Z480,Z480⟩,⟨Z1183,Z6030,Z1183,Z1183⟩,⟨(R u101 Z2304 101),Z6907,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,(R Z7745 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z656,(R Z4902 u8 8),Z656,Z656⟩,⟨(R u91 Z1384 91),Z6284,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,Z7041,Z2434,Z2434⟩,Z3246⟩,⟨⟨Z757,Z5192,Z757,Z757⟩,⟨(R u27 Z1566 27),(R (R Z6644 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2657 36),(R Z7249 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3413⟩⟩,⟨⟨⟨Z287,Z3813,Z287,Z287⟩,⟨(R u82 Z1026 82),Z5852,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1974 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2892,(R Z7466 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R Z509 u66 66),(R Z4775 u8 8),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6080,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,⟨Z3096,Z7766,Z3096,Z3096⟩⟩,⟨⟨Z678,Z5067,Z678,Z678⟩,⟨(R u27 Z1404 27),Z6454,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,Z7079,Z2471,Z2471⟩,Z3271⟩,⟨⟨Z783,Z5333,Z783,Z783⟩,⟨(R u30 Z1618 30),Z6685,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R Z2696 u100 100),(R (R Z7274 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3603,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z815,Z5479,Z815,Z815⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,⟨(R (R Z2776 u38 38) u56 56),Z7341,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1109 30),Z5969,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z2140 u44 44),(R (R Z6865 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4836 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1253,Z6188,Z1253,Z1253⟩,⟨Z2378,Z6996,Z2378,Z2378⟩,⟨(R u121 Z3150 121),(R (R Z7819 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z708,Z5132,Z708,Z708⟩,⟨(R u30 Z1502 30),Z6546,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u82 Z2574 82),(R Z7148 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z922 82),(R Z5604 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u36 Z1834 36),(R Z6756 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2805,(R (R Z7378 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z406,(R Z4657 u56 56),Z406,Z406⟩,⟨Z1155,Z6008,Z1155,Z1155⟩,⟨(R (R Z2195 u35 35) u44 44),Z6882,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z2955 57),Z7673,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4879 u8 8) u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1362 27),Z6254,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2414,(R (R Z7021 u44 44) u108 108),Z2414,Z2414⟩,⟨(R Z3207 u94 94),Z7835,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z737,Z5177,Z737,Z737⟩,⟨(R u30 Z1518 30),(R (R Z6629 u44 44) u108 108),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u99 Z2623 99),Z7182,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3752,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u91 Z982 91),(R Z5748 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1937 101),Z6777,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2847,Z7432,Z2847,Z2847⟩⟩,⟨⟨Z486,(R Z4757 u8 8),Z486,Z486⟩,⟨(R u85 Z1188 85),Z6040,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2313 101),Z6912,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7749 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4914,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z6310,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,Z7047,Z2439,Z2439⟩,Z3253⟩,⟨⟨Z761,(R Z5218 u56 56),Z761,Z761⟩,⟨(R u91 Z1584 91),(R (R Z6650 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2667 36),Z7253,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3818,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u82 Z1030 82),(R Z5863 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1998 101),Z6827,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2900,(R (R Z7470 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R u27 Z522 27),(R Z4781 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z6088,Z1232,Z1232⟩,⟨(R Z2354 u38 38),Z6940,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3102 u108 108),(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z682,Z5072,Z682,Z682⟩,⟨(R u91 Z1424 91),(R (R Z6465 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2485 u104 104),Z7112,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3280⟩,⟨⟨Z796,(R Z5408 u56 56),Z796,Z796⟩,⟨Z1626,Z6700,Z1626,Z1626⟩,⟨Z2700,Z7279,Z2700,Z2700⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3637,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z819,Z5491,Z819,Z819⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z6740 u104 104),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2790,Z7357,Z2790,Z2790⟩⟩,⟨⟨Z384,Z3882,Z384,Z384⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5984,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z2160,Z6869,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7650,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z592,(R (R Z4845 u8 8) u56 56),Z592,Z592⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6203 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2382,Z2382⟩,⟨(R u30 Z3173 30),(R (R Z7823 u44 44) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z718 u94 94),(R Z5144 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1506 30),Z6562,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u82 Z2580 82),(R (R Z7154 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3703,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z5649 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u37 Z1880 37),Z6760,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2828 u56 56),(R (R Z7382 u44 44) u108 108),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4736 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,Z6016,Z1167,Z1167⟩,⟨(R Z2219 u108 108),Z6891,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z7678,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z639,(R Z4888 u8 8),Z639,Z639⟩,⟨(R u27 Z1369 27),(R (R Z6265 u44 44) u108 108),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2421,Z7025,Z2421,Z2421⟩,⟨Z3211,Z7842,Z3211,Z3211⟩⟩,⟨⟨Z747,Z5182,Z747,Z747⟩,⟨(R u30 Z1522 30),(R (R Z6633 u44 44) u108 108),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u99 Z2636 99),(R (R Z7195 u44 44) u108 108),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3380⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3760,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1011 u18 18),Z5752,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1941 101),(R (R Z6786 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2854,Z7448,Z2854,Z2854⟩⟩,⟨⟨Z492,(R Z4762 u8 8),Z492,Z492⟩,⟨Z1194,Z6062,Z1194,Z1194⟩,⟨(R u101 Z2322 101),Z6920,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7753 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z5008 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),(R Z6320 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,(R Z7060 u104 104),Z2449,Z2449⟩,Z3260⟩,⟨⟨Z770,Z5261,Z770,Z770⟩,⟨(R u91 Z1591 91),Z6657,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2678,(R Z7266 u104 104),Z2678,Z2678⟩,Z3441⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3825,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1034,Z5872,Z1034,Z1034⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6843,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2910 u104 104),Z7474,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4795 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,Z6130,Z1236,Z1236⟩,⟨Z2361,Z6945,Z2361,Z2361⟩,⟨(R u57 Z3112 57),(R Z7804 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z686,Z5083,Z686,Z686⟩,⟨(R u91 Z1428 91),Z6469,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),Z7116,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z802 u8 8),Z5432,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1649,Z6715,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z7292,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z823,(R Z5504 u56 56),Z823,Z823⟩,⟨(R u99 Z1811 99),Z6744,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2795,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2795,Z2795⟩⟩,⟨⟨Z391,Z3891,Z391,Z391⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5999 u104 104),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z2164 u108 108),Z6873,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7663 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z603,(R Z4852 u8 8),Z603,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6209,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R Z7013 u104 104),Z2389,Z2389⟩,⟨Z3187,(R (R Z7827 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R Z722 u94 94),Z5162,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1510 30),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2584,Z7159,Z2584,Z2584⟩,Z3321⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3739,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z936,(R Z5689 u56 56),Z936,Z936⟩,⟨(R u101 Z1889 101),Z6767,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2832,Z7388,Z2832,Z2832⟩⟩,⟨⟨Z455,(R (R Z4747 u8 8) u56 56),Z455,Z455⟩,⟨(R u85 Z1176 85),Z6022,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z2291 37),Z6899,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,(R (R Z4898 u8 8) u56 56),Z647,Z647⟩,⟨(R u91 Z1380 91),Z6270,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2430,Z7030,Z2430,Z2430⟩,⟨Z3237,Z7848,Z3237,Z3237⟩⟩,⟨⟨Z752,(R Z5188 u56 56),Z752,Z752⟩,⟨Z1553,(R (R Z6638 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2649,Z7228,Z2649,Z2649⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3787,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1018 82),(R Z5848 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1961 37),Z6790,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z501,(R Z4767 u8 8),Z501,Z501⟩,⟨Z1203,(R (R Z6073 u44 44) u108 108),Z1203,Z1203⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨(R Z3075 u44 44),Z7761,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u30 Z674 30),Z5060,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1399 27),Z6325,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2458 u44 44),Z7072,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3265⟩,⟨⟨Z774,Z5301,Z774,Z774⟩,⟨(R u91 Z1598 91),Z6669,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2688,(R Z7270 u104 104),Z2688,Z2688⟩,Z3462⟩⟩,⟨⟨⟨Z331,Z3840,Z331,Z331⟩,⟨(R u85 Z1072 85),Z5954,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2096 121),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2928 57),Z7478,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4801 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1242,(R (R Z6142 u44 44) u108 108),Z1242,Z1242⟩,⟨Z2367,Z6976,Z2367,Z2367⟩,⟨(R u121 Z3132 121),(R Z7808 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 Z690 30),Z5091,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,⟨Z2541,Z7132,Z2541,Z2541⟩,Z3297⟩,⟨⟨Z807,Z5443,Z807,Z807⟩,⟨(R Z1653 u94 94),(R (R Z6724 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2740 101),Z7301,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z812,Z5462,Z812,Z812⟩,⟨(R Z1658 u94 94),Z6729,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2758,Z7337,Z2758,Z2758⟩⟩,⟨⟨(R Z348 u69 69),Z3863,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5966,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z2112 u97 97),(R Z6862 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2933 121),Z7486,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z576,(R (R Z4822 u8 8) u56 56),Z576,Z576⟩,⟨Z1249,Z6168,Z1249,Z1249⟩,⟨Z2375,(R Z6993 u104 104),Z2375,Z2375⟩,⟨(R u121 Z3143 121),(R Z7813 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z702,Z5121,Z702,Z702⟩,⟨(R u85 Z1493 85),(R (R Z6542 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2570,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2570,Z2570⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z828,(R Z5594 u56 56),Z828,Z828⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6749,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2802,(R Z7375 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z403 u104 104),(R Z4355 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u82 Z1140 82),(R (R Z6004 u44 44) u108 108),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2169 u108 108),Z6878,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4872 u8 8) u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1348 82),Z6233,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2404,(R (R Z7018 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3201,(R (R Z7832 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z729,(R Z5174 u56 56),Z729,Z729⟩,⟨(R u30 Z1515 30),(R Z6614 u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2594,Z7178,Z2594,Z2594⟩,Z3347⟩⟩,⟨⟨⟨Z175,Z3747,Z175,Z175⟩,⟨(R u91 Z971 91),Z5736,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z6774,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z7428,Z2841,Z2841⟩⟩,⟨⟨Z481,(R Z4754 u8 8),Z481,Z481⟩,⟨Z1184,Z6032,Z1184,Z1184⟩,⟨(R u101 Z2307 101),(R Z6909 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7746 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z657,(R Z4903 u8 8),Z657,Z657⟩,⟨(R u91 Z1385 91),Z6289,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,Z7043,Z2435,Z2435⟩,Z3247⟩,⟨⟨Z758,Z5193,Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z6645 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u36 Z2661 36),(R (R Z7250 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3415⟩⟩,⟨⟨⟨Z288,Z3814,Z288,Z288⟩,⟨(R u82 Z1027 82),(R Z5853 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6823,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2894,(R Z7467 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z510 u66 66),(R Z4776 u8 8),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6082,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2350 u38 38),Z6936,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3099 u108 108),(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z679 30),(R Z5069 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1421 91),(R Z6461 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2477,Z7108,Z2477,Z2477⟩,Z3274⟩,⟨⟨Z784,Z5366,Z784,Z784⟩,⟨(R u30 Z1620 30),Z6687,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2697 u100 100),(R (R Z7275 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z816,Z5481,Z816,Z816⟩,⟨(R u36 Z1726 36),Z6733,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7354 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨(R u30 Z1110 30),Z5972,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2148,(R (R Z6866 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z2937 121),Z7646,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4837 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1254,Z6194,Z1254,Z1254⟩,⟨Z2379,Z6997,Z2379,Z2379⟩,⟨Z3155,(R (R Z7820 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z710,(R Z5134 u56 56),Z710,Z710⟩,⟨(R u30 Z1503 30),Z6550,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u82 Z2577 82),(R Z7150 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z924 82),Z5606,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u36 Z1837 36),(R (R Z6757 u44 44) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2806,(R (R Z7379 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z411 1),(R Z4659 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1156,Z6010,Z1156,Z1156⟩,⟨(R u99 Z2207 99),Z6883,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2956 57),Z7674,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,(R Z4882 u8 8),Z618,Z618⟩,⟨(R u27 Z1365 27),Z6256,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2415,Z7022,Z2415,Z2415⟩,⟨(R Z3208 u94 94),Z7836,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z739,(R Z5179 u56 56),Z739,Z739⟩,⟨(R u30 Z1519 30),(R (R Z6630 u44 44) u108 108),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u99 Z2626 99),Z7183,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3756,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z989,(R Z5749 u56 56),Z989,Z989⟩,⟨(R u101 Z1938 101),Z6781,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,(R Z7445 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z488,(R Z4759 u8 8),Z488,Z488⟩,⟨(R u85 Z1189 85),Z6044,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2316 101),Z6915,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7750 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4917 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z6311,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,Z7051,Z2443,Z2443⟩,Z3257⟩,⟨⟨Z763,Z5219,Z763,Z763⟩,⟨(R u91 Z1585 91),(R (R Z6652 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2674,Z7254,Z2674,Z2674⟩,Z3436⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3820,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1031 82),(R Z5869 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1999 101),(R Z6840 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2903,(R (R Z7471 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z541 91),(R Z4782 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1233,Z6092,Z1233,Z1233⟩,⟨(R Z2355 u38 38),Z6941,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3103 u108 108),(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 Z683 30),Z5077,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1425 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7113,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3283⟩,⟨⟨(R Z798 u8 8),(R Z5412 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1640,Z6710,Z1640,Z1640⟩,⟨(R u37 Z2703 37),Z7280,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z820,Z5492,Z820,Z820⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z6741 u44 44) u108 108),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2791,Z7358,Z2791,Z2791⟩⟩,⟨⟨Z385,Z3883,Z385,Z385⟩,⟨(R u85 Z1124 85),Z5990,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2161,Z6870,Z2161,Z2161⟩,⟨(R u121 Z2941 121),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z593,(R Z4846 u8 8),Z593,Z593⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6205 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2385,(R Z7010 u104 104),Z2385,Z2385⟩,⟨(R u30 Z3174 30),(R (R Z7824 u44 44) u108 108),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z719,Z5146,Z719,Z719⟩,⟨(R u30 Z1507 30),Z6568,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2581,(R (R Z7155 u44 44) u108 108),Z2581,Z2581⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5656,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u37 Z1881 37),Z6761,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2829 u56 56),Z7383,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4740 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1168,Z6018,Z1168,Z1168⟩,⟨Z2276,(R Z6893 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7679,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z640,(R (R Z4890 u8 8) u56 56),Z640,Z640⟩,⟨(R u27 Z1377 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,Z7026,Z2424,Z2424⟩,⟨Z3219,Z7843,Z3219,Z3219⟩⟩,⟨⟨Z749,(R Z5183 u56 56),Z749,Z749⟩,⟨(R u30 Z1524 30),(R (R Z6634 u44 44) u108 108),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u99 Z2639 99),Z7196,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3382⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3762,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1013 u18 18),(R Z5798 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1957 u104 104),Z6787,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2855,Z7449,Z2855,Z2855⟩⟩,⟨⟨Z495,(R (R Z4764 u8 8) u56 56),Z495,Z495⟩,⟨Z1199,Z6064,Z1199,Z1199⟩,⟨Z2325,Z6922,Z2325,Z2325⟩,⟨Z3052,Z7754,Z3052,Z3052⟩⟩,⟨⟨Z671,Z5027,Z671,Z671⟩,⟨(R u27 Z1396 27),(R (R Z6321 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2450,(R (R Z7061 u44 44) u108 108),Z2450,Z2450⟩,Z3262⟩,⟨⟨Z771,(R Z5264 u56 56),Z771,Z771⟩,⟨(R u91 Z1592 91),Z6658,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2680,(R Z7267 u104 104),Z2680,Z2680⟩,Z3443⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3830,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1035,(R Z5922 u104 104),Z1035,Z1035⟩,⟨(R u57 Z2067 57),Z6845,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2911 u104 104),Z7475,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4796 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1237,Z6132,Z1237,Z1237⟩,⟨Z2362,Z6972,Z2362,Z2362⟩,⟨(R u57 Z3116 57),(R Z7805 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u30 Z687 30),(R Z5084 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1429 91),Z6473,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),(R Z7129 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3291⟩,⟨⟨(R Z803 u8 8),Z5436,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1650,Z6716,Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z7297,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z824,(R Z5505 u56 56),Z824,Z824⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6745,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨Z2796,(R Z7371 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z393,(R Z4015 u8 8),Z393,Z393⟩,⟨(R u85 Z1131 85),(R Z6000 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2165 u108 108),Z6874,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7664 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,(R (R Z4855 u8 8) u56 56),Z605,Z605⟩,⟨Z1307,Z6210,Z1307,Z1307⟩,⟨Z2392,(R Z7014 u104 104),Z2392,Z2392⟩,⟨Z3192,(R (R Z7828 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R Z723 u94 94),Z5165,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1511 30),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u82 Z2585 82),Z7160,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u27 Z941 27),Z5691,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1891 101),Z6769,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2834,Z7390,Z2834,Z2834⟩⟩,⟨⟨Z459,(R Z4749 u8 8),Z459,Z459⟩,⟨(R u85 Z1177 85),Z6023,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2294 37),Z6901,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),(R Z7742 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z650,(R (R Z4899 u8 8) u56 56),Z650,Z650⟩,⟨(R u91 Z1381 91),Z6272,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,Z7032,Z2431,Z2431⟩,Z3239⟩,⟨⟨Z753,(R Z5189 u56 56),Z753,Z753⟩,⟨(R u27 Z1559 27),(R (R Z6639 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,(R Z7230 u104 104),Z2651,Z2651⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3789,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1019 82),(R Z5849 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1962 37),Z6791,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2886,(R Z7462 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z504,(R Z4769 u8 8),Z504,Z504⟩,⟨Z1206,(R (R Z6074 u44 44) u108 108),Z1206,Z1206⟩,⟨Z2341,Z6927,Z2341,Z2341⟩,⟨(R Z3076 u44 44),Z7762,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z675,Z5061,Z675,Z675⟩,⟨(R u27 Z1400 27),Z6328,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2460 u44 44),(R Z7074 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3267⟩,⟨⟨Z775,(R Z5309 u56 56),Z775,Z775⟩,⟨Z1603,Z6672,Z1603,Z1603⟩,⟨Z2691,(R Z7271 u104 104),Z2691,Z2691⟩,Z3463⟩⟩,⟨⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R u85 Z1077 85),Z5958,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2100 121),(R Z6857 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4802 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1244,(R (R Z6144 u44 44) u108 108),Z1244,Z1244⟩,⟨Z2368,Z6977,Z2368,Z2368⟩,⟨(R u121 Z3136 121),(R Z7809 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u30 Z691 30),Z5093,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1473 u21 21),Z6485,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2547,Z7133,Z2547,Z2547⟩,Z3299⟩,⟨⟨Z808,(R Z5450 u56 56),Z808,Z808⟩,⟨(R Z1654 u94 94),Z6725,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7303,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33449 ok33449)
