import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s17148 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 693629115714191368) (lf 155655) (lf 155655)) (node (lf 12819243183) (lf 9445795912016963928112) (lf 12819243183) (lf 12819243183)) (lf 136904835915977) (lf 14363033686)) (node (node (lf 2080579607) (lf 9445453618654073847820) (lf 2080579607) (lf 2080579607)) (lf 12953526441) (lf 1859763) (lf 963886879764824104)) (node (node (lf 1302559) (lf 990895278289027086) (lf 1302559) (lf 1302559)) (lf 141300197744801) (lf 1153061709118619838) (lf 1044933528968298504)) (node (node (lf 57727112224777) (lf 792721501656055840) (lf 57727112224777) (lf 57727112224777)) (lf 69825364418591) (lf 138548935098396) (lf 990888681219186736))) (node (node (node (lf 1543577607) (lf 8117360100739585015816) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607917) (lf 127550328799302) (lf 132504104607917) (lf 132504104607917)) (lf 68726792429613) (lf 131956831289446)) (node (node (lf 87971199107208) (lf 8707709956493916209164) (lf 87971199107208) (lf 87971199107208)) (lf 35738222026797) (lf 1040503) (lf 900825490133614636)) (node (node (lf 106113677893785) (lf 1044956066809085966) (lf 106113677893785) (lf 106113677893785)) (lf 1646728) (lf 70926620958785) (lf 1112516660705427468)) (node (node (lf 6789194545579406164104) (lf 1044923081460154400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6510321697) (lf 125355600674856) (lf 135804450734150))) (node (node (node (lf 756688309476966532) (lf 1062924286098538504) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482805) (lf 129749620605008) (lf 1482805) (lf 1482805)) (lf 139654084739246) (lf 6862963500321660567580)) (node (node (lf 1286173) (lf 1044912086343991308) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 17114833147) (lf 1117009268303659066)) (node (node (lf 450388552992489509) (lf 792718202181648410) (lf 450388552992489509) (lf 450388552992489509)) (lf 16376365269) (lf 3440943) (lf 7986724878)) (node (node (lf 7315234853) (lf 846766894597242916) (lf 7315234853) (lf 7315234853)) (lf 7315726437) (lf 138550143057966) (lf 1062977067421630568))) (node (node (node (lf 2013388806) (lf 1062926485121253388) (lf 2013388806) (lf 2013388806)) (lf 1466519) (lf 16175145137) (lf 9298275991627431346204)) (node (node (lf 4093878285) (lf 1062937480237678606) (lf 4093878285) (lf 4093878285)) (lf 12953575611) (lf 141304224653533) (lf 1026938377012543574)) (node (node (lf 8412526037914533249156) (lf 990876586725834778) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68725987057755) (lf 3416479) (lf 98417028874272)) (node (node (lf 103915728511117) (lf 8707709976285125509168) (lf 103915728511117) (lf 103915728511117)) (lf 15638257831) (lf 138550948364346) (lf 693629111150690312)))) (node (node (node (node (lf 1106053) (lf 720650711867850760) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 1044938474622861372) (lf 62125695688749) (lf 62125695688749)) (lf 132506789388489) (lf 16644735096)) (node (node (lf 14429642899) (lf 8117306059743079727116) (lf 14429642899) (lf 14429642899)) (lf 16711622809) (lf 8389599349) (lf 8486529186987256873000)) (node (node (lf 52228882915343) (lf 5369282574) (lf 52228882915343) (lf 52228882915343)) (lf 106115288670369) (lf 70927023808625) (lf 806229005090111500)) (node (node (lf 92919941079177) (lf 8117414157129253093408) (lf 92919941079177) (lf 92919941079177)) (lf 6510338141) (lf 14228373534) (lf 1044933531652653104))) (node (node (node (lf 10134560903) (lf 846751501434454024) (lf 10134560903) (lf 10134560903)) (node (lf 1080961229026328744) (lf 1044956066809086022) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 139104396091621) (lf 138555109113976)) (node (node (lf 101165808427144) (lf 1044912086343794700) (lf 101165808427144) (lf 101165808427144)) (lf 33539064504349) (lf 2023639) (lf 1035937877001551916)) (node (node (lf 8265006124671624773784) (lf 1062977062656868366) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7516979281) (lf 141304358904033) (lf 98417028366350)) (node (node (lf 8560118009301034107016) (lf 8560280130087163756576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8657838161) (lf 138549740404776) (lf 120952453726259))) (node (node (node (lf 900812294652502150) (lf 8707854069482969071624) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 846777897163571364) (lf 1044956066809102428) (lf 846777897163571364) (lf 846777897163571364)) (lf 70926084186193) (lf 954862087518453788)) (node (node (lf 51129505521691) (lf 720660604922314766) (lf 51129505521691) (lf 51129505521691)) (lf 106115557138589) (lf 2072701) (lf 125358554284132)) (node (node (lf 125906229436579) (lf 8117414153830718210074) (lf 125906229436579) (lf 125906229436579)) (lf 135254360342678) (lf 3408183) (lf 806234503587856410)) (node (node (lf 33538393350181) (lf 990882084149575716) (lf 33538393350181) (lf 33538393350181)) (lf 128108474425509) (lf 123157382692916) (lf 1153051258992459884))) (node (node (node (lf 221203) (lf 693631313797922828) (lf 221203) (lf 221203)) (lf 1368215) (lf 141303419347121) (lf 1117009266424610846)) (node (node (lf 88521223397517) (lf 990882084149297166) (lf 88521223397517) (lf 88521223397517)) (lf 12819325103) (lf 139104664395965) (lf 8855473108646722584676)) (node (node (lf 6912548903) (lf 1153006175592890394) (lf 6912548903) (lf 6912548903)) (lf 558499136593936412) (lf 85772107743256) (lf 98417297113124)) (node (node (lf 130304812884133) (lf 1044931877553094704) (lf 130304812884133) (lf 130304812884133)) (lf 66527500755045) (lf 131954281152576) (lf 846751500762988552)))) (node (node (node (node (lf 1335431) (lf 6493992579054663139336) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 8560280145480326545468) (lf 35737416605737) (lf 35737416605737)) (lf 9150666052579048063176) (lf 131956428636256)) (node (node (lf 2214797321) (lf 8117360102938608271372) (lf 2214797321) (lf 2214797321)) (lf 94905178124558541550665754) (lf 16712114405) (lf 9150620980841263448104)) (node (node (lf 87971601793174) (lf 129749620408334) (lf 87971601793174) (lf 87971601793174)) (lf 7121298999747529801888) (lf 70927023611969) (lf 846775145632071692)) (node (node (lf 97318121808009) (lf 87966299504672) (lf 97318121808009) (lf 97318121808009)) (lf 6510338129) (lf 131951999451166) (lf 103366106071100))) (node (node (node (lf 21991843241990) (lf 74772159971336) (lf 21991843241990) (lf 21991843241990)) (node (lf 434227) (lf 129749620604998) (lf 434227) (lf 434227)) (lf 1135039063399366828) (lf 954848893110288408)) (node (node (lf 405355854179819538) (lf 76972122832908) (lf 405355854179819538) (lf 405355854179819538)) (lf 35738221977645) (lf 141303956283625) (lf 1026937274816561196)) (node (node (lf 303139) (lf 720660609083113498) (lf 303139) (lf 303139)) (lf 7516979281) (lf 141304224555201) (lf 103358119960590)) (node (node (lf 58278008946722) (lf 1153009474127773728) (lf 58278008946722) (lf 58278008946722)) (lf 17181712604) (lf 105564659515436) (lf 129754385449040))) (node (node (node (lf 360461) (lf 738667307118739468) (lf 360461) (lf 360461)) (node (lf 93696104730989123072213014) (lf 9445777921807710224476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70926084153393) (lf 116561655595036)) (node (node (lf 33537051025421) (lf 1062934181702746126) (lf 33537051025421) (lf 33537051025421)) (lf 9298023808194401697948) (lf 68726792364093) (lf 1008923977697722454)) (node (node (lf 125906229469349) (lf 84667764621338) (lf 125906229469349) (lf 125906229469349)) (lf 8120885273) (lf 3522875) (lf 990890334647713818)) (node (node (lf 59927477755949) (lf 1044925280483409956) (lf 59927477755949) (lf 59927477755949)) (lf 1099008067021611234) (lf 138550545711156) (lf 6493884492663606050824))) (node (node (node (lf 945853788618670227) (lf 6493974566855176880140) (lf 945853788618670227) (lf 945853788618670227)) (lf 4362543157) (lf 2007267) (lf 900825489865179176)) (node (node (lf 121506572230797) (lf 1153011673150554126) (lf 121506572230797) (lf 121506572230797)) (lf 17114325151) (lf 9445872513900345000124) (lf 806221308240166920)) (node (node (lf 11745419399) (lf 738678304516898848) (lf 11745419399) (lf 11745419399)) (lf 139103322218653) (lf 14228324376) (lf 98417297309732)) (node (node (lf 1062952877965025444) (lf 1062946276331094064) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 66527500754985) (lf 1736904) (lf 1044909887320080392)))) (node (node (node (node (lf 11074084997) (lf 8117306057544056471560) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783081) (lf 1153024867290562620) (lf 106114751783081) (lf 106114751783081)) (lf 9150666052578913616040) (lf 126459138850916)) (node (node (lf 2214797321) (lf 846753700457709580) (lf 2214797321) (lf 2214797321)) (lf 1126004373065261234) (lf 16980549813) (lf 900818893063749676)) (node (node (lf 432380750814478360) (lf 127550328799246) (lf 432380750814478360) (lf 432380750814478360)) (lf 9445602263833815416992) (lf 70926889525345) (lf 990890333708189708)) (node (node (lf 128104447385737) (lf 1062937480237989920) (lf 128104447385737) (lf 128104447385737)) (lf 53332689952801) (lf 94569274638376) (lf 1044938479656304700))) (node (node (node (lf 110511187370119) (lf 1062924286098456584) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482931) (lf 1044956066809086032) (lf 1482931) (lf 1482931)) (lf 1974503) (lf 1008916277895102488)) (node (node (lf 86871888846994) (lf 990868890144440332) (lf 86871888846994) (lf 86871888846994)) (lf 33538661785629) (lf 1121531563521933496) (lf 1035937877538422836)) (node (node (lf 55528894308389) (lf 738675006653104154) (lf 55528894308389) (lf 55528894308389)) (lf 134155184283858) (lf 9482761497348356702400) (lf 120958292295694)) (node (node (lf 3288702989) (lf 792723699739787300) (lf 3288702989) (lf 3288702989)) (lf 15504023779) (lf 125355869110316) (lf 1153042459476590643))) (node (node (node (lf 10470137988) (lf 76971182768140) (lf 10470137988) (lf 10470137988)) (lf 1515671) (lf 16175177961) (lf 1008922875233304604)) (node (node (lf 6241394717) (lf 87965628104718) (lf 6241394717) (lf 6241394717)) (lf 8523358271) (lf 139105067180253) (lf 1117018065336205412)) (node (node (lf 125906229436549) (lf 84668704227354) (lf 125906229436549) (lf 125906229436549)) (lf 6376104027) (lf 3408249) (lf 87968916750368)) (node (node (lf 59926403915789) (lf 8707854084876131860516) (lf 59926403915789) (lf 59926403915789)) (lf 1099008066820260004) (lf 123157785346106) (lf 8117197971152999383048))) (node (node (node (lf 1879244818) (lf 8117288045344570212364) (lf 1879244818) (lf 1879244818)) (lf 12953526453) (lf 2023635) (lf 1080973873006903336)) (node (node (lf 121508719763613) (lf 96763331870734) (lf 121508719763613) (lf 121508719763613)) (lf 70922862469153) (lf 2089087) (lf 98415418064904)) (node (node (lf 22542605918217) (lf 8707601881097975398432) (lf 22542605918217) (lf 22542605918217)) (lf 138553297895580) (lf 13423050780) (lf 98418102419504)) (node (node (lf 1433647) (lf 8707854091473201627184) (lf 1433647) (lf 1433647)) (lf 66528037642281) (lf 16107765872) (lf 6493947543058389352456))))) (node (node (node (node (node (lf 286727) (lf 8707556831907562078216) (lf 286727) (lf 286727)) (node (lf 104465417232550) (lf 103359462293564) (lf 104465417232550) (lf 104465417232550)) (lf 136904835915945) (lf 15034122336)) (node (node (lf 5838675991) (lf 6493992581253686394892) (lf 5838675991) (lf 5838675991)) (lf 12953526425) (lf 1728691) (lf 1008922876038610984)) (node (node (lf 18144022454287) (lf 103360401735694) (lf 18144022454287) (lf 18144022454287)) (lf 106115557105825) (lf 2105473) (lf 1112516660436992008)) (node (node (lf 57727649128457) (lf 8707655924293503942688) (lf 57727649128457) (lf 57727649128457)) (lf 432397797070389278) (lf 92369580261406) (lf 990890336124108848))) (node (node (node (lf 2617319431) (lf 792708307516522504) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607913) (lf 129749620490310) (lf 132504104607913) (lf 132504104607913)) (lf 504463088763568172) (lf 136355548954736)) (node (node (lf 101165808427158) (lf 76971183226892) (lf 101165808427158) (lf 101165808427158)) (lf 35738222026781) (lf 2040055) (lf 8855301941074556616748)) (node (node (lf 123708011454621) (lf 1062970465587003406) (lf 123708011454621) (lf 123708011454621)) (lf 15570903176) (lf 70926084087873) (lf 1062947927746248716)) (node (node (lf 8560081976655523119240) (lf 1062937480238071840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 70925010313297) (lf 126455112319016) (lf 16576659526))) (node (node (node (lf 900803497552822404) (lf 1152996279988125704) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094074917) (lf 140746079060048) (lf 4094074917) (lf 4094074917)) (lf 1974385) (lf 7084324429206577840156)) (node (node (lf 2214830107) (lf 1062926485121908748) (lf 2214830107) (lf 2214830107)) (lf 139101174472891) (lf 16980598971) (lf 116561655889984)) (node (node (lf 95119098552483) (lf 8117360110635189665818) (lf 95119098552483) (lf 95119098552483)) (lf 1761367) (lf 3391797) (lf 127555362160654)) (node (node (lf 4094009357) (lf 8117414159328276348964) (lf 4094009357) (lf 4094009357)) (lf 59930430971941) (lf 102266661453876) (lf 1062977063395098728))) (node (node (node (lf 3087130630) (lf 1152998479010840588) (lf 3087130630) (lf 3087130630)) (lf 1564839) (lf 17248952497) (lf 954855490582806558)) (node (node (lf 6241361933) (lf 846766893925957646) (lf 6241361933) (lf 6241361933)) (lf 12953575599) (lf 141304224653501) (lf 1080981572541087830)) (node (node (lf 8412526040113556504708) (lf 8560280126788628873242) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68725987057693) (lf 3539325) (lf 792723697793630244)) (node (node (lf 130304812916909) (lf 96762392526896) (lf 130304812916909) (lf 130304812916909)) (lf 1108013067185963174) (lf 13423345728) (lf 720650709317566472)))) (node (node (node (node (lf 1204357) (lf 720650712538939400) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 103360401899580) (lf 35737416622121) (lf 35737416622121)) (lf 132506789388457) (lf 16913170556)) (node (node (lf 14429708439) (lf 738667311011233804) (lf 14429708439) (lf 14429708439)) (lf 9150449853405299277976) (lf 8121131061) (lf 8855464068462118993960)) (node (node (lf 88521357615255) (lf 120952453644302) (lf 88521357615255) (lf 88521357615255)) (lf 141300197695665) (lf 70927023808609) (lf 1112473779751305228)) (node (node (lf 128104447402149) (lf 846764697184600096) (lf 128104447402149) (lf 128104447402149)) (lf 53332690051153) (lf 117658348077086) (lf 1062947930162167856))) (node (node (node (lf 11208302727) (lf 8117414143935113560072) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564880044) (lf 1062970465587003462) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 139104396091565) (lf 139654620758136)) (node (node (lf 32437673631771) (lf 1062926485121712140) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 2039929) (lf 1080973873275338796)) (node (node (lf 1008911880453079196) (lf 1153051255569743886) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 786513) (lf 141304358904001) (lf 98417296834574)) (node (node (lf 3154485283) (lf 8707854082677108604960) (lf 3154485283) (lf 3154485283)) (lf 6510223393) (lf 95669054717996) (lf 120958292295760))) (node (node (node (lf 900812294652502148) (lf 1062924286098653192) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675520925874) (lf 1062970465587019868) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 70926084186161) (lf 7896017197248293535772)) (node (node (lf 1946378253) (lf 846761396367736846) (lf 1946378253) (lf 1946378253)) (lf 139101174472885) (lf 70926889492573) (lf 131955624050800)) (node (node (lf 99517413531813) (lf 846761398649716762) (lf 99517413531813) (lf 99517413531813)) (lf 16510541974) (lf 3424567) (lf 806241100657721370)) (node (node (lf 26941055082509) (lf 90166262284324) (lf 26941055082509) (lf 26941055082509)) (lf 130307497681061) (lf 125356405981236) (lf 630578715562180616))) (node (node (node (lf 10403111059) (lf 8117261023746805940236) (lf 10403111059) (lf 10403111059)) (lf 2023591) (lf 141303419314353) (lf 900814494748737576)) (node (node (lf 103914654638235) (lf 90166262005774) (lf 103914654638235) (lf 103914654638235)) (lf 12819325087) (lf 139104127525053) (lf 9150621013826612281444)) (node (node (lf 11745435815) (lf 9445777885523826507802) (lf 11745435815) (lf 11745435815)) (lf 68175962783772) (lf 86871619387416) (lf 98417297195044)) (node (node (lf 130303739076749) (lf 990888681219424304) (lf 130303739076749) (lf 130303739076749)) (lf 57731273498665) (lf 136352327729216) (lf 74772159512584)))) (node (node (node (node (lf 1335443) (lf 6936714436824497684488) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 8707854098070271393852) (lf 62125695672361) (lf 62125695672361)) (lf 9150666052579048063144) (lf 136354475212896)) (node (node (lf 270361) (lf 792710506539778060) (lf 270361) (lf 270361)) (lf 105016045559963) (lf 16712114389) (lf 9150666016837537234984)) (node (node (lf 104464343359642) (lf 140746078863374) (lf 104464343359642) (lf 104464343359642)) (lf 9445602264933595545776) (lf 70926889590897) (lf 98415686500364)) (node (node (lf 128104984289445) (lf 990879885126320160) (lf 128104984289445) (lf 128104984289445)) (lf 8657838175) (lf 136350046027806) (lf 135802303070268))) (node (node (node (lf 1610686470) (lf 990866690986786824) (lf 1610686470) (lf 1610686470)) (node (lf 483379) (lf 140746079060038) (lf 483379) (lf 483379)) (lf 131957302001836) (lf 8412490000317058220056)) (node (node (lf 405355854314037266) (lf 1044912086343876620) (lf 405355854314037266) (lf 405355854314037266)) (lf 35738221977629) (lf 1153058410315284712) (lf 7084387492795500675124)) (node (node (lf 11208532131) (lf 8560009910810986151962) (lf 11208532131) (lf 11208532131)) (lf 7516979281) (lf 141303956250817) (lf 103366105989134)) (node (node (lf 1417261) (lf 8707908125872637149216) (lf 1417261) (lf 1417261)) (lf 15101296800) (lf 13423181868) (lf 120958292312156))) (node (node (node (lf 2953019405) (lf 792710503452491788) (lf 2953019405) (lf 2953019405)) (lf 1515699) (lf 62129454063665) (lf 1080973872201596956)) (node (node (lf 51131384569883) (lf 1153006175592333326) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401632412) (lf 114852675792889672658419772) (lf 1117010368754810966)) (node (node (lf 125905424130181) (lf 990876586591436826) (lf 125905424130181) (lf 125905424130181)) (lf 8120967193) (lf 3375425) (lf 98416626221082)) (node (node (lf 59926672416781) (lf 1062939679261327396) (lf 59926672416781) (lf 59926672416781)) (lf 9003074085041039229092) (lf 105565599039546) (lf 6936606350433440595976))) (node (node (node (lf 1946361875) (lf 6936696424625011425292) (lf 1946361875) (lf 1946361875)) (lf 8120639541) (lf 2007251) (lf 116561655693352)) (node (node (lf 121508719730843) (lf 96761721257998) (lf 121508719730843) (lf 121508719730843)) (lf 1581121) (lf 9445872513899808129212) (lf 806234502379896840)) (node (node (lf 15503581351) (lf 738678305187987488) (lf 15503581351) (lf 15503581351)) (lf 123160135106716) (lf 86871887822876) (lf 1062947929356861476)) (node (node (lf 1062946280693858444) (lf 1153018270220681264) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66528037642341) (lf 15034024032) (lf 1062924286097997832)))) (node (node (node (node (lf 11074117765) (lf 738665111987978248) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 8707908141265799938108) (lf 132504104607919) (lf 132504104607919)) (lf 893035) (lf 131956697071716)) (node (node (lf 88520954929289) (lf 8117414146134136815628) (lf 88520954929289) (lf 88520954929289)) (lf 1126003273486450842) (lf 16443547829) (lf 8412526040109193527340)) (node (node (lf 106113677910173) (lf 129749620490254) (lf 106113677910173) (lf 106113677910173)) (lf 5771943942) (lf 70926889525313) (lf 98415686696972)) (node (node (lf 101716705222793) (lf 1153009474127577120) (lf 101716705222793) (lf 101716705222793)) (lf 70925010329633) (lf 95668786282536) (lf 12013142086))) (node (node (node (lf 110512261111943) (lf 990866690986868744) (lf 110512261111943) (lf 110512261111943)) (node (lf 1532083) (lf 1062970465587003472) (lf 1532083) (lf 1532083)) (lf 2089201) (lf 1117002668952191000)) (node (node (lf 102265185861787) (lf 8560280119092047478796) (lf 102265185861787) (lf 102265185861787)) (lf 68723570810925) (lf 1153058410315186360) (lf 9298185932829023305780)) (node (node (lf 234211372563734562) (lf 738675007592628250) (lf 234211372563734562) (lf 234211372563734562)) (lf 14765695186) (lf 3547567) (lf 120954265763854)) (node (node (lf 7315267629) (lf 8117360116132747804708) (lf 7315267629) (lf 7315267629)) (lf 15504007331) (lf 131952938975276) (lf 129754385449054))) (node (node (node (lf 11543879812) (lf 990868890009583628) (lf 11543879812) (lf 11543879812)) (lf 2023609) (lf 17248952557) (lf 1135023664799907868)) (node (node (lf 33537319477261) (lf 87966299193358) (lf 33537319477261) (lf 33537319477261)) (lf 4228341807) (lf 139105067180221) (lf 1080990367828803686)) (node (node (lf 6641602578041397330052) (lf 1044919782925271066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6241869851) (lf 3449251) (lf 135800424022048)) (node (node (lf 103915728511141) (lf 1044925280483524644) (lf 103915728511141) (lf 103915728511141)) (lf 1099008067021611172) (lf 125356808634426) (lf 630578720930889736))) (node (node (node (lf 3489857554) (lf 720652912501719052) (lf 3489857554) (lf 3489857554)) (lf 12416622761) (lf 2056419) (lf 1117002670025932840)) (node (node (lf 121508719730829) (lf 1062946276330831886) (lf 121508719730829) (lf 121508719730829)) (lf 96718788228421268019740704) (lf 14093889002893308837950) (lf 98415418146824)) (node (node (lf 26940786647049) (lf 792721500045443104) (lf 26940786647049) (lf 26940786647049)) (lf 69825498701911) (lf 14228357148) (lf 135801497763888)) (node (node (lf 3288719375) (lf 9445723854422925869104) (lf 3288719375) (lf 3288719375)) (lf 540493534982864936) (lf 16644636792) (lf 6936669400828223897608))))) (node (node (node (node (node (lf 286739) (lf 6493974564656153624584) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 990895278289109052) (lf 1450033) (lf 1450033)) (lf 128108608430249) (lf 15302557796)) (node (node (lf 10671562903) (lf 738667309400621068) (lf 10671562903) (lf 10671562903)) (lf 16711688377) (lf 9224480056518695862450) (lf 1026937274548125736)) (node (node (lf 52229017165851) (lf 1044938474622779406) (lf 52229017165851) (lf 52229017165851)) (lf 141300197728433) (lf 70927023841401) (lf 1062947927477813256)) (node (node (lf 89464347826477860678582308) (lf 9445525687243228184608) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 567506335982895134) (lf 94568603549726) (lf 990888683031461936))) (node (node (node (lf 4764803079) (lf 8707655911099364409352) (lf 4764803079) (lf 4764803079)) (node (lf 864788446912544936) (lf 140746078945350) (lf 864788446912544936) (lf 864788446912544936)) (lf 558507933760831532) (lf 138554572243056)) (node (node (lf 101165338640520) (lf 990868890010042380) (lf 101165338640520) (lf 101165338640520)) (lf 68723839311931) (lf 2089207) (lf 116561655726124)) (node (node (lf 123708011454617) (lf 127550328913934) (lf 123708011454617) (lf 123708011454617)) (lf 876635) (lf 141304359002361) (lf 1153019920293822476)) (node (node (lf 8560118005452542083208) (lf 1153009474127659040) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 53332555735073) (lf 131952670539816) (lf 135805256138822))) (node (node (node (lf 900812293645844612) (lf 990866691121184776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 1062977062656868432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 62129722695761) (lf 6862999529118679597084)) (node (node (lf 18143888236557) (lf 1152998479011495948) (lf 18143888236557) (lf 18143888236557)) (lf 139100906021045) (lf 17114816699) (lf 1080973874617516096)) (node (node (lf 125905424130211) (lf 792718203121172506) (lf 125905424130211) (lf 125905424130211)) (lf 6376054855) (lf 3522869) (lf 129754385448974)) (node (node (lf 7315365933) (lf 846766896207855652) (lf 7315365933) (lf 7315365933)) (lf 7047258149) (lf 105565196386356) (lf 1112518865902731368))) (node (node (node (lf 3087253519) (lf 6936669403027247153164) (lf 3087253519) (lf 3087253519)) (lf 1564823) (lf 141303419347177) (lf 6862963501421172195358)) (node (node (lf 6241624093) (lf 90164651393038) (lf 6241624093) (lf 6241624093)) (lf 12953575583) (lf 141304224522429) (lf 1135024768069632086)) (node (node (lf 8412526040113757855876) (lf 8707854079378573721626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68176164135002) (lf 3359103) (lf 806241101328810020)) (node (node (lf 130304007577741) (lf 990888681219342384) (lf 130304007577741) (lf 130304007577741)) (lf 1908841) (lf 123158187999296) (lf 738665108095483912)))) (node (node (node (node (lf 1335429) (lf 720650713478463496) (lf 1335429) (lf 1335429)) (node (lf 62125695688745) (lf 1153024867290447932) (lf 62125695688745) (lf 62125695688745)) (lf 136904835899561) (lf 123159664394326)) (node (node (lf 1253401) (lf 792710504929165324) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 8389566517) (lf 9150611973642008690728)) (node (node (lf 105014166282395) (lf 6308806670) (lf 105014166282395) (lf 105014166282395)) (lf 141300197695649) (lf 70927023808577) (lf 806234502648332300)) (node (node (lf 97318121824393) (lf 8560136014899087638560) (lf 97318121824393) (lf 97318121824393)) (lf 70925010329693) (lf 123155906297886) (lf 1153019922709741616))) (node (node (node (lf 91269532549255) (lf 846751503045066760) (lf 91269532549255) (lf 91269532549255)) (node (lf 1080969475564880040) (lf 1153042459476590662) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 139104127590573) (lf 139654889193596)) (node (node (lf 50031738707987) (lf 1152998479011299340) (lf 50031738707987) (lf 50031738707987)) (lf 33539064438813) (lf 8658034793) (lf 1117002670294368300)) (node (node (lf 1008911880453079192) (lf 720660607472500762) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 917585) (lf 141304224751841) (lf 96760446189582)) (node (node (lf 31888924573730) (lf 9445723845626832846880) (lf 31888924573730) (lf 31888924573730)) (lf 70925010214945) (lf 98967589650476) (lf 135804450734160))) (node (node (node (lf 1155085) (lf 8707908112678497615880) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 1153042459476607068) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 62129722499121) (lf 7084387479601361141788)) (node (node (lf 4093878299) (lf 84667764260878) (lf 4093878299) (lf 4093878299)) (lf 7084401006900703232156) (lf 70926889492541) (lf 136353670561912)) (node (node (lf 95119098552453) (lf 8560136011600552755226) (lf 95119098552453) (lf 95119098552453)) (lf 8120967255) (lf 3359035) (lf 98416626024474)) (node (node (lf 59926672416805) (lf 1153011673150832676) (lf 59926672416805) (lf 59926672416805)) (lf 130307766132901) (lf 131953475846196) (lf 5682227753418909384712))) (node (node (node (lf 14161207443) (lf 8559982881516640485388) (lf 14161207443) (lf 14161207443)) (lf 9076653869361316282518) (lf 2023669) (lf 900818892795314216)) (node (node (lf 121506840682651) (lf 1044925280483049486) (lf 121506840682651) (lf 121506840682651)) (lf 17114325179) (lf 9445872513900345131228) (lf 9150666049822886068324)) (node (node (lf 15503532199) (lf 6493992592248802672672) (lf 15503532199) (lf 15503532199)) (lf 68176164134940) (lf 98966247473176) (lf 990882084149420068)) (node (node (lf 130304812884109) (lf 96763332132912) (lf 130304812884109) (lf 130304812884109)) (lf 66528037642343) (lf 138551351017536) (lf 990866690986328072)))) (node (node (node (node (lf 89070240841860) (lf 738665110377365512) (lf 89070240841860) (lf 89070240841860)) (node (lf 62126769446953) (lf 1044938474623057980) (lf 62126769446953) (lf 62126769446953)) (lf 8855486620552901755048) (lf 138553498501216)) (node (node (lf 3825410057) (lf 8707655913298387664908) (lf 3825410057) (lf 3825410057)) (lf 138001394393243) (lf 16712114357) (lf 6862999537914772619308)) (node (node (lf 104464343359638) (lf 120952453726222) (lf 104464343359638) (lf 104464343359638)) (lf 9445602264933595545760) (lf 70926889590881) (lf 135799081844748)) (node (node (lf 101716168319113) (lf 87967239028768) (lf 101716168319113) (lf 101716168319113)) (lf 6510338081) (lf 138549069316126) (lf 990895284127760444))) (node (node (node (lf 2684428294) (lf 74773099495432) (lf 2684428294) (lf 2684428294)) (node (lf 417827) (lf 1153049056546455622) (lf 417827) (lf 417827)) (lf 138554573168812) (lf 116561655562264)) (node (node (lf 102815008792731) (lf 1062926485121794060) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311925) (lf 9445854497302812360888) (lf 8855274923874838855732)) (node (node (lf 15235063971) (lf 8707583863400931000346) (lf 15235063971) (lf 15235063971)) (lf 14430134419) (lf 9482770506747171700928) (lf 12013142030)) (node (node (lf 3288703013) (lf 9445795903220870905888) (lf 3288703013) (lf 3288703013)) (lf 140752589652128) (lf 14228488236) (lf 1044956067815817308))) (node (node (node (lf 2953019405) (lf 846753699786244108) (lf 2953019405) (lf 2953019405)) (lf 1564857) (lf 70926083956785) (lf 1117002669220626460)) (node (node (lf 2214830093) (lf 738678302235164686) (lf 2214830093) (lf 2214830093)) (lf 9298010295745849426076) (lf 114852675792889672658288700) (lf 1117015866312949856)) (node (node (lf 99517413499013) (lf 1044919782925189146) (lf 99517413499013) (lf 99517413499013)) (lf 6443155480) (lf 3547567) (lf 135800021565466)) (node (node (lf 33538124849165) (lf 990882084283973668) (lf 33538124849165) (lf 33538124849165)) (lf 1062977070778040484) (lf 13423296570) (lf 630578719320277000))) (node (node (node (lf 3557007379) (lf 720652910891106316) (lf 3557007379) (lf 3557007379)) (lf 3825541145) (lf 2007219) (lf 1026930677478359080)) (node (node (lf 103914654638221) (lf 96762392346638) (lf 103914654638221) (lf 103914654638221)) (lf 35738221944865) (lf 9335178535360133824700) (lf 806241099449761800)) (node (node (lf 15503515783) (lf 8117306070738196004896) (lf 15503515783) (lf 15503515783)) (lf 1135030266232471708) (lf 94568469331996) (lf 1153019921904435236)) (node (node (lf 1062952877965025420) (lf 990888681353740336) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 62129454227497) (lf 15302459492) (lf 1152996279987585032)))) (node (node (node (node (lf 1105927) (lf 792708305905909768) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 120952453726278) (lf 106114751766697) (lf 106114751766697)) (lf 1941613) (lf 136354743648356)) (node (node (lf 101715631349897) (lf 846753702068322316) (lf 101715631349897) (lf 101715631349897)) (lf 1548349) (lf 16443416757) (lf 7084387488397454164012)) (node (node (lf 106113677910169) (lf 140746078945294) (lf 106113677910169) (lf 106113677910169)) (lf 6845685766) (lf 70926621089889) (lf 135799082041356)) (node (node (lf 128105521225897) (lf 990879885126402080) (lf 128105521225897) (lf 128105521225897)) (lf 6510321745) (lf 105564391079976) (lf 16576544838))) (node (node (node (lf 110511187370117) (lf 74773099577352) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466531) (lf 1153042459476590672) (lf 1466531) (lf 1466531)) (lf 2089191) (lf 1008922874964869144)) (node (node (lf 102265051635858) (lf 8707854071681992327180) (lf 102265051635858) (lf 102265051635858)) (lf 68723570810909) (lf 8523849851) (lf 1035937877941076026)) (node (node (lf 450384154677518370) (lf 6936768489915630878746) (lf 450384154677518370) (lf 450384154677518370)) (lf 16376307922) (lf 3383707) (lf 6308651022)) (node (node (lf 4094009381) (lf 792723700679311396) (lf 4094009381) (lf 4094009381)) (lf 126459139874978) (lf 105564793733166) (lf 140754065293406))) (node (node (node (lf 11544002701) (lf 76972122292236) (lf 11544002701) (lf 11544002701)) (lf 1564851) (lf 16175177905) (lf 9150666010240467468316)) (node (node (lf 51129505521677) (lf 990879885126008846) (lf 51129505521677) (lf 51129505521677)) (lf 4228341791) (lf 141304224719085) (lf 1117019164847833190)) (node (node (lf 8412526040113757855906) (lf 1062934181703188506) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6376087579) (lf 3375485) (lf 98417028759584)) (node (node (lf 97318390243469) (lf 1153011673151029284) (lf 97318390243469) (lf 97318390243469)) (lf 1892455) (lf 131953878499386) (lf 8559919828922833928200))) (node (node (node (lf 3489890322) (lf 8560009903114404757516) (lf 3489890322) (lf 3489890322)) (lf 12416622745) (lf 2056403) (lf 1135017068535447592)) (node (node (lf 990895282853224602) (lf 1153018270220419086) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115691421857) (lf 17249067259) (lf 990866690986631176)) (node (node (lf 57727649128485) (lf 792721500716531744) (lf 57727649128485) (lf 57727649128485)) (lf 53332690001951) (lf 123155772080156) (lf 96762392371248)) (node (node (lf 11142112670088899641358) (lf 1062946276331208752) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 136904835916005) (lf 16913072252) (lf 693629114774667272))))) (node (node (node (node (node (lf 2281848838) (lf 6936696422425988169736) (lf 2281848838) (lf 2281848838)) (node (lf 26941189365801) (lf 103360401817660) (lf 26941189365801) (lf 26941189365801)) (lf 136905372803301) (lf 16107864176)) (node (node (lf 10671546515) (lf 738667310071709708) (lf 10671546515) (lf 10671546515)) (lf 16711622825) (lf 2007157) (lf 1117009267095699496)) (node (node (lf 52229017165839) (lf 1062952873400696846) (lf 52229017165839) (lf 52229017165839)) (lf 141300197728417) (lf 70927023841345) (lf 98415686041612)) (node (node (lf 97318121824421) (lf 846764695573987360) (lf 97318121824421) (lf 97318121824421)) (lf 1843297) (lf 105563719991326) (lf 1112510066051481648))) (node (node (node (lf 4764852231) (lf 9445525674049088651272) (lf 4764852231) (lf 4764852231)) (node (lf 8855301943827497320616) (lf 120952588042310) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 558506284292014124) (lf 139654083887216)) (node (node (lf 828750302635278472) (lf 76972122750988) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064504365) (lf 2023655) (lf 1026930677746794540)) (node (node (lf 1008894837821505688) (lf 129749620604942) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 868442) (lf 141304359002305) (lf 98416625664014)) (node (node (lf 8560118009301034123400) (lf 990879885260718112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 70925010313249) (lf 136350717116456) (lf 140749501890630))) (node (node (node (lf 7379454317793297612932) (lf 8560280116893024223240) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702591025317) (lf 1153051255569743952) (lf 134702591025317) (lf 134702591025317)) (lf 62129722695729) (lf 7084360458003596869660)) (node (node (lf 33537319477275) (lf 9445777877827245113356) (lf 33537319477275) (lf 33537319477275)) (lf 106115557138605) (lf 139654890217658) (lf 123159531028576)) (node (node (lf 99517413499043) (lf 9445525683944693301274) (lf 99517413499043) (lf 99517413499043)) (lf 135254360342678) (lf 3359031) (lf 140749501890574)) (node (node (lf 7315234829) (lf 90165322760228) (lf 7315234829) (lf 7315234829)) (lf 7315693605) (lf 13423247412) (lf 1153049059969204328))) (node (node (node (lf 1204243) (lf 693631313126834188) (lf 1204243) (lf 1204243)) (lf 2023615) (lf 132507057856689) (lf 900822190659158046)) (node (node (lf 51131384569869) (lf 90165322481678) (lf 51131384569869) (lf 51131384569869)) (lf 17114341567) (lf 139104664527069) (lf 1135032464651026532)) (node (node (lf 3154452519) (lf 9445723842328297963546) (lf 3154452519) (lf 3154452519)) (lf 52782799994908) (lf 3383707) (lf 846775147242684452)) (node (node (lf 103915460010125) (lf 96763332050992) (lf 103915460010125) (lf 103915460010125)) (lf 62129454243941) (lf 125357211287616) (lf 792708304429236232)))) (node (node (node (node (lf 1204359) (lf 8707583853505326350344) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 990895278423507004) (lf 62126769446959) (lf 62126769446959)) (lf 128108474212521) (lf 139652339056726)) (node (node (lf 1677910025) (lf 792710505600253964) (lf 1677910025) (lf 1677910025)) (lf 4094124059) (lf 16980582645) (lf 8855473075661373751336)) (node (node (lf 855771900802187414) (lf 127550328717326) (lf 855771900802187414) (lf 855771900802187414)) (lf 141300197630113) (lf 70927023743041) (lf 806241099718197260)) (node (node (lf 101716705222821) (lf 8707709967489032486944) (lf 101716705222821) (lf 101716705222821)) (lf 53332690051105) (lf 125354929586206) (lf 103358791122995))) (node (node (node (lf 1122313) (lf 8707709954294892953608) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 127550328913990) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 138554573168868) (lf 6641530511643681980440)) (node (node (lf 405340461017030674) (lf 990868890010124300) (lf 405340461017030674) (lf 405340461017030674)) (lf 68723570860061) (lf 113643749955258445950943288) (lf 1008922876307046444)) (node (node (lf 1008911880453062808) (lf 720660608143589402) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7516979281) (lf 141304224751809) (lf 98418102239246)) (node (node (lf 58277203640354) (lf 1062937480238186528) (lf 58277203640354) (lf 58277203640354)) (lf 141302345474209) (lf 102266124582956) (lf 127555362160720))) (node (node (node (lf 229389) (lf 720652908340822028) (lf 229389) (lf 229389)) (node (lf 1098981675319574692) (lf 8707908158857985982556) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 70926084153425) (lf 900822190524940316)) (node (node (lf 6241361947) (lf 990876586591076366) (lf 6241361947) (lf 6241361947)) (lf 9298023808194401697964) (lf 70926889361469) (lf 139652205445246)) (node (node (lf 125905692598437) (lf 8707709964190497603610) (lf 125905692598437) (lf 125905692598437)) (lf 6510272537) (lf 3391803) (lf 98416626106394)) (node (node (lf 33538393350157) (lf 990882084149657636) (lf 33538393350157) (lf 33538393350157)) (lf 134706081079461) (lf 136351522422836) (lf 5903588682303826657288))) (node (node (node (lf 14161240211) (lf 6051252709085342334988) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 2056437) (lf 954865386858692648)) (node (node (lf 103914386186381) (lf 1062939679260966926) (lf 103914386186381) (lf 103914386186381)) (lf 12819226783) (lf 9445872513900345131196) (lf 9150666050922397696102)) (node (node (lf 15503515811) (lf 6936714450018637217824) (lf 15503515811) (lf 15503515811)) (lf 139103322218709) (lf 13423018008) (lf 990890335318802468)) (node (node (lf 846773498580074636) (lf 1044931877553176624) (lf 846773498580074636) (lf 846773498580074636)) (lf 62129454243881) (lf 139650862661696) (lf 74773099036680)))) (node (node (node (node (lf 9463472261) (lf 738665111048454152) (lf 9463472261) (lf 9463472261)) (node (lf 504438345926279208) (lf 1062952873400975420) (lf 504438345926279208) (lf 504438345926279208)) (lf 9150666052579047833768) (lf 139653010145376)) (node (node (lf 204809) (lf 9445525676248111906828) (lf 204809) (lf 204809)) (lf 855787295844221082) (lf 16980549861) (lf 7084360466799689891884)) (node (node (lf 104464276209814) (lf 6308888590) (lf 104464276209814) (lf 104464276209814)) (lf 9445602264933595480224) (lf 70926889590849) (lf 98415686582284)) (node (node (lf 128105521160357) (lf 1044923081460072480) (lf 128105521160357) (lf 128105521160357)) (lf 70925010329681) (lf 139648580960286) (lf 103366106267708))) (node (node (node (lf 2684551177) (lf 1044909887320539144) (lf 2684551177) (lf 2684551177)) (node (lf 417811) (lf 120952588042320) (lf 417811) (lf 417811)) (lf 138554371768492) (lf 963880281621315608)) (node (node (lf 837756402579759250) (lf 1152998479011381260) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221912093) (lf 1153058410315284664) (lf 116561655791668)) (node (node (lf 1351717) (lf 6936714446720102334490) (lf 1351717) (lf 1351717)) (lf 117661972979858) (lf 9482770506746634698944) (lf 120952453488654)) (node (node (lf 4094042157) (lf 792723699068698660) (lf 4094042157) (lf 4094042157)) (lf 140752589652128) (lf 123156845821996) (lf 1062970470351863900))) (node (node (node (lf 94568470126724) (lf 76970511679500) (lf 94568470126724) (lf 94568470126724)) (lf 1515687) (lf 13577380161132188991536) (lf 1144024266984898588)) (node (node (lf 4093911069) (lf 846764694902669326) (lf 4093911069) (lf 4093911069)) (lf 9298023808193998979228) (lf 141304224768237) (lf 1080989268317175908)) (node (node (lf 125906229502117) (lf 990876586591518746) (lf 125906229502117) (lf 125906229502117)) (lf 8053850136) (lf 3375473) (lf 87965628260384)) (node (node (lf 59927477723173) (lf 8560280132286187012132) (lf 59927477723173) (lf 59927477723173)) (lf 1099005867797004452) (lf 14228602938) (lf 630578719991365640))) (node (node (node (lf 3557007385) (lf 720652911562194956) (lf 3557007385) (lf 3557007385)) (lf 8120639529) (lf 2056439) (lf 1035937876733116456)) (node (node (lf 121506840682637) (lf 990888681219162126) (lf 121506840682637) (lf 121506840682637)) (lf 70922862567473) (lf 9445872510601273245884) (lf 846775145363636232)) (node (node (lf 1384489) (lf 738678306127511584) (lf 1384489) (lf 1384489)) (lf 138553499295900) (lf 102265050841116) (lf 846775148047990832)) (node (node (lf 8707709976289488437388) (lf 8560280138883256778800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66527500738601) (lf 15436677222) (lf 6051225685288554807304)))) (node (node (node (node (lf 1006706695) (lf 792708306576998408) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 6308888646) (lf 132503030833321) (lf 132503030833321)) (lf 68727060930661) (lf 138553766936676)) (node (node (lf 828750302635278472) (lf 8560136003903971360780) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738222026805) (lf 991351) (lf 900822191598682156)) (node (node (lf 123708011454623) (lf 120952588042254) (lf 123708011454623) (lf 123708011454623)) (lf 1900745) (lf 70926621089857) (lf 1044933529236733964)) (node (node (lf 128104984289417) (lf 87967239110688) (lf 128104984289417) (lf 128104984289417)) (lf 8657838173) (lf 13423149096) (lf 120958292295750))) (node (node (node (lf 110512261243017) (lf 1044909887320621064) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466515) (lf 127550328914000) (lf 1466515) (lf 1466515)) (lf 2089135) (lf 6641602571436743295004)) (node (node (lf 102265185853586) (lf 9445723834631716569100) (lf 102265185853586) (lf 102265185853586)) (lf 106115557187765) (lf 8389615675) (lf 1026937275756085306)) (node (node (lf 450388552992464930) (lf 792718201510559770) (lf 450388552992464930) (lf 450388552992464930)) (lf 134155184283858) (lf 3375401) (lf 12013256718)) (node (node (lf 3020201997) (lf 8707655926492527198244) (lf 3020201997) (lf 3020201997)) (lf 1876069) (lf 131953073193006) (lf 1062977062656868403))) (node (node (node (lf 94568470126724) (lf 1044912086343335948) (lf 94568470126724) (lf 94568470126724)) (lf 1466535) (lf 17248952553) (lf 9298239962830412316700)) (node (node (lf 51131384602653) (lf 87967238717454) (lf 51131384602653) (lf 51131384602653)) (lf 4228243487) (lf 141304224719069) (lf 1117024662405972080)) (node (node (lf 8412490009117514285188) (lf 1153006175592775706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1810525) (lf 3391869) (lf 990879885126164512)) (node (node (lf 130304007577765) (lf 846773493277622320) (lf 130304007577765) (lf 130304007577765)) (lf 15638257891) (lf 136351925076026) (lf 8707493781512778776584))) (node (node (node (lf 3489890328) (lf 8707583855704349605900) (lf 3489890328) (lf 3489890328)) (lf 16711622837) (lf 2056371) (lf 1144024267790204968)) (node (node (lf 990895282853224588) (lf 103359462211598) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115691323553) (lf 17249067199) (lf 98415418261512)) (node (node (lf 31338833158153) (lf 8117360113933724549152) (lf 31338833158153) (lf 31338833158153)) (lf 69825498701855) (lf 136349911810076) (lf 98418102501424)) (node (node (lf 11879702695) (lf 1153018270220795952) (lf 11879702695) (lf 11879702695)) (lf 128108608659625) (lf 17047289982) (lf 8117261021547782684680))))))
set_option maxRecDepth 524288 in
private def p17148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e160c98b8383be08ba5c0c0cb009d2dfe187822e96fb0e941954b7b826204f25bcc32d16ef009418e83ef14b52dd613e80a294cb00940254003827a000c01a42db837629920fec2db03f92dce0bb822896e3106c0dd842296df009c03041ad83f606b25a6c0bd169a02e25b6c19902c12dae00b8b5e96d309cc24f4b6780d22a825b2c09116c701e40008032961301a45844b61822a0bac05e4b5f81e201625aec1e500b52d6e00f8b528117022c1a54a65883629925acc0dd009d2d5e1c78690961304145844b55802205825a9c10700c12d461758298969f009c0818060969b0bac2614b4b8302296a5a4c27d014d026604c8ace968f0e341b24b4582f62d0e00f8034968307ac00d805e967f079402e4b3189c22962501c495166123fe50188fe95ff006457f4a0b892a092a501ca03004e0c6c501834514152cf60088b34967704240324b39875e0dda59bc069019629ba59ac15b02be0f3c1254b3382ee00d2598c27f096d2cbe009815e965b09fc1254b2b83660142594c1b900a12c9e0ef8b14964b038c0274b2382120182590c1bf00a12c7e0138006963b13742424b1b89c210ba0c2c1df03092c6629284f0962f13241b54b1588ba10ca589c01700b52c4600f8006961f00940034b0d88b210ca585c18300692c261ae80ae960f127453a4185803211740c88229158a08bc0ff809d03091a461ac8366813b02743484aeb86b22baa582c0c1009d2c0e23383cd08652c0600d81dd00ad2bfe0cc804095fb0f1c2134afb8676182a57cc069019e02ba57bc35d15eb106c1934af3821a02f4578c299098611f42378aef867a0de2576c0f700b92bae1c48366884b132c225842495d301a4573c131000d0f2613a8040835f04c40d74135826a0f22572c30f02592b8e0e3805295c3067c1164adf861e118c1164add864a0da2029c0e300a52b6e1ad832695b30d6c54f4ad7803206440204ad5868a15521efc01f00c106160c2804087930f241dec3df077929c600f8062898b07ec03242ed898a0bb414c4561821229bc2afc00100c11556013831a89f707ec34944af803e12860fd8062893f127c2574245894213ea118c2310489130e11d84c28aa315542a8454f8ac2157a2a4c5610a9d09462a48250912b03a402c4683894629c229fc4a70d050d1e19a834687fb0ff444a43b9894e0ee2295c52b0a7d1a1e251868694d3128c534434189460d02535c4a314d512e625184b8896b128c25a44b3894612ca038c23f00e1092e11c824a87c7129c1f1434b89520d2a1eac40d07a92b4e065805494c7106c5314ad1812e2b3e00f8032959b12b43114acb868a0c6a0c2c30904e9020e0138033006a0184031831b01060b7c0b3c167030907660ec8050959300cc030808d0202049a13ac02904e92b1e0e38050958b0bfc100822c84eb00ac1364185806a00cc13a818494ab0f1c52a416581ee2a4a025c097006501260248009009505760b2800d02b92b0e121807c958300640cc8164957f053c0d14abd839e014255bc2e5156e045254cc2f515312aee04c8032957317bc2f2850b0bd52ade12c8310956b060c52d4ab38022057a558c4d108492abe19d8606955b0e841b34aab81c2014a554c283062209940524aa781ce014a552c0e7009d2a8e13283109543024c03c4a9f80d202c214cc23b05312a760348a9b851e02c254cc1f50b612a5e0dd8424952b07ec2d544c389860a62549c01700b12a461418310951f0e341b44a8d83061f52545c05900ba006c0f8434989520d22544c05111592a1e1d18332950b0ea41994a8381ee0162540c455066529fe0e98050844b076c1124a7d86020c341364a7b847e08f400a439f873e29ec1c8839d149929ee1cf8a3d0712290a1cfc39307520e7c51b4a798016017a53bc0d5009d0d1e04483468a8f129417685468a0312942804a75847209f4125411784b2095408b44b7894612da539c8910196250a52cc4a314b129c61448a588acf02140514291846602ac148456584660a422a9c5530ace1592537c35d021202ba091c123062d15362b3854c8d0705b41f1416b85c605aa143c4a3050e1a0a0b5c16b0432080a529c4a30d0521ae0b582028a7f0a041738223062506160c2825114a614fa2a2c0e510d514ee29d854494db08e416582790932092a2a1c49709e1093e11c824e8227150c2ac41118222099408949bf893213c244ac4a309220ee412b84b49107128c24a827f09690ee61dc83e28a8715842a14547898a140229ec53d0a8e0942341c48f0969156e24d824d8472093227bc1bf03822252279c9bf038e220a124c23904910f6e27b846f09e50a6e11d84c305350f56251849114d50a5e11d82968633128c34140a987aa11c41ed40a18152096405043178632095418b454b83d6150600d805a8977098c1894341850a12ea0fec1fd04a215042ad854a86770cec23983408353077402d41a38346095c0d44a6b850e12e2343c28909751a0e14484b88d031a1c341834d0d0129a624884b294cf072c0284a65888e298e1e08422862b09e418a4a61830200d252fc2ef04d929760bd8a5b804a00d252cc48f096d295e0be83c50279295620d842294a7159c2a346ef83220112349c02700c51a4604d826c87d7129c0b6826c87cf0a0c09080a2829b053437783f50d2105361f383eb0d25050e0a1814d0029) (ReplayFast.packedGroup 6 0x31660df88e282532b3c1958061011a0e1c0944c57837e25ca5b9cb4316e629c261ec32b00ca0e1c61e4c55837e273a23cc4790671314e56381bf11dd303e0838b6e80eb0f74607405580ea0152628c305045d313e11c823d02b5313659289ce989701bc2424c33847230ca288c4f915721434288861295c3064400c87b888d70c3c2358ae0844b0c0c1124329872e0ca2021c011001a010a381c49b14e91c06381870104d93126046807e988f03845064c45894a1102621c0cb11990b1616280bc98832b444094c3f86b220b20edc30303b50216097808502552aae55588fe987b040409541db83b608ba61dc20109fe1102094c10102512f260bb8bc89873095c0524c3781e60dda61ac0ed01750be61ac8b9a85870b8416184c282330be408c4c3384f209b25dac01b176930c604b80cf00f130be12180cd00f930b61c58c28985706d44ec4c2986b6033c1b3444d889a0cc25dac1e71769309e1e281b516f530962248a8498470d6457a4c2188aa2a1260fc49b04953076583824b09320dd260dc2e3062530665cc88c2982f134420d8426982b2fe44b94c13878e07340bd8002982323fc5f8c2f501262fc2607c1f908812a5e20d8a96929f2d9c4a74c0d93c60d561ca834501260d52605c2db116530261e3813c95370d7454d4c0781b20db2602cb67128d300e11c823d02c1300611c823d08ea12041e8816097ff06540c4826c97fb07e40d7c41b038206ba5fdc35b01a602c25fcc3c717ef073420d8b7116f608340d74bef88362fba5fac06b017d2fce078837897e3035c08c4bef878e07342114b2f80162cba5f6c239047a058a5f5c6190c360fb430e4be786060b5a5d9c0e301c226225c4c35b06b22002184c303061e28320cec309033a08ba56cc1e309d610c24d8c38b074626c2526c0e313511ee618f80448f53078c5e1478f88ce1b723bec35b06b225623b1c23904760b52396c23f047602f2156c399075a29320d6cb2b055a06b4594872c855b06b4156845d035a2f0c5928736816b0b3c05a82d68e63129c5c442ad974e1cc2151cba711fd09ce15682a2822709cc08946fd80322eca31bc0cf15b10d1e13e8636846b12a41a341ad96561e3c11a8be709d606b421a42358dfa2c943d482348dfb1e3c37e877d03d21d8a3bec78f0dfa2f9c27584350dfa06b622181ad065a1df237ec6fd0f531e3c3b6c4eb03c61d7e22e84348dfb11745928b210eda06443c781e3086a08dc271875f0f722c9437e87a897d3113c1964b1189d610da3b1cb21035a1d8a37ec3ad065518b631585ef0a2e18b211bc303045d08d611b823516221bf258fc3cd164d1e3e5d3878f046e08d458f4be7964a06b43c04be581da0dda5e9c01917a506b60dc81ac8467005c02b41ad846608d40d64be3804a00ca149c0d916ad03ae0758293021a02da02dc1ed00b51bbe00c86ee941b28645064be1972a23fa5efc38706552f7600f8ac897b70e2c1954a19973228625b3c0c316cd2c260618b0896c7024406c8b6296e707e45b94bd9804a2b2a2aec35906d5122e222832c8227122c089855c8aa7038c070882a89ab12fc26a449f8196033c45e427784ee127a122c55304892f5e17482028917122c1184bd58a5e0a1452c40a7810a029a5e9c19102bd2f4625f8564979f13941bb469588ba1a525e6c27b093605441264bcb892a09fc25c4bc983f208b25e3c469178b138c21a4bc389d610d25e0c131027d124e2498318977f005c5da4bbb81f62eea5dec44306592eee00d81e700bd2ace13e8248801300245594bb9811a0e1c096464b868a192a5dbc0f503c2015a5dac0f500ad2ece0c4813302b52ec60c8822e975f0f3c1e58484975b09f40524bab88a60cca5d4c3cd03d62c32058c1c5051e02c45b4c005172d2d461e381310382106c09f8b97084e090414684c905a903260f6805c815f0d6c06480ae94c30ea41954a1b803e2982476c02506391b761e684308dab01bc19b46d389c610c2359c0c1168107f60fe81b086e703c41b9462f848618ba34ec3210be11a5e0048b548c8702f45a880b887570eac195463f802605822eec39906551736049857089d30a842e243df82120f7a0eac0e103aa015215cc4eb09d20f4215bc2b711da0f0447742b7878a0f1c49442b38b9a17a414f85dc855b0adc15c82ad0d650aa615982a30c7e0a7c32142a385660a8c15486968cef1b7433d83ed0ced1a560ef84348ccf071c0e18a1a8c83042414786668567190434a82b30d391b46121876485a308ec11c82d08c7716841fc861a85a303e418384e505a1050612181408c73116c21a4637893a09321a8c63706a218e41a6863a86a30d441a786d48c6f1b4431b83530da50cc61c883308abb122c5b4453b8a76158a2a6c54d0ab91b761fc83ef0db92b0e0348ac2974f038402746d9974e1b6436b83f70dbd1b661fa83f90db12e9e33c867b07e619d25d2c45306590cbe226832e974713441b64aad86b603245564ba1804e0c725aec01716b92e7e07d81e100b92e76181822a973713441b54af986b62be2579caf30171059e00f8a7100c200d401982df0102081c0b34b9987220caa5cbc41b03610c6e012831a972b0e741954b9384d20f8a5c8c44d06592e3e2608500951f0d64547469187161a420d4c01b03512e360fc8692971703dc59f4b898946104a5c3ca6d02b9)) (q (ReplayFast.packedGroup 6 0xc84532825304be068437c859e8dff2e6437f474d82fa309a3a5c23d0472006c0f5815a8e5b03d4064470583721e22096c08d0e0a00643a6812c8e4f03b4396412d825a2e6438d4705811a1c14096872f16521c1a382c08d025a1c143a587510e1a1c3c0da81fb0e4d1d463a5874d95e201423a5c12d067a08e40f48abb15f21d445948b250f051c16046812d0e0a1d2c3a687518e1e2e9438f474d974e1ddc5d287988e9708f411c83cd16d91c9e3498ad68e0b0234096825f04ba08e40f782030e0a1d943bb870f037e1b442d6470595822a52096c33d002e152c02d805901d21c1409684fb0e4d1d163a88a5f0f291c9e2a58017009a1d2c3b247058f221da452f874c825b1c9c395408d811a1c1419e812d0e4605945ca87b6825b0434026805115b21e2a046c08d178202340868722811b02343a24127847608e40f08b72811b0cf460e878b003e0184019832b020202341c3812d024e0c3c07b87c8983b12bc3a24bc18f161c8c56c80508b9317642e482ab0c292ee60748a92973b17542e3829f0bc51de61f683f90b451d2e3878a9300b603a43a547278e66297c39346f98df21de23a5c77714be1d2a3e4c7c907461eda5b9c30305992c0e0f18b9c95f308ec11c84eb01f20b5252fc23b0472297a578c1b9037e1d9256cc1b90e452b5e0288712958306e40db8710957707a41e68ac0953b005c02d45c58b8a174c15585ec8df31be40bd87688ae3120423a823d0472077400d857107a2058a2b8c1dd003615c200ec01d14f521360ee884c95372e5438c466583be2132300c28f0cc915c60c98c4e867b11d4129848304c20d2419e80a30ae218041a7832a909b06444264a5f84860a3c2e14a4f812215c2522c0910ad5290e078872c8adb024c2b64a15838e1e2a4ebc1ed00bd26d661f882a85d703c45af800b017202f41758af0936707845a849af84fa307202ac131000e015409f49a983c203bc02e498989a2301a16bcbcd05ad25260668a9c925707045bd49258382108a385c70b0e1209b2490c069185d244603480cd1535213600c8c4e908f06f444c47c5837a1c423e1cb6710f9031e44f80c710f91f0606589488f7f090c09f412f861e0ebc09746df83c61b7a3dac24317811b7e2348c508db713ac61b42ad874a0ab233bc3a7146d157e5218293147908960e1880681bb037446e80db1201063e33b86df0db60fc433c410d821a01420c6c1910012057456b824118910436086804f158e03544d18ac7173226ba086c04f031a0304070818f11fe04340c680c1031e2b1c2af8191044a07e43498a228e070cec302455f818206340c78ac718c1063e0d9855f18e20c3c0c7455f8606063a0d6c70302b5063e1968c3d088607e4115418d958e31bc08681b318a6013c0c88ac701c2241c11b844312360ccc1c88926821b24ac563810c82cf063c0c3826c821b1fcc0258025122102be081855f015d0216028810d0f7e0634042807b0cce2c940e18a1102ce0eac4d44167964a059c42381b306062ec44eb4167964a1ed40d681668f7f01ec0c684430f7d01e657c8069185204045dc80788f7f0cb4333cb251471066e5928920831b021403d819b031a013c06a89a08337021403d8c65031a013c06a80e113190636028845d025626d4027845d025603845cc8a14825703e418181e309d60b5c56c8bcd046d043603d891900f62e64492408580f62b1c4948ac7148a2b1c086884d06560cb41c38443075626cc0288ac7164a293c3e087c50366199c11b80f90606066c0c680850256297c115410d8f861efc0b3805080f701ec0868abb00a22c944c48a77133926261d58b2508ce2c0c1e681c3131231a453089ac96072c946314abb821a01ec0288b1f1576013c06a8c56957731941958c71070e138449a410d80f604340288c6d033e119c0d9822f061e2e9c63888fe835701bc19e410d80a204344da810d00f606cc63a8b250366013c06080cb12ae31cc62a410d80f631640d98b73021a2c0c0d581c318b506ae00f804f1576038462e410d80f606ac02781b308ce030406580e10ff6043462d41ab809e007c0198073000e06ac5384b73964a01ec62c81b318ca2c0c5b98c5e98b331dc62c804f01aa038446b4c5998ee013c06080cb01c2232c0d9846718b204360c983cd165e043263bcb25036631d402781b30182032c46781bf18e623a263ac467178531ce0c983cd0f1e0b160ae8b2f058924d6582837680f701ec563893514ee268a4dac1c311fd24d603d8ac7164a26d449a83ab135526d65638a77174e263a49ac07b009e035456380cb126a298419589b5070e139461b407b80f6014463981b3033e2e9c47f8461046d31ce0d9819f177a08dc117830f18e3013c5308c4680f72b1c03d8c7114ee203a638c07b15a22b1c637ca7711c101ee028807b12572b1c637892a8253007c0944c6f958e2b445f3cb991095059e0df816692572b44420407b958e01ec0e1890680f72b1c3f9891b164a248c07c81b3012e012c000807b04822f9c2728a61125531b60cf846703c608da06ec0dd01ce235a547c0e7099e2a3a082c105119931ae1908418821b02e405e810d098610ba634c1e30da5319e170822c86db133c1b649d7837e275a632c32d08861ea2631c1bf12e931860df89d298bf06fc40c4b738366119c5b94c5d837e25ba62dc1bf1025) (ReplayFast.packedGroup 6 0x29d42368495021e03440b982ff1866059c06d81ff026608a40aa801481b708e42378a7508da126c24a83e7160e05d408780d102e6047405b82ff02ce00240ef80da82e70f9c58083a70af1043e0ba846f04fa03441f389af1602049404f81910dee043c05c80c50af1036e5808085105a21b444f80d30ca103460c98419082e055c0b98228818f185c30683810b19031606280c710d90316062894d01b624ca062c0d1018a263213dc3cd0831086e329864f0caa195c28487c482eb0f945e58174821f0b94087417584fa307c0ba4187894a0b9c619417584fa029413e824b08da05d41108ab317a604cc61982ff014505d610d8ab3030e08a40ba81570c7609ea10dc27b030e086c0b9868b07f20fc4310468b8ef216920b9c2e3094e05cc619410f817a043a13dc17514ea126c30e4187956606445a48ab302a2088c0ba827d04720bfc1f58bea82eb2acc13e8175030e1a2c17f827b0dd711b4125468b82ea2acc0c88b4882eb05d45ba454581c203342a2468984fa08e412580a508da02740998bd282eb2acc17f83bf04fa05d4110824b08da30cc0998bd3014905d6090811d05fe0efc559846f04fa05342538c3302e604cc0ba822902aa005405d824b08e601c20a6c689029a1bb434586ea90cb037c346c1d709a21a32417c3630c0520b608688ba88df09f4170824b053311bc14c465b89a2039432d4827803601623e4c05f173223fa09ec3c5030204f2374c4e1141912ce2598a69091e10ba17dc0f103ca117453c8b4d086909165b7855506fa0caa11ac24505f5022e0458235017d01e606780788d1f151c1788111022a021c05e468d95ba2bf2345c3ef0d191a2634486e90d160fa434746e987ee0fc4374468987f20fb41f986888f8b2834147896a852f0a5c1748c668f6f098c12a81a08f6303142b0479786b61c2a3cac131161d1e3e3c7882715a223f23c7c7950f2e27ec0b2889713e61ec44a3879713f60144195804f070e03843c786db14191ec63cb89fb02ca2e0444b47958f2e27ec4c2879516d630123cbc9ff052626141ac879715d60394506832708361cb45004797964a225a3cac89714ee26123c7c1c7140113de2a6856484f708e413d826c89e713dc279478d82f6060c3224769878e19123aec3a513610aa614282a8824f03d409347518a9615c23a5c46918d11d160ef878e8e670cf43ae4719811a1ec237cc6f911fd1c460348c3086af024c1ab470b873a0d9a37cc711105e1be4385810d11411c2e1958907065a110c388882f003e0e1c37c8733131e2b2438580f7061e1c645094733929e1ccc5ef8711105e241c00f80e915911c4638888a108d7043423580508e231c44399c3ab131d1c460b28b9514251be64f084af120d11ae0e381b913c1040e34981f908d5017e47f832d11fe040c02f889d088a113c50b8a0d17c2283c59583348207017c44e80850df1017e38888ff00be262c0b28b95141d017e3a289df0e6623fc02f81eb1722285a02fc9030e96283c388801700be03c44a5810316de281a3a5cb7d11fd1d160d48733938a1c444818a07004e1ccc4c58bb915d2252a399c3ab11fd1c9619a8a0c8e330e8c506471192062b44416470b803e018c5e48b428e1307ac21946f99652277a37bc00b001e0112006c011001a01120e5c1cb03a62762326c2190502306a322c9d11732276a2cec4e116710be607282f88a6702842b5440783da0eee271863882df05bc1dd83e2855314cc20384b484e70aa4139859d0c8a0a84323459d85620a9c32644679136033c432440f8a0a17b2206c5110c2d0f5e1348c38874f0e9c526887c874f036406a88ba808f00645aa8046866b138431c4119874e0462044c335011201c2107c5a50b3a083c2cd42cd958e0232096c28f0c6d0236046812d07ae0b3437c840d16422c9c3b3440d811a04b437c81c300a21be2166c6f9067a2c1416643d7811a04b41eb8b050df10f5e046812d067a0b341eb81df081d0f5e19e808d025a0b341eb830f081a0f34207c08d025a1be402881bf03861d9a206c6f900a2070c3cc8be914310f5e19e808d025a0b3437c823b04720f5c332804f04e61bdc094873287af0234096848108ea0f5c23383e50df208bc206840f047608e402785b30bf617e42e385e304e606fc37fc51f02250b3611d823905991be619e823b04721c2c38c86f9059b0c0c0f182cc8df31be437f87450e1a1c2438c8131077e08ec38887c5051e04fc2d78577085a0af42f047198df20efc37f87450e1a04c419e87250e3203e438887c50f7d1c9606086f90dfe1d143868709067a1c9418180788e4b08ec11c87110f8a0a3c2d785c3085a178415a84cf0ba60c3c3924745867a2cfc5c580f50e8a1dbc5ed87708e8b1d145ed879714be1d4a37fc33d0dfe03a459f470b84be09741298261162a07943a586ff0e151d2e37c81e50e1a078c52f87108dff0cf43938a9a8df3152c11c82cf0e3e1be45f487248df30cf42a581df0e0e1994378801f00c607e422e830f1666089a167c1df03260f340ae412d811a04b419684430df20b3c22a84530dfe1d2c1e6854b0e4a2c6c54d474b84be094c0d3874b0e3d1bfe59482cf811a04b419686f9059e0f345d4870f00a206cc58642cf84761be419e825f04a608e40d387890e96113c387878d00a206cc0e1877709c60c1c16746f98dfe))) (q (q (ReplayFast.packedGroup 6 0x300a038c33f0cb500760388189003a022420e808d018e152c3d7876b16961e6a044c71900e2110c044833d14c61eba044c07104a611d40448463096a00740c4848108fe097c093875109de06941e980ab02720f0c06887750ece13342d44139847608e42e585db0b72187c30e82210556064c2f340d1847608e41fb83c30bbe173c31482ab0ecd02ae11c87c70f32191426685a90ba204e430f4089803a0624038825f04a6069c04487890292120423a80d08113094c12f801d00e2069c0c48443090211d40e5808902fa052405583d30b41052600d8c008113110c0c4801d00e2072c129825f034e060c24084750292061c04441cb865a1dfa0c9c517141905261e983c10b41034605583d30c8a0f1c2d0401d803a0624038844302be052400e815f0e321204038825f03120f8c23a82530efe1ebc231884d096a0f4c3b583c301a1052638c833d02ca05244268bb50f061ddc20d8ab082931c642458a550c89034630c85b90c3a087c1f88148803b06240688017003a1282068c18900e21cd419e808d083a03420c4c07100a21c5c38f848b0119061e1df8b7082fb097c12e825304c20f04380417580a21c3a0b3cac70e2d057e20e845d02ab02343bf41498b4e168c1f485a081a3059400b848108ea120c3a183d1067e0f043648a7b00763004342817d0e55031e04686fa81571e3412f825d04a60984380817d0de5022600d8c0280e3110c19680890df611843bf873500e229c2044c45f08b2118422180ab011102de07a81f0815702ac3c7877f067a05945438782815b174414f85e081571c6412f825d040602ac19e8165015a1d1c39c841b084902b623f8475067a059427684fb0f4e07ec3cf84cb0b8102ae055879a8113118404440ab89f61cd2044c0510e1e1c4c27d870680e307ec39a403f85be020429e403d815a2e5a01cc6130c2a141430b402b975a034401c82c905960ddc19d823904fa00e415f82c916ea047417e803d0ab6056401f80d106060c1c1638bbf179a0b2c044802b0f1e05d43c3889104ea0114055865900e210244fb84ad0afd02ae06580bb1285022611c827d00720afc1648b75023a0bf401e855b0292056401f80d101122f343404089895209d400a80bb011100ae01c82c702aa00e401e803f01a22dd4183827d0ab605645e682fd023a0b2415f82cb02ea00ac055857a805708e402286f7005609d405b8187018d02ae2c486070c12175c05584090176059a0aac2130b69048610989f680e301c433085190cb901c628e8070821f057c0dc81bf1375015e1738500807b2eb401c82c7007a0d1c24e822904fa08e402b80a305fa11e404e40578032062201ec27d014600e416482cb024a05d401c83030242015c114803d02aa2ed408741558376224201ec039007a0b1c2d9412180ae00f4114815500720b1c5ba81250b660c0c16482cb03262ed40ba8120832705d445e4121985627e2087c1bb038226ea02bc0d100720b1c2da803905920b2c0ba8056814b06441114057807e00f4114815500720b2416585f30af217f402b811d014a108430240a58452055406a89aa80af0b2415f829d014a108405d804d00ad029630e85db0b1e145424484bf024215340c94057893e259201fc495007209f416e84b6807b00f401c82c70b6900f65d6803f01a20294114815500720b1c164803d00ae043c4fc81c71121043e13e8276814b00e416482cb02e900fe13e80a500722dd417e811d024a0bfc16382c9057e0b2c01f803d03962cbc08780b7030e031c61941cb80720b1c5ba8bbf024a08a40aa82c9059616d40ba81cb055d0bfe01c827d05bb0c1c05142af917a0734444422981a208a2148c1b909e508a65d6803905920b2c1ba8347058e006411481898312043a114c03905920b2c15f8239030e2dd408e82fd013a0c1c61a80c6844700640048044818f128c25480c70eaa1ef4114822284ef00e418180a282eb05d42bd4229845209dc055857d0a2a160213bc5e10a2a1762114c58d0a2a1652111c57f0bbe02ac2c9415f912206d4444415580720b2c1638436807309f40aa803915660624052403994da09f4505803882430b741484039960e182c13e803902aa098c1888125160e180c090827d0072055413183130a060c4408e846f160e0d8c0af86690d820b7405582af097e15942a885630496121c0c9415f82420d8c13e803902aa098c1898503062204742378b070912057c11183f704520abc3e44229960e09f460f86be8447140c1b1848904ee15642a785d703270abc26a415f8cc619bc16e80ab055e12fc27b84d4824300e40aa827d04c60c440908b070af505560aa8039160e057c18b81210af5057e13e823902be099c53e80a282ab09f40aa80c102be0b9423780bb018226bc559882701b505d6417860a82e703843e4416792c612b44b340c7818e059c2cb837b0b1505c6506805f072e23fa0b3c37d06fe183a0afc27d0dd630ca0a3c2e302e230ca068c27d02a901c628a865e807309f4052815f04fa092c239807109360344559803d0072028c17f8689028e00520afc27d014611bc08e81210175055609280a2821f04cc0af40db8a8a036c07187c081b7151423340d194ea034424d8223044209f455980090dde0292068cab314ea11b424a823904fa0344087817502e60bfc0b380db0dee029206dc23902ea) (ReplayFast.packedGroup 6 0x190443642c7809a194215fc05f129a241459b889e823f047c13987c88437002c15f40c58536031410d42bf86e213ac5a642a9915223041a282a884ef107413b42af941a073c3c742a991520c6c3ee429d89c20f3421484b2852316ec2cc820d0b5509fe17b86a284c3098413ec019079a0c8a130c15902a60f2c1e6842d0852098213bc08d0e2e2ca400e4261826e098428184e309fe149421e818f026e130c2e385d50bf616cc153811284c313045c7854700ae098c12a83e314a6063c2e385d50bf6178c2d985f9054e1bfa12fc2e502360c4212ec2f3088608541074253976608f40728878849b065400c8049001a09f40ad423d847a035406c889a847b2ecc439423b85c20c4a10ec281043a0c4a11cc491055108c60f08b128257119426b842e81b707a421840cb83d22c4204bc3af179d013604b80cb009a2ca44a0404d81c2025c47f804d01aa032c0c38ac712ba1174095409781b603540658187009a038408680970256110c2348b99150a25a206dc0cb01b508a622c843481b72ca45cc8944812f2e6402f404d8196038c11480e3019608e44b1804d01b6025c3ff8957033e08c211cc0c10196038c06a8187009a036c4ab823908a61114227894312ca259c181874b03c6138c16b86de8473038c065832d12ad08c608686df14c2259a094c29100a1025e5688c4301aa032c0c380e3009a030404b80db04620c0c09488ce8463025c11841b99732258204bc051012e032c07081b303722b3c11c8335047624f43c78bc30752110c199423b88ba2f0c4654239838e2342118c0cb01c608a659489428447096412a81148443106c492421f86b2132c5a341e784c609540d341d9886a13241b441cb96562f0a0dac2e5022906b61ac8364834b23fc0d289c3073a06d44b781ad1526204c56888e2835b03a40d641b591fe06945be89c2835b30a449b41a5835a06944b741ad85d62d9c49b41a591c6059462040a58322029400681ad0091064e0dc887f036a25e40d9854083132c944d64187925e232449682451261060e1e38181125505f61f7832c823b04742b34167850a12d20afc48d056a08c2093c4951659032624a827f0499031e3438319091e14da04fc0fb019101c62788434803b007404680890df62b4439a403b87e617ea00ec01d02ce007403888ff024e10742408475018e0f643b583c7038200ec0f080890e661bec1298261013e024431941278076049c0b34071803a107403880c702aa1daa063c5710075007600e8071958e02243788ad10e0d007601d833d024e1d4411d841b003a1d9c0388749051e033456d876f01ee15da038c767083a11fc23a8483148603a427a80710edd007601d833d0ea2049c0af841b003a0f1c09880c7084606bc604844903f205dc184822c818f00ec19e8751024e057c09880c682bf07040e2876682ab04c40e080c7878e1efa044c08902aa057c0638ac7011a1dac0df8ad300a61d3c39387aa82bf11fc01d812708ea2d7400b8a8309ea12040aa83d90e3208e40af88ff0ed61eac12183c709a21aea0afc03b16ba1c6423f812708ea005c54184f5090205541ec847509060cfc1308349003a057c0be87b30ee2017c1ce80e50d1905f61a2879f0f2205d61c8835901ca0d9a0afc6e10dca107c3714155807619943a8871902ce0b34063c7070e362b54389408981120cf43cd408981121d8456a8728811300ec11d823f06aa1cfc044871b169e1d4c58280bc811321345ae8b130ee21eec0d981e1078e04c43df805e8107122c041403b8e5e00ec56886f480771dfc04680c70eca02243c484450032107400e848108ea0f041e88c0100761b5a044c0c70eca00643bf808d067a08f411c81990112056c1df81b302ea05945da8783182e1dda063c0c7036604dc3bf833d011a10741e3841b06560cb421383270a320d843c781f105a21e0a063c155018d04e607a8b50818f1e2c09b848108ea04e438783d9038208e41e3869b026e106c57e86d109921f2406380fb0ec504e60ec878a818f11d424183390d6100760be815f03061e2c09c8789003a06cc0c38765038e071438787c90036031c2058c4e830705f40aa815f803a06d40c1841d011a057c3b54183803a06ec0af801d036a1dca0afc01d02be10742a5808d03721c5a0afc01d02be01340c4415f82be060c00e81b3047a08e40d2840b0326058a0d2c01d036608f411c815b0327006c0dd8722830705f400e81b304be094c0d3818282bf00740d98019189e066409c817d003a06cc3828b130e3d04e600e81390372057c0c94155883a05520c9c13902fa007450a8139009a00740c4c1d315b104e61f281870272064c0be801d0366097c12981bb0e1e06243b2419382fa00740d9825f04a61dcc391818983062c4c0d34139830e107404681390e2d061e0be801d030e107404681b50efd060e240847504720f440ae417d88ba05f400e871908c206240c1847509020f4c38c81b308fe120c19e812715da052419f84f503821d9c3b784d10dcd06260be8719003a061c0e3870c830f00740e08718830707043b5417d88c211740be8719003a06cc2408475047a08e41e88163158e006c38f417d8e32122c38c801d0ea2071c38b414987821da209cc54b0ed50346098828f172d02de54980b7162500ee01d8a7a818f006c0f38bec81570f1c49540898032)) (q (ReplayFast.packedGroup 6 0x754475423d91d205544804233848a27d20fec1551031051e1c38bdc80230044014814702b507be07d89b283ab055402f41c9840611020d2c1e101de08ca0c9c923172223da0c4cacb111501d61d58007800e0b7a017c0cd030d001e0178ac7000d00be003802f021a001c03a816d000e00bc03a808503c61174196844f178a062206ec75d135900be00380dd00ea001c017816d89d603fe19583871269038e0f486dc805f2c940174007800e03fa03ac13b00e903764c1819300a101d603a800710fe03740ef80e3163e0cd443e8be91101038e00380e310f21a4443d40dd800e21c45ca887901ba2e9443e40dd90e221cc1e684591636220418b845501930bdc2f440758192001c07f807502da021406e810c82db2e9c4b740ff82da213a064c007019203fc09fc1d50f9104ee5d387c881ff2ca44b640c990fe21c406481ef066a0cb422a8880819321cc4378243039203fc071887900fa08f4002800104de295c09f813b063a21f41df817707ba119420980c90676192206ec1d500a20cb40d9844f0e4901d603a804f01ba09140ea805e80eb25bc5528974800f01d40fe8b9f0352001c0d28809130e25c45ae8155133106965cf81a905ca2dac5498b5d030e03041798251004e06940aa8b2312ed069657481a484a3094446a42f38df22b0c4bc42e585ca1f8a0fec2df00ea07f454980c116d6061c16b806914de13ec4c042eb83f62cea16bcb9911bd07f60038b99101901d616b81fd172a01d2168c15505a10b96122880c85bf2e644ca42dd82122dba16cc46516350b46122805e84a3055446b41fd972a23720bcc4a7188905b6122887a80c713645a1817700c610fc02b8226810306f43da4075848a269a031c02500c601d44764061899a2a5a01fc1310382106c0fe81ae805f2ca44bf400794ca001c4cb816d12e2286c46c4007805e26640b689710eb21d5c1e388d9003e2d0c567806100c605e40bf808105be09442a481310382106c5cb8155000e2f44213402f805e0f94102816d12e21d643ab841d11b22b3c00f832d168605e40bf806100c60cac01f855708ae0e5c4ca402f82da25c44bd802f14ce21d2017c97b005e26640b68c1312e100be4bd816d005e0b640d182d085b305b44b8897b02f6116419684551336101c4c381c900060efc58d82d7972a264a168c99708a605b44b8817b005e0f145d583230cf219d422d842907f6266c28a867c82db05b443a82d1158e266422e80510386261c3d48b2513250b460b68875165225ea0b6c1a90a9626645c8897a807b05b41ff83b8800f106c0988327007a001a166ca1d0712287a164c5070a1a18a2163c61b07ee188a0c7c6d90772063a0bec17d1741057e15a815e857f096455142b9989a221a095c3cd0255057e246815f0a76134a154c0ef13ad0a76260848f16310a560968940834f096413481a681f30f1c4f8409781f2025a13ec1e3178d0476141811c818f123c06341858cca061213bc109030d09ce165831484e3095c25d415f84e2057a137c88116fa22da130c051065a08243494253879a2c3211ac0f500b102ee1e683cf0e3e1c8411a80bb175e230412988bb06b20cec57583890182033c43681ad01720cdc08083430705094e1e688c1079608d40f482b9086a110c19888b284970cec19b40bb89b6098412588bb1182131c1ac84f909fa231c1c68c2906ce21b406080bb02020e12125c26109b607a45e1824b098e2304129886d0db603cc294868f01750986146829510da18dc45d824b0f85094e584887c849703e41254235879a227c11a88bb01ca22cc34888c0847f0ee4220423d87460db211ac235079a1c841e7823d01da08fc125c47d09b22bba11fc1ad0c8508f61e6889f10da0a3c0668a9f06ba230211ac3cd11660eac43e41ad847e01bc5d7415384ae092c37e410b82162fd2070c359168d0316227878e80ef09f4214815301c201dc062852d023d038e12980d7047903160718077070e031400d84c9046a22bc0d688b0846b038c07080c50032054c1e68429164a08d41ee883b11da287211ac4b3031d038e2148497085a0f340a9807701c217e42cf844f08a60fe42fd852d018e08bc3c740e180ee0e1c1958077070e031400d83cd0992038c45d81ad118101de062801b079a01dc070823481c728e451f80e30ab908d633388b281c301dc062801b079a08d445d8a49009e0384508832b09c60e5c5284235964a2f6c4604159894e128c0c740c78a5e059a03bc0c502b20f342168429067609cc2598bd509c601dc47f86a50d6e0ac4361407788520984062833b04e62f5424b83cd097209bc2598503018e138c11a80c500360cec0ac842d0d4a1adc3618635056201dc027889a846b1b2c36386cf0d86114c1d2838b05b208d2139c0c502a610a419d86730d960fe4366411f8b3e09cc2fc40c58852054c13e829d04ee063c1e583cd023e10a40a9827d053a09dc0c780c500320f2c1e683e307ae0d4213bc29d018a09f427084eb04c2006400d83cd0552013c62385f30bfe142c2fd421b87260caa062c4e1079a10a4259842902a609f4062836f09b2086c0c7427387f217ea10dc4a70036002c1e583cd023e0cdc13b8bae823f2e4c1a540c586de0dc413e84e109d609840ac801b079a10b424b842904360a6c15f8273023e059c062411f857e047c163885f1182) (ReplayFast.packedGroup 6 0x4065d083dd16de040434981f908ba11042198435094a13040d680b8821f043c00e814116f202120a0cb9501b61fb2090cb910fcd043e5ca811711ed00d6012801d00b60f345bb8051024200d206dc0db158e007206dc01d01b60434087805b03be007406a800700b6064400e832d010a110c227823716fe311a09dc1df032200640c287b904b62cf2087c04f0039036e06d813b01b6045c47d40db803a016c06d83cd00a206cc19684430865036e06d810f025e04ee08b824513f9043e06d810f025f04ec00e40db81b6045c5ca8232822f2ca400e410f91f62e9449440db81b6066c00e40db803a0cb42298b2511ed02ee27580da803b0eac00e406383d205b200eca6500c6043c102801d00b6001c02580bb1732050400c8191022e30944624117875e118c56f871d158a07fc04e83c9025e2b9407681168177018c02d810f009606ac05d819103b62e5461288be83b7043c0038b8d15bd02ee025812880c7043c025826101760cb422181db1832016c0ef833500c61a520edc04b05c902ee0258c19021e001c02d804b08ba2c7c59380bb063e05040c2819102b101c60ef845d030a0644236847716fe076c0384261821e016c025826103be0cb40d58335163e218c227885e84c3012c430410f8096043c27d826100962e44429426184c2012c43082ff05b22e645d288c085ff012c42942d980b6012c1e682d91842218a179c45b163509860d5804b172a13ec44841ab809606aa0c4c00b0c7d040e22a833080b7012c02d810310a209144454103972a062408183e5063e1554195834d069e17ec2b784930be106260c4805b0206012c130885b065a110c2278863066a2c6c13e81b3077e1ed442a426180b6040c025832d08a6214a0c4c05b00963064245810280b72c945908b9913aa016c0c4845d17322c840818b81127601d41f280ed0b3a2774259844f15990626086805a82db116c369410394ca040a09fc5090bfd040e09f804b02062e644604103827e040c0a0c04b04c104a65ca87d8820704fc03a81291732012c530885d0206231209fc085025304a402d804b021f2e64449405b80b604a4087813b172a26ea09dc16d0275043e02d804b027e2e540878050827f03fc275813e825304a40a0804b10a2009c0c4426197321f6a0a0c32d172204a403a826100960504172cb99172a22e20a0c2e508aa110c0258245118a1a4c58d8209041a025c1df814100bd0b9602582d197322172130c04b10c2012c12288c283572e5442d4129972a06ac0948050835709845338b9100a2073c196845511de03fc27586e88253012c08740fd89ae14d202dc1290097016c025807480b7016c07880fc8097012c02d80fd02d32a0c0058b9f15e5023e07888268097023c0258b9911f1023e02d80fd16d6016c07e80f1104e012c5cc88eb14ba1fba025c05b02d201d407e808f09f6009c0d5804b104506ae02d80f10327167410d878e8027004c1de416982ca01d2047c05b01fa2dac047409583562d32047c027011e02540258824812b12bc5f3408f804e2e4402582de80b7023c02d8bb900e9023e04a805b172a023c03a80e9028e2d0449189f9095e212204ac08f00b6025403a814781d22c0204acb950325023e1688b95028e03f403a80e90e6e1cec1728205167e248c179802511da2f8c01a8169012a023a172c0fd00ea2e540a382e517721fb2172c147172a23dc52e82d1828e2e5447442978bba001a0a3c07505a203f40748297167e2e540a38bb91091051e07e80e9028d0b4607e80e9052e0b940a38b95048a21140d282d085cb03f41848b951772206214bc30901fa2ee427d8251972a208207ec251035203f2128ca6501fa0a5c128805b00ea05945cf87f702aa1fea07ec25101fa016c03a81650ff22f644a2429794ca0a5a0a3c14706550a5e02d80fd04a201d40b280f70ff22cfc401425187560b9402d800705fe0a5c532825085bb0334058425181ee2c045cf816504a10a5e02d800702ca0bfc5cf80f705ba017c066829685ff0bfc02d800702ca03f453287e685ff0bfc184c02700950bfe02d800702ca03f416e882285cb0eac00382e500b603dc0b280fd16022d04532882485cb001c07e805b05ca0bf43e482ff0e5a23ea17fc02700d203f416e8ae713790bf65cf8b8b0df10b9600380cd00b603dc0b28297864215e207ec075172203f402d8165052e29944014297852e016c07b80fd095e1674196845511a50a5e02d80fd02ca0b9207ec05b01fa006c54140fd81fa01a402d8165052e1e5425788ee852f13ec3f940fd80b603dc27d80fd0b3a0cb422a88f081fb01a40b2879517321fba047c08f007d01e607a89d680b3005c02c405b80f201d202cc05b01fa016203cc29703522e540c98078852f2e5414b88cf048a258214bcb9500f20a5c0c98a6505e71fb400b8bb704790a5e013804b065a01e45ca8193091601a422182f31032191400b819f176e0cec4e18297051e175a179c02715cd064e20e8193172208ca03cc07903520bca004c0090f710bce5ca82f313f213ec49142f38a9601e20dcc3230b3d01e603c833b172a1a7400b8b5d176e25944ec89210df101e603c8b95173227d203cc079172a06e203cc07909f62e6448f4079985204b403c838b073e0c1c02f42e589f61f8216fc245104509be56a8a4a84a31f940aa87e883ab)))) (q (q (q (ReplayFast.packedGroup 6 0x5945dc8025018a2e544a98561144d03165ca890a80e70cb422980c480b7009402d81ab023211640e788a303960094451845913c601cc55541cf823206ac012805b01b611640e58025030b01440df89b7039e270208cc02500b60614012805b023200945908645174a26da0d5c02500b6037c4e38187804a228c53389e281bf009404180251642037a0c2c9e3138e299c451416d972a28a208cc8a9174a223202dc02500b60f940b683e5010a036e5cc88a680b7117406d87a9004a016c5908ba71381036e06d8025023105b604288a282330f9404281188283034c3cb411998da226445280e515d6229a06dc025063e036c4e380ed9642228a06dc0db03c6037c0768b25139103b60df85b281bf2e5445240db80b62c84041cb951391016e454888500b62262036cb99146500460c8801900222b8200ac27500da0052040c0ed15e5016e1e2808080ab2d34217401388b203b402a801316990156076816d085d0096041854b00aa020c22e801d01b600945c587a905f623fc02d8185122d036e02a845d003a036c08c88db01be1ea40a0891481bf0154041801d0232236c0f2845d122e23fc0c3891501be0e3c1ac81d8830f007447f80550106245c17d81859222233208cc055010600745c581191229036e041805508ba2d7419080db0f52101c0ed810f8766040619d839f0d8d036e080808300aa07943af8b15092e036c1d9801d11fe2d74190824f0676028435286c70d6e18d415886c317aa0d4c366410181b60074041805508ba2d7459f80e90202043c08cc05501062cfc07480c103ca007408c410f821e28da08cc77d02e5043e1ef8956820300743fe81191075036e041805517160bec02d40a9830e202c1ef899e81070074054805508ba020c3d48185115d016e5b7817d003a016a054c05508ba020c3d4807b0049020e041801d01522162041c01d0545015602a854b0106007444784fb10b1015602a8083003a06ac06d88f511ce040442c80f1122e239c47a810f002e236c15488ff04860bd406b82330c8e0afc1a5864a8467093c24e84e706f1040600e810081b7007404181ab01b6233448b835d013e252447f41ab8106007401384fb111e27b40d58bd9103d06ae4f6816516a625f202dc05b133d066e0f68bc282fb041c13b416d89ce13646258b4c80e706cc0e78072815f0efc17940839652007447a8ad513d901ce5e188fe80b309545c74055803a01644f58b2900a901665928055803a015402c84fb13d5016602a8025010602bc5d4801d09f626e440f8131161e27b45b7805900e62b3a057c01d06121f5a041c0550106007400b80af00f223fc0b684fb052902be00e816d09f602ba0b9c459162e10d20b6c01d002e0aa447f80e5177213ec4be8b5713d9020e041805480b30d641b3837d0aa9015600e891500aa016400e88f511ce040652e87ea80b3040402a801d01b6005c02c8a9300f2030447f88e715862332080c01d02021fac5ec891682030074080810f97722162080c14111b50156012801d17522162012c01d004a28e402a883b122a040450d89ce82030074012891502da043c4f581df009e0304080804c82db00740128055107628e4457854b1696273a02ac025003a043c4f58b5d115e24540138a3914ee267403889cf078a06fc02a4119803a0d6c4a488ff171a2c0a02dc027003a2d4c5a78958804b2c9402d845d004a00740b681191166079421a8b3f147e1324060855c823300740be88ff02e6117400e819b01ca06ac0f28b3f086a03a408c41ab8fae286c15c419b88ba00740ef854b01ca10d445884c90ab905ce00e817303ca1d7c26481ab0d66066c1b58359133d05f60c2817d03b703d459f417d82fa06ae00e819b10162d2c4b9419b81320a4c41e418583c6117400e843504fa22c426480e1116d05f60f1801d02e6006c5a082a90ebe030408cc4c9023105ce3eb809910ed05b600e8b5d01532b54458405b821e00740b6881f13de009450d89b9083a2c9402d80a900362d0403c80e9052a23fa0b6c01d021e009420e8b250152005c0b688ff025a25045dc897d052627b20b6c079055202be4be80af1281009620e8b250049046600e877d06d5043e27d841d1652009207fc3bb166902a60128083803a13ec4474025804a2184491808303520adc0548702810724a447d8083156a1fca041c017010608d444a86f9025a2342041c8e10526249a012c02501b62d7408780ff004b036c00e88f502321fac01280828233007448a8017023201e45dc88ff025a233208cc01d122a236c1d08119123a101c60841198126036408c41418526245a097c16102de0532090c5a50b420fcc2d34117822e20fc40f874d102d045e3c689ef030226e2087c01d12321fac5a588e681ff03fc0d4886081ff152c06dc01d10b1020e48c8b0b11e9016e5b1897c809723d40db88fe806b07a4586401d94ca00740258035021a036c08b82de806b04bc01a404b81b6012c02d810d0039016e09087f2809700d4025801d01fe138406d805b163e0cb43fa844f0fe1012e01a80db0fce007407f84e101b60cb422a87f4806b043c0a08b9509f6007401a810d00b604dc3c289f90f02020a01ac01d006a02140be8a5a806b0074196803500b6012c02781730886013c06081e90862296c0bb8051058a084c5394141821e036c5ca82451089) (ReplayFast.packedGroup 6 0x126001814503be07a40d18157029e1f2409b8159063e01242fe85c715220aac17085d482b300e400181450346053c09b831f08b600940af81590f49057e18683010006006413a87b8826f051400181e90f92055c09b841d00f20bb418f815e8347000c0a281df0072116c0d18abf085d068e001814503d606cc01c845b03460c8c012859f0bf217d41fa81ce8347000c0a281e903be07ac01281570f920c8c2cf85fd0b8e0af402781c3151a22a20b3c32302cd06561a5824a82cf17d42f1859f0bf20fd410a89e8808b0c7c02241458c7200e200ac019032a051400a8bfe808b0064022824d04e9048602788a703f6228a08cc305030901ce191811f010901b64f1839713cd00e6001812103d2068c012806d046a0c5c0b380730f92078c08c8039063e0d042fe85150bf50466092831f068201242fc852b023100e6308803911060a1411d85c880db01b4512423583460484012800303d201cc3e482f7063e178a10dc2eb10cd078e22884551441048601281a30426048421b843504720c7c0f14039887600e2090c025034610dc109843514d210ec09040cf974a2872004c0190011013602688a5019e219a0b9c17302e2228c50f8a8f1439070e027888c836f1f240db81c3111901ce4f1807313d107b651688ad16b2266a0f2c8ad055e07b20b3c167085e10ec01281a30646084c08c88830682000c19181e4837b152c001416780060f3c19181a3026e009420e821b0a8e10ec21a843d037a17e40f48abf02ae17dc0b381b907de01e4504421b8436220c0b3815e845328841d18a2884370464109ca25146a2e943c74209915228a45178a8f1411081e5168b25115907b651688ad154e28320f2c137083a057e2fe85c70bfe178c25e850702bd078e21d811883b71e743d08bdb0f4505b60b68a20837b17f42fd85f90a26289451a84530f1d068e34a80028023000c0ef801080b7016c06f4085810a22a206fc0df11fd05f622c8003079a10ba082c5e50c26147c30840318062068c0de8677133d026e0be810511b500ae04d802b0dfa02720c0c18103b6146c28f862883b717ac28985ec8397148c28e85ea837f2ae4288840d0a4218aa0dec39b071a26720d1c3ad0eba0e5c4d341938522064c2d282070b7d066e2f286110a1e185a0c9c2130412166a056c0ad0d89061e3508699053e1a7a018c0310abe26920c2c3b30a71040e08181850a3e143c31541858c46143431341818c4a188c28b85e8822f10ac5c340db822e036a01dc5f9007617d20b9c3a3072e01cc52441218c5a0b2420785ea823317f42fd85050bfd03f607e8b1d0a69045e08b82a709d1045e2e182b10ba5040e2f485eb0a1217ba070c121058e0fe41fa861c81bb0bdc36240ad85620a8435a40798b8a02b415282b50b85016e2d985c705760a9c2fe84c30ba900c615680dc8007009402d8079000600c407081ed080e066c07d876d09d62c4451284590206068c08b83230a8e19f433f85070a0a19c411c867a81c3009400180e102e6278a070c00311fe00944e381bd121201e40188a1f171607943af82fb02fa0a6c4a881110c0100c6001802500f22874018811903da101c1148a250992038450f4119804a000c48489c700b620c408c818482e7000c012805b106224245a289c68233000c47f8031004a287403c81e5143e0d6407281728063000c0128a210232000c01289c700b620c40c08909030a000c02d80251062007c03c81db1322024401841198006009451089090006016c0128831138e060408c8185968a278a08cc003004a01e447f89c7037a079458a83bf16f5040e16a82d304f2156a057c0c106d5020e3358671056219b2001c003004a01e4041805b102a061c4db84af11c9000e02d802500062e6441a4003810601e40df8459033600940c381930232061c0c281cb02f62d1408180af0005072e49f83df11e5064e012808300f2061c0c2819301e20a5c2ce8b450207040c489419381e217740c98006837f009403c8083037e016c40a81cb136e1e345a188e483972e2c003809911c906fe03c808300b600940c381bf106e2e9440e41bf804a01e40418187037e06045d28b4311e506fe48784af13d1061e5c581e5000e0cd40f1832a827b17744024083804a020c02d8025030e01e409e8407004a06fc513821b145906fe03c813d004a06fc0ed8b63000d04f602d8025027a061e5ca8832827b009409e8187004a06fe5ed8184830f27945a2890a830b24345a289e6827b01e40f28b150ebe125c01280df049e06f412185ac81bf28145ed805e80f70c845ce407980f201ec01289c680f701e40c3807901be009403d88a281bf01e402d8025114600945108831026206fc09e40db8b5a16bc14f85b080f3009406f80db110a01e41f28459010a072c0c24079804a036c02d88150c8a037c1918079136e068c3c684530cf2116c4e68329139501e603c888481b72c8401280da80f31db403c805083f72f6c45241d99166256c3d88a3e81db013c43b405b80b600940ec89c701da242450f8991020e2d7426289e281db009407641e3875a0e6451941d980b601d20e7c051115106ae028888c823304644db81b7138104660de87c8818b07ec083806480f301e444281c3138101e60df884680b7016c54980c1002e01e45dc8025018a271c47f8ac312a1031602d8a930182)) (q (ReplayFast.packedGroup 6 0x17a401dc20d0b7900d60018009079a00d201cc1e9086500c65018a59032e057200aca25172a28b2008c003001211645c24009804a002422d841d011a00e42708031018e14c418f8011007617cc510839d14510046012831f0012107404680390062031c00884d709c6138422d8003085a01dc09b8073002a010c0b64015883a023400a854b01d500f618f85f08063009420e808d00720024271800308b600c4384803d09c213243e48041063e00ea01ec03d083a0094046803900121374535403d883a009404680390006002422d80310e1200f427184e109921f24020831f0db101160938160807b000c018803d00321074012808d00720024292845b002213745e584b902c2095c12a816f039100f6012800908b600c400881668063000c2a58031007a000c0a8800908b61074012808d007210b426b84e309c2076c06f83d500e6005427f844105d2036a018c31f004a1074046803909920024270800308b6138c06f804100ee10b40218025083a023401c84c90012138422d801109c6037c020842d0062098c1dc81b70d5619ac1f786a8806310b409384c3030d00460de800303be002422d8433001200c4187841d004a023401c8527018e000c0ef84e308b601dc056804502be002420e8025011a00e4293845b015a000c03b830b03be0044220816f01fd00c60018b2700061074012808d0072077c00484e309c2116c26480310322089c10081ff0986037c020831f0772063c09380828083288451788a914520d641c580e706d100c6004845b006200f461d800302a20c8c20e8025011a00e40ef84e309c2016a018c00303be002422d822e8013000c2a5803100120124026831f00061074012808d007210ac59384eb036e031c21c8041039d013620e8025011a00e40048049018e10cc0d9831f0076073a024c41d004a023401c803109b2002402b84eb085204dc0248271029d012620e8025011a00e401884d90012015c214800300ee10b427580c7015a011409d80c8808b0c8c0428043831e095c0264031883a009404680390012000c038804501ba01242158031036e081c3e48173041216dc0d58123019e2a042ba80e7114500c620e8025011a00e4001800900e200c400c804501ba012421582cb02c60c7c021810f024a0402024c43303d2193410e82e70092110206ec0450006009420e808d0072002403880310426045c00c80c7086607a41388209029a04bc1f1847b137d01160128003083a023401c800900e200c4214813703b60114140801509b60c4a022c41d004a023401c8429001204dc03881db085a000c0228031818e107404683230bf601cc2fa80dd03720a040d381e707d617dc1f4803081bb0fdc0b64073864610a40b68157007a047a038c00308ba077c03980710866032600181910032077c22e8009083a00940468039026e2e3c139815b02de11040af801080e7000c0ef845d08661174004841d004a023401c8137171e01cc056c03d04321102039c45d083a009404680390012031c039404d82662cd2024c53f08e211ec27840418d4e1ab41f486a88063288451a89e904522a02004c0030a9600c40018009164e1074012808d007213ac02081b300910106012803100060024593841d011a00e42758040809310ac10987c90356078c0644041836e084c3e481ab05ee16c2004c3b100821074012808d007200241438207087606fa020c009004a1074046803907620a1c103839f02090026001841d004a023401c8041085600c402680090646167c02485e28083000c0188709009a1074012808d0072059c21981b3008203840e740418032220c529869705120102026c00308ba2e0a018c41d004a023401c8429000610b405680dd050e0544018854b02a6151c0d64031809a037420e8025011a00e41438159085213ac1da8031153a04140f6404d81ba00f40018151083a0094046803902b210a4056842d0a96013409084d901d600540d181ad81b61f220d1c54705d211020c3c1b7030e1f22075c77b0f262af438a404d804a10740468039000605642a580dd09d6136c0ed8015034603ac02641a383b606b40264015802a2eba0a9c103141a1e3c55e88ac81bb0c7c06e414f87720722090c429085a037c0f281b70356078c13f404d809a048206ec1a300061074012808d007210b421480ad029e05641e78153146a27a450481e301b9054e0a9818e8347009420e808d007210a4056814f0345056620e8025011a00e421480ad02b2079c01e8b8f10d611020acc323083a00940468039085202b40a781c3023e05620e1c41d004a023401c8429015a053c0e18323085207ac2a384c1171e0bc42a18263186a063c517890f141219044aa41eb8646047c0818a3483871074012808d007210a40a78323034713ac08f816c829f294c1fe825704aa2e3c0e440ad883a009404680390852000c21680ad0322089c0ff831f029d057e3ce87a30bba1d6a0a7c42903222d740a74159944228bc2ee8996815b000c056841d004a023401c82870a960214191803d0852055e2fc85fb07da17da056c0250006152c191841d011a00e4214842d02ad020e0c38083015a0fbc35e82a70d710236046879a82af089c0ff814f94d2063c0424145800e2642024c5f502ba16cc44182110bf60fdc4f440398072116c024842e826f098c17382e3047d) (ReplayFast.packedGroup 6 0x207c56888f4801f004c5cc800d158e223a006c00d1732004a006c013001a003c020891a801f004c006891b005a00d40b28841001e0f7c4ae400f801a00b45238035012e016a006c02d002600ec00780150fd6236c0218091001a044404d88cd0ad6030c00f80fb0ae500365af801b0019005601d800f002600544d28b5b1085005601d800f005a004c00a80291776006c5af8111013602a4031801f148900a6009803b005206ec009802d0076003c02a80590446017407980a7012615a406a805680bb015447f8ab71531016602a8107012614ca00fc8ff15520bd42c34015802a0034088809b0b22305400f80fb09ca15cc2ca841f17ee030c49c401f91fe0bd42c38aa9012615aa006cb5f01e2002c02e80bd0172088c0328269034207c41608bd70019005600a805900d601bc3d88b23003e1f5a037c05110d101ae028887680b3005402a810700b201ac111806504d2021c0d081f3032603cc5eb80bc80cb04540da87b700c901ae0f9858480b323fc0fb82f50b622adc2c2405594fe21da007c013005a00ec00788db00aa2fe44738bbb11fe0e545f84055801e216453b88da801f003c5b5802981361312007c0550052003c079805880cb0bbc006405991fe074406080ed03ea01ba007c00f0053044404d80590b2206642c1820d00c9003e0dd800f00a2302a007c06b0446159c57f800f00522d82035c1990172003c0358aff0146095c12a828304060032037c10705ea16142d8822304bd01b656a814480ab005402a40598222026c2c8844703b2268202ac05110ee303c451403b80aa00ec4218ad1123900ee02a801300761fac5ec8908807700b402a801300b200ec5dd805b095e018e17587fc80b703dc1d7837317ca137c04a405980aa29fc02bcad10fad01560168165002629fc42c8165008b2b54451404394fe2162016c013173200b2020c0c5134500b6009802d12362b545114035965222d2016c02d006900ee5fc84af102d00e607a8a92806b004c01a891515aa287201ac035002600e4484803b018a051201dc35900762ed447f84d1059a0d9201dcbf9138d00e6009803909f60d5446d4039802600d401c8bb505f223fa01ccad517f2239a01ac031002629fc00e88a507160cba018ca7f004d00b622680128057090c4e7402790b2228c01384a110b1009606b862e802b07340e988868027004c00a801d13cd00560098015003a28c200acb910027245c4f684fb143d0046028888e801b083c006825d007500362f4820b0b7d002601583c88007000c0048459079a00542198b1f001a2c6c217841d004a023400880bb062e004c5d481b300690056016800900062ea41e68459001a010c01c80250586005420e808d0022137409a84d7090a010403780bf0062015200ac043001a0b0c016800900062ea41e684590072009418b8015033201045368189017e046c02a4015801a010c02b80250012116400a804502d6110420184050bf204fc2fd405785ce2e3a022c00900061164022832104f501361d08356809303a40b4404780320292022c00d17aa010a018c11b156d00b6006800300121d1453682ce802309ac02b400d804a000c004802d1752003458f83cd019606dc179845903320044209843d02062a22008c00300120f3422c842f05e62c7c0238059166100360128003001200b45d48011079a00c4031845903321cc409a841d011a013427e82ed001a13740228484801b000c004802d079a00c4031804d05da13f427f819908b2003420983e100221cc409a8ba9083a00940468185013a0104045810b04da0cec145824700910136012800900060f34016819908b20034008803100c61cc409a841d011a14d407e804d000600245d48025008b0104045806f049501060db803580a20102006c00908b2000c1e6802d006200440068401006a14942174035801212c40128003079a018c22c81990e6204d420e808d088204ac242804504ca00d2022c20304d200d61a581270676062419b400d8012000c1e6803100c600b40cc8019001a0112018c025000600245d4801108b200c401a81b7073e0ec40828a888063002400183cd08b200c402d829d085d016e0018009005a00441e684590086011e2478199140612dc341825704aa011c101840108810106453885704362232018c3cd08b207a401880e2805b000c0048ba9004a0f3422c8041005a0bcc58681b31512040c0018009079a1164190843d082100b601a802501be00b4036800300b6052c03d405b8006094c004405784ce080c0bc402d80ae016c0208035000600240128135079a116420e808d00da062c26182ed0536099413380fd086601bc016814280db01040018009079a1164635405b80ae0094004803501be010422c80150206151c26089bf0566072c1d8810480af00940018009006a037c02083cd08b21b740c080150a6a0bb403c814b18d5012636a84848083000c00483cd08b201040cb842f16620122020c003004a00240088035094604d41e68459083a0234190841507c2010c247804905e613645988a03090a096412a818906962e3c2618203066e0dbc020807b141901260018009026a1074012808d0946010c2478459006a0a7402484d7090a037c026812700f50136261829b04ca01bc0ca4049873e00541d8819a808705f40044041833605c403682f7041e))) (q (q (ReplayFast.packedGroup 6 0x224a003ca770036002c0038080803f05540214007800e06a4118809d13b1001e0498b6700c606943e480d7154201fc002800703ba06341df841b038a2e5c1558426803729dc00580290036036404983a1155a0d9c5508c0700fe01ac1928005034a1f2415d82ab0361006e1d08aad003e01c44c487c9034a301c00d804d0992017c2558463023101c603881a5014e1f2200fc3e5033e11841d0801f0f922194052401f86760e840f0801f076e02940e086ae805329dc01483a1180e132426884cb0f9202241828463009a12ac0c2400b815a002c05081a9016220645b387ff004226a441540b18676293a056c3a101420cec04983b30c79016e614805a815302842e640a787422622052c0d901260e84603807f09961344089804c814703bc3e4409d80421be204dcc2900b9025e0d4800e804b03c43e48025049e126424e8bf2812b026402e856100e900860498020808b2b44022402b81320112003c0070055012e003804a811b001c3be408b800e1eb2044c007116d021e0038840810b001c4e94083800e27aa040c007115d01f60038a3a80f7001c51b4079800e22c203bc007133d01d6003883c80e7001c4f64071800e256a037c007119901ae003895c80cb001c49c4063800e255a02fc00712bd017600387fc80b7001c4a04059800e20c202bc0071145015600389e280a3001c41d4047800e207a022c007102d010e00389ce8083001c46d403f800e245a01ec007123100ee00388e68073001c48a4037800e242201ac0070fd500ce0038858805b001c48d401d800e247200ac00711e9002e56887d8800f000c1d5800b002a08140078006802b0eac00e810d005a2e5400a80068063090c072807d0c92019c124824f017a095414c40158016059400a892302ca09bc515402d802a00a643088c315aa22aa011c017176d007600a800b001e260a00acac7003a005200fc1e118a1007600f81a9003e2e6403a800b002e2edc02f801d02aa272a00fcb99003a229a009c1d701ca004a00cc1dd008d00260c88019040a02245d8819d0011006e256804c801700b45c8801b003a00b400f800b0046000c08687d503c22eec07d8028805b006c0018be68047008c00dc01b095e006c5c880031732249a014cb511029007e014800b00360074016801f01e22c04414881505f6055441c40218486035c03f401f803e006c1d58020805b007c00d802d00622e64400403196ce000c406880f06ba0b72016c8070ff62c2402f40298036008e5ca8b99108900863e7822500a1007e005801b003e0084024800317321f6c563884a8043007c005801b0042008c3fd805f15ee0bf2011c01b0016007c01080f716022e2c01189110066200a011c0351095008600d80210006008a010c01b174e1f343ed828f06ba1f2c08480030fbe07145b480b2803f006c00f80210df226d457a40218042007c005801b0052051c016814700622f6c01ac155103500c60ba884a805300a442287ff10920d7414781c5083602c40608b01036204c440c4029805204b4018403382aa1fda018c2f9100100b60fe8848805305044014021803e006c5ca8020804711ac3e940218fb22b1c424401f8016006c00f8b3f01d2008402f882b185a1fea010cb3f01d2008442289110ffd008659f80e90182008200fc01b003d00865c4870a803f04a42a9804e8017006c010802300521fe4078801f17762044098802d104a07045af800b017a0a345cb402d8042008c04f801f8042008c00d80290ff203c454587c90036008401180290ff203c45a08811005a090c119801f100900b60108023003600a43fc8b5f00160202014c0290036208c09e801b005a0054412402d8e5a0082014c01b0f921f9c066806914de208a011c01b04a1008600d87d10006006c56388248037000c00d80210f1e309456888fa8043140c00d8003177a003200ac0150659006e010802315a2006c1d58b8b05ad006e010802315a200b4014802d01222e6439e8741124e006c475402d805a07840ee8b9903aa249a016caed05ad00a658080c116c9008e011802780060432011cad105a100865ca802715a200b4014401b8066008c010801a805b06a4001892311d208f40f0813880530eac46e402780060434172401f814215b200dc03702fe00fa00ac44308920032009c4d1078e0dac19284268023140c22f800c801f005400980030022003c22189f100362ed44dc80f90441006e008801a8027000c00a80130023003c5de8b290022059400f88588023003c5de8010802b2ef400740118006005400784430022009c51d8029176a00b2014c00f1476110c03088fe804f005401c80110a0623fc1ed84cf15f5004600a8029176a23fc0088a3d148e0f6c19d812d0cb603a44af40118022009a014c0b70029009e19d803c802b2ca4013401188be003e001801114c2003a008c00f005227c4008816513d6132c00a8bb5177e26e40d9841b15f900560088165005227c4007850311fe0f6c0b289eb17f600544a040118052223c4f881c7002200a6014891b14462b545204029801e112c0148165155d00b65f789ce805300c401a401f808a22c200dc8ff02ca27ac5dc8294802b03a419d865a8027223c56389f0801f000c006c00f001a004c5cc89f0801f004c006800f173230344be400f802600340078b99002a059461189ea802b) (ReplayFast.packedGroup 5 0x4c18380f50042118c0f08b0104562ff400d40218052003c0018011003a003416d80148027008400980228043009c01040138e22001a004c01f06b200240608003002a2e6c3e440098f92002400d800300260052012c0030049002600180150f920714004800d1602014c00b400980060054268820500122a5a014c01f0006087c00a4025958e0052005cac7002d00160028020800f002c0034005800a29dc00b4005804a0064002802b01ae1f240148b9f17f20032015c00b16ca001a014c09f002900160058007003629dc00b8bbb011e1f240028b64804b0094013c00301b20d7c0058015000e024419d80a114ee0e8431880171746028a012cb670045002620e8008800300040254023800201ba010c0010081007e000803e803b000401e401b800200ea00cc0010071005e0008032802b0004016400f80020072006c0010029002e000800b001e010401b8355007d002e000800d0066013c000800d00660354005400d800206a401d8b5d005a08c43e481d7002600e45b580d100dd002e0008041001600ec013803302ca008c0a380390f9204b4037400b8002010400581650066000c563802c8017000401c8003005a002c00987c880170004001802d00462b1c0194007800200d2002c0d7005d00060018005000e0004002800b001a01f419d8097010a005c0078bb70f9204b403580e90061003600580050002059400340098886112c006400595a2002c0108029000a002403a80510712026a004c001001e067c2308ac50012023400780230f9213440578a928013003c01187c90116007c0ee8008800b00a40108025001600040078023000a0c7c00c40058002003c00580230f92006c0468001001e13440a4836b01a60014032401b8016000400780230f9201ec00d806280530084005800101d22a4c012c07518460142010c00b0002059403a8ad500b1006e03480cd14dd002e56880010016006c00780870002003c53f8046803704340054005835e07045bd8155044207e40bb87c908860c0c1164001800201b403b400180060004002833b0151001600d8001000a00a45b3809900ba03c44138bf90089000600d800515260304550800109410016002807315aa0152003cad1010d0016002801b004200a405080250056001c3e4402b81f62eec4d9802a804b0084049802901e22c0402289b3004900a604c8086804306a45cf8b6b0f922d9c0108064803729dc005c07915aa015a003c0d701290016003808314ee001c005833b000a0a4c4fe40058742016c04980d9180e2a8403f84c909a2019c00282410f9203bc05c80bd0c62047414680b503662e5a005c8910526)) (q (ReplayFast.packedGroup 2 0xbdc10b40138036000c05580148023002400c801f00922e7c01189110f91002e00180150016004400e8013000e006c00181830029004e008801d000600540d482db001900460018011004a005c00981a90035004e0018015001200640aa81ef0f910026001801500122b8c00b4009801200a40078003002a) (q (ReplayFast.packedGroup 1 0x342258025002e004400680090032002c0078003002a001c000817b00362eec03087c88003009400b8011001a002400c800b001e004c5dd87c90002) (ReplayFast.packedGroup 0 0x1401280170016003c00180150022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17148 : (runProg 6 (evenMask 217) (s17148,get4 s17148 0) p17148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u119 (R u103 (R u101 Z1987 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z1996 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z1998 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2000 101) 103) 119)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s17148 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6774 u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u119 Z1183 119),Z7686,(R u119 Z1183 119),(R u119 Z1183 119)⟩,Z2681,(R (R (R Z4868 u8 8) u42 42) u72 72)⟩,⟨⟨(R u27 Z518 27),Z6945,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1425 91),(R u121 Z2943 121),(R Z5382 u42 42)⟩,⟨⟨Z724,(R Z7122 u71 71),Z724,Z724⟩,Z1642,(R Z3260 u111 111),Z6014⟩,⟨⟨Z1005,(R Z7429 u111 111),Z1005,Z1005⟩,Z2401,(R (R Z4766 u8 8) u72 72),Z6469⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1242,(R (R Z7772 u99 99) u104 104),Z1242,Z1242⟩,Z2771,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6989,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1502,(R u57 (R u27 Z3012 27) 57),(R Z5454 u36 36)⟩,⟨⟨Z815,(R Z7159 u71 71),Z815,Z815⟩,(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),Z3283,Z6088⟩,⟨⟨Z1036,(R Z7464 u104 104),Z1036,Z1036⟩,(R u44 Z2448 44),(R (R Z4793 u8 8) u72 72),(R Z6580 u99 99)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6860 u104 104),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1307,(R (R Z7809 u104 104) u111 111),Z1307,Z1307⟩,(R u119 (R Z2854 u117 117) 119),Z5090⟩,⟨⟨Z671,(R Z7027 u111 111),Z671,Z671⟩,Z1528,(R u121 Z3132 121),(R Z5677 u42 42)⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z7335 u104 104),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3539,(R (R Z6151 u71 71) u111 111)⟩,⟨⟨(R u21 Z1102 21),(R Z7513 u99 99),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u34 Z2553 34),(R (R Z4824 u8 8) u72 72),Z6690⟩⟩,⟨⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R Z6898 u71 71),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,(R u91 Z1385 91),(R u119 Z2892 119),Z5190⟩,⟨⟨(R u10 Z688 10),(R Z7079 u71 71),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u91 Z1580 91),Z3198,(R Z5790 u42 42)⟩,⟨⟨Z933,(R Z7383 u111 111),Z933,Z933⟩,Z2332,Z3875,(R Z6330 u111 111)⟩,⟨⟨Z1135,Z7640,Z1135,Z1135⟩,(R u119 Z2627 119),(R (R Z4847 u8 8) u72 72),(R Z6732 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6784 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1205,(R Z7701 u99 99),Z1205,Z1205⟩,Z2685,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z554 91),Z6953,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1430 91),(R u57 Z2947 57),Z5403⟩,⟨⟨Z739,(R (R (R Z7137 u71 71) u99 99) u104 104),Z739,Z739⟩,Z1649,Z3269,Z6038⟩,⟨⟨Z1018,Z7438,Z1018,Z1018⟩,(R u44 Z2436 44),(R (R (R Z4775 u8 8) u42 42) u72 72),Z6478⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6830 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1250 u72 72),(R Z7783 u99 99),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2790,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z7005 u99 99),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1506,(R u121 (R u91 Z3041 91) 121),(R Z5468 u36 36)⟩,⟨⟨Z826,(R Z7167 u71 71),Z826,Z826⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),Z3298,(R Z6110 u71 71)⟩,⟨⟨Z1041,Z7475,Z1041,Z1041⟩,(R u44 Z2452 44),(R (R Z4797 u8 8) u72 72),(R Z6605 u104 104)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6871,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1354 u74 74),(R Z7833 u111 111),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2873,(R Z5118 u42 42)⟩,⟨⟨Z675,(R Z7053 u71 71),Z675,Z675⟩,Z1538,Z3158,(R (R Z5755 u36 36) u42 42)⟩,⟨⟨Z918,Z7347,Z918,Z918⟩,(R (R Z2220 u99 99) u108 108),Z3574,Z6238⟩,⟨⟨Z1106,(R Z7533 u99 99),Z1106,Z1106⟩,Z2571,(R (R Z4831 u8 8) u72 72),Z6706⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z6924 u104 104),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1390 91),Z2900,(R Z5282 u42 42)⟩,⟨⟨Z699,(R Z7089 u71 71),Z699,Z699⟩,(R u91 Z1590 91),Z3203,Z5853⟩,⟨⟨(R u27 Z945 27),(R Z7391 u111 111),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2353 u38 38) u174 174),(R (R Z4733 u8 8) u72 72),(R Z6366 u99 99)⟩,⟨⟨Z1139,(R Z7656 u99 99),Z1139,Z1139⟩,Z2649,(R (R Z4855 u8 8) u72 72),(R Z6737 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1212,Z7719,Z1212,Z1212⟩,Z2694,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),Z6976,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1470,(R u121 Z2974 121),Z5409⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z7142 u71 71) u99 99),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1653,Z3274,Z6058⟩,⟨⟨Z1027,(R (R Z7453 u99 99) u104 104),Z1027,Z1027⟩,(R u44 Z2440 44),(R (R Z4780 u8 8) u72 72),(R Z6498 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z6848 u99 99) u104 104),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7788 u99 99) u111 111),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2801 u117 117),(R Z4912 u42 42)⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z7011 u104 104) u111 111),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,Z1511,Z3089,(R Z5475 u42 42)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7302 u111 111),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),Z3306,(R Z6125 u71 71)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z7482 u111 111),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z4802 u8 8) u72 72),(R Z6618 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z6887 u71 71),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u27 Z1377 27),Z7839,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2877,(R (R Z5148 u36 36) u42 42)⟩,⟨⟨Z679,(R Z7065 u71 71),Z679,Z679⟩,Z1549,Z3178,(R Z5761 u36 36)⟩,⟨⟨Z924,(R (R Z7362 u99 99) u104 104),Z924,Z924⟩,(R u44 Z2233 44),Z3596,Z6270⟩,⟨⟨Z1110,(R Z7542 u104 104),Z1110,Z1110⟩,(R Z2588 u98 98),(R (R Z4836 u8 8) u72 72),Z6719⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6934,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u27 Z1395 27),(R u121 Z2932 121),(R Z5363 u36 36)⟩,⟨⟨Z706,(R Z7094 u71 71),Z706,Z706⟩,(R u91 Z1598 91),Z3207,Z5954⟩,⟨⟨(R u91 Z979 91),(R Z7402 u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2371,(R (R (R Z4742 u8 8) u42 42) u72 72),(R Z6382 u111 111)⟩,⟨⟨(R Z1143 u85 85),(R Z7664 u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2656,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R Z6744 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1232,(R Z7726 u111 111),Z1232,Z1232⟩,Z2699,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R Z6983 u99 99),(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1495 u85 85),(R u121 Z2979 121),(R Z5433 u36 36)⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z7148 u71 71) u104 104),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,Z1658,Z3278,Z6078⟩,⟨⟨Z1031,(R Z7458 u99 99),Z1031,Z1031⟩,Z2444,(R (R Z4784 u8 8) u72 72),Z6518⟩⟩,⟨⟨⟨Z176,(R Z6853 u99 99),Z176,Z176⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7804 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u119 (R u103 Z2838 103) 119),(R Z5014 u36 36)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7022 u111 111),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1517,(R Z3102 u108 108),(R Z5612 u36 36)⟩,⟨⟨Z898,(R Z7312 u104 104),Z898,Z898⟩,(R (R Z2164 u98 98) u108 108),Z3316,(R Z6146 u71 71)⟩,⟨⟨(R u21 Z1098 21),(R Z7504 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u121 Z2516 121),(R (R Z4807 u8 8) u72 72),Z6669⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6893 u71 71) u104 104),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1381 91),(R u119 Z2886 119),(R Z5158 u42 42)⟩,⟨⟨(R u10 Z684 10),(R (R Z7073 u71 71) u99 99),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u27 Z1560 27),Z3192,(R Z5776 u36 36)⟩,⟨⟨Z929,(R (R Z7372 u104 104) u111 111),Z929,Z929⟩,(R u37 Z2278 37),Z3859,(R Z6315 u99 99)⟩,⟨⟨Z1114,Z7554,Z1114,Z1114⟩,(R Z2592 u98 98),(R (R Z4842 u8 8) u72 72),Z6725⟩⟩,⟨⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z6940,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,(R u91 Z1421 91),(R u121 Z2937 121),(R Z5378 u36 36)⟩,⟨⟨Z713,(R (R Z7113 u71 71) u111 111),Z713,Z713⟩,Z1626,Z3211,(R Z5994 u99 99)⟩,⟨⟨Z992,Z7408,Z992,Z992⟩,(R (R Z2380 u102 102) u109 109),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z6458 u99 99)⟩,⟨⟨Z1148,Z7675,Z1148,Z1148⟩,Z2665,(R (R (R Z4864 u8 8) u36 36) u72 72),Z6767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z7697 u99 99) u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2682,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨(R u27 Z522 27),Z6947,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1426 91),(R u121 Z2944 121),(R Z5383 u42 42)⟩,⟨⟨Z726,(R (R Z7123 u71 71) u111 111),Z726,Z726⟩,Z1646,Z3264,Z6016⟩,⟨⟨Z1008,Z7431,Z1008,Z1008⟩,(R (R Z2404 u39 39) u175 175),(R (R Z4768 u8 8) u72 72),Z6470⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6824 u111 111),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1245,(R (R Z7773 u99 99) u104 104),Z1245,Z1245⟩,(R (R Z2776 u38 38) u182 182),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7001 u99 99) u104 104),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1503,(R u121 (R u91 Z3029 91) 121),Z5460⟩,⟨⟨Z819,(R Z7160 u71 71),Z819,Z819⟩,(R (R (R Z1867 u98 98) u99 99) u104 104),Z3284,Z6090⟩,⟨⟨Z1038,(R Z7465 u104 104),Z1038,Z1038⟩,Z2449,(R (R Z4794 u8 8) u72 72),(R (R Z6584 u99 99) u111 111)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6862 u104 104),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u10 Z1324 10),(R (R Z7811 u104 104) u111 111),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2859,Z5091⟩,⟨⟨(R u10 Z672 10),(R Z7028 u111 111),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1530,(R u121 Z3138 121),(R (R Z5708 u36 36) u42 42)⟩,⟨⟨Z910,Z7337,Z910,Z910⟩,Z2170,Z3564,(R Z6154 u71 71)⟩,⟨⟨(R u21 Z1103 21),Z7516,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2554,(R (R Z4826 u8 8) u72 72),Z6691⟩⟩,⟨⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R Z6900 u71 71),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,(R u91 Z1387 91),(R u119 Z2894 119),(R Z5199 u42 42)⟩,⟨⟨(R u10 Z689 10),(R Z7084 u71 71),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u91 Z1584 91),Z3199,(R Z5792 u42 42)⟩,⟨⟨Z934,Z7384,Z934,Z934⟩,Z2345,Z3879,Z6353⟩,⟨⟨Z1136,(R (R Z7652 u99 99) u104 104),Z1136,Z1136⟩,(R Z2644 u99 99),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z6733 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6785 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,(R (R Z7707 u104 104) u111 111),Z1206,Z1206⟩,Z2686,(R (R (R Z4874 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z6954 u111 111),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1446,(R u57 Z2950 57),Z5404⟩,⟨⟨Z751,(R (R Z7139 u71 71) u99 99),Z751,Z751⟩,Z1650,Z3270,Z6040⟩,⟨⟨Z1019,(R Z7439 u111 111),Z1019,Z1019⟩,Z2437,(R (R Z4776 u8 8) u72 72),Z6482⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1251 u72 72),(R Z7784 u99 99),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2794,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z621,(R Z7006 u99 99),Z621,Z621⟩,Z1507,Z3052,(R Z5469 u36 36)⟩,⟨⟨(R Z827 u72 72),(R Z7171 u71 71),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),Z3299,(R Z6114 u71 71)⟩,⟨⟨(R u21 Z1043 21),Z7476,(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R u44 Z2453 44),(R (R Z4799 u8 8) u72 72),(R Z6606 u104 104)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6875 u111 111),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1356 u74 74),(R Z7834 u111 111),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2874,Z5119⟩,⟨⟨(R u10 Z676 10),(R Z7057 u71 71),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1539,Z3172,(R (R Z5757 u36 36) u42 42)⟩,⟨⟨Z920,(R Z7348 u111 111),Z920,Z920⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3575,Z6246⟩,⟨⟨Z1107,(R (R Z7534 u99 99) u111 111),Z1107,Z1107⟩,Z2574,(R (R Z4832 u8 8) u72 72),(R Z6713 u71 71)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6926,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1391 91),Z2903,(R Z5317 u36 36)⟩,⟨⟨Z700,(R (R Z7090 u71 71) u111 111),Z700,Z700⟩,(R u91 Z1591 91),Z3204,Z5854⟩,⟨⟨(R u91 Z967 91),Z7394,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R Z4734 u8 8) u72 72),(R Z6370 u104 104)⟩,⟨⟨Z1140,(R Z7661 u104 104),Z1140,Z1140⟩,Z2651,(R (R Z4856 u8 8) u72 72),(R (R Z6740 u71 71) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1214,Z7720,Z1214,Z1214⟩,Z2695,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z6977 u111 111),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1476,(R u121 Z2975 121),Z5412⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R Z7144 u71 71) u99 99),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,Z1654,Z3275,(R Z6066 u99 99)⟩,⟨⟨Z1028,(R Z7455 u99 99),Z1028,Z1028⟩,(R u44 Z2441 44),(R (R Z4781 u8 8) u72 72),(R Z6500 u99 99)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z6850 u99 99),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7790 u99 99) u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2802 u102 102) u117 117),Z4960⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R Z7012 u104 104),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,Z1512,(R Z3099 u108 108),Z5587⟩,⟨⟨(R u65 Z859 65),Z7303,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z3308,(R Z6126 u71 71)⟩,⟨⟨Z1095,Z7483,Z1095,Z1095⟩,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z6654 u111 111)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R Z6889 u71 71),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,(R u91 Z1378 91),Z2878,(R Z5153 u36 36)⟩,⟨⟨Z681,(R Z7067 u71 71),Z681,Z681⟩,Z1550,Z3180,(R Z5765 u36 36)⟩,⟨⟨Z925,(R Z7364 u99 99),Z925,Z925⟩,(R u44 Z2242 44),Z3614,(R Z6274 u111 111)⟩,⟨⟨Z1111,(R Z7543 u104 104),Z1111,Z1111⟩,Z2589,(R (R Z4838 u8 8) u72 72),Z6720⟩⟩,⟨⟨⟨(R u10 Z460 10),Z6935,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u27 Z1398 27),(R u121 Z2933 121),(R (R Z5373 u36 36) u42 42)⟩,⟨⟨Z707,(R (R Z7109 u71 71) u99 99),Z707,Z707⟩,Z1606,Z3208,Z5974⟩,⟨⟨(R u91 Z980 91),(R Z7403 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2377 u102 102) u109 109),(R (R Z4751 u8 8) u72 72),Z6390⟩,⟨⟨(R Z1144 u85 85),(R Z7666 u104 104),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2658,(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z6745 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6801 u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1236,Z7727,Z1236,Z1236⟩,(R u37 (R u21 Z2710 21) 37),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z596,Z6986,Z596,Z596⟩,(R Z1498 u85 85),(R u121 Z2981 121),Z5437⟩,⟨⟨Z806,(R (R Z7149 u71 71) u104 104),Z806,Z806⟩,(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),Z3279,(R Z6082 u111 111)⟩,⟨⟨Z1032,(R Z7460 u99 99),Z1032,Z1032⟩,Z2445,(R (R Z4785 u8 8) u72 72),(R (R Z6570 u99 99) u104 104)⟩⟩,⟨⟨⟨Z177,(R Z6857 u104 104),Z177,Z177⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7805 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u119 (R u103 Z2840 103) 119),(R Z5018 u36 36)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7023,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1518,(R Z3103 u108 108),Z5641⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z7315 u111 111),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3339,(R Z6147 u71 71)⟩,⟨⟨(R u21 Z1099 21),Z7506,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u121 Z2529 121),(R (R Z4809 u8 8) u72 72),(R Z6678 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z6895 u71 71),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1382 91),(R u119 Z2887 119),(R Z5163 u42 42)⟩,⟨⟨Z685,(R (R Z7074 u71 71) u104 104),Z685,Z685⟩,(R u27 Z1564 27),Z3193,(R Z5779 u36 36)⟩,⟨⟨Z930,(R Z7373 u104 104),Z930,Z930⟩,(R u37 Z2285 37),Z3861,(R Z6316 u99 99)⟩,⟨⟨Z1132,(R Z7557 u111 111),Z1132,Z1132⟩,(R Z2593 u98 98),(R (R Z4843 u8 8) u72 72),(R Z6726 u111 111)⟩⟩,⟨⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z6941 u111 111),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,(R u91 Z1422 91),(R u121 Z2939 121),(R Z5379 u36 36)⟩,⟨⟨Z717,(R Z7115 u71 71),Z717,Z717⟩,Z1631,(R Z3236 u55 55),(R Z5998 u104 104)⟩,⟨⟨Z1001,(R Z7425 u99 99),Z1001,Z1001⟩,Z2388,(R (R (R Z4759 u8 8) u42 42) u72 72),(R Z6460 u99 99)⟩,⟨⟨(R u21 Z1151 21),Z7677,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R (R Z2673 u36 36) u180 180),(R (R (R Z4865 u8 8) u36 36) u72 72),Z6768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6781,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1201,(R Z7699 u99 99),Z1201,Z1201⟩,Z2683,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z544 91),(R Z6950 u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1427 91),(R u121 Z2945 121),(R Z5384 u42 42)⟩,⟨⟨Z728,(R Z7124 u71 71),Z728,Z728⟩,Z1647,Z3265,Z6018⟩,⟨⟨Z1011,Z7433,Z1011,Z1011⟩,(R (R Z2406 u39 39) u175 175),(R (R Z4769 u8 8) u72 72),Z6471⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1248 u72 72),(R (R Z7775 u99 99) u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R (R Z2777 u38 38) u182 182),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z7003 u99 99),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1504,(R u121 (R u91 Z3038 91) 121),(R (R Z5464 u36 36) u42 42)⟩,⟨⟨Z822,(R (R Z7163 u71 71) u111 111),Z822,Z822⟩,(R u37 Z1885 37),Z3291,Z6098⟩,⟨⟨Z1039,(R Z7467 u104 104),Z1039,Z1039⟩,Z2450,(R (R Z4795 u8 8) u72 72),(R Z6588 u99 99)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6869 u111 111),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1329,(R Z7812 u104 104),Z1329,Z1329⟩,Z2871,Z5115⟩,⟨⟨Z673,(R Z7030 u111 111),Z673,Z673⟩,Z1533,(R u121 Z3144 121),(R Z5713 u36 36)⟩,⟨⟨Z913,(R Z7338 u111 111),Z913,Z913⟩,(R u44 Z2175 44),Z3570,(R Z6158 u71 71)⟩,⟨⟨(R u21 Z1104 21),(R Z7517 u111 111),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u34 Z2557 34),(R (R Z4827 u8 8) u72 72),Z6692⟩⟩,⟨⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z6921,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,(R u91 Z1388 91),Z2896,Z5210⟩,⟨⟨(R u10 Z690 10),(R (R Z7086 u71 71) u99 99),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u91 Z1585 91),Z3200,(R Z5794 u42 42)⟩,⟨⟨Z935,Z7385,Z935,Z935⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3880,Z6354⟩,⟨⟨Z1137,(R Z7654 u99 99),Z1137,Z1137⟩,Z2647,(R (R Z4852 u8 8) u72 72),(R Z6734 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6788 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1208,(R Z7711 u104 104),Z1208,Z1208⟩,Z2688,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z565,(R Z6973 u99 99),Z565,Z565⟩,Z1447,(R u57 Z2953 57),Z5405⟩,⟨⟨Z753,(R (R (R Z7140 u71 71) u99 99) u111 111),Z753,Z753⟩,Z1651,Z3271,Z6046⟩,⟨⟨Z1021,Z7440,Z1021,Z1021⟩,Z2438,(R (R Z4777 u8 8) u72 72),Z6490⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z6834 u111 111),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R Z1252 u72 72),(R Z7786 u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2797,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z637,(R Z7008 u99 99),Z637,Z637⟩,Z1508,(R u44 Z3069 44),(R Z5470 u36 36)⟩,⟨⟨(R Z828 u72 72),(R Z7298 u99 99),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),Z3302,(R Z6121 u71 71)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z7478,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,Z2455,(R (R Z4800 u8 8) u72 72),(R Z6608 u104 104)⟩⟩,⟨⟨⟨Z247,Z6878,Z247,Z247⟩,⟨(R Z1357 u74 74),(R Z7836 u111 111),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2875,Z5127⟩,⟨⟨(R u10 Z677 10),(R (R Z7060 u71 71) u104 104),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1547,Z3173,(R (R Z5758 u36 36) u42 42)⟩,⟨⟨Z921,Z7349,Z921,Z921⟩,(R u44 Z2229 44),Z3589,(R Z6258 u99 99)⟩,⟨⟨Z1108,(R Z7538 u99 99),Z1108,Z1108⟩,Z2580,(R (R Z4834 u8 8) u72 72),Z6715⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6928,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1393 91),(R u121 Z2930 121),(R Z5342 u36 36)⟩,⟨⟨Z701,(R Z7091 u71 71),Z701,Z701⟩,(R u91 Z1592 91),Z3205,Z5857⟩,⟨⟨(R u91 Z971 91),Z7399,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R Z4738 u8 8) u72 72),Z6377⟩,⟨⟨Z1141,(R (R Z7662 u104 104) u111 111),Z1141,Z1141⟩,Z2652,(R (R Z4857 u8 8) u72 72),(R Z6742 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6797 u99 99),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1219,(R Z7723 u111 111),Z1219,Z1219⟩,Z2696,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u10 Z579 10),Z6979,(R u10 Z579 10),(R u10 Z579 10)⟩,Z1483,(R u121 Z2976 121),Z5431⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7146 u71 71) u104 104),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z1655,Z3276,(R Z6068 u99 99)⟩,⟨⟨Z1029,(R (R Z7456 u99 99) u111 111),Z1029,Z1029⟩,(R u44 Z2442 44),(R (R Z4782 u8 8) u72 72),Z6510⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z6851 u99 99) u111 111),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7793 u99 99),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z647,(R Z7013 u104 104),Z647,Z647⟩,Z1513,Z3100,Z5594⟩,⟨⟨(R u65 Z866 65),Z7304,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u121 Z2106 121),Z3312,(R (R Z6138 u71 71) u104 104)⟩,⟨⟨(R u21 Z1096 21),Z7487,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2485 u104 104) u111 111),(R (R (R Z4804 u8 8) u42 42) u72 72),Z6659⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R Z6890 u71 71),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,(R u91 Z1379 91),Z2879,(R Z5154 u36 36)⟩,⟨⟨(R u10 Z682 10),(R Z7068 u71 71),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1551,Z3181,(R Z5771 u36 36)⟩,⟨⟨Z926,(R Z7366 u99 99),Z926,Z926⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z3620,(R Z6276 u111 111)⟩,⟨⟨Z1112,(R Z7552 u111 111),Z1112,Z1112⟩,(R Z2590 u98 98),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z6722 u99 99)⟩⟩,⟨⟨⟨(R u10 Z465 10),(R Z6937 u99 99),(R u10 Z465 10),(R u10 Z465 10)⟩,(R u27 Z1402 27),(R u121 Z2934 121),(R Z5376 u36 36)⟩,⟨⟨Z711,(R (R Z7110 u71 71) u104 104),Z711,Z711⟩,Z1620,Z3209,Z5982⟩,⟨⟨(R u91 Z982 91),Z7405,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2378 u109 109),(R (R Z4753 u8 8) u72 72),Z6398⟩,⟨⟨(R Z1145 u85 85),(R Z7673 u111 111),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2660,(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z6747 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6820 u99 99),Z88,Z88⟩,⟨Z1238,(R (R Z7770 u99 99) u104 104),Z1238,Z1238⟩,Z2753,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z608,(R Z6987 u111 111),Z608,Z608⟩,Z1500,(R u121 Z2982 121),Z5443⟩,⟨⟨Z809,(R (R Z7151 u71 71) u104 104),Z809,Z809⟩,(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),Z3281,(R Z6084 u111 111)⟩,⟨⟨Z1033,(R Z7462 u104 104),Z1033,Z1033⟩,(R u44 Z2446 44),(R (R Z4788 u8 8) u72 72),(R (R Z6572 u99 99) u104 104)⟩⟩,⟨⟨⟨Z182,(R (R Z6858 u104 104) u111 111),Z182,Z182⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u119 (R u103 Z2849 103) 119),(R Z5022 u42 42)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7024,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1519,(R u57 Z3106 57),(R Z5667 u36 36)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z7332,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3341,(R (R Z6149 u71 71) u111 111)⟩,⟨⟨(R u21 Z1100 21),(R Z7507 u111 111),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2537 u97 97) u117 117),(R (R Z4815 u8 8) u72 72),(R Z6688 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6896 u71 71) u111 111),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1383 91),(R u119 Z2889 119),Z5187⟩,⟨⟨Z686,(R Z7076 u71 71),Z686,Z686⟩,(R u27 Z1565 27),Z3195,(R Z5780 u36 36)⟩,⟨⟨Z931,(R Z7374 u104 104),Z931,Z931⟩,(R u37 Z2291 37),Z3873,(R Z6318 u104 104)⟩,⟨⟨Z1133,(R Z7560 u111 111),Z1133,Z1133⟩,Z2594,(R (R Z4845 u8 8) u72 72),Z6727⟩⟩,⟨⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z6942,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,(R u91 Z1423 91),(R u121 Z2940 121),(R Z5380 u36 36)⟩,⟨⟨(R Z720 u74 74),(R Z7117 u71 71),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1635,(R u119 Z3239 119),Z6005⟩,⟨⟨Z1002,(R Z7426 u104 104),Z1002,Z1002⟩,Z2389,(R (R Z4761 u8 8) u72 72),(R Z6461 u104 104)⟩,⟨⟨(R Z1173 u55 55),(R Z7679 u111 111),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2675,(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z6771 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),Z6782,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z1202,(R (R Z7700 u99 99) u111 111),Z1202,Z1202⟩,Z2684,(R (R (R Z4872 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z6951 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1429 91),Z2946,(R Z5387 u42 42)⟩,⟨⟨Z733,(R Z7125 u71 71),Z733,Z733⟩,Z1648,Z3268,(R Z6030 u71 71)⟩,⟨⟨Z1016,(R Z7435 u99 99),Z1016,Z1016⟩,Z2435,(R (R Z4773 u8 8) u72 72),Z6472⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1249,(R (R Z7782 u99 99) u111 111),Z1249,Z1249⟩,(R (R Z2778 u38 38) u182 182),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),(R (R Z7004 u99 99) u111 111),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1505,(R u121 (R u91 Z3040 91) 121),(R Z5467 u36 36)⟩,⟨⟨(R Z825 u72 72),(R (R Z7164 u71 71) u111 111),(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),Z3294,(R Z6106 u71 71)⟩,⟨⟨Z1040,(R Z7474 u111 111),Z1040,Z1040⟩,Z2451,(R (R Z4796 u8 8) u72 72),(R Z6598 u99 99)⟩⟩,⟨⟨⟨Z191,Z6870,Z191,Z191⟩,⟨Z1348,(R Z7816 u104 104),Z1348,Z1348⟩,Z2872,Z5116⟩,⟨⟨Z674,Z7033,Z674,Z674⟩,Z1537,(R (R Z3155 u109 109) u117 117),(R (R Z5754 u36 36) u42 42)⟩,⟨⟨Z914,Z7342,Z914,Z914⟩,(R (R Z2219 u108 108) u111 111),Z3572,(R Z6166 u71 71)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7531 u99 99) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u34 Z2560 34),(R (R (R Z4828 u8 8) u36 36) u72 72),Z6698⟩⟩,⟨⟨⟨Z406,(R Z6923 u99 99),Z406,Z406⟩,(R u91 Z1389 91),Z2898,(R Z5248 u36 36)⟩,⟨⟨Z691,(R (R Z7087 u71 71) u104 104),Z691,Z691⟩,(R u91 Z1586 91),Z3201,(R Z5805 u42 42)⟩,⟨⟨(R u27 Z941 27),Z7387,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),Z3881,Z6358⟩,⟨⟨Z1138,(R (R Z7655 u99 99) u111 111),Z1138,Z1138⟩,Z2648,(R (R Z4853 u8 8) u72 72),(R Z6736 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6790,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,(R Z7718 u111 111),Z1210,Z1210⟩,Z2689,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u10 Z567 10),(R Z6974 u104 104),(R u10 Z567 10),(R u10 Z567 10)⟩,(R u21 Z1455 21),(R u121 Z2973 121),Z5408⟩,⟨⟨(R Z771 u71 71),(R (R Z7141 u71 71) u99 99),(R Z771 u71 71),(R Z771 u71 71)⟩,Z1652,Z3273,Z6054⟩,⟨⟨Z1026,Z7441,Z1026,Z1026⟩,Z2439,(R (R Z4778 u8 8) u72 72),(R Z6497 u99 99)⟩⟩,⟨⟨⟨Z141,Z6836,Z141,Z141⟩,⟨(R Z1253 u72 72),(R (R Z7787 u99 99) u111 111),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R Z2800 u102 102) u117 117),Z4908⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z7010 u104 104),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,Z1510,Z3074,(R Z5474 u42 42)⟩,⟨⟨(R Z829 u72 72),(R Z7299 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),Z3303,(R Z6122 u71 71)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z7480 u111 111),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,Z2477,(R (R Z4801 u8 8) u72 72),(R Z6614 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z6886 u71 71),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R Z1358 u74 74),Z7837,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2876,(R Z5128 u36 36)⟩,⟨⟨(R u10 Z678 10),(R Z7062 u71 71),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1548,Z3174,(R (R Z5760 u36 36) u42 42)⟩,⟨⟨Z922,Z7350,Z922,Z922⟩,(R u44 Z2230 44),Z3591,(R Z6262 u104 104)⟩,⟨⟨Z1109,(R Z7540 u104 104),Z1109,Z1109⟩,Z2585,(R (R Z4835 u8 8) u72 72),Z6716⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6932,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,(R u121 Z2931 121),(R Z5354 u42 42)⟩,⟨⟨Z705,(R Z7092 u71 71),Z705,Z705⟩,(R u91 Z1596 91),Z3206,Z5863⟩,⟨⟨(R u91 Z977 91),Z7400,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2367,(R (R (R Z4741 u8 8) u36 36) u72 72),Z6378⟩,⟨⟨(R Z1142 u85 85),(R Z7663 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2654,(R (R Z4858 u8 8) u72 72),(R (R Z6743 u71 71) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6798 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1227 u8 8) u152 152),(R Z7724 u111 111),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,Z2698,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6981,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R Z1494 u85 85),(R u121 Z2977 121),Z5432⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R (R Z7147 u71 71) u104 104) u111 111),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z1656,Z3277,(R Z6070 u104 104)⟩,⟨⟨Z1030,(R Z7457 u99 99),Z1030,Z1030⟩,Z2443,(R (R Z4783 u8 8) u72 72),(R Z6514 u111 111)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z6852 u99 99),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7803 u104 104) u111 111),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2804 u102 102) u117 117),(R Z5013 u36 36)⟩,⟨⟨(R Z665 u69 69),(R Z7015 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1514,(R Z3101 u108 108),(R (R Z5608 u36 36) u42 42)⟩,⟨⟨Z883,Z7309,Z883,Z883⟩,(R (R Z2112 u97 97) u109 109),Z3314,(R Z6145 u71 71)⟩,⟨⟨(R u21 Z1097 21),(R Z7503 u99 99),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R Z2487 u104 104) u108 108),(R (R Z4806 u8 8) u72 72),Z6662⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6892 u71 71) u99 99),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1380 91),(R Z2881 u55 55),(R Z5156 u36 36)⟩,⟨⟨(R u10 Z683 10),(R Z7071 u71 71),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1552,Z3186,(R Z5775 u36 36)⟩,⟨⟨Z927,(R Z7371 u104 104),Z927,Z927⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z3826,(R Z6313 u99 99)⟩,⟨⟨Z1113,Z7553,Z1113,Z1113⟩,(R Z2591 u98 98),(R (R (R Z4840 u8 8) u42 42) u72 72),(R Z6723 u104 104)⟩⟩,⟨⟨⟨(R u10 Z471 10),(R Z6938 u104 104),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u27 Z1403 27),(R u121 Z2935 121),(R Z5377 u36 36)⟩,⟨⟨Z712,(R Z7112 u71 71),Z712,Z712⟩,Z1621,Z3210,Z5986⟩,⟨⟨Z989,(R Z7406 u111 111),Z989,Z989⟩,(R (R Z2379 u102 102) u109 109),(R (R Z4756 u8 8) u72 72),Z6450⟩,⟨⟨Z1147,Z7674,Z1147,Z1147⟩,Z2662,(R (R (R Z4863 u8 8) u36 36) u72 72),Z6765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6821 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,(R (R (R Z7771 u99 99) u104 104) u111 111),Z1240,Z1240⟩,Z2764,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R Z612 u74 74),Z6988,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1501,(R u57 (R u27 Z3003 27) 57),(R Z5444 u36 36)⟩,⟨⟨Z813,(R (R Z7158 u71 71) u111 111),Z813,Z813⟩,(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),Z3282,Z6086⟩,⟨⟨Z1034,(R (R Z7463 u104 104) u111 111),Z1034,Z1034⟩,(R u44 Z2447 44),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z6578 u99 99)⟩⟩,⟨⟨⟨Z187,(R Z6859 u104 104),Z187,Z187⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7808 u104 104) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u119 (R u103 Z2852 103) 119),Z5089⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7026,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1527,(R u57 Z3112 57),(R Z5674 u42 42)⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z7334 u99 99),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,(R (R Z2168 u74 74) u98 98),Z3508,(R (R Z6150 u71 71) u111 111)⟩,⟨⟨(R u21 Z1101 21),Z7509,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2541,(R (R Z4822 u8 8) u72 72),Z6689⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6897 u71 71),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1384 91),(R u119 Z2890 119),Z5188⟩,⟨⟨Z687,(R (R Z7077 u71 71) u111 111),Z687,Z687⟩,(R u27 Z1570 27),Z3196,(R Z5783 u36 36)⟩,⟨⟨Z932,(R Z7376 u104 104),Z932,Z932⟩,Z2329,Z3874,Z6325⟩,⟨⟨Z1134,(R Z7638 u111 111),Z1134,Z1134⟩,(R u119 Z2621 119),(R (R Z4846 u8 8) u72 72),Z6728⟩⟩,⟨⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z6943,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,(R u91 Z1424 91),(R u121 Z2941 121),(R Z5381 u36 36)⟩,⟨⟨(R Z723 u74 74),(R (R Z7120 u71 71) u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1640,(R u119 Z3246 119),(R Z6010 u111 111)⟩,⟨⟨Z1003,Z7428,Z1003,Z1003⟩,Z2392,(R (R Z4765 u8 8) u72 72),(R Z6462 u104 104)⟩,⟨⟨(R u119 Z1181 119),(R Z7681 u111 111),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2677,(R (R (R Z4867 u8 8) u36 36) u72 72),Z6773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17148 ok17148)
